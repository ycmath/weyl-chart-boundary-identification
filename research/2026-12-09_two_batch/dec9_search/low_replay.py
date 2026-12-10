"""Exact low-density degree contradictions. Use --discover to regenerate integer witnesses."""
from functools import lru_cache
from pathlib import Path
import argparse
import json
import subprocess
import sys
import tempfile

import numpy as np
from scipy.optimize import linprog

HERE=Path(__file__).resolve().parent
def _base():
    for p in HERE.parents:
        for rel in ('dec7/global','Weyl_Q4_20261207/dec7/global','dec7_main/global'):
            if (p/rel/'point_lp.py').is_file():return p/rel
    raise RuntimeError("missing December 7 global modules")
sys.path.insert(0,str(_base()))
import shadow
from conditional import cond_rows,structure
from find_flat_certificates import compute
from point_lp import make,PROOFS
from verify_certificates import dual_min

CASES=(56,57,58,59)
@lru_cache(None)
def install_caps():
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'plane_exact'
        subprocess.run(['c++','-O3','-std=c++20',str(HERE/'plane_exact.cpp'),'-o',str(exe)],check=True)
        out=subprocess.check_output([str(exe),'28'],text=True)
    rows=[tuple(map(int,line.split())) for line in out.splitlines()]
    assert [r[0] for r in rows]==list(range(29))
    caps=[r[1] for r in rows]
    shadow.plane_capacity=lambda n: 0 if n<0 else caps[n] if n<len(caps) else 96
    shadow.anchored.cache_clear()
    shadow.full_capacity.cache_clear()
    return caps

def hyper(b):
    return {(3,k):max(0,8-max(0,min(8,(b-7+min(k,7))//4))) for k in range(9)}

def replay_hierarchy(b,certs):
    lower=hyper(b)
    for d in (2,1,0):
        for delta in range(1+(1<<d)):
            cert=certs[f'{d},{delta}']
            j,A,tags=cond_rows(d,delta,b,all_masks=True)
            named={('cap',*t):row for t,row in zip(tags,A)}
            count=j+delta
            for t,k,cn in structure(d,delta,all_masks=True)[1]:
                if t>d:
                    value=lower[t,k[0]]
                    named['size',t,*k,value]=cn*(value-(16-(1<<t))*(count-k[0]))
            score=dual_min(j,count+b>=11,named,cert['terms'],cert['scale'])
            lb=max(0,-((-(16-(1<<d))*score)//cert['scale']))
            assert score==cert['score'] and lb==cert['lower']
            lower[d,delta]=lb
    for (d,k),z in lower.items():
        if d<3:PROOFS[f'{b},{d},{k}']['lower']=z
    return lower

def hierarchy_discover(b):
    lower=hyper(b);certs={}
    for d in (2,1,0):
        for delta in range(1+(1<<d)):
            lb,cert=compute(b,d,delta,lower)
            lower[d,delta]=lb
            certs[f'{d},{delta}']=cert
    return certs

def objective(keys):
    return np.array([k[1]*(k[2]+k[3]) if k[0]=='e' else 0 for k in keys],dtype=np.int64)

def discover(p):
    b=81-p;hier=hierarchy_discover(b)
    replay_hierarchy(b,hier)
    A,h,_,keys=make(p,81);S=objective(keys)
    r=linprog(S,A_ub=A,b_ub=h,bounds=(0,None),method='highs')
    assert r.success
    unit=10**9
    w=np.rint(unit*np.maximum(0.,-r.ineqlin.marginals)).astype(np.int64)
    return dict(hierarchy=hier,degree=dict(unit=unit,terms=[[int(i),int(v)] for i,v in enumerate(w) if v]))

def verify(p,cert):
    b=81-p;lo=replay_hierarchy(b,cert['hierarchy'])
    A,h,_,keys=make(p,81);degree=cert['degree'];unit=degree['unit']
    assert type(unit) is int and unit>0
    col=[unit*int(x) for x in objective(keys)];rhs=0;seen=set()
    for i,w in degree['terms']:
        assert type(w) is int and w>0 and 0<=i<A.shape[0] and i not in seen
        seen.add(i);rhs+=w*int(h[i])
        for t in range(A.indptr[i],A.indptr[i+1]):
            col[A.indices[t]]+=w*int(A.data[t])
    total=sum(mass*min(cc for cc,k in zip(col,keys) if k[0]==t)
              for t,mass in [('u',1),('w',256),('e',256)])-rhs
    lower= -((-total)//unit)
    # The maximum-degree sum is bounded at occupied and absent positions separately.
    th0,th1=p-lo[0,0],p+1-lo[0,1]
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'degree_envelope'
        subprocess.run(['c++','-O3','-std=c++20',str(HERE/'degree_envelope.cpp'),'-o',str(exe)],check=True)
        upper=int(subprocess.check_output([str(exe),str(p),str(b),str(th0),str(th1)],text=True))
    assert lower>upper
    return dict(p=p,b=b,absent_sum_cap=th0,occupied_sum_cap=th1,
                S_numerator=total,S_denominator=unit,S_lower=lower,S_upper=upper)

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--discover',action='store_true');args=ap.parse_args()
    caps=install_caps();fname=HERE/'low_duals.json'
    if args.discover:
        certs={str(p):discover(p) for p in CASES}
        fname.write_text(json.dumps(certs,separators=(',',':'))+'\n')
    certs=json.loads(fname.read_text())
    return dict(exact_plane_capacity=caps,exclusions=[verify(p,certs[str(p)]) for p in CASES])

if __name__=='__main__':print(json.dumps(main(),indent=2))
