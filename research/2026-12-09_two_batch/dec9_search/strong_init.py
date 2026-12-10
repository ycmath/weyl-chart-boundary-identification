"""Rebuild the December 7 pointed model with the exact plane capacities."""
from functools import cache
from pathlib import Path
import json
import subprocess
import tempfile
import sys

from low_replay import HERE, install_caps
import shadow
import conditional
import point_lp as pl
from find_flat_certificates import compute
from verify_certificates import dual_min, ALL

@cache
def plane_exterior():
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'local_plane_exact'
        subprocess.run(['c++','-std=c++20','-O3',str(HERE/'local_plane_exact.cpp'),'-o',str(exe)],check=True)
        result=json.loads(subprocess.check_output([str(exe)],text=True))
    return {int(k):v for k,v in result['lower_by_b_plus_r'].items()}

def setup(p,B,discover=False):
    """One (p,B) per Python process. Return flat bounds and mutate pl.PROOFS."""
    b=B-p
    install_caps()
    exterior=plane_exterior()
    baseline=shadow.full_capacity
    limit=2 if b==12 and p<71 else 1 if b==8 and p<=73 else None
    if limit:
        def bounded(k,b0):
            val=baseline(k,b0)
            return min(limit,val) if b0==b else val
        shadow.full_capacity=bounded
        conditional.full_capacity=bounded
    def hyper(b0,n):
        return max(0,8-(b0-7+min(n,7))//4,8*max(0,11-b0-min(n,7)),7 if b0==8 and p<=73 else 0)
    pl.hyper=hyper
    lower={(3,k):hyper(b,k) for k in range(9)}
    path=HERE/f'strong_flat_{p}_{B}.json'
    certs={} if discover else json.loads(path.read_text())
    for d in (2,1,0,-1):
        for k in range(1+(1<<d) if d>=0 else 1):
            key=f'{d},{k}'
            if discover:
                _,certs[key]=compute(b,d,k,lower)
            cert=certs[key]
            if d<0:
                j,A,tags=shadow.rows(b,ALL);incidence=shadow.feature_rows()[3]
            else:
                j,A,tags=conditional.cond_rows(d,k,b,all_masks=True)
                incidence=conditional.structure(d,k,all_masks=True)[1]
            named={('cap',*t):row for row,t in zip(A,tags)}
            for t,shape,tab in incidence:
                if t>d:
                    n=lower[t,shape[0]]
                    named['size',t,*shape,n]=tab*(n-(16-(1<<t))*(j+k-shape[0]))
            score=dual_min(j,j+k+b>=11,named,cert['terms'],cert['scale'])
            assert score==cert['score']
            factor=16-(1<<d) if d>=0 else 16
            result=max(0,-((-factor*score)//cert['scale']))
            if d==2:result=max(result,exterior.get(b+k,0))
            if discover:cert['lower']=result
            assert result==cert['lower']
            lower[d,k]=result
            pl.PROOFS[f'{b},{d},{k}']=cert
    if discover:path.write_text(json.dumps(certs,separators=(',',':'))+'\n')
    return lower

if __name__=='__main__':
    from low_replay import objective
    from scipy.optimize import linprog
    p=int(sys.argv[1]);B=int(sys.argv[2])
    L=setup(p,B,'--discover' in sys.argv)
    A,h,_,keys=pl.make(p,B)
    res=linprog(objective(keys),A_ub=A,b_ub=h)
    print(p,B,p-L[0,0],p+1-L[0,1],res.fun)
