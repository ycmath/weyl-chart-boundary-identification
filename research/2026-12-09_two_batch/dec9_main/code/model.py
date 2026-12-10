"""Load the audited pointed model, optionally extending flat bounds for specific budgets."""
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[1]
inputs=[ROOT.parent/'previous'/'dec7',ROOT.parent/'Weyl_Q4_20261207'/'dec7',ROOT.parent/'dec7']
PREV=next(x for x in inputs if (x/'global/point_lp.py').is_file())
sys.path.insert(0,str(PREV/'global'))
import point_lp as pl
import shadow,conditional
import numpy as np
import json
from extended_matching import use_profiles
from find_flat_certificates import compute
from verify_certificates import dual_min,ALL
from conditional import cond_rows,structure
from shadow import rows,feature_rows

def init(p,B,strong,discover=False):
    b=B-p
    if not strong:return
    use_profiles()
    baseline=shadow.full_capacity
    if b==12 and p<71:limit=2
    elif b==8 and p<=73:limit=1
    else:limit=None
    if limit:
        def cap(shape,b0):
            val=baseline(shape,b0)
            return min(limit,val) if b0==b else val
        shadow.full_capacity=cap
        conditional.full_capacity=cap
    def hyper(b,n):
        return max(0,8-(b-7+min(n,7))//4,8*max(0,11-b-min(n,7)),7 if b==8 and p<=73 else 0)
    pl.hyper=hyper
    lows={(3,k):hyper(b,k) for k in range(9)}
    frozen=json.loads((PREV/'results/local_plane.json').read_text())['lower_by_b_plus_r']
    path=ROOT/'certificates'/f'hierarchy_{p}_{B}.json'
    certs={} if discover else json.loads(path.read_text())
    for d in (2,1,0,-1):
        for de in range(1+(1<<d) if d>=0 else 1):
            tag=f'{d},{de}'
            if discover:_,certs[tag]=compute(b,d,de,lows)
            obj=certs[tag]
            if d<0:
                j,A,names=rows(b,ALL);incidence=feature_rows()[3]
            else:
                j,A,names=cond_rows(d,de,b,all_masks=True)
                incidence=structure(d,de,all_masks=True)[1]
            named={('cap',*n):v for n,v in zip(names,A)}
            for t,shape,tab in incidence:
                if t>d:
                    n=lows[t,shape[0]]
                    named['size',t,*shape,n]=tab*(n-(16-(1<<t))*(j+de-shape[0]))
            m=dual_min(j,j+de+b>=11,named,obj['terms'],obj['scale'])
            assert m==obj['score']
            factor=16-(1<<d) if d>=0 else 16
            low=max(0,-((-factor*m)//obj['scale']))
            if d==2:low=max(low,int(frozen.get(str(b+de),0)))
            if discover:obj['lower']=low
            assert obj['lower']==low
            lows[d,de]=low;pl.PROOFS[f'{b},{d},{de}']=obj
    if discover:path.write_text(json.dumps(certs,separators=(',',':')))
