"""Replay the point-conditioned degree cap and global third-moment contradictions.

Uses shadow.py and conditional.py in the same directory or on PYTHONPATH.
"""
from math import comb
from pathlib import Path
import json
import numpy as np
from conditional import cond_rows
from shadow import rows


def min_score(j,A,objective,certificate):
    w=certificate['weights'];rate=certificate['rate'];unit=certificate['unit']
    assert unit>0 and all(isinstance(x,int) and x>=0 for x in w) and len(w)==len(A)
    bound=unit*max(abs(int(x)) for x in objective)+abs(rate)*max(map(int,j))
    bound+=sum(v*int(np.abs(row).max()) for v,row in zip(w,A))
    dtype='int64' if bound<2**63 else object
    # Checked sum of absolute magnitudes precludes fixed-width overflow.
    value=np.asarray(objective,dtype=dtype)*unit+np.asarray(w,dtype=dtype)@A-np.asarray(j,dtype=dtype)*rate
    return int(value.min())


def verify(B,p,certificate):
    b=B-p
    j,A,names=cond_rows(0,1,b,True)
    good=j+1+b>=11
    cell=certificate['cell']
    score=min_score(j[good],A[:,good],15*j[good],cell)
    assert cell['rate']==0
    smin=-((-score)//cell['unit'])
    theta=p+1-smin
    assert theta==certificate['theta']
    j,A,names=rows(b,np.arange(65536))
    good=j+b>=11;j=j[good];A=A[:,good]
    f2=np.array([240*comb(int(k),2) for k in j],dtype=np.int64)
    f3=np.array([3360*comb(int(k),3) for k in j],dtype=np.int64)
    obj=3*f3-(3*(p-2)-2*(theta-6))*f2
    upper=3*comb(p,3)-3*(p-2)*comb(p,2)+(theta-6)*(p*p+p)+p*p+7*p
    cert=certificate['hist']
    score=min_score(j,A,obj,cert)
    unit=16*cert['unit']
    lower_numerator=16*score+cert['rate']*p
    gap=lower_numerator-unit*upper
    assert gap>0,(B,p,gap)
    return dict(B=B,p=p,minimum_residual_edges_at_occupied_cell=smin,theta=theta,
                graph_moment_upper=upper,lower_numerator=lower_numerator,
                lower_denominator=unit,gap_numerator=gap)


if __name__=='__main__':
    data=json.loads(Path(__file__).with_name('matching_weights.json').read_text())
    outputs=[verify(*map(int,k.split(',')),v) for k,v in data.items()]
    print(json.dumps(outputs,indent=2))
