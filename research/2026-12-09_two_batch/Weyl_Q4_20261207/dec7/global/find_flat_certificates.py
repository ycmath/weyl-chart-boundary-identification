import sys,json,math
from pathlib import Path
import argparse
from conditional import *
from scipy.optimize import linprog

def compute(b,d,delta,lower):
 if d<0:
  j,A,names=rows(b,orbit_reps())
  counts=j
  lst=[(t,k,tab[orbit_reps()]) for t,k,tab in feature_rows()[3]]
 else:
  j,A,names=cond_rows(d,delta,b);counts=j+delta;lst=structure(d,delta)[1]
 nr=list(A);tags=[('cap',*nm) for nm in names]
 for t,k,tab in lst:
  if t<=d:continue
  L=lower[t,k[0]]
  nr.append(tab*(L-(16-(1<<t))*(counts-k[0])));tags.append(('size',t,*k,L))
 A=np.array(nr,dtype=np.int64)
 ok=counts+b>=11
 sol=linprog(j[ok],A_eq=[np.ones(ok.sum())],b_eq=[1],A_ub=A[:,ok],b_ub=np.zeros(len(A)),bounds=(0,None))
 if not sol.success:raise RuntimeError((d,delta,sol.message))
 scale=10**8; w=np.maximum(0,np.rint(-scale*sol.ineqlin.marginals).astype(np.int64))
 score=int(np.min((scale*j+w@A)[ok]))
 n=16-(1<<d) if d>=0 else 16
 lb=-( -n*score//scale)
 lb=max(0,lb)
 return lb,dict(scale=scale,score=score,lower=lb,terms=[[list(tag),int(v)] for tag,v in zip(tags,w) if v])

if __name__=='__main__':
 parser=argparse.ArgumentParser(description="Optional LP discovery; write new duals to the specified directory")
 parser.add_argument("output",type=Path)
 target=parser.parse_args().output
 target.mkdir(parents=True,exist_ok=True)
 out={};direct={}
 for b in range(4,26):
  j,A,names=rows(b,orbit_reps()); keep=j+b>=11
  sol=linprog(j[keep],A_eq=[np.ones(keep.sum())],b_eq=[1],A_ub=A[:,keep],b_ub=np.zeros(len(A)),bounds=(0,None))
  assert sol.success
  w=np.maximum(0,np.rint(-sol.ineqlin.marginals*10**8).astype(np.int64))
  direct[b]=dict(scale=10**8,smallest_score=int(min((10**8*j+w@A)[keep])),weights=[[list(t),int(v)] for t,v in zip(names,w) if v])
  lower={(3,k):max(0,8-max(0,min(8,(b-7+min(k,7))//4))) for k in range(9)}
  for d in (2,1,0,-1):
   for delta in range(1+(1<<d) if d>=0 else 1):
    lower[d,delta],out[f'{b},{d},{delta}']=compute(b,d,delta,lower)
  print(b,lower[-1,0],lower[0,0],lower[0,1],flush=True)
 (target/'hierarchy_duals.json').write_text(json.dumps(out,separators=(',',':')))
 (target/'shadow_duals.json').write_text(json.dumps(direct,separators=(',',':')))
