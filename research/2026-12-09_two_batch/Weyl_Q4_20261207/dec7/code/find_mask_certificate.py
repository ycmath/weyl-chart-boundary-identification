import sys,json,math
import numpy as np
from scipy.sparse import coo_matrix,vstack
from scipy.optimize import linprog
from pathlib import Path
import argparse
parser=argparse.ArgumentParser(description='Search for a cut-cover lower certificate')
parser.add_argument('output',type=Path)
output=parser.parse_args().output
from rank_oracle import *
board=board_from_hex(json.load((Path(__file__).resolve().parents[1]/'results/board70.json').open()))
g=permutations()
G=g[~board[np.arange(16),g].any(1)]
addr=16*np.arange(16)+G
ng=len(G)
rank=np.asarray([eval_rank(i) for i in range(65536)],dtype=int)
req=11-rank[::-1]
# Minimal cut supports S are complements of flats of rank D-k.
masks=np.arange(65536)
ok=(req>0)
for x in range(16):
 ok&= ((masks&(1<<x))==0) | (req[masks&~(1<<x)]<req)
masks=masks[ok]
mats=((masks[:,None]>>np.arange(16))&1).astype(float)
order=[(j,65535) for j in range(ng)]
seen=set(order)
print('flats',len(masks),flush=True)
for step in range(80):
 rows=[i for i,(j,s) in enumerate(order) for x in range(16) if (s>>x)&1]
 cols=[addr[j,x] for j,s in order for x in range(16) if (s>>x)&1]
 A=coo_matrix((-np.ones(len(rows)),(rows,cols)),shape=(len(order),256)).tocsr()
 rhs=-np.array([req[s] for j,s in order])
 res=linprog(np.ones(256),A_ub=A,b_ub=rhs,bounds=(0,1))
 assert res.success
 print('step',step,'lp',res.fun,'n',len(order),flush=True)
 # Exact candidate dual receipt, one unit = 1/1M.
 coeff=np.maximum(0,np.rint(-res.ineqlin.marginals*1000000).astype(np.int64))
 terms=[[int(j),int(s),int(t)] for (j,s),t in zip(order,coeff) if t]
 load=np.zeros(256,dtype=np.int64); rhs_int=0
 for j,s,t in terms:
  rhs_int+=int(req[s])*t
  load[[addr[j,x] for x in range(16) if s>>x&1]]+=t
 bound=rhs_int-sum(map(int,np.maximum(0,load-1000000)))
 output.write_text(json.dumps(dict(scale=1000000,terms=terms,dual_numerator=bound))+'\n')
 if bound>115000000:break
 added=[]
 for off in range(0,ng,32):
  arr=(mats @ res.x[addr[off:off+32]].T)-req[masks,None]
  # three most violated inequalities per map
  js=np.argpartition(arr,2,axis=0)[:3]
  for k in range(js.shape[1]):
   for i in js[:,k]:
    if arr[i,k]<-1e-7 and (off+k,int(masks[i])) not in seen:
     added.append((off+k,int(masks[i])));seen.add(added[-1])
 if not added:break
 order+=added
