"""Finite incidence relaxation using a marked input. Discovery uses SciPy."""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path
import json
import numpy as np
from scipy.sparse import coo_matrix, vstack
from scipy.optimize import linprog
from conditional import structure, cond_rows, representatives
from shadow import orbit_reps, feature_rows, rows
BASE=Path(__file__).resolve().parents[1]
PROOFS=json.loads((BASE/'results/hierarchy_duals.json').read_text())
def hyper(b,n):
    return max(0,8-max(0,min(8,(b-7+min(n,7))//4)))
@lru_cache(None)
def point_types():
    from rank_oracle import permutations
    G=permutations();G=G[G[:,0]==0]
    bit=1<<G.astype(np.int64)
    lookup={}
    for i,z in enumerate(representatives(0)):
        pts=[x for x in range(16) if z>>x&1]
        for w in set(map(int,bit[:,pts].sum(axis=1))):
            lookup[w]=i
    hist={}
    for z in orbit_reps():
        z=int(z)
        for x in range(16):
            pt=sum(1<<(y^x) for y in range(16) if y!=x and z>>y&1)
            a=(z,z>>x&1,lookup[pt]);hist[a]=hist.get(a,0)+1
    return hist
def make(p,B):
    b=B-p; zz=list(map(int,orbit_reps())); nu=len(zz)
    th=[p+d-PROOFS[f'{b},0,{d}']['lower'] for d in range(2)]
    maxdeg=min(16,max(th)-(p+15)//16)
    xkeys=[];idx={}; names=[];rhs=[];ii=[];jj=[];vv=[]
    def var(x):
        idx[x]=len(xkeys);xkeys.append(x)
    for z in zz:
        if z.bit_count()+b>=11:var(('u',z))
    cond={}
    for d in range(2):
        j,A,tags=cond_rows(0,d,b); j=j.astype(int)
        lr=list(A);labs=[('cap',*tag) for tag in tags]
        for t,k,cn in structure(0,d)[1]:
            if t>0:
                low=PROOFS[f'{b},{t},{k[0]}']['lower'] if t<3 else hyper(b,k[0])
                lr.append(cn*(low-(16-(1<<t))*(j+d-k[0])))
                labs.append(('size',t,*k,low))
        cond[d]=j,lr,labs
        for s in range(th[d]+1):
            if d and s<2:continue
            for i,jv in enumerate(j):
                if jv+d+b>=11:var(('w',d,s,i))
        for a,c in combinations_with_replacement(range(maxdeg+1),2):
            if a+c<=th[d] and (not d or a>0):var(('e',d,a,c))
    def add(label, vals, n=0,equality=False):
        tab=defaultdict(int)
        for x,c in vals:
            if x in idx and c: tab[idx[x]]+=int(c)
        if not tab:return
        for sign in ([1,-1] if equality else [1]):
            row=len(rhs);rhs.append(sign*n);names.append([sign,*label])
            for col,val in tab.items():
                if val:ii.append(row);jj.append(col);vv.append(sign*val)
    U=lambda f: [(('u',z),f(z.bit_count())) for z in zz]
    W=lambda d,s,f: [(('w',d,s,i),f(i)) for i in range(len(cond[d][0]))]
    ed=[x for x in xkeys if x[0]=='e']
    def E(f):return [(x,f(*x[1:])) for x in ed]
    add(['mass'],U(lambda j:1),1,True)
    add(['mean'],U(lambda j:16*j),p,True)
    for d,(j,mat,labs) in cond.items():
        for s in range(th[d]+1):
            if d and s<2:continue
            add(['n',d,s],W(d,s,lambda i:1)+[(x,-1) for x in ed if x[1]==d and x[2]+x[3]==s],0,True)
            add(['meanpoint',d,s],W(d,s,lambda i:15*j[i]-(p+d-s)),0,True)
            for a,lab in zip(mat,labs):
                add(['flat',d,s,*lab],W(d,s,lambda i:a[i]))
        for i in range(len(j)):
            add(['glue',d,i],[(('w',d,s,i),1) for s in range(th[d]+1)]+[(('u',z),-16*point_types().get((z,d,i),0)) for z in zz],0,True)
    # Global flat caps are implied by some marked rows, but cost little.
    j,A,labs=rows(b,orbit_reps())
    for row,lab in zip(A,labs):add(['global',*lab],[(('u',z),v) for z,v in zip(zz,row)])
    for i in range(maxdeg+1):
        add(['degrees',i],E(lambda d,a,c:(16*d-i)*(int(a==i)+int(c==i))),0,True)
    add(['allproducts'],E(lambda d,a,c:a*c),p*p,True)
    add(['second'],E(lambda d,a,c:d*(a+c))+U(lambda j:480*comb(j,2)),p*p+p,True)
    constant=3*comb(p,3)-3*(p-2)*comb(p,2)+7*p
    add(['third'],U(lambda j:10080*comb(j,3)-3*(p-2)*240*comb(j,2))+E(lambda d,a,c:d*(6*(a+c)-(a+c)**2-a*c)),constant,True)
    # Count distinct full signatures with exactly t hits. A fixed extendible
    # t-tuple has at least E_t extensions; its full-hit fiber has size <= cap.
    from shadow import full_capacity,key
    for t,E_t in enumerate([322560,20160,1344,96,8,1]):
        caps=[full_capacity(key(z),b) for z in zz if z.bit_count()==t]
        C=max(caps)
        add(['signature',t],U(lambda j:E_t*int(j==t)-C*comb(j,t)))
    A=coo_matrix((vv,(ii,jj)),shape=(len(rhs),len(xkeys)),dtype=np.int64).tocsr()
    return A,np.array(rhs,dtype=np.int64),names,xkeys
def test(p,B):
    A,h,n,keys=make(p,B)
    from scipy.sparse import hstack,csr_matrix
    # Relax all inequalities by a common epsilon; positive optimum gives a dual.
    a=hstack([A,csr_matrix(-np.ones((len(h),1)))],format='csr')
    sol=linprog([0]*len(keys)+[1],A_ub=a,b_ub=h,bounds=(0,None),method='highs')
    print(B,p,sol.success,round(sol.fun,9) if sol.success else sol.message,flush=True)
    if not sol.success or sol.fun<1e-9:return
    w=np.maximum(0.,-sol.ineqlin.marginals)
    # Every valid solution has sum u=1, sum e=sum w=256. Bound rounding effect.
    for scale in (10**9,10**12):
        wt=np.rint(w*scale).astype(np.int64)
        cols=wt@A; hu=sum(int(x)*int(y) for x,y in zip(wt,h))
        mint={t:int(min(cols[i] for i,key in enumerate(keys) if key[0]==t)) for t in ('u','e','w')}
        gap=mint['u']+256*(mint['e']+mint['w'])-hu
        if gap>0:
            return dict(gap=gap,terms=[[i,int(v)] for i,v in enumerate(wt) if v])
def main():
    res={}
    for B in (79,80,81):
        for p in range(56,75):
            if PROOFS[f'{B-p},-1,0']['lower']>p:continue
            out=test(p,B)
            if out:res[f'{B},{p}']=out
        (BASE/'results/point_duals.json').write_text(json.dumps(res,separators=(',',':')))
if __name__=='__main__':main()
