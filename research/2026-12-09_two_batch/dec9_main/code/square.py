"""Lower bound on the integer degree square sum by nonnegative pointed-incidence weights."""
from model import ROOT,init,pl,np,json
from scipy.optimize import linprog
from pathlib import Path
import sys

def verify(p,B,strong,discover,threshold):
    init(p,B,strong,discover)
    A,h,_,keys=pl.make(p,B)
    obj=np.array([k[1]*(k[2]+k[3]) if k[0]=='e' else 0 for k in keys])
    path=ROOT/'certificates'/f'square_{p}_{B}.json'
    def lower(w,u):
        assert type(u) is int and u>0
        columns=[u*int(v) for v in obj]
        rhs=0;seen=set()
        for i,t in w:
            assert 0<=i<A.shape[0] and type(t) is int and t>0 and i not in seen
            seen.add(i);rhs+=t*int(h[i])
            for k in range(A.indptr[i],A.indptr[i+1]):
                columns[A.indices[k]]+=t*int(A.data[k])
        m=sum(n*min(v for v,k in zip(columns,keys) if k[0]==kind)
              for n,kind in ((1,'u'),(256,'w'),(256,'e')))-rhs
        return -((-m)//u),m
    if discover:
        sol=linprog(obj,A_ub=A,b_ub=h,bounds=(0,None))
        assert sol.success
        for unit in (10**8,10**11,10**13):
            weights=[[int(i),int(t)] for i,t in enumerate(np.maximum(0,np.rint(-unit*sol.ineqlin.marginals)).astype('int64')) if t]
            ceilnum,num=lower(weights,unit)
            if ceilnum>=threshold:break
        assert ceilnum>=threshold,(p,B,ceilnum,threshold)
        path.write_text(json.dumps(dict(unit=unit,lower_numerator=num,weights=weights),separators=(',',':')))
    data=json.loads(path.read_text())
    lb,num=lower(data['weights'],data['unit'])
    assert num==data['lower_numerator'] and lb>=threshold
    b=B-p
    nonedge=p-pl.PROOFS[f'{b},0,0']['lower']
    theta=max(nonedge,p+1-pl.PROOFS[f'{b},0,1']['lower'])
    return dict(first=p,budget=B,min_square=lb,used=threshold,max_degree_sum=theta,max_missing_sum=nonedge)

if __name__=='__main__':
    p,B,strong,disc,t=map(int,sys.argv[1:])
    print(json.dumps(verify(p,B,bool(strong),bool(disc),t)))
