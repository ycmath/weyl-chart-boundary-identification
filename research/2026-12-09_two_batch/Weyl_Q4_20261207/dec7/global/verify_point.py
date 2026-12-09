"""Integer replay of marked-incidence inequality certificates. No optimizer call."""
from pathlib import Path
import json
import numpy as np
from point_lp import make, BASE, PROOFS


def check_all():
    path=BASE/'results/point_duals.json'
    certs=json.loads(path.read_text())
    gaps={}
    for pair, cert in certs.items():
        B,p=map(int,pair.split(','))
        A,h,_,variables=make(p,B)
        # Iterate only over nonzero terms, using arbitrary-precision Python ints.
        col=[0]*A.shape[1]
        rhs=0;seen=set()
        for i,w in cert['terms']:
            assert 0<=i<A.shape[0] and i not in seen and type(w) is int and w>0
            seen.add(i);rhs+=w*int(h[i])
            for pos in range(A.indptr[i],A.indptr[i+1]):
                col[A.indices[pos]]+=w*int(A.data[pos])
        floor=sum(mult*min(c for c,var in zip(col,variables) if var[0]==kind)
                  for mult,kind in ((1,'u'),(256,'w'),(256,'e')))
        assert floor-rhs==cert['gap'] and floor>rhs
        gaps[pair]=floor-rhs
    candidates={str(B):[p for p in range(56,75)
                if PROOFS[f'{B-p},-1,0']['lower']<=p and f'{B},{p}' not in certs]
                for B in (79,80,81)}
    return dict(exact_contradiction_gaps=gaps,remaining_first_sizes=candidates)
if __name__=='__main__':print(json.dumps(check_all(),indent=2))
