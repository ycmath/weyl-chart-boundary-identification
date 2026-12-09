"""Independent positive controls on the actual minimum-identity branches."""
from itertools import product
from pathlib import Path
import json

def rank(points):
    pivot = {}
    for x in points:
        k=5
        row=1|(x<<1)
        for i in range(4):
            for j in range(i+1,4):
                row |= ((x>>i)&(x>>j)&1)<<k
                k+=1
        while row and row.bit_length() in pivot:
            row ^= pivot[row.bit_length()]
        if row:
            pivot[row.bit_length()]=row
    return len(pivot)

def control(omitted):
    first={(x,y) for x in (0,1,2,4,8) for y in range(omitted,16)}
    H={x for x in range(16) if (x,x) in first}
    assert len(H)==5-omitted  # Every graph takes 5 distinct frame outputs.
    maps=[list(range(16))]
    if omitted==2:
        maps.append([x^(1^((x&14).bit_count()&1)) for x in range(16)])
    basis=set(H)
    second=set()
    for x in sorted(range(16),key=lambda x:len({g[x] for g in maps})):
        if rank(basis|{x})>rank(basis):
            basis.add(x)
            second.update((x,g[x]) for g in maps)
    assert rank(basis)==11 and len(first)+len(second)==82
    total=first|second
    local=0
    for v in range(1,16):
        X={x for x in range(16) if (x,x^v) in first}
        for w,t in product(range(16),range(2)):
            if (w&v).bit_count()%2: continue
            P={x for x in range(16) if ((x&w).bit_count()%2)^t}
            assert len(X&P)>=len(H&P)
            if X&P: continue
            assert not H&P
            g=[x^(v if x in P else 0) for x in range(16)]
            assert rank([x for x in range(16) if (x,g[x]) in total])==11
            local+=1
    return dict(p=len(first),h=len(H),second=len(second),total=len(total),
                distinct_direction_form_pairs_passing=local)

if __name__=='__main__':
    rows=json.loads(Path(__file__).with_name('shared.json').read_text())
    ans=[]
    for i in [2,1]:
        c=control(i)
        c['dp_lower']=next(r['lower'] for r in rows if (r['p'],r['h'])==(c['p'],c['h']))
        assert c['dp_lower']<=c['total']
        ans.append(c)
    print(json.dumps(ans,indent=2))
