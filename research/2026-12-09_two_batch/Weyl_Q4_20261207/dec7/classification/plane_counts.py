"""Exact terminal costs for all families sharing a pointwise affine two-plane.
The only first hits used are in that plane. Counts are optimized in the
translation blocks of three exterior cosets. No cell-subset enumeration.
"""
from rank17 import erank, rank


def plane_optimum(maps,K,hits):
    K=set(K)
    hits=set(hits)
    origin=min(K)
    U={x^origin for x in K}
    if (len(K)!=4 or rank(U)!=2 or not hits<=K or
        any(any(g[x]!=maps[0][x] for x in K) for g in maps)):
        raise ValueError("all maps must agree on the stated two-plane containing all hits")
    direction=sorted(U-{0})
    cosets=[]
    placed=set(K)
    for x in range(16):
        if x not in placed:
            C=tuple(sorted(x ^ u for u in U))
            cosets.append(C)
            placed.update(C)
    edges=[tuple((i,g[C[0]]) for i,C in enumerate(cosets)) for g in maps]
    labels=sorted({b for e in edges for b in e},key=lambda b:(-sum(b in e for e in edges),b))
    containing=[[i for i,e in enumerate(edges) if b in e] for b in labels]
    capacity=[2]*len(edges)
    saved=[0]*len(labels)
    best=-1
    chosen=None
    def optimize(j,total):
        nonlocal best,chosen
        if total+2*(len(labels)-j)<=best:
            return
        if j==len(labels):
            best=total
            chosen=list(saved)
            return
        affected=containing[j]
        for d in range(min(capacity[i] for i in affected),-1,-1):
            saved[j]=d
            for i in affected: capacity[i]-=d
            optimize(j+1,total+d)
            for i in affected: capacity[i]+=d
    optimize(0,0)
    out={(x,maps[0][x]) for x in K-hits}
    for (i,t),d in zip(labels,chosen):
        C=cosets[i]
        base=C[0]
        x2=base^direction[i]
        x3=next(x for x in C if x not in (base,x2))
        g=next(g for g in maps if g[base]==t)
        out.update((x,g[x]) for x in (base,x2,x3)[:3-d])
    for g in maps:
        assert erank([x for x in range(16) if x in hits or (x,g[x]) in out])==11
    return len(out),sorted(out)
