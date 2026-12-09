"""Rank/template-only decision at terminal budget 18, for a complete first fiber."""
from itertools import combinations
from rank17 import erank, take, weighted_policy, pair_plane_data, bridge_policy, rank


def classify18(maps,hits):
    H=set(hits)
    r=erank(H)
    def reject(kind):
        return dict(accepted=False,kind=kind)
    def exact(kind,n,S=None):
        result=dict(accepted=n<=18,kind=kind,minimum=n)
        if n<=18:
            if S is None:S=weighted_policy(maps,H)
            S=set(S)
            assert len(S)==n
            assert all(erank(x for x in range(16) if x in H or (x,g[x]) in S)==11 for g in maps)
            result['second']=sorted(S)
        return result
    if len(maps)==1:return exact("one",11-r)
    plane=[]
    for i,j in combinations(range(len(maps)),2):
        common=[x for x in range(16) if maps[i][x]==maps[j][x]]
        lb=22-erank(common)-r
        if len(maps)==2:return exact("pair",lb)
        if lb>18:return reject("pair bound")
        if len(common)<4:return reject("line pair saturated")
        if len(common)==4:plane.append((i,j))
    if not plane:
        g=maps[0]
        K=[x for x in range(16) if all(f[x]==g[x] for f in maps)]
        c=erank(K)
        if len(K)==8:return exact("common form",7-r+4*len(maps))
        masks=[sum((f[x]!=g[x])<<x for x in range(16)) for f in maps]
        assert len(maps)==(1<<rank(masks))
        return exact("output shear",22-r-c)
    i,j=plane[0]
    A,B=maps[i],maps[j]
    K,_=pair_plane_data(A,B)
    for C in maps:
        if all(C[x]==A[x] for x in K):continue
        if r!=2 or len(maps)!=3:return reject("noncommon plane exceeds budget")
        p=[x for x in range(16) if C[x]==A[x]]
        q=[x for x in range(16) if C[x]==B[x]]
        if len(p)<len(q):
            A,B=B,A
            p,q=q,p
        if len(p)!=8 or len(q)!=4:return reject("insufficient union rank")
        common=set(p)&set(q)
        assert len(common)==2 and H==common
        measured={(x,A[x]) for x in K}
        measured.update((x,B[x]) for x in q)
        measured.update((x,A[x]) for x in take(p,common))
        for g in maps:
            known=[x for x in range(16) if (x,g[x]) in measured]
            measured.update((x,g[x]) for x in take(range(16),known))
        return exact("one hyperplane and two planes",18,measured-{(x,A[x]) for x in H})
    # Every map agrees on K. The following checks include every nonedge pair.
    for i,j in plane:
        A,B=maps[i],maps[j]
        K,cosets=pair_plane_data(A,B)
        for k,C in enumerate(maps):
            if k==i or k==j:continue
            shared=[t for t,S in enumerate(cosets)
                    if (C[S[0]]==A[S[0]] or C[S[0]]==B[S[0]])]
            if len(shared)==2:continue
            if r!=4 or len(shared)!=1:return reject("plane: not enough private queries")
            if any(f[x] not in (A[x],B[x],C[x]) for f in maps for x in range(16)):
                return reject("plane: saturated triple misses a coset")
            single=next(t for t in range(3) if t!=shared[0])
            policy={(x,g[x]) for t,S in enumerate(cosets) for x in S[:1 if t==single else 3]
                    for g in maps}
            return exact("one shared exterior coset",18,policy)
    i,j=plane[0]
    policy=bridge_policy(maps,H,i,j)
    assert policy is not None
    return exact("plane bridges",16+len(maps)-r,policy)
