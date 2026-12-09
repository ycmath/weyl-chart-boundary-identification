"""Verified upper capacities and incidence rows for a first signature inside an affine flat."""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import comb
from pathlib import Path
import sys
import numpy as np
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"code"))
from rank_oracle import gf2_rank,eval_rank

@lru_cache(None)
def key(z):
    return (z.bit_count(),gf2_rank(16|x for x in range(16) if z>>x&1)-1,eval_rank(z))

@lru_cache(None)
def flats():
    points=range(16)
    pairs=list(combinations(points,2))
    squares=[a for a in combinations(points,4) if a[0]^a[1]^a[2]^a[3]==0]
    hypers=[[x for x in points if (x&a).bit_count()%2==b] for a in range(1,16) for b in (0,1)]
    return [[sum(1<<x for x in xs) for xs in f] for f in [[(x,) for x in points],pairs,squares,hypers]]

@lru_cache(None)
def plane_capacity(n):
    """Upper bound for maps agreeing on a 2-flat after completing its signs."""
    if n<7:return 0
    if n>=23: # any two of the three block labels determine the map
        return min(96,(n//3)*((n+1)//3))
    # A coset's labels have counts 1,2,3. Enumerate unordered triples of
    # multiplicity profiles and upper bound extendible pairs for each projection.
    prof=[]
    for a in range(13):
        for b in range(13-a):
            for c in range(13-a-b):
                costs=(1,)*a+(2,)*b+(3,)*c
                if costs and sum(costs)<=n-2:
                    prof.append((sum(costs),costs))
    prof.sort()
    @lru_cache(None)
    def row_bound(A,B,C):
        def longest(w):
            z=len(C)-1
            for t in B:
                if z>=0 and w+t+C[z]>=7:z-=1
            return len(C)-1-z
        return sum(longest(w) for w in A)
    best=0
    for ia,(pa,A) in enumerate(prof):
        if 3*pa>n:break
        for ib in range(ia,len(prof)):
            pb,B=prof[ib]
            if pa+2*pb>n:break
            for pc,C in prof[ib:]:
                if pa+pb+pc>n:break
                best=max(best,min(row_bound(A,B,C),row_bound(B,C,A),row_bound(C,A,B)))
    return best

@lru_cache(None)
def anchored(d,r,b):
    if b<11-r:return 0
    if d==4:return 1
    c=(0,1,2,4,7)[d+1]
    if d==3:return min(8,(b-7+r)//4)
    if d==2:return min(96,plane_capacity(b-4+r))
    # k new independent fixed-flat signs. Every map then needs 11-r-k
    # more occupied addresses, each fixes an additional affine frame point.
    return min((322560,20160,1344)[d+1],
               max((b-k)*anchored(d+1,r+k+1,b-k-1)//(11-r-k)
                   for k in range(c-r+1)))

@lru_cache(None)
def full_capacity(shape,b):
    j,d,r=shape
    if b<11-r:return 0
    upper=anchored(d,r,b)
    if b<=17 or b+r<=18:
        common_form=max(1,(b-7+r)//4)
        common_vector=max([1]+[m for m,c,maxj in [(2,7,8),(4,4,4),(8,2,2),(16,0,0)]
                               if j<=maxj and b>=22-c-r and r<=c])
        # If not all pairs meet on a hyperplane, a plane pair is needed.
        # At total useful size 18 such a pair cannot have a third member.
        other=0 if b+r<18 else 2 if b+r==18 else min(5,b+r-16)
        upper=min(upper,max(common_form,common_vector,other))
    # Each useful new positive among an interpolation basis can increase
    # affine hull dimension by 0 or 1. First j<3 points already span their flat
    # except j=2 (a 2-point line) which is also exhausted.
    if j<3:
        upper=min(upper,b*full_capacity((j+1,d+1,r+1),b-1)//(11-r))
    return max(0,upper)

@lru_cache(None)
def feature_rows():
    # Ground set and all affine flats are explicit. Each entry gives, for every
    # input mask Z, the number of flats meeting it in the indicated shape.
    masks=np.arange(65536,dtype=np.int64)
    keys=sorted({key(i) for i in range(65536)})
    id_of={k:i for i,k in enumerate(keys)}
    ids=np.array([id_of[key(i)] for i in range(65536)],dtype=np.uint8)
    sizes=np.array([int(i).bit_count() for i in masks],dtype=np.int16)
    data=[]
    for t,fs in enumerate(flats()):
        fc={i:np.zeros(65536,dtype=np.int16) for i in {id_of[key(f&m)] for f in fs[:1] for m in masks.tolist()}}
        for f in fs:
            v=ids[masks&f]
            for i in fc:fc[i]+=(v==i)
        for i,tab in fc.items():
            data.append((t,keys[i],tab))
    return sizes,ids,keys,data

@lru_cache(None)
def orbit_reps():
    perm=[[x^1 for x in range(16)],[(x>>1)|((x&1)<<3) for x in range(16)],
          [x^(1 if x&2 else 0) for x in range(16)],[x//4*4+((x&1)<<1)+((x&2)>>1) for x in range(16)]]
    unseen=set(range(65536)); representatives=[]
    while unseen:
        m=min(unseen); unseen.remove(m); representatives.append(m); q=[m]
        while q:
            a=q.pop()
            for p in perm:
                image=sum(1<<p[x] for x in range(16) if a>>x&1)
                if image in unseen:unseen.remove(image);q.append(image)
    return np.array(representatives)

def rows(b,indices):
    sizes,ids,keys,data=feature_rows()
    j=sizes[indices].astype(np.int64)
    names=[];A=[]
    for t,k,tab in data:
        ext=(20160,1344,96,8)[t]
        L=min(anchored(t,k[2],b),full_capacity(k,b))
        if L>=ext:continue
        A.append(tab[indices]*(ext*(j==k[0])-L))
        names.append((t,*k,L))
    return j,np.asarray(A),names
