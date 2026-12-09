"""Conditional incidence inequalities after specifying a flat restriction."""
import numpy as np
from functools import lru_cache
from shadow import *
from rank_oracle import permutations

@lru_cache(None)
def representatives(d):
    side=1<<d
    group=permutations()
    group=group[(group[:,:side]==np.arange(side)).all(axis=1)]
    allm=set(range(0,65536,1<<side));reps=[]
    bits=1<<group.astype(np.int64)
    while allm:
        rep=min(allm);reps.append(rep)
        cols=[x for x in range(side,16) if rep>>x&1]
        allm.difference_update(bits[:,cols].sum(axis=1).tolist())
    return tuple(reps)

@lru_cache(None)
def structure(d,delta,all_masks=False):
    side=1<<d
    L=(1<<side)-1
    fixed=(1<<delta)-1
    z=(np.arange(0,65536,1<<side) if all_masks else np.array(representatives(d)))|fixed
    counts=np.array([int(i).bit_count() for i in z]); incid=[]
    # Include the initial flat itself for the all-exterior-zero fiber.
    for t in range(d,4):
        ls=[f for f in flats()[t] if f&L==L]
        keys=sorted({key(int(f&v)) for f in ls for v in z})
        for k in keys:
            cn=np.array([sum(key(f&int(v))==k for f in ls) for v in z])
            incid.append((t,k,cn))
    return counts,incid

def cond_rows(d,delta,b,all_masks=False):
    j,incid=structure(d,delta,all_masks)
    rows=[];names=[]
    for t,k,cn in incid:
        E=(20160,1344,96,8)[t]
        cap=min(anchored(t,k[2],b),full_capacity(k,b))
        if cap==E:continue
        rows.append(cn*(E*(j==k[0])-cap));names.append((t,*k,cap))
    return j-delta,np.array(rows),names
