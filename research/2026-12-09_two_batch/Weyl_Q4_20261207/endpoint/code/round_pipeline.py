#!/usr/bin/env python3
"""Exact-query learner with batched pair acquisition and one-batch-delayed cleanup."""
from math import comb
from random import Random
import json


def span_extend(flat, outputs):
    base = min(flat)
    flat = set(flat)
    for value in outputs:
        delta = base ^ value
        flat |= {x ^ delta for x in flat}
    return flat


def learn(q, oracle):
    """q>=2. Known data used only via oracle(list_of_distinct_(x,y)_addresses)."""
    n = 1 << q
    universe = set(range(n))
    images = {}
    signs = {}
    def acquire(plan):
        answers = oracle(plan)
        for (x,y), val in zip(plan,answers):
            if val:
                assert x not in signs
                images[x] = y
                signs[x] = val
    acquire([(x,y) for x in (0,1) for y in range(1,n)])
    for x in (0,1):
        images.setdefault(x,0)

    flat = set(images.values())
    pending = None
    def pending_plan():
        if not pending:
            return []
        x,domain = pending
        return [(x,y) for y in sorted(domain)[1:]]
    def finish_pending():
        if pending:
            x,domain = pending
            images.setdefault(x,min(domain))

    todo = [1 << i for i in range(1,q)]
    for k in range(0,len(todo),2):
        pair = todo[k:k+2]
        old = pending_plan()
        if len(pair)==1:
            domain = universe - flat
            acquire(old + [(pair[0],y) for y in sorted(domain)[1:]])
            finish_pending()
            pending = None
            images.setdefault(pair[0],min(domain))
        else:
            a = min(flat)
            c = min(universe-flat)
            coset = {y ^ a ^ c for y in flat}
            exterior = sorted(universe - flat - coset)
            acquire(old + [(x,y) for x in pair for y in exterior])
            finish_pending()
            misses = [x for x in pair if x not in images]
            assert len(misses)<=1
            pending = (misses[0],coset) if misses else None
            flat = span_extend(flat,[images.get(x,c) for x in pair])
    if pending:
        acquire(pending_plan())
        finish_pending()

    def value_at(x):
        y = images[0]
        for i in range(q):
            if (x >> i) & 1:
                y ^= images[1 << i] ^ images[0]
        return y
    info = [x for x in range(n) if x.bit_count()<=2]
    acquire([(x,value_at(x)) for x in info if x not in signs])
    # Triangular interpolation from the standard degree-two information set.
    coeff = {}
    for x in info:
        bit = int(signs[x]<0)
        for m,val in coeff.items():
            if x&m == m:
                bit ^= val
        coeff[x] = bit
    return tuple(value_at(x) for x in range(n)), coeff


def worst_case_directions(q):
    """Witness with one hole in every pair, including the deferred within-coset query."""
    n=1<<q
    space={0,1}
    dirs=[1]
    while len(dirs)<q:
        c=min(set(range(n))-space)
        if len(dirs)==q-1:
            dirs.append(c)
            break
        coset={v^c for v in space}
        d=min(set(range(n))-space-coset)
        dirs += [min(coset), d]
        space=span_extend(space,[min(coset),d])
    return dirs


def verify():
    rng = Random(2026120519)
    rows = []
    for q in range(2,9):
        n = 1<<q
        max_cost=max_round=0
        for rep in range(121):
            offset=rng.randrange(n)
            space={0}
            dirs=[]
            for j in range(q):
                y=rng.choice(sorted(set(range(n))-space))
                dirs.append(y); space=span_extend(space,[y])
            if rep==120:
                offset=0
                dirs=worst_case_directions(q)
            graph=[offset]
            for d in dirs:
                graph+= [x^d for x in graph]
            coeff={x:rng.randrange(2) for x in range(n) if x.bit_count()<=2}
            vals=[(-1)**(sum(y for m,y in coeff.items() if x&m==m)%2) for x in range(n)]
            queried=set()
            sizes=[]
            def oracle(plan):
                assert len(set(plan))==len(plan) and queried.isdisjoint(plan)
                queried.update(plan)
                sizes.append(len(plan))
                return [vals[x] if graph[x]==y else 0 for x,y in plan]
            out,pol=learn(q,oracle)
            assert tuple(graph)==out and coeff==pol
            assert len(queried)<=q*(n-1)+1+q+comb(q,2)
            assert len(sizes)<=(q+5)//2
            if rep==120:
                assert len(queried)==q*(n-1)+1+q+comb(q,2)
                assert len(sizes)==(q+5)//2
                witness_sizes=sizes
            max_cost=max(max_cost,len(queried))
            max_round=max(max_round,len(sizes))
        rows.append(dict(q=q,seeded_random_cases=120,explicit_worst_cases=1,
                         witness_batch_sizes=witness_sizes,sample_max_cost=max_cost,
                         sample_max_batches=max_round,max_batches_bound=(q+5)//2,
                         minimax_exact_count=q*(n-1)+1+q+comb(q,2)))
    return dict(seed=2026120519,status="PASS",groups=rows)

if __name__=="__main__":
    print(json.dumps(verify(),indent=2))
