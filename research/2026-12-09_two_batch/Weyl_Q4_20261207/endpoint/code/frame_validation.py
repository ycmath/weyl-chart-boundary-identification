"""Exact frame protocols for signed affine graphs with a quadratic phase on F2^q."""
from itertools import combinations, permutations
from collections import Counter
import json
import random

def span(vectors):
    space = {0}
    for vector in vectors:
        space |= {x ^ vector for x in space}
    return space

def as_map(q, offset, columns):
    values = [offset]
    for col in columns:
        values += [y ^ col for y in values]
    assert len(values) == 1 << q and len(set(values)) == len(values)
    return tuple(values)

def phase_basis(q):
    return [0] + [1<<i for i in range(q)] + [(1<<i) ^ (1<<j) for i,j in combinations(range(q),2)]

def evaluate_phase(point, monomials, coefficient_bits):
    return sum((coefficient_bits>>i)&1 for i,monomial in enumerate(monomials)
               if monomial & point == monomial) & 1

def inverse_transform(samples, monomials):
    coeff = 0
    for i,point in enumerate(monomials):
        if samples[point] ^ evaluate_phase(point, monomials, coeff):
            coeff |= 1<<i
    return coeff

def frame_protocol(q, block_sizes, signed_oracle):
    """Batch several frame images; all columns of a multi-column block skip one common row."""
    n = 1 << q
    frame = [0] + [1<<i for i in range(q)]
    monomials = phase_basis(q)
    assert sum(block_sizes) == len(frame) and min(block_sizes) >= 1
    known = {}
    signs = {}
    costs = []
    pending = list(frame)
    for block_size in block_sizes:
        columns, pending = pending[:block_size],pending[block_size:]
        unavailable = set()
        if known:
            unavailable = {known[0] ^ y for y in span(known[0]^v for v in known.values())}
        choices = sorted(set(range(n)) - unavailable)
        omitted = choices[-1] if block_size >= 2 else None
        if omitted is None:
            # The next addresses within a singleton block are fixed at this stage.
            # Reading the entire available column range already attains the minimax cost.
            probe = choices
        else:
            probe = choices[:-1]
        addresses = [(u,x) for x in columns for u in probe]
        observed = {(u,x):signed_oracle(u,x) for u,x in addresses}
        costs.append(len(addresses))
        for x in columns:
            hit = [(u,observed[u,x]) for u in probe if observed[u,x]]
            if hit:
                (u,value), = hit
                known[x] = u
                signs[x] = int(value<0)
            else:
                assert omitted is not None
                known[x] = omitted
    graph=as_map(q,known[0],[known[0]^known[1<<i] for i in range(q)])
    extra=[x for x in monomials if x not in signs]
    costs.append(len(extra))
    for x in extra:
        val=signed_oracle(graph[x],x)
        assert val
        signs[x]=int(val<0)
    return graph,inverse_transform(signs,monomials),costs

def build_plans(q,graph,block_sizes):
    """Cache eager queries per graph to check the full signed family efficiently."""
    records=[]
    def oracle(u,x):
        records.append((u,x))
        return int(graph[x]==u)
    g,zero,costs=frame_protocol(q,block_sizes,oracle)
    assert g==graph and zero==0 and sum(costs)==len(set(records))
    return records,costs

def run():
    q=3
    n=1<<q
    frame=[0,1,2,4]
    mono=phase_basis(q)
    modes={'two':[4],'three':[2,2],'four':[2,1,1]}
    hist={mode:Counter() for mode in modes}
    terminal={mode:set() for mode in modes}
    adaptive_bound=q*(n-1)+len(mono)
    examples={}
    phase_signs=[sum(evaluate_phase(x,mono,c)<<x for x in range(n)) for c in range(1 << len(mono))]
    assert len(set(phase_signs))==128 and all(s.bit_count()%2==0 for s in phase_signs)
    graphs=0
    for cols in permutations(range(1,n),q):
        if len(span(cols))!=n:
            continue
        for b in range(n):
            graph=as_map(q,b,cols)
            graphs+=1
            for mode,blocks in modes.items():
                probes,cost=build_plans(q,graph,blocks)
                hist[mode][sum(cost)]+=1
                occ=sum(1<<(8*u+x) for u,x in probes if graph[x]==u)
                assert all(occ >> (8*graph[x]+x)&1 for x in mono)
                for c,word in enumerate(phase_signs):
                    # Every branch uses only occupancy. A compressed transcript is
                    # (occupied queried addresses, subset with a negative answer).
                    neg=sum(1<<(8*graph[x]+x) for x in mono if word>>x&1)
                    terminal[mode].add((occ,neg))
                examples[mode]=max(examples.get(mode,0),sum(cost))
    assert graphs==1344 and all(len(t)==172032 for t in terminal.values())
    assert examples=={'two':32,'three':29,'four':28} and adaptive_bound==28

    rng=random.Random(20261205)
    sampled=0
    for q in range(1,9):
        n=1<<q
        mono=phase_basis(q)
        for _ in range(12):
            cols=[]
            while len(cols)<q:
                y=rng.randrange(1,n)
                if y not in span(cols):
                    cols.append(y)
            g=as_map(q,rng.randrange(n),cols)
            c=rng.getrandbits(len(mono))
            def oracle(u,x):
                return 0 if u!=g[x] else 1-2*evaluate_phase(x,mono,c)
            for blocks in ([q+1],[2]+[1]*(q-1)):
                g2,c2,cost=frame_protocol(q,blocks,oracle)
                assert (g2,c2)==(g,c)
                if blocks[0]==2 and all(s==1 for s in blocks[1:]):
                    assert sum(cost)<=q*(n-1)+len(mono)
                sampled+=1
    return {'exhaustive_q3':{'affine_maps':graphs,'quadratic_phases':128,'charts':172032,
            'worst_and_batch_sizes':{'two':[28,4],'three':[14,10,5],'four':[14,6,4,4]},
            'worst_total':examples,'histogram_by_support':{k:dict(sorted(v.items())) for k,v in hist.items()},
            'distinct_signed_transcripts':{k:len(v) for k,v in terminal.items()}},
            'general_q_samples':{'q_range':[1,8],'recovered_protocol_instances':sampled,'seed':20261205}}
if __name__=='__main__':
    print(json.dumps(run(),indent=2))
