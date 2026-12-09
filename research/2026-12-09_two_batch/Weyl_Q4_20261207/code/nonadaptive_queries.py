#!/usr/bin/env python3
"""Predetermined scalar-query protocols, with exact CPU checks.

Every protocol constructs its entire (u,x) query list before reading values.
No path enumeration is used by the reconstruction algorithms. The small test
oracle uses a direct exact Walsh-section sum for independent verification.
"""
from __future__ import annotations

import json
from pathlib import Path


def parity(x):
    return x.bit_count() & 1


def degree_masks(q,t):
    return [x for x in range(1 << q) if x.bit_count() <= t]


def phase_tables(q,t):
    monomials=degree_masks(q,t)
    for packed in range(1 << len(monomials)):
        yield [sum((packed >> j) & 1 for j,mask in enumerate(monomials)
                   if x & mask == mask) & 1 for x in range(1 << q)]


def phase_interpolation(n,t,values):
    coefficients={}
    for mask in degree_masks(n,t):
        sub=mask
        value=0
        while True:
            value ^= values[sub]
            if not sub:
                break
            sub=(sub-1)&mask
        coefficients[mask]=value
    return [sum(value for mask,value in coefficients.items()
                if x & mask == mask)&1 for x in range(1 << n)]


def insert_wire(z,r,bit):
    below=(1 << r)-1
    return (z & below) | ((z & ~below) << 1) | (bit << r)


def remove_wire(x,r):
    below=(1 << r)-1
    return (x & below) | ((x >> (r+1)) << r)


def scalar_oracle(q,mixed_mask,a,phase):
    submasks=[]
    z=mixed_mask
    while True:
        submasks.append(z)
        if not z:
            break
        z=(z-1)&mixed_mask
    def query(u,x):
        constant=parity(u&a)^parity((u & mixed_mask)&x)
        unmixed=x & ~mixed_mask
        return sum((-1)**(constant ^ phase[unmixed|s] ^ parity(s&(x^u)))
                   for s in submasks)
    return query


def read_fixed(plan,oracle,expected):
    assert len(plan)==expected
    assert len(set(plan))==expected
    # The list is frozen before the first oracle evaluation.
    return {key:oracle(*key) for key in plan}


def single_hadamard(q,t,r,oracle):
    n=q-1
    e=1 << r
    low=degree_masks(n,t)
    plan=[]
    for z in low:
        x=insert_wire(z,r,0)
        plan.extend([(0,x),(e,x)])
    plan.extend([(0,e),(e,e)])
    for i in range(q):
        if i != r:
            plan.extend([(1 << i,0),((1 << i)|e,0)])
    expected=2*(q+len(low))
    values=read_fixed(plan,oracle,expected)
    d_values={}
    s_values={}
    for z in low:
        x=insert_wire(z,r,0)
        d=int(values[(0,x)]==0)
        value=values[(d << r,x)]
        assert abs(value)==2
        d_values[z]=d
        s_values[z]=int(value<0)
    d_table=phase_interpolation(n,t,d_values)
    s_table=phase_interpolation(n,t,s_values)
    d0=d_table[0]
    s0=s_table[0]
    extra=values[((1^d0) << r,e)]
    a_r=int(extra<0)^s0^(1^d0)
    a=a_r << r
    for i in range(q):
        if i != r:
            value=values[((1 << i)|(d0 << r),0)]
            a |= (int(value<0)^s0) << i
    phase=[]
    for x in range(1 << q):
        z=remove_wire(x,r)
        phase.append(s_table[z] ^ (a_r & d_table[z]) ^ (((x >> r)&1)&d_table[z]))
    return a,phase,expected


def full_hadamard(q,oracle):
    size=1 << q
    frequencies=[0]+[1 << i for i in range(q)]
    plan=[(u,lam^u) for u in frequencies for lam in range(size)]
    expected=size*(q+1)
    values=read_fixed(plan,oracle,expected)
    walsh=[values[(0,lam)] for lam in range(size)]
    phase=[]
    for x in range(size):
        value=sum((-1)**parity(lam&x)*walsh[lam] for lam in range(size))
        assert abs(value)==size
        phase.append(int(value<0))
    lam=next(lam for lam,v in enumerate(walsh) if v)
    a=0
    for i in range(q):
        u=1 << i
        v=values[(u,lam^u)]
        assert abs(v)==abs(walsh[lam])
        a |= (int(v*walsh[lam]<0)^((lam >> i)&1)^1) << i
    return a,phase,expected


def affine_partial(q,m,oracle):
    mixed=(1 << m)-1
    n=2*q-m
    plan=[]
    blocks=[]
    for b_s in range(1 << m):
        block=[(b_s,0)]
        for i in range(m):
            x=1 << i
            block.append((x^b_s,x))
        for i in range(m,q):
            block.append((b_s|(1 << i),0))
        for i in range(m,q):
            block.append((b_s,1 << i))
        assert len(block)==n+1
        blocks.append(block)
        plan.extend(block)
    expected=(1 << m)*(n+1)
    values=read_fixed(plan,oracle,expected)
    b_s=next(b for b,block in enumerate(blocks) if values[block[0]])
    block=blocks[b_s]
    signs=[int(values[(u,x)]<0)^parity((u&mixed)&x) for u,x in block]
    assert all(abs(values[key])==(1 << m) for key in block)
    constant=signs[0]
    a=0
    b=b_s
    pointer=1
    for i in range(m):
        a |= (signs[pointer]^constant) << i
        pointer += 1
    for i in range(m,q):
        a |= (signs[pointer]^constant) << i
        pointer += 1
    for i in range(m,q):
        b |= (signs[pointer]^constant) << i
        pointer += 1
    c=constant^parity(b_s&a)
    phase=[parity(b&x)^c for x in range(1 << q)]
    return a,phase,expected


def arbitrary_partial(q,m,oracle):
    size=1 << q
    mixed=(1 << m)-1
    block_size=1 << m
    plan=[(0,x) for x in range(size)]
    for i in range(q):
        u=1 << i
        plan.extend((u,lam^(u&mixed)) for lam in range(block_size))
    expected=size+q*block_size
    values=read_fixed(plan,oracle,expected)
    phase=[0]*size
    for z in range(1 << (q-m)):
        origin=z << m
        walsh=[values[(0,origin|lam)] for lam in range(block_size)]
        for s in range(block_size):
            value=sum((-1)**parity(lam&s)*walsh[lam] for lam in range(block_size))
            assert abs(value)==block_size
            phase[origin|s]=int(value<0)
    lam=next(lam for lam in range(block_size) if values[(0,lam)])
    base=values[(0,lam)]
    a=0
    for i in range(q):
        u=1 << i
        x=lam^(u&mixed)
        value=values[(u,x)]
        assert abs(value)==abs(base)
        a |= (int(value*base<0)^parity((u&mixed)&x)) << i
    return a,phase,expected


def main():
    records=[]
    for q in range(1,4):
        for t in range(1,q+1):
            tests=0
            for phase in phase_tables(q,t):
                for a in range(1 << q):
                    for r in range(q):
                        recovered_a,recovered_phase,count=single_hadamard(
                            q,t,r,scalar_oracle(q,1 << r,a,phase))
                        assert (recovered_a,recovered_phase)==(a,phase)
                        tests += 1
            records.append(dict(protocol="single_H",q=q,t=t,tests=tests,
                                queries=count,optimal_count=2*(q+len(degree_masks(q-1,t)))))
    for q in range(1,4):
        for t in range(1,q+1):
            tests=0
            for phase in phase_tables(q,t):
                for a in range(1 << q):
                    recovered_a,recovered_phase,count=full_hadamard(
                        q,scalar_oracle(q,(1 << q)-1,a,phase))
                    assert (recovered_a,recovered_phase)==(a,phase)
                    tests += 1
            records.append(dict(protocol="full_H",q=q,t=t,tests=tests,
                                queries=count,optimal_count=(1 << q)*(q+1)))
    for q in range(1,4):
        for m in range(q+1):
            tests=0
            for phase in phase_tables(q,1):
                for a in range(1 << q):
                    recovered_a,recovered_phase,count=affine_partial(
                        q,m,scalar_oracle(q,(1 << m)-1,a,phase))
                    assert (recovered_a,recovered_phase)==(a,phase)
                    tests += 1
            records.append(dict(protocol="affine_partial_H",q=q,m=m,tests=tests,
                                queries=count,optimal_count=(1 << m)*(2*q-m+1)))
    for q in range(1,4):
        for m in range(q+1):
            tests=0
            for phase in phase_tables(q,q):
                for a in range(1 << q):
                    recovered_a,recovered_phase,count=arbitrary_partial(
                        q,m,scalar_oracle(q,(1 << m)-1,a,phase))
                    assert (recovered_a,recovered_phase)==(a,phase)
                    tests += 1
            records.append(dict(protocol="arbitrary_partial_H",q=q,m=m,t=q,tests=tests,
                                queries=count,optimal_count=(1 << q)+q*(1 << m)))
    result=dict(arithmetic="exact integers and F2",query_design="all query coordinates fixed before values read",
                q_range=[1,2,3],records=records,total_trials=sum(x["tests"] for x in records),failures=0)
    out=Path(__file__).resolve().parents[1]/"results"/"nonadaptive_queries_results.json"
    out.parent.mkdir(exist_ok=True,parents=True)
    out.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result,indent=2))


if __name__ == "__main__":
    main()
