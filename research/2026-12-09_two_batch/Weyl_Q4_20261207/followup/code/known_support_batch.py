#!/usr/bin/env python3
"""Exact binary arithmetic for the known-support one- versus two-batch theorem."""
import argparse
from itertools import combinations
import json
import random

def gf_rank(rows):
    pivots = {}
    for work in rows:
        while work:
            i = work.bit_length() - 1
            if i not in pivots:
                pivots[i] = work
                break
            work ^= pivots[i]
    return len(pivots)

def mask_positions(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit

def apply_involution(rows, operation):
    name, a, b = operation
    if name == "row_swap":
        rows[a], rows[b] = rows[b], rows[a]
    elif name == "col_swap":
        bits = (1 << a) | (1 << b)
        for i, row in enumerate(rows):
            if (row & bits).bit_count() == 1:
                rows[i] ^= bits
    elif name == "row_add":
        for i in mask_positions(b):
            rows[i] ^= rows[a]
    elif name == "col_add":
        for i, row in enumerate(rows):
            if row >> a & 1:
                rows[i] ^= b
    else:
        raise ValueError(name)

def diagonalize(rows):
    """Record commuting-batch elementary operations within each reduction step."""
    d = len(rows)
    rows = rows.copy()
    log = []
    def act(op):
        apply_involution(rows, op)
        log.append(op)
    rank = 0
    for i in range(d):
        pivot = next((j for j in range(i, d) if rows[j]), None)
        if pivot is None:
            break
        if pivot != i:
            act(("row_swap", i, pivot))
        first_col = (rows[i] & -rows[i]).bit_length() - 1
        if first_col != i:
            act(("col_swap", i, first_col))
        affected = sum(1 << j for j in range(i+1, d) if rows[j] >> i & 1)
        if affected:
            act(("row_add", i, affected))
        tail = rows[i] ^ (1 << i)
        if tail:
            act(("col_add", i, tail))
        rank += 1
    assert rows == diagonal(d, rank)
    return rank, log

def diagonal(d, rank):
    return [1 << i if i < rank else 0 for i in range(d)]

def diagonal_witness(d, rank):
    """X and X + diag(I_rank,0) are invertible. Polynomial companion blocks."""
    if d == 1 and rank == 1:
        raise ValueError("no witness in GL(1,2)")
    rows = [1 << i for i in range(d)]
    if rank == 1:
        rows[:2] = [2, 1]
    elif rank >= 2:
        offset = 0
        if rank % 2:
            rows[:3] = [4, 5, 2]  # companion of X^3+X+1
            offset = 3
        for i in range(offset, rank, 2):
            rows[i:i+2] = [2 << i, 3 << i]  # X^2+X+1
    return rows

def difference_witness(rows):
    rank, operations = diagonalize(rows)
    first = diagonal_witness(len(rows), rank)
    for op in reversed(operations):
        apply_involution(first, op)
    return first, [x ^ y for x, y in zip(first, rows)]

def scramble(rows, rng):
    d = len(rows)
    rows = rows.copy()
    for _ in range(4*d):
        a, b = rng.sample(range(d), 2)
        apply_involution(rows, (rng.choice(("row_add", "col_add")), a, 1 << b))
    return rows

def columns_pivot_normal(rows, d):
    """Unique nonzero normal to d-1 independent binary rows."""
    rows = rows.copy()
    pivot_cols = []
    for j in range(d):
        p = len(pivot_cols)
        found = next((i for i in range(p,len(rows)) if rows[i] >> j & 1), None)
        if found is None:
            continue
        rows[p], rows[found] = rows[found], rows[p]
        for i, value in enumerate(rows):
            if i != p and value >> j & 1:
                rows[i] ^= rows[p]
        pivot_cols.append(j)
    assert len(pivot_cols) == d-1
    free_col, = set(range(d)) - set(pivot_cols)
    normal = 1 << free_col
    for col, row in zip(pivot_cols, rows):
        if row >> free_col & 1:
            normal |= 1 << col
    return normal

def information_points(n):
    return [0] + [1 << i for i in range(n)] + [
        (1 << i) | (1 << j) for i,j in combinations(range(n),2)
    ]

def truth_bit(coeff, point):
    """ANF of degree <=2; coeff is keyed by squarefree monomial masks."""
    limited = [0]
    bits = list(mask_positions(point))
    limited.extend(1 << b for b in bits)
    limited.extend((1 << i) | (1 << j) for i,j in combinations(bits,2))
    return sum(coeff[m] for m in limited) % 2

def recover_two_batch(k, d, query):
    """Returns coefficients of corrected chart phase and the two query batches."""
    n = k + 2*d
    points = information_points(n)
    pairs = [[(1 << (k+i)) | (1 << (k+d+j)) for j in range(d)] for i in range(d)]
    absent = set(pairs[-1]) if d else set()
    batch1 = [p for p in points if p not in absent]
    first = {p:query(p) for p in batch1}
    coeff = {0:first[0]}
    for p in batch1[1:]:
        coefficient = first[p] ^ coeff[0]
        if p.bit_count() == 2:
            for j in mask_positions(p):
                coefficient ^= coeff[1 << j]
        coeff[p] = coefficient
    if d == 0:
        return coeff, batch1, []
    previous = [sum(coeff[p] << j for j,p in enumerate(row)) for row in pairs[:-1]]
    normal = columns_pivot_normal(previous, d)
    pivot = (normal & -normal).bit_length()-1
    last = pairs[-1]
    batch2 = [p for j,p in enumerate(last) if j != pivot]
    second = {p:query(p) for p in batch2}
    for p in batch2:
        i,j = mask_positions(p)
        coeff[p] = second[p] ^ coeff[0] ^ coeff[1 << i] ^ coeff[1 << j]
    coeff[last[pivot]] = 1
    for j in mask_positions(normal ^ (1 << pivot)):
        coeff[last[pivot]] ^= coeff[last[j]]
    return coeff, batch1, batch2

def run(max_dimension=64,seed=20261205):
    rng = random.Random(seed)
    counts = {}
    for d in (2,3,4):
        mask = (1<<d)-1
        for matrix in range(1 << (d*d)):
            target = [(matrix >> (i*d)) & mask for i in range(d)]
            left,right = difference_witness(target)
            assert gf_rank(left) == gf_rank(right) == d
            assert [a^b for a,b in zip(left,right)] == target
        counts[str(d)] = 1 << (d*d)
    ranks_tested = 0
    for d in range(2,max_dimension+1):
        for r in range(d+1):
            target = scramble(diagonal(d,r),rng)
            assert gf_rank(target) == r
            left,right = difference_witness(target)
            assert gf_rank(left) == gf_rank(right) == d
            assert [a ^ b for a,b in zip(left,right)] == target
            ranks_tested += 1
    by_d = {}
    for d in range(4):
        count = 0
        for matrix in range(1 << (d*d)):
            rows = [(matrix >> (i*d)) & ((1 << d)-1) for i in range(d)]
            if gf_rank(rows) != d:
                continue
            for k in range(3):
                points = information_points(k + 2*d)
                restricted = {(1 << (k+i)) | (1 << (k+d+j)):rows[i] >> j & 1
                              for i in range(d) for j in range(d)}
                free = [m for m in points if m not in restricted]
                # All coefficients for <=9 free bits; larger slices cover 8 random vectors.
                choices = (range(1 << len(free)) if len(free) <= 9 else
                           (rng.getrandbits(len(free)) for _ in range(8)))
                for choice in choices:
                    coeff = dict(restricted)
                    coeff.update({m: choice >> i & 1 for i,m in enumerate(free)})
                    used = []
                    def query(point):
                        used.append(point)
                        return truth_bit(coeff,point)
                    recovered, first, second = recover_two_batch(k,d,query)
                    assert coeff == recovered and used == first + second
                    assert len(used) == len(set(used)) == len(points) - (d>0)
                    assert len(second) == max(d-1,0)
                    count += 1
        by_d[str(d)] = count
    return {"seed":seed, "max_rank_test_dimension":max_dimension,
            "all_matrices_decomposition_by_d":counts,
            "scrambled_rank_representatives":ranks_tested,
            "two_batch_recovery_cases_by_d":by_d,
            "two_batch_shared_dimensions":[0,1,2], "status":"passed"}

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-dimension", type=int, default=64)
    args = parser.parse_args()
    print(json.dumps(run(args.max_dimension),indent=2))
