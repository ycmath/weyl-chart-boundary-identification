#!/usr/bin/env python3
"""Exact optimal scalar-query reconstruction with known Clifford support.

Canonical support is u_1=x_1 with k constrained coordinates. Write x=(x_1,x_2),
u=(u_1,u_2), m=q-k. The occupied, chirp-corrected phase R(x,u_2) is quadratic.
Unitarity says exactly that its x_2-by-u_2 cross coefficient matrix is invertible.
The learner below uses D_2(2q-k)-1 queries if m>0, D_2(q) if m=0.

This is the unrestricted real-Clifford class with prescribed support, not an
assertion about every fixed circuit skeleton. Python standard library only.
"""
from __future__ import annotations

from itertools import combinations
import json
from pathlib import Path
from random import Random


def degree_two_masks(n):
    return [0] + [1 << i for i in range(n)] + [
        (1 << i) | (1 << j) for i, j in combinations(range(n), 2)]


def evaluate(coeffs, point):
    return sum(bit for mask, bit in coeffs.items() if point & mask == mask) & 1


def rref(rows, width):
    a = list(rows)
    pivots = []
    i = 0
    for j in range(width):
        p = next((p for p in range(i, len(a)) if a[p] & (1 << j)), None)
        if p is None:
            continue
        a[i], a[p] = a[p], a[i]
        for p in range(len(a)):
            if p != i and (a[p] & (1 << j)):
                a[p] ^= a[i]
        pivots.append(j)
        i += 1
    return a[:i], pivots


def is_invertible(rows, width):
    return len(rref(rows, width)[0]) == width


def recover(q, k, oracle):
    """oracle(point) returns a bit: phase at an occupied canonical point."""
    m = q-k
    s = q+m
    coefficients = {mask: 0 for mask in degree_two_masks(s)}
    query_count = 0
    queried = set()

    def query(point):
        nonlocal query_count
        assert point not in queried, (q, k, point)
        queried.add(point)
        query_count += 1
        return oracle(point)

    # Recover f(x) on u_2=0.
    for mask in degree_two_masks(q):
        value = query(mask)
        coefficients[mask] = value ^ evaluate(coefficients, mask)
    # Recover g(u_2), choosing g(0)=0.
    for small in degree_two_masks(m)[1:]:
        mask = small << q
        coefficients[mask] = query(mask) ^ evaluate(coefficients, mask)
    # Recover the arbitrary x_1-by-u_2 block A.
    for i in range(k):
        for j in range(m):
            mask = (1 << i) | (1 << (q+j))
            coefficients[mask] = query(mask) ^ evaluate(coefficients, mask)

    # First m-1 rows of C. All rows are independent by the promise.
    rows = []
    for i in range(max(0, m-1)):
        row = 0
        for j in range(m):
            mask = (1 << (k+i)) | (1 << (q+j))
            bit = query(mask) ^ evaluate(coefficients, mask)
            coefficients[mask] = bit
            row |= bit << j
        rows.append(row)

    if m:
        rr, pivots = rref(rows, m)
        assert len(rr) == m-1
        free = next(j for j in range(m) if j not in pivots)
        normal = 1 << free
        for row, pivot in zip(rr, pivots):
            if row & (1 << free):
                normal |= 1 << pivot
        assert all((row & normal).bit_count() % 2 == 0 for row in rows)
        omitted = (normal & -normal).bit_length()-1
        final_row = 0
        for j in range(m):
            if j == omitted:
                continue
            mask = (1 << (k+m-1)) | (1 << (q+j))
            bit = query(mask) ^ evaluate(coefficients, mask)
            coefficients[mask] = bit
            final_row |= bit << j
        # The final row is outside the known hyperplane, hence dot(normal)=1.
        missing = 1 ^ ((final_row & normal).bit_count() & 1)
        coefficients[(1 << (k+m-1)) | (1 << (q+omitted))] = missing
        final_row |= missing << omitted
        rows.append(final_row)
        assert is_invertible(rows, m)

    expected = 1+s+s*(s-1)//2 - int(m>0)
    assert query_count == expected
    return coefficients, query_count


def free_masks(q, k):
    m=q-k
    excluded = {(1 << (k+i)) | (1 << (q+j))
                for i in range(m) for j in range(m)}
    return [mask for mask in degree_two_masks(q+m) if mask not in excluded]


def build_coefficients(q, k, free_bits, matrix_rows):
    result = {mask: (free_bits >> j) & 1 for j, mask in enumerate(free_masks(q,k))}
    for i, row in enumerate(matrix_rows):
        for j in range(q-k):
            result[(1 << (k+i)) | (1 << (q+j))] = (row >> j) & 1
    return result


def check_orthogonality(q, k, coefficients):
    m=q-k
    size=1 << q
    matrix=[]
    for u in range(size):
        line=[]
        for x in range(size):
            if ((u ^ x) & ((1 << k)-1)):
                line.append(0)
            else:
                point=x | ((u >> k) << q)
                line.append((-1)**evaluate(coefficients, point))
        matrix.append(line)
    for x in range(size):
        for y in range(size):
            value=sum(matrix[u][x]*matrix[u][y] for u in range(size))
            assert value == ((1 << m) if x == y else 0)


def main():
    records=[]
    for q in [1,2]:
        for k in range(q+1):
            m=q-k
            matrices=[]
            for packed in range(1 << (m*m)):
                rows=[(packed >> (m*i)) & ((1 << m)-1) for i in range(m)]
                if is_invertible(rows,m):
                    matrices.append(rows)
            tests=0
            for rows in matrices:
                for bits in range(1 << len(free_masks(q,k))):
                    original=build_coefficients(q,k,bits,rows)
                    learned,nq=recover(q,k,lambda p: evaluate(original,p))
                    assert original == learned
                    check_orthogonality(q,k,original)
                    tests += 1
            s=2*q-k
            lower=(tests-1).bit_length()
            assert nq == lower
            records.append(dict(q=q,k=k,mode="exhaustive",tests=tests,
                                scalar_queries=nq,counting_lower_bound=lower))
    rng=Random(20261203)
    for q in [3,4,5,8,12]:
        for k in sorted(set([0,1,q//2,q])):
            m=q-k
            for trial in range(30):
                while True:
                    rows=[rng.getrandbits(m) for _ in range(m)]
                    if is_invertible(rows,m):
                        break
                original=build_coefficients(q,k,rng.getrandbits(len(free_masks(q,k))),rows)
                learned,nq=recover(q,k,lambda p: evaluate(original,p))
                assert original == learned
                if q <= 5:
                    check_orthogonality(q,k,original)
            records.append(dict(q=q,k=k,mode="seeded",tests=30,scalar_queries=nq))
    result=dict(arithmetic="exact F2 and integers",seed=20261203,
                theorem_scope="all real Clifford charts with prescribed balanced affine support; no fixed-skeleton claim",
                records=records,total_trials=sum(x["tests"] for x in records),
                failures=0)
    output=Path(__file__).resolve().parents[1]/"results"/"known_support_optimal.json"
    output.parent.mkdir(exist_ok=True,parents=True)
    output.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result,indent=2))


if __name__ == "__main__":
    main()
