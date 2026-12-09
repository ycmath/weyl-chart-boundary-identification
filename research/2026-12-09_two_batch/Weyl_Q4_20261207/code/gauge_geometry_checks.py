#!/usr/bin/env python3
"""Independent exact integer checks of multi-boundary gauge claims.

Run from any directory. Uses only the Python standard library, writes a JSON
result next to the other frozen results. No network or repository operations.
"""
from __future__ import annotations

import json
from collections import Counter
from pathlib import Path


def dot(x: int, y: int) -> int:
    return (x & y).bit_count() & 1


def gate_data(q: int, t: int):
    monomials = [m for m in range(1 << q) if m.bit_count() <= t]
    for a in range(1 << q):
        for c in range(1 << len(monomials)):
            signs = tuple(
                -1 if sum((c >> j) & 1 for j, m in enumerate(monomials)
                          if (x & m) == m) & 1 else 1
                for x in range(1 << q)
            )
            yield a, c, signs


def matrix(q: int, a: int, signs):
    n = 1 << q
    return tuple(tuple(signs[x] if y == (x ^ a) else 0
                       for x in range(n)) for y in range(n))


def hadamard(q: int, wire: int):
    n = 1 << q
    e = 1 << wire
    return tuple(tuple((-1 if x & e else 1) if y == x else
                       1 if y == (x ^ e) else 0
                       for x in range(n)) for y in range(n))


def matmul(a, b):
    n = len(a)
    return tuple(tuple(sum(a[i][k] * b[k][j] for k in range(n))
                       for j in range(n)) for i in range(n))


def left_gate(a, shift, signs):
    n = len(a)
    return tuple(tuple(signs[y ^ shift] * a[y ^ shift][x]
                       for x in range(n)) for y in range(n))


def right_gate(a, shift, signs):
    n = len(a)
    return tuple(tuple(a[y][x ^ shift] * signs[x]
                       for x in range(n)) for y in range(n))


def is_signed_translation(a, scale=1):
    n = len(a)
    shift = None
    for x in range(n):
        support = [y for y in range(n) if a[y][x]]
        if len(support) != 1 or abs(a[support[0]][x]) != scale:
            return False
        proposed = support[0] ^ x
        if shift is not None and shift != proposed:
            return False
        shift = proposed
    return True


def check_partial_hadamard_gauges():
    records = []
    for q, t in [(1, 1), (2, 1), (2, 2), (3, 2), (3, 3)]:
        for m in range(q + 1):
            n = 1 << q
            core = tuple(tuple(int(x == y) for x in range(n)) for y in range(n))
            for r in range(m):
                core = matmul(hadamard(q, r), core)
            count = 0
            tested = 0
            for a, coeff, signs in gate_data(q, t):
                conjugated = matmul(right_gate(core, a, signs), core)
                actual = is_signed_translation(conjugated, 1 << m)
                # Necessity: P(s,z) is affine in s, with z-independent slope.
                slope = [signs[1 << r] * signs[0] for r in range(m)]
                expected = True
                for z in range(1 << (q - m)):
                    origin = z << m
                    for s in range(1 << m):
                        v = signs[origin]
                        for r in range(m):
                            if s & (1 << r):
                                v *= slope[r]
                        expected &= signs[origin | s] == v
                assert actual == expected, (q, t, m, a, coeff)
                count += actual
                tested += 1
            dimension = sum(1 for z in range(1 << (q - m))
                            if z.bit_count() <= t)
            predicted = 1 << (q + m + dimension)
            assert count == predicted
            records.append(dict(q=q, t=t, mixed_wires=m, tested=tested,
                                stabilizer_size=count, predicted=predicted))
    return records


def check_nonlocal_two_hadamard_fibers():
    q, t, wire = 2, 2, 0
    gates = list(gate_data(q, t))
    h = hadamard(q, wire)
    fibers = Counter()
    for am, cm, sm in gates:
        center = matmul(right_gate(h, am, sm), h)
        for al, cl, sl in gates:
            left = left_gate(center, al, sl)
            for ar, cr, sr in gates:
                fibers[right_gate(left, ar, sr)] += 1
    histogram = Counter(fibers.values())
    assert len(fibers) == 128
    assert histogram == Counter({2048: 128})
    # J=CZ, H_0 H_0=2I and J H_0 H_0 J=2I.
    j_signs = tuple(-1 if x == 3 else 1 for x in range(4))
    twice_identity = matmul(h, h)
    witness = right_gate(left_gate(twice_identity, 0, j_signs), 0, j_signs)
    assert witness == twice_identity
    hjh = matmul(right_gate(h, 0, j_signs), h)
    assert not is_signed_translation(hjh, 2)
    return dict(q=q, t=t, hadamard_wires=[wire, wire],
                ordered_triples=len(gates) ** 3, distinct_operators=len(fibers),
                fiber_histogram={str(k): v for k, v in sorted(histogram.items())},
                independent_local_gauge_orbit_size=32 ** 2,
                local_orbits_per_operator=2,
                nonlocal_witness="(I,I,I) and (CZ,I,CZ)",
                witness_equal=True, CZ_not_in_local_intersection=True)


def main():
    result = dict(arithmetic="integer only; no floating point",
                  partial_hadamard=check_partial_hadamard_gauges(),
                  nonlocal_two_hadamard=check_nonlocal_two_hadamard_fibers())
    root = Path(__file__).resolve().parents[1]
    out = root / "results" / "gauge_geometry_checks.json"
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n")
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
