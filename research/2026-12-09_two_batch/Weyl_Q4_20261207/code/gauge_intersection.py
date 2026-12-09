#!/usr/bin/env python3
"""Exact G_2 intersection gauges for a known real Clifford mixer.

Compute the alternating-shear linear constraints independently of dense
signed-translation membership. Enumerate all G_2 gates only at q <= 3.
Gate lists are chronological. No remote repository writes.
"""
from __future__ import annotations
import hashlib
import json
import random
import time
from itertools import combinations
from pathlib import Path
from weyl_exact import Gate, bits, dense_operator, gf2_rank, parity, poly_eval


def matmul(A: list[int], B: list[int], n: int) -> list[int]:
    """Binary matrices encoded as row bitsets."""
    out = []
    for row in A:
        new = 0
        for j in bits(row):
            new ^= B[j]
        out.append(new)
    assert len(out) == n
    return out


def inverse(A: list[int], n: int) -> list[int]:
    aug = [A[i] | (1 << (n + i)) for i in range(n)]
    for j in range(n):
        pivot = next(i for i in range(j, n) if (aug[i] >> j) & 1)
        aug[j], aug[pivot] = aug[pivot], aug[j]
        for i in range(n):
            if i != j and ((aug[i] >> j) & 1):
                aug[i] ^= aug[j]
    assert [row & ((1 << n) - 1) for row in aug] == [1 << i for i in range(n)]
    return [row >> n for row in aug]


def symplectic_matrix(q: int, gates: list[Gate]) -> list[int]:
    """Conjugation labels (a,b) for X_a Z_b; signs are discarded."""
    n = 2*q
    columns = [1 << i for i in range(n)]
    for g in gates:
        if g.kind == "H":
            ia, ib = g.wire, q + g.wire
            for j, column in enumerate(columns):
                if ((column >> ia) ^ (column >> ib)) & 1:
                    columns[j] ^= (1 << ia) | (1 << ib)
        else:
            rows = [0] * q
            for monomial in g.phase:
                if monomial.bit_count() == 2:
                    i, j = list(bits(monomial))
                    rows[i] ^= 1 << j
                    rows[j] ^= 1 << i
            for j, column in enumerate(columns):
                a = column & ((1 << q) - 1)
                Ba = sum(parity(row & a) << i for i, row in enumerate(rows))
                columns[j] ^= Ba << q
    return [sum(((columns[j] >> i) & 1) << j for j in range(n)) for i in range(n)]


def forbidden_coordinates(M: list[int], q: int) -> int:
    """Zero exactly for an alternating lower-left block and zero elsewhere."""
    n = 2*q
    values = []
    for i in range(n):
        for j in range(n):
            if not (i >= q and j < q):
                values.append((M[i] >> j) & 1)
    for i in range(q):
        values.append((M[q+i] >> i) & 1)
    for i, j in combinations(range(q), 2):
        values.append(((M[q+i] >> j) ^ (M[q+j] >> i)) & 1)
    return sum(value << i for i, value in enumerate(values))


def intersection_dimension(q: int, gates: list[Gate]):
    S = symplectic_matrix(q, gates)
    Sinv = inverse(S, 2*q)
    assert matmul(S, Sinv, 2*q) == [1 << i for i in range(2*q)]
    basis = list(combinations(range(q), 2))
    constraints = []
    conjugates = []
    for i, j in basis:
        N = [0] * (2*q)
        N[q+i] = 1 << j
        N[q+j] = 1 << i
        conjugate = matmul(matmul(S, N, 2*q), Sinv, 2*q)
        conjugates.append(conjugate)
        constraints.append(forbidden_coordinates(conjugate, q))
    constraint_rank = gf2_rank(constraints)
    dimension = len(basis) - constraint_rank
    # Enumerate the very small coefficient space as a second check of dimension.
    valid_coefficients = []
    for choice in range(1 << len(basis)):
        value = 0
        for i in bits(choice):
            value ^= constraints[i]
        if not value:
            valid_coefficients.append(choice)
    assert len(valid_coefficients) == 1 << dimension
    return {"dimension": dimension, "constraint_rank": constraint_rank,
            "shear_basis_pairs": basis, "constraint_columns": constraints,
            "valid_shear_coefficients": valid_coefficients,
            "symplectic_rows": S, "inverse_symplectic_rows": Sinv,
            "predicted_gauge_size": 1 << (2*q + 1 + dimension)}


def phase_degree_from_signs(signs: list[int], q: int):
    coefficients = [int(s < 0) for s in signs]
    for i in range(q):
        for m in range(1 << q):
            if (m >> i) & 1:
                coefficients[m] ^= coefficients[m ^ (1 << i)]
    return max((m.bit_count() for m, c in enumerate(coefficients) if c), default=0)


def conjugate_scaled(C, shift: int, signs: list[int]):
    """Numerator C U C^T when C is the integer unscaled mixer matrix."""
    size = len(C)
    return [[sum(C[y][x ^ shift] * signs[x] * C[z][x] for x in range(size))
             for z in range(size)] for y in range(size)]


def signed_translation_membership(numerator, scale: int, q: int):
    size = 1 << q
    common_shift = None
    signs = []
    for x in range(size):
        nonzero = [(y, numerator[y][x]) for y in range(size) if numerator[y][x]]
        if len(nonzero) != 1:
            return False
        y, value = nonzero[0]
        if abs(value) != scale:
            return False
        if common_shift is None:
            common_shift = y ^ x
        if (y ^ x) != common_shift:
            return False
        signs.append(1 if value > 0 else -1)
    return phase_degree_from_signs(signs, q) <= 2


def enumerate_intersection(q: int, gates: list[Gate]):
    C = dense_operator(q, gates)
    h = sum(g.kind == "H" for g in gates)
    scale = 1 << h
    phase_basis = [m for m in range(1 << q) if m.bit_count() <= 2]
    accepted = 0
    by_shear = {}
    shear_basis = [m for m in phase_basis if m.bit_count() == 2]
    for coefficient_mask in range(1 << len(phase_basis)):
        phase = {m for i, m in enumerate(phase_basis) if (coefficient_mask >> i) & 1}
        shear = sum(int(m in phase) << i for i, m in enumerate(shear_basis))
        signs = [1 - 2 * poly_eval(phase, x) for x in range(1 << q)]
        for shift in range(1 << q):
            numerator = conjugate_scaled(C, shift, signs)
            if signed_translation_membership(numerator, scale, q):
                accepted += 1
                by_shear[shear] = by_shear.get(shear, 0) + 1
    return {"accepted": accepted, "gates_enumerated": 1 << (q + len(phase_basis)),
            "accepted_per_shear_mask": by_shear,
            "scale_denominator": scale}


def random_mixer(q: int, h: int, rng):
    basis = [m for m in range(1 << q) if m.bit_count() <= 2]
    gates = []
    for j in range(h + 1):
        gates.append(Gate.U(rng.randrange(1 << q),
                           [m for m in basis if rng.getrandbits(1)]))
        if j < h:
            gates.append(Gate.H(rng.randrange(q)))
    return gates


def nonlocal_witness():
    q = 2
    CZ = Gate.U(0, {3})
    H = Gate.H(0)
    baseline = dense_operator(q, [H, H])
    alternative = dense_operator(q, [CZ, H, H, CZ])
    target = [[2*int(y == x) for x in range(4)] for y in range(4)]
    assert baseline == alternative == target
    numerator = conjugate_scaled(dense_operator(q, [H]), 0,
                                 [1 - 2 * poly_eval({3}, x) for x in range(4)])
    assert not signed_translation_membership(numerator, 2, q)
    # H CZ H is a CNOT. It is monomial but its shift depends on the input.
    H_CZ_H = [[value // 2 for value in row] for row in numerator]
    output_rows = [next(y for y in range(4) if H_CZ_H[y][x]) for x in range(4)]
    shifts = [x ^ output_rows[x] for x in range(4)]
    assert len(set(shifts)) > 1
    return {"q": q, "h": 2, "wire": 0,
            "factorization_left_middle_right_1": ["I", "I", "I"],
            "factorization_left_middle_right_2": ["CZ_01", "I", "CZ_01"],
            "both_operator_matrices": target,
            "H_CZ_H_matrix": H_CZ_H, "H_CZ_H_input_dependent_shifts": shifts,
            "CZ_in_local_H_signed_translation_gauge": False,
            "conclusion": "Two local seam gauge groups do not generate this full factorization fiber."}


def main():
    start = time.perf_counter()
    rng = random.Random(20261203017)
    cases = []
    for q in range(1, 4):
        for mask in range(1 << q):
            gates = [Gate.H(i) for i in bits(mask)]
            cases.append((q, gates, f"partial_H_q{q}_mask{mask}", mask.bit_count()))
        for j, h in enumerate({1: (2, 3), 2: (2, 3, 5), 3: (2, 3, 5, 6)}[q]):
            cases.append((q, random_mixer(q, h, rng), f"random_q{q}_trial{j}", None))
    records = []
    for q, gates, label, mixed_wires in cases:
        predicted = intersection_dimension(q, gates)
        direct = enumerate_intersection(q, gates)
        assert predicted["predicted_gauge_size"] == direct["accepted"]
        assert all(count == (1 << (2*q+1)) for count in direct["accepted_per_shear_mask"].values())
        if mixed_wires is not None:
            remaining = q - mixed_wires
            D2 = 1 + remaining + remaining*(remaining-1)//2
            partial_formula = 1 << (q + mixed_wires + D2)
            assert direct["accepted"] == partial_formula
            assert predicted["dimension"] == remaining*(remaining-1)//2
        else:
            partial_formula = None
        records.append({"label": label, "q": q,
                        "h": sum(g.kind == "H" for g in gates),
                        "partial_H_m": mixed_wires,
                        "partial_H_formula": partial_formula,
                        "gates": [g.as_dict() for g in gates],
                        "linear_constraints": predicted, "dense_enumeration": direct})
    result = {"status": "PASS", "seed": 20261203017,
              "model": "G2 intersection C^-1 G2 C; exact signed observations retain global sign",
              "cases": len(records),
              "total_G2_gates_checked": sum(r["dense_enumeration"]["gates_enumerated"] for r in records),
              "integer_arithmetic_only": True,
              "formula": "2^(2q+1+dim L_C)",
              "records": records, "nonlocal_counterexample": nonlocal_witness(),
              "elapsed_seconds": time.perf_counter() - start,
              "source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    out = Path(__file__).resolve().parents[1] / "results/gauge_intersection_results.json"
    out.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: v for k, v in result.items() if k not in ("records",)}, indent=2))


if __name__ == "__main__":
    main()
