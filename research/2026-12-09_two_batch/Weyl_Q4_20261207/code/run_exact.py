#!/usr/bin/env python3
"""Reproduce exact checks and write machine-readable results next to code/."""
from __future__ import annotations
import csv
import hashlib
import json
import platform
import random
import sys
import time
from collections import Counter
from pathlib import Path
from weyl_exact import (Gate, QuadraticKernel, bits, compile_circuit, column_chart_entry, dense_chart,
                        dense_operator, gf2_rank, parity, poly_eval,
                        simulate_path, sum_by_quadratization)

ROOT = Path(__file__).resolve().parents[1]
RESULTS = ROOT / "results"
SEED = 20261203016


def monomials(n: int, degree: int):
    return [m for m in range(1 << n) if m.bit_count() <= degree]


def random_circuit(q, h, rng, degree=2):
    pool = monomials(q, degree)
    gates = []
    for j in range(h + 1):
        gates.append(Gate.U(rng.randrange(1 << q),
                           [m for m in pool if rng.getrandbits(1)]))
        if j < h:
            gates.append(Gate.H(rng.randrange(q)))
    return gates


def verify_abstract(rng):
    counts = Counter()
    rank_hist = Counter()
    for n in range(5):
        quadratic = [m for m in range(1 << n) if m.bit_count() == 2]
        for selector in range(1 << len(quadratic)):
            terms = {m for j, m in enumerate(quadratic) if (selector >> j) & 1}
            kernel = QuadraticKernel(n, terms)
            assert kernel.rank == gf2_rank(kernel.rows)
            assert kernel.rank % 2 == 0
            basis = [v for pair in kernel.pairs for v in pair] + kernel.radical
            assert gf2_rank(basis) == n
            for v in kernel.radical:
                assert all(kernel.bilinear(v, 1 << i) == 0 for i in range(n))
            for linear in range(1 << n):
                for constant in range(2):
                    value = kernel.sum(linear, constant)
                    direct = sum(1 - 2 * (poly_eval(terms, x) ^ parity(linear & x) ^ constant)
                                 for x in range(1 << n))
                    assert value == direct
                    assert abs(value) in (0, 1 << (n - kernel.rank // 2))
                    counts[f"n{n}_forms"] += 1
                    counts["forms"] += 1
                    rank_hist[f"n{n}_rank{kernel.rank}"] += 1
    for n in range(5, 11):
        quadratic = [m for m in range(1 << n) if m.bit_count() == 2]
        for _ in range(30):
            terms = {m for m in quadratic if rng.getrandbits(1)}
            kernel = QuadraticKernel(n, terms)
            linear, constant = rng.randrange(1 << n), rng.randrange(2)
            direct = sum(1 - 2 * (poly_eval(terms, x) ^ parity(linear & x) ^ constant)
                         for x in range(1 << n))
            assert kernel.sum(linear, constant) == direct
            counts["random_forms"] += 1
    # A radical vector can carry a nonzero homogeneous quadratic value.
    # Q=xy+xz+yz has radical 111, Q(111)=1, so Q alone sums to zero.
    witness = QuadraticKernel(3, {3, 5, 6})
    assert witness.radical == [7]
    assert witness.sum() == 0
    assert witness.sum(1) == 4
    return {"counts": dict(counts), "rank_histogram": dict(rank_hist),
            "radical_offset_witness": {"n": 3, "quadratic_terms": [3, 5, 6],
                                        "radical": [7], "Q_on_radical": 1,
                                        "sum_Q": 0, "sum_Q_plus_x0": 4}}


def verify_circuit(q, gates, label, counts, full_paths=False):
    compiled = compile_circuit(q, gates)
    kernel = compiled.kernel
    assert kernel is not None
    descriptor = compiled.descriptor()
    mat = dense_operator(q, gates)
    chart = dense_chart(mat)
    h, rank = compiled.h, kernel.rank
    codim = h - rank
    assert 0 <= codim <= q
    assert gf2_rank([compiled.endpoint_map(v) for v in kernel.radical]) == codim
    assert rank % 2 == 0
    magnitude = 1 << (h - rank // 2)
    support_count = 1 << (q - codim)
    assert gf2_rank([sum(m for m in eq if m and not (m >> q))
                     for eq in descriptor.support]) == codim
    assert gf2_rank([sum(m >> q for m in eq if m >> q)
                     for eq in descriptor.support]) == codim
    signs = Counter()
    # Infer each radical support equation's affine RHS from x=0 and basis inputs.
    affine_support = []
    for v, qv in kernel.radical_values:
        def rhs(x):
            p = compiled.path_polynomial(x)
            linear = sum(m for m in p if m.bit_count() == 1)
            return qv ^ parity(linear & v)
        c = rhs(0)
        coeff = sum((rhs(1 << j) ^ c) << j for j in range(q))
        affine_support.append((compiled.endpoint_map(v), coeff, c))
        for x in range(1 << q):
            assert rhs(x) == (c ^ parity(coeff & x))
    for x in range(1 << q):
        literal_paths = None
        if full_paths:
            literal_paths = []
            for p in range(1 << h):
                y, exponent = simulate_path(q, gates, x, p)
                assert y == (x ^ compiled.endpoint_delta(p))
                assert exponent == poly_eval(compiled.phase, x | (p << q))
                literal_paths.append((y, exponent))
                counts["literal_paths_checked"] += 1
        nonzero = 0
        for u in range(1 << q):
            value = compiled.chart(u, x)
            assert value == chart[u][x]
            assert value == descriptor.chart(u, x)
            if literal_paths is not None:
                literal_value = sum(1 - 2 * (s ^ parity(u & (y ^ x)))
                                    for y, s in literal_paths)
                assert value == literal_value
                counts["chart_entries_three_methods"] += 1
            occupied = all(parity(a & u) == (parity(b & x) ^ c)
                           for a, b, c in affine_support)
            assert bool(value) == occupied
            assert abs(value) in (0, magnitude)
            nonzero += int(value != 0)
            signs[str(value)] += 1
            counts["chart_entries"] += 1
        assert nonzero == support_count
        assert sum(chart[u][x] ** 2 for u in range(1 << q)) == (1 << (q + h))
        counts["columns_checked"] += 1
    for u in range(1 << q):
        assert sum(chart[u][x] != 0 for x in range(1 << q)) == support_count
        assert sum(chart[u][x] ** 2 for x in range(1 << q)) == (1 << (q + h))
        counts["rows_checked"] += 1
    # Check exact scaled orthogonality independently of the chart compiler.
    for x in range(1 << q):
        for z in range(1 << q):
            assert sum(mat[y][x] * mat[y][z] for y in range(1 << q)) == ((1 << h) if x == z else 0)
    counts["circuits"] += 1
    return {"label": label, "q": q, "h": h, "rank": rank, "support_codim": codim,
            "nonzero_magnitude": magnitude, "nonzeros_per_column": support_count,
            "chart_value_histogram": dict(signs),
            "affine_support_equations": [{"u_mask": a, "x_mask": b, "constant": c}
                                         for a, b, c in affine_support],
            "compact_descriptor": descriptor.as_dict(),
            "gates": [g.as_dict() for g in gates]}


def verify_circuits(rng):
    counts = Counter()
    records = []
    # Exactly 120 new, independently seeded circuits matching the user's regime.
    for h in range(2, 7):
        for j in range(24):
            records.append(verify_circuit(3, random_circuit(3, h, rng),
                           f"replication_q3_h{h}_{j:02d}", counts, full_paths=True))
    replication_counts = dict(counts)
    for q in (1, 2, 4, 5):
        for h in (0, 1, 2, 3, 4, 6, 8, 10):
            for j in range(3):
                records.append(verify_circuit(q, random_circuit(q, h, rng),
                               f"extended_q{q}_h{h}_{j}", counts,
                               full_paths=(h <= 4)))
    # Explicit degenerate cases: no qubits; H H; disjoint H; repeated same H.
    cases = [(0, [], "zero_wires"),
             (1, [Gate.H(0), Gate.H(0)], "H_squared"),
             (3, [Gate.H(0), Gate.H(1), Gate.H(2)], "three_distinct_H"),
             (1, [Gate.H(0)] * 8, "eight_repeated_H")]
    for q, gates, label in cases:
        records.append(verify_circuit(q, gates, label, counts, full_paths=True))
    return {"counts": dict(counts), "replication_counts": replication_counts,
            "records": records}


def verify_higher_degree(rng):
    records = []
    cubic = {7}
    assert sum_by_quadratization(cubic, 3) == (6, 1)
    # Apply H on each input wire and then CCZ. At x=0 all branch signs before
    # CCZ are +1, so the terminal chart is the Walsh spectrum of p0 p1 p2.
    gates = [Gate.H(0), Gate.H(1), Gate.H(2), Gate.U(0, {7})]
    compiled = compile_circuit(3, gates)
    chart = dense_chart(dense_operator(3, gates))
    assert chart[0][0] == 6
    for x in range(8):
        for u in range(8):
            value, s = sum_by_quadratization(compiled.path_polynomial(x, u), 3)
            assert value == chart[u][x]
    witness = {"q": 3, "h": 3, "gates": [g.as_dict() for g in gates],
               "x0_frequency_values": [chart[u][0] for u in range(8)],
               "K_0_0": 6, "branch_variables": 1}
    for n in range(3, 11):
        pool = monomials(n, min(4, n))
        for j in range(12):
            poly = {m for m in rng.sample(pool, min(len(pool), 2*n)) if rng.getrandbits(1)}
            value, selected = sum_by_quadratization(poly, n)
            direct = sum(1 - 2 * poly_eval(poly, x) for x in range(1 << n))
            assert value == direct
            records.append({"n": n, "trial": j, "terms": sorted(poly),
                            "branched_variables": selected, "value": value})
    for q, h in [(3, 4), (4, 5), (5, 6)]:
        for j in range(4):
            gates = random_circuit(q, h, rng, degree=3)
            c = compile_circuit(q, gates)
            chart = dense_chart(dense_operator(q, gates))
            for x, u in [(rng.randrange(1 << q), rng.randrange(1 << q)) for _ in range(16)]:
                value, selected = sum_by_quadratization(c.path_polynomial(x, u), h)
                assert value == chart[u][x]
                records.append({"q": q, "h": h, "circuit_trial": j, "u": u, "x": x,
                                "branched_variables": selected, "value": value})
    return {"cubic_counterexample": witness,
            "abstract_random_forms": 96, "random_circuits": 12,
            "random_circuit_entries": 192, "witness_entries": 64, "records": records}


def large_runs(rng):
    records = []
    for q, h in [(8, 64), (8, 128), (8, 256)]:
        gates = random_circuit(q, h, rng)
        start = time.perf_counter()
        c = compile_circuit(q, gates)
        compiled_seconds = time.perf_counter() - start
        k = c.kernel
        assert k is not None
        assert 0 <= h - k.rank <= q
        assert gf2_rank([c.endpoint_map(v) for v in k.radical]) == h - k.rank
        start = time.perf_counter()
        descriptor = c.descriptor()
        descriptor_compile_seconds = time.perf_counter() - start
        start = time.perf_counter()
        entries = []
        for _ in range(16):
            x, u = rng.randrange(1 << q), rng.randrange(1 << q)
            v = c.chart(u, x)
            assert abs(v) in (0, 1 << (h - k.rank // 2))
            entries.append({"u": u, "x": x, "value": str(v)})
        query_seconds = time.perf_counter() - start
        start = time.perf_counter()
        for entry in entries:
            assert descriptor.chart(entry["u"], entry["x"]) == int(entry["value"])
        descriptor_query_seconds = time.perf_counter() - start
        # Separate state-vector propagation is exponential in q, but independent
        # of h-path enumeration; q=8 makes it practical as a reference here.
        start = time.perf_counter()
        for entry in entries:
            assert column_chart_entry(q, gates, entry["u"], entry["x"]) == int(entry["value"])
        reference_seconds = time.perf_counter() - start
        records.append({"q": q, "h": h, "rank": k.rank, "support_codim": h-k.rank,
                        "compile_seconds": compiled_seconds,
                        "compact_descriptor_compile_seconds": descriptor_compile_seconds,
                        "sixteen_queries_seconds": query_seconds,
                        "sixteen_compact_descriptor_queries_seconds": descriptor_query_seconds,
                        "sixteen_independent_statevector_queries_seconds": reference_seconds,
                        "path_count_avoided": str(1 << h), "entries": entries,
                        "compiled_anf_terms": len(c.phase),
                        "compact_descriptor": descriptor.as_dict(),
                        "independent_statevector_entries_checked": len(entries),
                        "gates": [g.as_dict() for g in gates]})
    return records


def main():
    RESULTS.mkdir(parents=True, exist_ok=True)
    rng = random.Random(SEED)
    started = time.perf_counter()
    abstract = verify_abstract(rng)
    circuits = verify_circuits(rng)
    higher = verify_higher_degree(rng)
    large = large_runs(rng)
    summary = {"status": "PASS", "seed": SEED,
               "python": sys.version, "platform": platform.platform(),
               "integer_arithmetic_only": True,
               "original_user_120_circuits_available": False,
               "fresh_120_circuits_are_independent_replication": True,
               "abstract": abstract,
               "circuits": {k: v for k, v in circuits.items() if k != "records"},
               "higher_degree": {k: v for k, v in higher.items() if k != "records"},
               "large_runs": large,
               "elapsed_seconds": time.perf_counter() - started,
               "source_sha256": {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                                 for p in (Path(__file__), Path(__file__).with_name("weyl_exact.py"))}}
    for name, obj in [("exact_summary.json", summary),
                      ("circuit_cases.json", circuits["records"]),
                      ("higher_degree_cases.json", higher["records"])]:
        (RESULTS / name).write_text(json.dumps(obj, indent=2, ensure_ascii=False) + "\n")
    with (RESULTS / "circuit_summary.csv").open("w", newline="") as f:
        fields = ["label", "q", "h", "rank", "support_codim", "nonzero_magnitude", "nonzeros_per_column"]
        writer = csv.DictWriter(f, fieldnames=fields)
        writer.writeheader()
        writer.writerows({k: r[k] for k in fields} for r in circuits["records"])
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
