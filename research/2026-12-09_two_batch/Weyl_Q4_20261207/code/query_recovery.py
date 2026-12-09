#!/usr/bin/env python3
"""Exact scalar-query recovery protocols and small optimal decision trees.

No circuit parameters are read by a recovery routine: it receives only q, m
and an oracle returning one signed chart entry. Oracle calls are counted.
All masks use wire 0 as the least significant bit. Standard library only.
"""
from __future__ import annotations
import argparse
from collections import Counter
from functools import lru_cache
from itertools import product
import json
from pathlib import Path
import time


def dot(a, b):
    return (a & b).bit_count() & 1


def fwht(values):
    out = list(values)
    half = 1
    while half < len(out):
        for start in range(0, len(out), 2 * half):
            for i in range(start, start + half):
                a, b = out[i], out[i + half]
                out[i], out[i + half] = a + b, a - b
        half *= 2
    return out


class CountedOracle:
    def __init__(self, func):
        self.func, self.calls = func, []

    def __call__(self, u, x):
        value = self.func(u, x)
        self.calls.append((u, x, value))
        return value


def direct_chart(q, m, a, truth, u, x):
    """Independent exact operator-column definition for U[a,P] H_S.

    The integer H_S column has support z_nonS=x_nonS and value
    (-1)^(z_S.x_S). Apply U to each supported basis vector and use (2.1).
    """
    smask = (1 << m) - 1
    outside = x & ~smask
    total = 0
    for s in range(1 << m):
        z = s | outside
        phase = truth[z] ^ dot(s, x) ^ dot(u, (z ^ a) ^ x)
        total += 1 - 2 * phase
    return total


def recover_affine(q, m, oracle):
    """Recover (a,b,c) with <=2^m+2q-m scalar entries, including m=0."""
    smask = (1 << m) - 1
    base = None
    for candidate in range(1 << m):
        value = oracle(candidate, 0)
        if value:
            base = (candidate, value)
            break
    if base is None:
        raise ValueError("not an anchored affine chart")
    bs, baseline = base
    basebit = int(baseline < 0)
    a, b = 0, bs
    for j in range(q):
        u = bs ^ (1 << j)
        x = (1 << j) & smask
        value = oracle(u, x)
        assert abs(value) == 1 << m
        corrected = int(value < 0) ^ dot(u & smask, x)
        a |= (corrected ^ basebit) << j
    for j in range(m, q):
        value = oracle(bs, 1 << j)
        assert abs(value) == 1 << m
        b |= (int(value < 0) ^ basebit) << j
    c = basebit ^ dot(bs, a)
    return a, b, c


def recover_full_fourier(q, oracle):
    """Recover arbitrary Boolean P and shift a using exactly 2^q+q calls."""
    n = 1 << q
    spectrum = [oracle(0, x) for x in range(n)]
    inverse = fwht(spectrum)
    assert all(v in (-n, n) for v in inverse)
    truth = [int(v < 0) for v in inverse]
    lam = next(i for i, v in enumerate(spectrum) if v)
    base = spectrum[lam]
    a = 0
    for j in range(q):
        u, x = 1 << j, lam ^ (1 << j)
        value = oracle(u, x)
        assert abs(value) == abs(base)
        aj = int((value < 0) != (base < 0)) ^ dot(u, x)
        a |= aj << j
    return a, truth


def recover_partial_arbitrary(q, m, oracle):
    """Arbitrary P, any known H_S layer: exactly 2^q+q scalar entries."""
    n, width = 1 << q, 1 << m
    smask = width - 1
    observations = [oracle(0, x) for x in range(n)]
    truth = [0] * n
    for outside in range(0, n, width):
        values = fwht(observations[outside:outside + width])
        assert all(v in (-width, width) for v in values)
        truth[outside:outside + width] = [int(v < 0) for v in values]
    anchor = next(x for x in range(n) if observations[x])
    baseline = observations[anchor]
    a = 0
    for j in range(q):
        u = 1 << j
        x = anchor ^ (u & smask)
        value = oracle(u, x)
        assert abs(value) == abs(baseline)
        aj = int((value < 0) != (baseline < 0)) ^ dot(u & smask, x)
        a |= aj << j
    return a, truth


def low_weight_points(n, t):
    return [x for x in range(1 << n) if x.bit_count() <= t]


def rm_coefficients(n, t, values):
    """Möbius inversion restricted to a downward-closed low-weight ball."""
    coeff = {}
    for mask in low_weight_points(n, t):
        bit = values[mask]
        sub = mask
        while sub:
            sub = (sub - 1) & mask
            bit ^= coeff.get(sub, 0)
        coeff[mask] = bit
    return [m for m, bit in coeff.items() if bit]


def eval_coefficients(coeff, x):
    return sum((x & m) == m for m in coeff) & 1


def recover_single_h_rm(q, t, oracle):
    """Known H_0, P of degree<=t>=1: <=q+D_t(q) entries.

    P(s,z)=R(z)+sD(z). Support learns D; occupied signs learn R and a.
    The implementation deliberately does not reuse first-stage signs,
    making its exact accounting and the worst-case upper bound explicit.
    """
    assert q >= 1 and t >= 1
    n = q - 1
    dv = {z: int(oracle(0, z << 1) == 0) for z in low_weight_points(n, t - 1)}
    dc = rm_coefficients(n, t - 1, dv)
    rv = {}
    for z in low_weight_points(n, t):
        x = (z << 1) | eval_coefficients(dc, z)
        value = oracle(0, x)
        assert abs(value) == 2
        rv[z] = int(value < 0)
    rc = rm_coefficients(n, t, rv)
    d0, r0 = eval_coefficients(dc, 0), eval_coefficients(rc, 0)
    a = 0
    for j in range(q):
        u = 1 << j
        x = (u & 1) ^ d0
        value = oracle(u, x)
        assert abs(value) == 2
        aj = int(value < 0) ^ dot(u & 1, x) ^ r0
        a |= aj << j
    truth = [eval_coefficients(rc, x >> 1) ^
             ((x & 1) & eval_coefficients(dc, x >> 1)) for x in range(1 << q)]
    return a, truth


def exact_minimax(tables):
    """Exhaustive finite decision-tree optimization, used only q<=2.

    State is a bitset of distinct unknown operators. Queries are all chart
    coordinates. Return optimum worst depth and memoized-state count.
    """
    assert len(set(tuple(v) for v in tables)) == len(tables)
    n, nq = len(tables), len(tables[0])
    masks = []
    for j in range(nq):
        buckets = {}
        for i in range(n):
            buckets[tables[i][j]] = buckets.get(tables[i][j], 0) | (1 << i)
        masks.append(tuple(buckets.values()))

    @lru_cache(None)
    def depth(state):
        count = state.bit_count()
        if count <= 1:
            return 0
        candidates, seen = [], set()
        for query in masks:
            parts = tuple(sorted(p for mask in query if (p := state & mask)))
            if len(parts) <= 1 or parts in seen:
                continue
            seen.add(parts)
            candidates.append((max(p.bit_count() for p in parts), parts))
        candidates.sort(key=lambda a: a[0])
        best = count - 1
        for _, parts in candidates:
            worst = 0
            for p in sorted(parts, key=int.bit_count, reverse=True):
                worst = max(worst, depth(p))
                if worst + 1 >= best:
                    break
            best = min(best, worst + 1)
        return best
    answer = depth((1 << n) - 1)
    return answer, depth.cache_info().currsize


def run(outdir):
    start = time.perf_counter()
    affine_results, full_results, minimax_results = [], [], []
    raw = []
    total_affine = total_full = 0
    for q in range(5):
        n = 1 << q
        for m in range(q + 1):
            worst, hist, cases = 0, Counter(), 0
            tables = []
            for a, b, c in product(range(n), range(n), range(2)):
                truth = [dot(b, z) ^ c for z in range(n)]
                f = lambda u, x, a=a, truth=truth: direct_chart(q, m, a, truth, u, x)
                oracle = CountedOracle(f)
                assert recover_affine(q, m, oracle) == (a, b, c)
                count = len(oracle.calls)
                assert count <= (1 << m) + 2 * q - m
                hist[count] += 1
                worst = max(worst, count)
                cases += 1
                if q <= 2:
                    tables.append(tuple(f(u, x) for u in range(n) for x in range(n)))
                if a == n - 1 and b == n - 1 and c == 1:
                    raw.append({"family": "affine_partial", "q": q, "m": m,
                                "a": a, "b": b, "c": c, "calls": oracle.calls})
            assert worst == (1 << m) + 2 * q - m
            total_affine += cases
            affine_results.append({"q": q, "m": m, "cases": cases,
                                   "worst_queries": worst, "claimed_optimum": worst,
                                   "query_count_histogram": dict(sorted(hist.items()))})
            if q <= 2:
                optimum, states = exact_minimax(tables)
                assert optimum == worst
                minimax_results.append({"family": "affine_partial", "q": q,
                                        "m": m, "operators": len(tables),
                                        "optimum": optimum, "states": states})
    for q in range(4):
        n = 1 << q
        cases, tables = 0, []
        for truth_mask in range(1 << n):
            truth = [(truth_mask >> z) & 1 for z in range(n)]
            for a in range(n):
                f = lambda u, x, a=a, truth=truth: direct_chart(q, q, a, truth, u, x)
                oracle = CountedOracle(f)
                assert recover_full_fourier(q, oracle) == (a, truth)
                assert len(oracle.calls) == n + q
                cases += 1
                if q <= 2:
                    tables.append(tuple(f(u, x) for u in range(n) for x in range(n)))
                if truth_mask == (1 << (n - 1)) and a == n - 1:
                    raw.append({"family": "arbitrary_full", "q": q, "a": a,
                                "truth_mask": truth_mask, "calls": oracle.calls})
        total_full += cases
        full_results.append({"q": q, "all_boolean_phases": 1 << n,
                             "cases": cases, "queries": n + q})
        if q <= 2:
            optimum, states = exact_minimax(tables)
            assert optimum == n + q
            minimax_results.append({"family": "arbitrary_full", "q": q,
                                    "operators": len(tables), "optimum": optimum,
                                    "states": states})
    result = {"status": "PASS", "oracle": "one exact signed scalar K(u,x)",
              "query_model": "deterministic adaptive exact worst case; computation free",
              "affine_cases": total_affine, "arbitrary_boolean_cases": total_full,
              "affine_partial": affine_results, "arbitrary_full": full_results,
              "small_decision_tree_optima": minimax_results,
              "elapsed_seconds": time.perf_counter() - start}
    single_results, arbitrary_partial_results = [], []
    for q in range(1, 4):
        n = 1 << q
        for t in range(1, q + 1):
            monomials = low_weight_points(q, t)
            cases = 0
            for coefficients in range(1 << len(monomials)):
                coeff = [m for i, m in enumerate(monomials) if (coefficients >> i) & 1]
                truth = [eval_coefficients(coeff, x) for x in range(n)]
                for a in range(n):
                    oracle = CountedOracle(lambda u, x, a=a, truth=truth: direct_chart(q, 1, a, truth, u, x))
                    assert recover_single_h_rm(q, t, oracle) == (a, truth)
                    assert len(oracle.calls) == q + len(monomials)
                    cases += 1
                if coeff == [1]:
                    raw.append({"family": "single_H_RM", "q": q, "t": t,
                                "a": a, "phase_anf": coeff, "calls": oracle.calls})
            single_results.append({"q": q, "t": t, "cases": cases,
                                   "queries": q + len(monomials),
                                   "claimed_optimum": q + len(monomials)})
        for m in range(q + 1):
            tables, cases = [], 0
            for truth_mask in range(1 << n):
                truth = [(truth_mask >> z) & 1 for z in range(n)]
                for a in range(n):
                    f = lambda u, x, a=a, truth=truth: direct_chart(q, m, a, truth, u, x)
                    oracle = CountedOracle(f)
                    assert recover_partial_arbitrary(q, m, oracle) == (a, truth)
                    assert len(oracle.calls) == n + q
                    if q <= 2 and m < q:
                        tables.append(tuple(f(u, x) for u in range(n) for x in range(n)))
                    cases += 1
            arbitrary_partial_results.append({"q": q, "m": m, "cases": cases,
                                              "queries": n + q})
            if tables:
                optimum, states = exact_minimax(tables)
                assert optimum == n + q
                minimax_results.append({"family": "arbitrary_partial", "q": q,
                                        "m": m, "operators": len(tables),
                                        "optimum": optimum, "states": states})
    result["single_H_RM"] = single_results
    result["single_H_RM_cases"] = sum(row["cases"] for row in single_results)
    result["arbitrary_partial"] = arbitrary_partial_results
    result["arbitrary_partial_cases"] = sum(row["cases"] for row in arbitrary_partial_results)
    result["elapsed_seconds"] = time.perf_counter() - start
    outdir.mkdir(parents=True, exist_ok=True)
    (outdir / "query_recovery_results.json").write_text(json.dumps(result, indent=2) + "\n")
    (outdir / "query_recovery_witnesses.json").write_text(json.dumps(raw, indent=2) + "\n")
    print(json.dumps({k: result[k] for k in ("status", "affine_cases", "arbitrary_boolean_cases", "single_H_RM_cases", "arbitrary_partial_cases", "small_decision_tree_optima", "elapsed_seconds")}, indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", type=Path, default=Path(__file__).resolve().parents[1] / "results")
    run(parser.parse_args().out)
