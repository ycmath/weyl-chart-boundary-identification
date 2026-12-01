#!/usr/bin/env python3
"""Exact stdlib verification of WeylChart.ReedMullerPeeling & BoundaryIdentifiability:
1. Two-stage Deep Boundary Identification in exactly Q = m * (q + D_t) binary queries
   across Clifford (t=1,2), non-Clifford cubic (t=3), q=8 (L=33, 2048 unseen L=65 tests),
   and q=16 (M=2,295 bits vs 4^16 = 4,294,967,296 chart entries per operator).
2. Passive variable-word observation recovery without experimenter word control.
3. Converse singular-B constant-phase gauge indistinguishability witness across all 4^q entries.
"""

import itertools
import random


def low_weight_masks(q: int, t: int) -> list[int]:
    masks = []
    for w in range(t + 1):
        for comb in itertools.combinations(range(q), w):
            m = 0
            for idx in comb:
                m |= 1 << idx
            masks.append(m)
    return masks


def eval_anf_point(anf: dict[int, int], x: int) -> int:
    acc = 0
    for s, c in anf.items():
        if c and ((x & s) == s):
            acc ^= 1
    return acc


def moebius_low_weight_from_probes(probe_vals: dict[int, int], masks_le_t: list[int]) -> dict[int, int]:
    """Exact subcube Moebius transform on |s| <= t using ONLY probe values at |y| <= t."""
    coeffs: dict[int, int] = {}
    for s in masks_le_t:
        acc = 0
        # Enumerate submasks y <= s
        y = s
        while True:
            acc ^= probe_vals[y]
            if y == 0:
                break
            y = (y - 1) & s
        coeffs[s] = acc
    return coeffs


def shift_anf_exact(anf: dict[int, int], a: int, masks_le_t: list[int]) -> dict[int, int]:
    """Compute ANF of x |-> P(x ^ a) for P in RM(t, q) by probing at |x| <= t."""
    probes = {x: eval_anf_point(anf, x ^ a) for x in masks_le_t}
    return moebius_low_weight_from_probes(probes, masks_le_t)


def eval_word_shift_and_phase_probe(
    lib: list[tuple[int, dict[int, int]]], word: list[int], u: int, x: int
) -> int:
    """Native terminal Weyl probe bit b in {0, 1} where K_{U_w}(u, x) = (-1)^b."""
    cur_x = x
    phase = 0
    net_a = 0
    for idx in word:
        a_j, anf_j = lib[idx]
        phase ^= eval_anf_point(anf_j, cur_x)
        cur_x ^= a_j
        net_a ^= a_j
    return phase ^ ((u & net_a).bit_count() & 1)


def gf2_left_inverse(b_rows: list[list[int]], m: int) -> tuple[list[int], list[list[int]]] | None:
    """Select m linearly independent rows of b_rows over GF(2) and return (row_indices, B_sub^{-1})."""
    pivots: dict[int, tuple[int, int, int]] = {}  # col -> (vec_mask, comb_mask, orig_row)
    selected: list[int] = []
    for r_idx, row in enumerate(b_rows):
        vec = sum((bit & 1) << j for j, bit in enumerate(row))
        comb = 1 << len(selected)
        # Tentatively test independence
        tmp = vec
        for col in sorted(pivots.keys()):
            if (tmp >> col) & 1:
                tmp ^= pivots[col][0]
        if tmp != 0:
            selected.append(r_idx)
            # Rebuild square elimination on selected once len == m
            pivot_col = (tmp & -tmp).bit_length() - 1
            pivots[pivot_col] = (tmp, comb, r_idx)
            if len(selected) == m:
                break
    if len(selected) < m:
        return None
    # Exact Gauss-Jordan inversion of the m x m submatrix b_rows[selected]
    aug = []
    for i, r_idx in enumerate(selected):
        row_bits = sum((b_rows[r_idx][j] & 1) << j for j in range(m))
        aug.append([row_bits, 1 << i])
    for col in range(m):
        piv = next(r for r in range(col, m) if (aug[r][0] >> col) & 1)
        aug[col], aug[piv] = aug[piv], aug[col]
        for r in range(m):
            if r != col and ((aug[r][0] >> col) & 1):
                aug[r][0] ^= aug[col][0]
                aug[r][1] ^= aug[col][1]
    inv = [[(aug[i][1] >> p) & 1 for p in range(m)] for i in range(m)]
    return selected, inv


def identify_library_from_boundary(
    oracle_fn, words: list[list[int]], m: int, q: int, t: int
) -> tuple[list[tuple[int, dict[int, int]]], int]:
    """Exact Q = m * (q + D_t) two-stage boundary identification algorithm."""
    masks = low_weight_masks(q, t)
    b_rows = [[word.count(j) & 1 for j in range(m)] for word in words]
    res = gf2_left_inverse(b_rows, m)
    assert res is not None, "Parity incidence matrix B must have GF(2) rank m"
    sel_idx, b_inv = res
    sel_words = [words[p] for p in sel_idx]

    query_count = 0
    word_shifts = [0] * m
    word_anfs: list[dict[int, int]] = []

    for p, w in enumerate(sel_words):
        # 1) Probe (u=0, x) for |x| <= t (D_t queries, including (0, 0)!)
        phase_probes: dict[int, int] = {}
        for x in masks:
            phase_probes[x] = oracle_fn(w, 0, x)
            query_count += 1
        q0 = phase_probes[0]
        # 2) Probe (u=e_r, x=0) for r=0..q-1 (q queries; reuse q0 = probe(w, 0, 0)!)
        a_w = 0
        for r in range(q):
            b_er = oracle_fn(w, 1 << r, 0)
            query_count += 1
            if (b_er ^ q0) & 1:
                a_w |= 1 << r
        word_shifts[p] = a_w
        word_anfs.append(moebius_low_weight_from_probes(phase_probes, masks))

    # Stage 1: Recover every gate shift a_j = B^{-1} A_w over GF(2)
    rec_shifts = [0] * m
    for j in range(m):
        aj = 0
        for r in range(q):
            bit = 0
            for p in range(m):
                if b_inv[j][p] and ((word_shifts[p] >> r) & 1):
                    bit ^= 1
            if bit:
                aj |= 1 << r
        rec_shifts[j] = aj

    # Stage 2: Top-down Reed-Muller degree peeling from d = t down to d = 0
    rec_anfs: list[dict[int, int]] = [{s: 0 for s in masks} for _ in range(m)]
    for d in range(t, -1, -1):
        masks_d = [s for s in masks if s.bit_count() == d]
        # Subtract known strictly higher-degree (> d) path-shifted contributions from each word p
        residuals: list[dict[int, int]] = []
        for p, w in enumerate(sel_words):
            known_acc = {s: 0 for s in masks}
            prefix_a = 0
            for gate_idx in w:
                shifted_known = shift_anf_exact(rec_anfs[gate_idx], prefix_a, masks)
                for s in masks:
                    known_acc[s] ^= shifted_known[s]
                prefix_a ^= rec_shifts[gate_idx]
            residuals.append({s: word_anfs[p][s] ^ known_acc[s] for s in masks_d})

        # Invert B on every degree-d monomial coefficient
        for s in masks_d:
            for j in range(m):
                coeff = 0
                for p in range(m):
                    if b_inv[j][p] and residuals[p][s]:
                        coeff ^= 1
                rec_anfs[j][s] = coeff

    return [(rec_shifts[j], rec_anfs[j]) for j in range(m)], query_count


def make_random_library_and_words(rng: random.Random, q: int, t: int, m: int, depth: int):
    masks = low_weight_masks(q, t)
    lib = []
    for _ in range(m):
        a = rng.randrange(1 << q)
        anf = {s: rng.randrange(2) for s in masks}
        lib.append((a, anf))
    # Construct m deep random words with invertible GF(2) parity matrix (each odd length `depth`)
    assert depth % 2 == 1
    while True:
        words = [[rng.randrange(m) for _ in range(depth)] for _ in range(m)]
        b_rows = [[w.count(j) & 1 for j in range(m)] for w in words]
        if gf2_left_inverse(b_rows, m) is not None:
            return lib, words, len(masks)


def run_all_benchmarks() -> None:
    rng = random.Random(20261202)
    configs = [
        (3, 1, 5, 9),
        (4, 1, 7, 11),
        (4, 2, 5, 9),
        (4, 3, 12, 15),   # Non-Clifford cubic RM(3, 4) library!
        (8, 2, 25, 33),   # 256x256 operators, depth 33!
        (16, 2, 15, 29),  # 65,536x65,536 operators (4^16 = 4.29e9 Weyl entries), depth 29!
    ]
    for q, t, m, depth in configs:
        lib, words, d_t = make_random_library_and_words(rng, q, t, m, depth)
        expected_q = m * (q + d_t)
        rec_lib, used_q = identify_library_from_boundary(
            lambda w, u, x: eval_word_shift_and_phase_probe(lib, w, u, x),
            words, m, q, t,
        )
        assert used_q == expected_q
        assert rec_lib == lib
        ratio = used_q / float(1 << (2 * q))
        print(
            f"[PASS] (q={q:2d}, t={t}, m={m:2d}, L={depth:2d}): exact {expected_q:4d}/{expected_q:4d} "
            f"bits recovered in {used_q:4d} binary queries (queries / single 4^q chart = {ratio:.2e})."
        )

        if (q, t, m) == (8, 2, 25):
            # Test 2,048 unseen random words of depth L_test = 65!
            for _ in range(2048):
                tw = [rng.randrange(m) for _ in range(65)]
                u = rng.randrange(1 << q)
                x = rng.randrange(1 << q)
                assert eval_word_shift_and_phase_probe(rec_lib, tw, u, x) == eval_word_shift_and_phase_probe(lib, tw, u, x)
            print("[PASS] Unseen out-of-distribution generalization: 0/2048 errors on depth-65 words at q=8.")

    # Passive variable-word regime (random lengths in 8..24 without experimenter control)
    q, t, m = 6, 2, 14
    masks = low_weight_masks(q, t)
    passive_lib = [(rng.randrange(1 << q), {s: rng.randrange(2) for s in masks}) for _ in range(m)]
    stream_words = [[rng.randrange(m) for _ in range(rng.randint(8, 24))] for _ in range(3 * m)]
    rec_passive, q_passive = identify_library_from_boundary(
        lambda w, u, x: eval_word_shift_and_phase_probe(passive_lib, w, u, x),
        stream_words, m, q, t,
    )
    assert rec_passive == passive_lib and q_passive == m * (q + len(masks))
    print(f"[PASS] Passive variable-length stream (q=6, t=2, m=14): exact recovery in {q_passive} queries.")

    # Converse singular-B gauge indistinguishability check across ALL 4^q = 256 entries
    q, t, m = 4, 2, 4
    masks4 = low_weight_masks(q, t)
    base_lib = [(rng.randrange(1 << q), {s: rng.randrange(2) for s in masks4}) for _ in range(m)]
    # Every probe word has even total length using pairs (0,1), (1,2), (2,3), so c = (1,1,1,1) is in ker_F2(B)!
    singular_words = [[0, 1, 2, 2], [1, 2, 3, 3], [0, 3, 1, 1], [0, 2]]
    gauge_lib = []
    for a_j, anf_j in base_lib:
        anf_g = dict(anf_j)
        anf_g[0] ^= 1  # flip constant phase c_j = 1
        gauge_lib.append((a_j, anf_g))
    assert gauge_lib != base_lib
    for w in singular_words:
        for u in range(1 << q):
            for x in range(1 << q):
                assert eval_word_shift_and_phase_probe(gauge_lib, w, u, x) == eval_word_shift_and_phase_probe(base_lib, w, u, x)
    print("[PASS] Converse singular-B witness: distinct libraries have identical 256-entry Weyl charts on all words.")


if __name__ == "__main__":
    run_all_benchmarks()
    print("ALL DEEP BOUNDARY IDENTIFICATION CHECKS PASSED.")
