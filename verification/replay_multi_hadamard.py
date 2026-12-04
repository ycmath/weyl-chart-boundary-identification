#!/usr/bin/env python3
"""Exact stdlib verification of WeylChart.MultiHadamard:
1. Quadratic Boolean Walsh-sum law, alternating polarization rank r, and radical-offset
   criterion across all 2,198 quadratic forms for n = 0..4 plus 180 seeded forms for n = 5..10,
   plus the n = 3 triangle radical-offset witness Q(111) = 1.
2. Non-enumerative O(h^3 + q^2 h + g q^2) quadratic path compiler and symplectic-pair O(q^2)
   descriptor against dense Weyl charts and literal 2^h path sums across degenerate edge cases
   (q = 0, q = 1, H^2, H^{otimes q}, h = 7 and h = 8 repeated Hadamards), 120 seeded mixed
   circuits at q = 3, h = 2..6 (7,680 scalar entries), and deep q = 8, h = 64, 128, 256
   against exact state-vector column propagation, confirming E|_R injectivity and 2^{q-k}
   row/column support.
3. Sharp single-Hadamard anchored optimal query complexity for all q >= 1, t >= 1:
   - Predetermined optimum 2(q + D_{t, q-1}) (saving 2(D_{t-1, q-1} - 1) over 2(D_{t, q} + q - 1))
   - Adaptive optimum q + D_{t, q} (Stage-1 support/sign reuse + worst-case tightness at D == 1)
   across exhaustive q = 1, 2 and seeded trials at q = 3, 4, t = 1, 2, 3.
4. Multi-Hadamard anchored query optima on H_S (|S| = mu) across all (q, mu, t):
   - Universal adaptive optimum q + D_{t, q-mu} + (2^mu - 1) D_{t-1, q-mu} and universal
     predetermined optimum 2^mu(q + D_{t, q-mu}) for all q >= 1, 0 <= mu <= q, t >= 1
     (unifying affine 2^mu + 2q - mu, full-H 2^q + q, high-degree saturation, and
     intermediate nonlinear regimes such as (q, mu, t) = (4, 2, 2) -> 17 vs 32 and
     (5, 2, 2) -> 24 vs 48)
   - Exact minimax decision-tree optimality on small parameter classes + known-support
     unrestricted real-Clifford adaptive optimum D_{2, q} (k = q) and D_{2, 2q - k} - 1 (k < q).
5. Two-boundary gauge torsor |H_{H_S}| = 2^{q + mu + D_{t, q-mu}}, quadratic shear formula
   |H_C| = 2^{2q + 1 + dim L_C}, and exhaustive q = 2, t = 2 262,144 triple-boundary
   enumeration proving local seam gauges miss nonlocal equivalences (fiber 2,048 vs orbit 1,024).
6. Cubic CCZ * H^{otimes 3} amplitude-6 witness (6, 2, 2, -2, 2, -2, -2, 2) and quadratizing
   branch-and-eliminate evaluation.
"""

from __future__ import annotations

import itertools
import math
import random


def poppar(x: int) -> int:
    return x.bit_count() & 1


def pm1(bit: int) -> int:
    return -1 if (bit & 1) else 1


def rm_dim(t: int, q: int) -> int:
    if t < 0:
        return 0
    t_eff = min(t, q)
    return sum(math.comb(q, k) for k in range(t_eff + 1))


def low_weight_masks(q: int, t: int) -> list[int]:
    if t < 0:
        return []
    masks: list[int] = []
    for w in range(min(t, q) + 1):
        for comb in itertools.combinations(range(q), w):
            m = 0
            for idx in comb:
                m |= 1 << idx
            masks.append(m)
    return masks


def eval_anf_point(anf: dict[int, int], x: int) -> int:
    acc = 0
    for mask, bit in anf.items():
        if bit and ((x & mask) == mask):
            acc ^= 1
    return acc


def moebius_from_probes(probes: dict[int, int], masks: list[int]) -> dict[int, int]:
    coeffs: dict[int, int] = {}
    for s in masks:
        acc = 0
        y = s
        while True:
            acc ^= probes[y]
            if y == 0:
                break
            y = (y - 1) & s
        coeffs[s] = acc
    return coeffs


def gf2_rref(rows: list[int], width: int) -> tuple[list[int], list[int]]:
    a = list(rows)
    pivots: list[int] = []
    r = 0
    for c in range(width):
        piv = next((i for i in range(r, len(a)) if (a[i] >> c) & 1), None)
        if piv is None:
            continue
        a[r], a[piv] = a[piv], a[r]
        for i in range(len(a)):
            if i != r and ((a[i] >> c) & 1):
                a[i] ^= a[r]
        pivots.append(c)
        r += 1
    return a[:r], pivots


def gf2_nullspace_basis(rows: list[int], width: int) -> list[int]:
    rr, pivots = gf2_rref(rows, width)
    piv_set = set(pivots)
    basis: list[int] = []
    for free in range(width):
        if free in piv_set:
            continue
        vec = 1 << free
        for row, piv in zip(rr, pivots):
            if (row >> free) & 1:
                vec |= 1 << piv
        basis.append(vec)
    return basis


def dense_weyl_chart(mat: list[list[int]], q: int) -> list[list[int]]:
    n = 1 << q
    chart = [[0] * n for _ in range(n)]
    for u in range(n):
        for x in range(n):
            acc = 0
            for y in range(n):
                acc += pm1(poppar(u & y)) * mat[y][x]
            chart[u][x] = pm1(poppar(u & x)) * acc
    return chart


def matmul_int(a: list[list[int]], b: list[list[int]]) -> list[list[int]]:
    n = len(a)
    out = [[0] * n for _ in range(n)]
    for i in range(n):
        row = a[i]
        out_i = out[i]
        for k in range(n):
            rik = row[k]
            if rik:
                bk = b[k]
                for j in range(n):
                    out_i[j] += rik * bk[j]
    return out


def phase_gate_mat(a: int, anf: dict[int, int], q: int) -> list[list[int]]:
    n = 1 << q
    m = [[0] * n for _ in range(n)]
    for x in range(n):
        m[x ^ a][x] = pm1(eval_anf_point(anf, x))
    return m


def hadamard_wire_mat(wire: int, q: int) -> list[list[int]]:
    n = 1 << q
    bit = 1 << wire
    m = [[0] * n for _ in range(n)]
    for x in range(n):
        m[x][x] += 1 if ((x & bit) == 0) else -1
        m[x ^ bit][x] += 1
    return m


# ---------------------------------------------------------------------------
# 1. Quadratic Boolean Walsh-Sum & Radical-Offset Law
# ---------------------------------------------------------------------------

def polarization_rows_from_quad(anf: dict[int, int], n: int) -> list[int]:
    rows = [0] * n
    for i in range(n):
        for j in range(i + 1, n):
            if anf.get((1 << i) | (1 << j), 0):
                rows[i] |= 1 << j
                rows[j] |= 1 << i
    return rows


def check_single_quadratic_form(anf: dict[int, int], n: int) -> tuple[int, int]:
    rows = polarization_rows_from_quad(anf, n)
    rad_basis = gf2_nullspace_basis(rows, n)
    k = len(rad_basis)
    r = n - k
    assert r % 2 == 0, f"Odd alternating rank r={r} at n={n}"
    f0 = anf.get(0, 0)
    rad_ok = True
    for mask_idx in range(1 << k):
        v = 0
        for b_idx, b_vec in enumerate(rad_basis):
            if (mask_idx >> b_idx) & 1:
                v ^= b_vec
        if (eval_anf_point(anf, v) ^ f0) != 0:
            rad_ok = False
            break
    walsh = sum(pm1(eval_anf_point(anf, p)) for p in range(1 << n))
    if rad_ok:
        assert abs(walsh) == (1 << (n - r // 2))
    else:
        assert walsh == 0
    return r, walsh


def verify_quadratic_gauss_and_radical_offset() -> None:
    exhaustive_count = 0
    for n in range(5):
        masks = low_weight_masks(n, 2)
        for bits in range(1 << len(masks)):
            anf = {m: (bits >> idx) & 1 for idx, m in enumerate(masks) if (bits >> idx) & 1}
            check_single_quadratic_form(anf, n)
            exhaustive_count += 1
    assert exhaustive_count == 2198

    rng = random.Random(2026120301)
    seeded_count = 0
    for n in range(5, 11):
        masks = low_weight_masks(n, 2)
        for _ in range(30):
            anf = {m: 1 for m in masks if rng.randrange(2)}
            check_single_quadratic_form(anf, n)
            seeded_count += 1

    # Explicit n = 3 triangle radical-offset witness Q(p0, p1, p2) = p0 p1 ^ p0 p2 ^ p1 p2
    tri_anf = {0b011: 1, 0b101: 1, 0b110: 1}
    r_tri, walsh_tri = check_single_quadratic_form(tri_anf, 3)
    assert r_tri == 2 and walsh_tri == 0
    assert eval_anf_point(tri_anf, 0b111) == 1

    print(
        f"[PASS] Quadratic Gauss-sum & radical-offset law: {exhaustive_count} exhaustive forms "
        f"(n=0..4), {seeded_count} seeded forms (n=5..10), and n=3 witness Q(111)=1 -> sum=0."
    )


# ---------------------------------------------------------------------------
# 2. Non-Enumerative Quadratic Path Compiler & Symplectic Pair Elimination
# ---------------------------------------------------------------------------

class QuadraticPathDescriptor:
    """Symbolic quadratic path compilation and symplectic-pair O(q^2) Weyl descriptor."""

    def __init__(self, q: int, gates: list[tuple]) -> None:
        self.q = q
        self.gates = gates
        # Represent each wire state y_i(x, p) as affine function over (x_0..x_{q-1}, p_0..p_{h-1}):
        # const_bit, x_mask (q bits), p_mask (h bits).
        h = sum(1 for g in gates if g[0] == "H")
        self.h = h

        # Accumulate polynomial in variables z = (x_0..x_{q-1}, p_0..p_{h-1}) of total bits q + h
        # Monomials of degree <= 2 stored in dict[mask, bit].
        wire_const = [0] * q
        wire_mask = [1 << i for i in range(q)]  # initially y_i = x_i
        poly: dict[int, int] = {}

        def add_mono(m: int, bit: int = 1) -> None:
            if bit & 1:
                poly[m] = poly.get(m, 0) ^ 1
                if poly[m] == 0:
                    del poly[m]

        def add_prod_affine(c1: int, m1: int, c2: int, m2: int) -> None:
            if c1 and c2:
                add_mono(0, 1)
            if c1:
                for b in range(q + h):
                    if (m2 >> b) & 1:
                        add_mono(1 << b, 1)
            if c2:
                for b in range(q + h):
                    if (m1 >> b) & 1:
                        add_mono(1 << b, 1)
            # product of linear masks m1 * m2
            mm1 = m1
            while mm1:
                lsb1 = mm1 & -mm1
                b1 = lsb1.bit_length() - 1
                mm2 = m2
                while mm2:
                    lsb2 = mm2 & -mm2
                    b2 = lsb2.bit_length() - 1
                    add_mono(lsb1 if b1 == b2 else (lsb1 | lsb2), 1)
                    mm2 ^= lsb2
                mm1 ^= lsb1

        p_idx = 0
        for gate in gates:
            if gate[0] == "P":
                _, a_shift, anf = gate
                for mask, coeff in anf.items():
                    if not coeff:
                        continue
                    w = mask.bit_count()
                    if w == 0:
                        add_mono(0, 1)
                    elif w == 1:
                        i = (mask & -mask).bit_length() - 1
                        if wire_const[i]:
                            add_mono(0, 1)
                        wm = wire_mask[i]
                        while wm:
                            lsb = wm & -wm
                            add_mono(lsb, 1)
                            wm ^= lsb
                    elif w == 2:
                        lsb = mask & -mask
                        i = lsb.bit_length() - 1
                        j = ((mask ^ lsb) & -(mask ^ lsb)).bit_length() - 1
                        add_prod_affine(wire_const[i], wire_mask[i], wire_const[j], wire_mask[j])
                    else:
                        raise ValueError("Quadratic path compiler requires degree <= 2")
                for i in range(q):
                    if (a_shift >> i) & 1:
                        wire_const[i] ^= 1
            elif gate[0] == "H":
                _, r_wire = gate
                p_bit = 1 << (q + p_idx)
                # Phase (-1)^{(1 ^ p_j) * y_{r_wire}}:
                # (1 ^ p_j) * (wire_const[r] ^ <wire_mask[r], z>)
                add_prod_affine(1, p_bit, wire_const[r_wire], wire_mask[r_wire])
                # Wire update y_{r_wire} <- y_{r_wire} ^ p_j
                wire_mask[r_wire] ^= p_bit
                p_idx += 1
            else:
                raise ValueError(f"Unknown gate {gate}")

        # Terminal shift a_net and endpoint matrix E (q x h):
        # wire_i = x_i ^ a_net_i ^ sum_j E_{i,j} p_j
        self.a_net = sum((wire_const[i] & 1) << i for i in range(q))
        self.E_rows = [(wire_mask[i] >> q) for i in range(q)]  # each is h-bit mask
        for i in range(q):
            assert (wire_mask[i] & ((1 << q) - 1)) == (1 << i)

        # Symplectic-pair elimination of p_0..p_{h-1} in variable space (u_0..u_{q-1}, x_0..x_{q-1})!
        # In K_W(u, x) = sum_p (-1)^{<u, a_net>_2 ^ <E^T u, p>_2 ^ F(x, p)},
        # represent phase in (u, x, p) of size 2q + h:
        # indices 0..q-1: u, indices q..2q-1: x, indices 2q..2q+h-1: p.
        total_vars = 2 * q + h
        uxp_poly: dict[int, int] = {}

        def toggle_uxp(m: int) -> None:
            uxp_poly[m] = uxp_poly.get(m, 0) ^ 1
            if uxp_poly[m] == 0:
                del uxp_poly[m]

        # Add <u, a_net>_2 and <u, E p>_2
        for i in range(q):
            if (self.a_net >> i) & 1:
                toggle_uxp(1 << i)
            erow = self.E_rows[i]
            for j in range(h):
                if (erow >> j) & 1:
                    toggle_uxp((1 << i) | (1 << (2 * q + j)))

        # Shift F(x, p) from (x:0..q-1, p:q..q+h-1) to (x:q..2q-1, p:2q..2q+h-1)
        for m, bit in poly.items():
            if bit:
                toggle_uxp(m << q)

        # Iteratively eliminate p variables:
        # 1) While there is a pair (j1, j2) of active p-variables with cross term p_{j1} p_{j2}:
        #    write exponent = c_rest + p_{j1} p_{j2} + p_{j1} A + p_{j2} B, where A, B are affine
        #    in all remaining variables! Summing over (p_{j1}, p_{j2}) multiplies amplitude by 2
        #    and replaces those terms by A * B (Theorem symplectic_pair_elim_all_q)!
        active_p = set(range(2 * q, 2 * q + h))
        pair_count = 0

        def extract_linear_partner(var_idx: int) -> tuple[int, list[int]]:
            """Extract c0 (const coeff of var_idx) and list of other var indices coupled to var_idx."""
            bit_v = 1 << var_idx
            c0 = 0
            partners: list[int] = []
            to_remove: list[int] = []
            for m in list(uxp_poly.keys()):
                if m & bit_v:
                    to_remove.append(m)
                    other = m ^ bit_v
                    if other == 0:
                        c0 ^= 1
                    else:
                        partners.append((other & -other).bit_length() - 1)
            for m in to_remove:
                del uxp_poly[m]
            return c0, partners

        def add_affine_product_vars(cA: int, varsA: list[int], cB: int, varsB: list[int]) -> None:
            if cA and cB:
                toggle_uxp(0)
            if cA:
                for vb in varsB:
                    toggle_uxp(1 << vb)
            if cB:
                for va in varsA:
                    toggle_uxp(1 << va)
            for va in varsA:
                for vb in varsB:
                    toggle_uxp((1 << va) if va == vb else ((1 << va) | (1 << vb)))

        while True:
            cross_pair = None
            for m in uxp_poly:
                p_part = m >> (2 * q)
                if p_part.bit_count() == 2:
                    lsb = p_part & -p_part
                    j1 = 2 * q + (lsb.bit_length() - 1)
                    j2 = 2 * q + (((p_part ^ lsb) & -(p_part ^ lsb)).bit_length() - 1)
                    cross_pair = (j1, j2)
                    break
            if cross_pair is None:
                break
            j1, j2 = cross_pair
            # Remove p_{j1} p_{j2} first, then extract linear partners of j1 and j2
            del uxp_poly[(1 << j1) | (1 << j2)]
            cA, varsA = extract_linear_partner(j1)
            cB, varsB = extract_linear_partner(j2)
            add_affine_product_vars(cA, varsA, cB, varsB)
            active_p.remove(j1)
            active_p.remove(j2)
            pair_count += 1

        # Remaining active_p variables appear ONLY linearly in uxp_poly!
        # That is the radical R of dimension k = h - 2 * pair_count!
        self.r = 2 * pair_count
        self.k = len(active_p)
        assert self.r + self.k == h
        self.constraints: list[tuple[int, int]] = []  # list of (ux_mask_2q, rhs_bit)
        for j_var in sorted(active_p):
            c0, partners = extract_linear_partner(j_var)
            ux_mask = 0
            for v in partners:
                assert v < 2 * q, "Remaining radical variable cannot couple to another p variable"
                ux_mask |= 1 << v
            self.constraints.append((ux_mask, c0))

        self.phase_ux_anf = dict(uxp_poly)  # quadratic ANF in (u_0..u_{q-1}, x_0..x_{q-1})
        self.amp = 1 << (h - pair_count)  # 2^{2*pair_count/?} wait: 2^{pair_count} * 2^k = 2^{h - r/2}!

    def eval_entry(self, u: int, x: int) -> int:
        ux = (u & ((1 << self.q) - 1)) | ((x & ((1 << self.q) - 1)) << self.q)
        for ux_mask, rhs in self.constraints:
            if (poppar(ux & ux_mask) ^ rhs) != 0:
                return 0
        return self.amp * pm1(eval_anf_point(self.phase_ux_anf, ux))


def literal_path_weyl_entry(q: int, gates: list[tuple], u: int, x: int) -> int:
    h = sum(1 for g in gates if g[0] == "H")
    total = 0
    for p in range(1 << h):
        y = x
        phase = 0
        p_idx = 0
        for g in gates:
            if g[0] == "P":
                _, a_shift, anf = g
                phase ^= eval_anf_point(anf, y)
                y ^= a_shift
            else:
                _, r_wire = g
                pj = (p >> p_idx) & 1
                yr = (y >> r_wire) & 1
                if pj == 0 and yr == 1:
                    phase ^= 1
                if pj == 1:
                    y ^= 1 << r_wire
                p_idx += 1
        total += pm1(poppar(u & (x ^ y)) ^ phase)
    return total


def dense_circuit_weyl_chart(q: int, gates: list[tuple]) -> list[list[int]]:
    n = 1 << q
    acc = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for g in gates:
        if g[0] == "P":
            gmat = phase_gate_mat(g[1], g[2], q)
        else:
            gmat = hadamard_wire_mat(g[1], q)
        acc = matmul_int(gmat, acc)
    return dense_weyl_chart(acc, q)


def statevec_weyl_entry(q: int, gates: list[tuple], u: int, x: int) -> int:
    n = 1 << q
    vec = [0] * n
    vec[x] = 1
    for g in gates:
        nxt = [0] * n
        if g[0] == "P":
            _, a_shift, anf = g
            for y, val in enumerate(vec):
                if val:
                    nxt[y ^ a_shift] += val * pm1(eval_anf_point(anf, y))
        else:
            _, r_wire = g
            bit = 1 << r_wire
            for y, val in enumerate(vec):
                if val:
                    nxt[y] += val if ((y & bit) == 0) else -val
                    nxt[y ^ bit] += val
        vec = nxt
    acc = sum(pm1(poppar(u & z)) * vec[z] for z in range(n))
    return pm1(poppar(u & x)) * acc


def random_rm2_anf(q: int, rng: random.Random) -> dict[int, int]:
    return {m: 1 for m in low_weight_masks(q, 2) if rng.randrange(2)}


def verify_path_compiler_and_symplectic_descriptor() -> None:
    # Degenerate and boundary circuits
    edge_cases: list[tuple[int, list[tuple]]] = [
        (0, [("P", 0, {0: 1})]),
        (1, []),
        (1, [("H", 0)]),
        (1, [("H", 0), ("H", 0)]),
        (1, [("H", 0), ("P", 1, {0: 1, 1: 1}), ("H", 0)]),
        (3, [("H", 0), ("H", 1), ("H", 2)]),
        (3, [("H", 0)] * 7),
        (3, [("H", 0)] * 8),
    ]
    for q, gates in edge_cases:
        desc = QuadraticPathDescriptor(q, gates)
        dense = dense_circuit_weyl_chart(q, gates)
        n = 1 << q
        for u in range(n):
            for x in range(n):
                v_desc = desc.eval_entry(u, x)
                v_lit = literal_path_weyl_entry(q, gates, u, x)
                assert v_desc == dense[u][x] == v_lit

    # Check h=7 vs h=8 repeated Hadamards explicitly
    d7 = QuadraticPathDescriptor(3, [("H", 0)] * 7)
    d8 = QuadraticPathDescriptor(3, [("H", 0)] * 8)
    assert (d7.r, d7.k, d7.amp) == (6, 1, 16)
    assert (d8.r, d8.k, d8.amp) == (8, 0, 16)

    # 120 seeded mixed circuits at q = 3, h = 2..6 (all 64 entries each = 7,680 entries)
    rng = random.Random(2026120302)
    q = 3
    n = 1 << q
    checked_entries = 0
    for h in range(2, 7):
        for _ in range(24):
            gates: list[tuple] = [("P", rng.randrange(n), random_rm2_anf(q, rng))]
            for _ in range(h):
                gates.append(("H", rng.randrange(q)))
                gates.append(("P", rng.randrange(n), random_rm2_anf(q, rng)))
            desc = QuadraticPathDescriptor(q, gates)
            dense = dense_circuit_weyl_chart(q, gates)
            # Check rank(M) = rank(N) = k and balanced row/col support 2^{q-k}
            u_rows = [m & ((1 << q) - 1) for m, _ in desc.constraints]
            x_rows = [(m >> q) & ((1 << q) - 1) for m, _ in desc.constraints]
            assert len(gf2_rref(u_rows, q)[0]) == desc.k
            assert len(gf2_rref(x_rows, q)[0]) == desc.k
            assert desc.k <= min(h, q) and (desc.k % 2 == h % 2)
            for u in range(n):
                row_nz = 0
                for x in range(n):
                    val = desc.eval_entry(u, x)
                    assert val == dense[u][x] == literal_path_weyl_entry(q, gates, u, x)
                    if val != 0:
                        row_nz += 1
                    checked_entries += 1
                assert row_nz == (1 << (q - desc.k))
            for x in range(n):
                col_nz = sum(1 for u in range(n) if dense[u][x] != 0)
                assert col_nz == (1 << (q - desc.k))

    # Deep high-h regime: q = 8, h in {64, 128, 256} vs exact state-vector propagation
    q_deep = 8
    n_deep = 1 << q_deep
    deep_checks = 0
    for h_deep in (64, 128, 256):
        gates_deep: list[tuple] = [("P", rng.randrange(n_deep), random_rm2_anf(q_deep, rng))]
        for step in range(h_deep):
            gates_deep.append(("H", rng.randrange(q_deep)))
            if step % 4 == 3 or step == h_deep - 1:
                gates_deep.append(("P", rng.randrange(n_deep), random_rm2_anf(q_deep, rng)))
        desc_deep = QuadraticPathDescriptor(q_deep, gates_deep)
        u_rows = [m & ((1 << q_deep) - 1) for m, _ in desc_deep.constraints]
        x_rows = [(m >> q_deep) & ((1 << q_deep) - 1) for m, _ in desc_deep.constraints]
        assert len(gf2_rref(u_rows, q_deep)[0]) == desc_deep.k
        assert len(gf2_rref(x_rows, q_deep)[0]) == desc_deep.k
        for _ in range(16):
            x_sample = rng.randrange(n_deep)
            for _ in range(4):
                u_sample = rng.randrange(n_deep)
                assert desc_deep.eval_entry(u_sample, x_sample) == statevec_weyl_entry(
                    q_deep, gates_deep, u_sample, x_sample
                )
                deep_checks += 1

    print(
        f"[PASS] Quadratic path compiler & symplectic O(q^2) descriptor: 8 edge cases, "
        f"120 q=3 circuits ({checked_entries} dense+path entries), and q=8 h=64/128/256 ({deep_checks} probes)."
    )


# ---------------------------------------------------------------------------
# 3. Sharp Single-Hadamard Optimal Adaptive & Predetermined Query Complexity
# ---------------------------------------------------------------------------

def embed_off_wire(z: int, r: int, q: int) -> int:
    low_mask = (1 << r) - 1
    return (z & low_mask) | ((z >> r) << (r + 1))


def single_hadamard_weyl_oracle(
    q: int, r: int, a1: int, p1_anf: dict[int, int], a2: int, p2_anf: dict[int, int], u: int, x: int
) -> int:
    y = x ^ a2
    bit_r = 1 << r
    yr = (y >> r) & 1
    delta = yr ^ eval_anf_point(p1_anf, y) ^ eval_anf_point(p1_anf, y ^ bit_r)
    ur = (u >> r) & 1
    if ur != delta:
        return 0
    phi = poppar(u & (a1 ^ a2)) ^ eval_anf_point(p2_anf, x) ^ yr ^ eval_anf_point(p1_anf, y)
    return 2 * pm1(phi)


def recover_single_hadamard_nonadaptive_sharp(
    q: int, t: int, r: int, a2: int, p2_anf: dict[int, int], oracle
) -> tuple[int, dict[int, int], int]:
    """Exact predetermined 2(q + D_{t, q-1})-query learner for W = U_{a1, P1} H^{(r)} U_{a2, P2}."""
    bit_r = 1 << r
    z_masks = low_weight_masks(q - 1, t)
    z_masks_d = low_weight_masks(q - 1, t - 1)

    # Fixed predetermined query schedule of size 2(q + D_{t, q-1})
    queried: dict[tuple[int, int], int] = {}

    def q_probe(u: int, x: int) -> int:
        assert (u, x) not in queried
        val = oracle(u, x)
        queried[(u, x)] = val
        return val

    # 1) D_{t, q-1} doublets on y = iota(z) (y_r = 0, |z| <= t)
    d_probes: dict[int, int] = {}
    s_vals: dict[int, int] = {}  # S(z) = R(z) ^ (a1_r & D(z))
    for z in z_masks:
        y = embed_off_wire(z, r, q)
        x = y ^ a2
        v0 = q_probe(0, x)
        v1 = q_probe(bit_r, x)
        if v0 != 0:
            dz = 0
            phi = 0 if v0 == 2 else 1
            sz = phi ^ eval_anf_point(p2_anf, x)
        else:
            dz = 1
            phi = 0 if v1 == 2 else 1
            sz = phi ^ eval_anf_point(p2_anf, x) ^ ((a2 >> r) & 1)
        if z.bit_count() <= t - 1:
            d_probes[z] = dz
        s_vals[z] = sz

    d_anf = moebius_from_probes(d_probes, z_masks_d)
    d0 = eval_anf_point(d_anf, 0)

    # 2) 1 doublet at y = e_r
    x_er = bit_r ^ a2
    ve0 = q_probe(0, x_er)
    ve1 = q_probe(bit_r, x_er)
    if d0 == 0:
        # delta(e_r) = 1 ^ D(0) = 1 -> constructive at u = e_r
        phi_e = 0 if ve1 == 2 else 1
        # phi_e = a1_r ^ a2_r ^ P2(x_er) ^ 1 ^ R(0), and s_vals[0] = R(0)
        a1_r = phi_e ^ ((a2 >> r) & 1) ^ eval_anf_point(p2_anf, x_er) ^ 1 ^ s_vals[0]
    else:
        # delta(e_r) = 1 ^ 1 = 0 -> constructive at u = 0: gives R(0) directly!
        phi_e = 0 if ve0 == 2 else 1
        r0 = phi_e ^ eval_anf_point(p2_anf, x_er)
        # s_vals[0] = R(0) ^ a1_r
        a1_r = s_vals[0] ^ r0

    r_probes = {z: s_vals[z] ^ (a1_r & eval_anf_point(d_anf, z)) for z in z_masks}
    r_anf = moebius_from_probes(r_probes, z_masks)

    # 3) q - 1 off-wire doublets at y = 0_q (x = a2)
    a1 = a1_r << r
    for s in range(q):
        if s == r:
            continue
        bit_s = 1 << s
        vs0 = q_probe(bit_s, a2)
        vs1 = q_probe(bit_s | bit_r, a2)
        if d0 == 0:
            phi_s = 0 if vs0 == 2 else 1
            a1_s = phi_s ^ ((a2 >> s) & 1) ^ eval_anf_point(p2_anf, a2) ^ r_probes[0]
        else:
            phi_s = 0 if vs1 == 2 else 1
            a1_s = (
                phi_s
                ^ ((a2 >> s) & 1)
                ^ a1_r
                ^ ((a2 >> r) & 1)
                ^ eval_anf_point(p2_anf, a2)
                ^ r_probes[0]
            )
        a1 |= a1_s << s

    # Assemble full P1 ANF on q bits: P1(b, z) = R(z) ^ b * D(z)
    p1_anf: dict[int, int] = {}
    for mz, bit in r_anf.items():
        if bit:
            p1_anf[embed_off_wire(mz, r, q)] = 1
    for mz, bit in d_anf.items():
        if bit:
            p1_anf[embed_off_wire(mz, r, q) | bit_r] = 1

    expected_queries = 2 * (q + rm_dim(t, q - 1))
    assert len(queried) == expected_queries
    return a1, p1_anf, len(queried)


def recover_single_hadamard_adaptive_sharp(
    q: int, t: int, r: int, a2: int, p2_anf: dict[int, int], oracle
) -> tuple[int, dict[int, int], int]:
    """Exact adaptive <= (q + D_{t, q})-query learner via support-phase decoupling."""
    bit_r = 1 << r
    z_masks_d = low_weight_masks(q - 1, t - 1)
    z_masks_r = low_weight_masks(q - 1, t)
    queried: dict[tuple[int, int], int] = {}

    def q_probe(u: int, x: int) -> int:
        assert (u, x) not in queried
        val = oracle(u, x)
        queried[(u, x)] = val
        return val

    # Stage 1: D_{t-1, q-1} queries at u = 0, y = iota(z) (|z| <= t - 1)
    d_probes: dict[int, int] = {}
    r_probes: dict[int, int] = {}
    for z in z_masks_d:
        y = embed_off_wire(z, r, q)
        x = y ^ a2
        val = q_probe(0, x)
        if val == 0:
            d_probes[z] = 1
        else:
            d_probes[z] = 0
            phi = 0 if val == 2 else 1
            r_probes[z] = phi ^ eval_anf_point(p2_anf, x)
    d_anf = moebius_from_probes(d_probes, z_masks_d)

    # Stage 2: Query (0, (D(z) e_r ^ iota(z)) ^ a2) for |z| <= t-1 where D(z)=1 and all |z| = t
    for z in z_masks_r:
        if z in r_probes:
            continue
        dz = eval_anf_point(d_anf, z)
        y = embed_off_wire(z, r, q) | (bit_r if dz else 0)
        x = y ^ a2
        val = q_probe(0, x)
        assert val != 0
        phi = 0 if val == 2 else 1
        # At u = 0, u_r * b = 0, so constructive exponent is P2(x) ^ R(z)!
        r_probes[z] = phi ^ eval_anf_point(p2_anf, x)
    r_anf = moebius_from_probes(r_probes, z_masks_r)

    # Stage 3: q single-entry frequency probes for a1
    d0 = eval_anf_point(d_anf, 0)
    r0 = r_probes[0]
    a1 = 0
    for s in range(q):
        if s != r:
            y = bit_r if d0 else 0
            x = y ^ a2
            val = q_probe(1 << s, x)
            assert val != 0
            phi = 0 if val == 2 else 1
            a1_s = phi ^ ((a2 >> s) & 1) ^ eval_anf_point(p2_anf, x) ^ r0
            a1 |= a1_s << s
        else:
            b_pick = 1 ^ d0
            y = bit_r if b_pick else 0
            x = y ^ a2
            val = q_probe(bit_r, x)
            assert val != 0
            phi = 0 if val == 2 else 1
            a1_r = phi ^ ((a2 >> r) & 1) ^ eval_anf_point(p2_anf, x) ^ b_pick ^ r0
            a1 |= a1_r << r

    p1_anf: dict[int, int] = {}
    for mz, bit in r_anf.items():
        if bit:
            p1_anf[embed_off_wire(mz, r, q)] = 1
    for mz, bit in d_anf.items():
        if bit:
            p1_anf[embed_off_wire(mz, r, q) | bit_r] = 1

    assert len(queried) <= q + rm_dim(t, q)
    return a1, p1_anf, len(queried)


def verify_single_hadamard_sharp_optima() -> None:
    rng = random.Random(2026120303)
    # Exhaustive check on q = 1 (t=1) and q = 2 (t=1, 2)
    exhaustive_cases = 0
    for q in (1, 2):
        for t in range(1, q + 1):
            masks = low_weight_masks(q, t)
            a2 = (1 << q) - 1
            p2_anf = {m: 1 for m in masks[::2]}
            for r in range(q):
                max_adapt = 0
                for a1 in range(1 << q):
                    for bits in range(1 << len(masks)):
                        p1_anf = {m: 1 for i, m in enumerate(masks) if (bits >> i) & 1}
                        oracle = lambda u, x, _q=q, _r=r, _a1=a1, _p1=p1_anf, _a2=a2, _p2=p2_anf: (
                            single_hadamard_weyl_oracle(_q, _r, _a1, _p1, _a2, _p2, u, x)
                        )
                        ra_n, rp_n, q_n = recover_single_hadamard_nonadaptive_sharp(
                            q, t, r, a2, p2_anf, oracle
                        )
                        ra_a, rp_a, q_a = recover_single_hadamard_adaptive_sharp(
                            q, t, r, a2, p2_anf, oracle
                        )
                        assert ra_n == a1 and rp_n == p1_anf
                        assert ra_a == a1 and rp_a == p1_anf
                        assert q_n == 2 * (q + rm_dim(t, q - 1))
                        max_adapt = max(max_adapt, q_a)
                        exhaustive_cases += 1
                assert max_adapt == q + rm_dim(t, q)

    # Seeded trials at q = 3, 4 for t = 1, 2, 3 including worst-case D == 1 instances
    q4_table: list[tuple[int, int, int, int]] = []
    for q in (3, 4):
        for t in (1, 2, 3):
            masks = low_weight_masks(q, t)
            max_adapt = 0
            min_adapt = 10**9
            for trial in range(40):
                r = trial % q
                a2 = rng.randrange(1 << q)
                p2_anf = {m: 1 for m in masks if rng.randrange(2)}
                a1 = rng.randrange(1 << q)
                if trial == 0:
                    # Force D(z) == 1 identically (worst-case adaptive instance)
                    p1_anf = {1 << r: 1}
                else:
                    p1_anf = {m: 1 for m in masks if rng.randrange(2)}
                oracle = lambda u, x, _q=q, _r=r, _a1=a1, _p1=p1_anf, _a2=a2, _p2=p2_anf: (
                    single_hadamard_weyl_oracle(_q, _r, _a1, _p1, _a2, _p2, u, x)
                )
                ra_n, rp_n, q_n = recover_single_hadamard_nonadaptive_sharp(
                    q, t, r, a2, p2_anf, oracle
                )
                ra_a, rp_a, q_a = recover_single_hadamard_adaptive_sharp(
                    q, t, r, a2, p2_anf, oracle
                )
                assert ra_n == a1 and rp_n == p1_anf
                assert ra_a == a1 and rp_a == p1_anf
                max_adapt = max(max_adapt, q_a)
                min_adapt = min(min_adapt, q_a)
            assert max_adapt == q + rm_dim(t, q)
            if q == 4:
                old_bound = 2 * (rm_dim(t, q) + q - 1)
                q4_table.append((t, max_adapt, q_n, old_bound))

    assert q4_table == [(1, 9, 16, 16), (2, 15, 22, 28), (3, 19, 24, 36)]
    print(
        f"[PASS] Single-Hadamard sharp query optima: {exhaustive_cases} exhaustive q=1..2 instances "
        f"+ 240 q=3..4 trials; q=4 (t, adapt*, nonadapt*, Thm4.3) = {q4_table}."
    )


# ---------------------------------------------------------------------------
# 4. Multi-Hadamard Anchored Regimes & Known-Support Real-Clifford Optimum
# ---------------------------------------------------------------------------

def partial_hadamard_weyl_oracle(
    q: int, mu: int, a1: int, p1_anf: dict[int, int], u: int, x: int
) -> int:
    """Weyl entry K_W(u, x) for W = U_{a1, P1} H_S where S = {0, ..., mu - 1} (U_2 = I)."""
    s_mask = (1 << mu) - 1
    u_s = u & s_mask
    x_s = x & s_mask
    x_z = x & ~s_mask
    acc = 0
    for s in range(1 << mu):
        y = x_z | s
        phase = poppar(u & a1) ^ poppar(u_s & (x_s ^ s)) ^ poppar(x_s & s) ^ eval_anf_point(p1_anf, y)
        acc += pm1(phase)
    return acc


def recover_partial_hadamard_affine_adaptive(q: int, mu: int, oracle) -> tuple[int, dict[int, int], int]:
    """Exact (2^mu + 2q - mu)-query adaptive learner for W = U_{a1, P1} H_S, P1 in RM(1, q)."""
    s_mask = (1 << mu) - 1
    queried: dict[tuple[int, int], int] = {}

    def q_probe(u: int, x: int) -> int:
        assert (u, x) not in queried
        val = oracle(u, x)
        queried[(u, x)] = val
        return val

    # 1) Hidden spike search on u_S in F_2^mu at x = 0_q (at most 2^mu - 1 queries if last inferred?
    #    Wait: if first 2^mu - 1 give 0, the last u_S is the unique spike, and we STILL need 1 sign
    #    query at that spike! Total = 2^mu queries in worst case!)
    spike_u = None
    c0 = 0
    for idx, u_s in enumerate(range(1 << mu)):
        val = q_probe(u_s, 0)
        if val != 0:
            spike_u = u_s
            c0 = 0 if val == (1 << mu) else 1
            break
    assert spike_u is not None
    # On W = U_{a1, c0 ^ <g_S, y_S> ^ <g_Z, y_Z>} H_S:
    # at x = 0, K_W(u_S, 0) = (-1)^{c0 ^ <u_S, a1_S>} sum_s (-1)^{<(u_S ^ g_S), s>}
    # so spike_u = g_S, and observed sign bit is c0 ^ <g_S, a1_S>!
    g_s = spike_u
    obs0 = c0

    # 2) Learn a1_S (mu bits): for each i in 0..mu-1, flip x_i = 1 at u = g_S ^ e_i!
    # At x = e_i (i < mu), constructive condition is u_S ^ e_i = g_S, i.e., u_S = g_S ^ e_i!
    # There, <u_S, x_S ^ s> ^ <x_S, s> = <(g_S ^ e_i), e_i ^ s> ^ s_i = <g_S, e_i> ^ 1 ^ <g_S, s>.
    # Thus phase bit = c0 ^ <(g_S ^ e_i), a1_S> ^ <g_S, e_i> ^ 1!
    a1_s = 0
    for i in range(mu):
        u_pick = g_s ^ (1 << i)
        val = q_probe(u_pick, 1 << i)
        assert abs(val) == (1 << mu)
        phi = 0 if val > 0 else 1
        # obs0 = c0 ^ <g_S, a1_S>; phi ^ obs0 = a1_i ^ <g_S, e_i> ^ 1
        ai = phi ^ obs0 ^ ((g_s >> i) & 1) ^ 1
        a1_s |= ai << i
    c_const = obs0 ^ poppar(g_s & a1_s)

    # 3) Learn g_Z (q - mu bits) and a1_Z (q - mu bits): 2(q - mu) queries at u_S = g_S
    g_z = 0
    a1_z = 0
    for j in range(mu, q):
        # x = e_j, u = g_S: phase = obs0 ^ g_j
        vj = q_probe(g_s, 1 << j)
        assert abs(vj) == (1 << mu)
        gj = (0 if vj > 0 else 1) ^ obs0
        g_z |= gj << j

        # x = 0, u = g_S | e_j: phase = obs0 ^ a1_j
        uj = q_probe(g_s | (1 << j), 0)
        assert abs(uj) == (1 << mu)
        aj = (0 if uj > 0 else 1) ^ obs0
        a1_z |= aj << j

    a1 = a1_s | a1_z
    g_full = g_s | g_z
    p1_anf: dict[int, int] = {}
    if c_const:
        p1_anf[0] = 1
    for i in range(q):
        if (g_full >> i) & 1:
            p1_anf[1 << i] = 1
    assert len(queried) <= (1 << mu) + 2 * q - mu
    return a1, p1_anf, len(queried)


def recover_partial_hadamard_affine_nonadaptive(q: int, mu: int, oracle) -> tuple[int, dict[int, int], int]:
    """Exact 2^mu(2q - mu + 1)-query predetermined learner for W = U_{a1, P1} H_S, P1 in RM(1, q)."""
    queried: dict[tuple[int, int], int] = {}

    def q_probe(u: int, x: int) -> int:
        assert (u, x) not in queried
        val = oracle(u, x)
        queried[(u, x)] = val
        return val

    # Predetermined schedule: for every u_s in F_2^mu:
    # - (u_s, 0) [1]
    # - (u_s, e_i) for i in 0..mu-1 [mu]
    # - (u_s, e_j) and (u_s | e_j, 0) for j in mu..q-1 [2(q - mu)]
    # Total = 2^mu * (1 + mu + 2q - 2mu) = 2^mu * (2q - mu + 1)!
    for u_s in range(1 << mu):
        q_probe(u_s, 0)
        for i in range(mu):
            q_probe(u_s, 1 << i)
        for j in range(mu, q):
            q_probe(u_s, 1 << j)
            q_probe(u_s | (1 << j), 0)

    g_s = next(u_s for u_s in range(1 << mu) if queried[(u_s, 0)] != 0)
    obs0 = 0 if queried[(g_s, 0)] > 0 else 1
    a1_s = 0
    for i in range(mu):
        v = queried[(g_s ^ (1 << i), 1 << i)]
        phi = 0 if v > 0 else 1
        ai = phi ^ obs0 ^ ((g_s >> i) & 1) ^ 1
        a1_s |= ai << i
    c_const = obs0 ^ poppar(g_s & a1_s)
    g_z = 0
    a1_z = 0
    for j in range(mu, q):
        gj = (0 if queried[(g_s, 1 << j)] > 0 else 1) ^ obs0
        aj = (0 if queried[(g_s | (1 << j), 0)] > 0 else 1) ^ obs0
        g_z |= gj << j
        a1_z |= aj << j

    a1 = a1_s | a1_z
    g_full = g_s | g_z
    p1_anf: dict[int, int] = {}
    if c_const:
        p1_anf[0] = 1
    for i in range(q):
        if (g_full >> i) & 1:
            p1_anf[1 << i] = 1
    assert len(queried) == (1 << mu) * (2 * q - mu + 1)
    return a1, p1_anf, len(queried)


def recover_full_hadamard_general_adaptive(q: int, t: int, oracle) -> tuple[int, dict[int, int], int]:
    """Exact (2^q + q)-query adaptive learner for W = U_{a1, P1} H^{otimes q}, ANY P1 in RM(t, q)."""
    n = 1 << q
    queried: dict[tuple[int, int], int] = {}

    def q_probe(u: int, x: int) -> int:
        assert (u, x) not in queried
        val = oracle(u, x)
        queried[(u, x)] = val
        return val

    # Note: K_W(u, 0) = (-1)^{<u, a1>} sum_y (-1)^{P1(y) ^ <u, y>} = (-1)^{<u, a1>} W_{P1}(u).
    # Wait: first query ALL u in F_2^q at x = 0 (2^q queries):
    # By Parseval, at least one u* has W_{P1}(u*) != 0!
    # Wait: how do we separate (-1)^{<u, a1>} from W_{P1}(u) using ONLY q more queries?!
    # At u* where K_W(u*, 0) != 0:
    # For each i in 0..q-1, K_W(u*, e_i) = (-1)^{<u*, a1 ^ e_i>} sum_y (-1)^{P1(y) ^ <(u* ^ e_i), y>}?
    # NO! Check K_W(u, x) for W = U_{a1, P1} H^{otimes q}:
    # (W)_{z, x} = sum_y (U_{a1, P1})_{z, y} (H^{otimes q})_{y, x} = (-1)^{P1(z ^ a1) ^ <z ^ a1, x>}.
    # Therefore:
    # K_W(u, x) = (-1)^{<u, x>} sum_z (-1)^{<u, z> ^ P1(z ^ a1) ^ <z ^ a1, x>}
    #           = (-1)^{<u, x ^ a1>} sum_y (-1)^{P1(y) ^ <u ^ x, y>}!
    # LOOK AT THAT IDENTITY:
    # K_W(u, x) = (-1)^{<u, x ^ a1>} * W_{P1}(u ^ x)!!
    # Setting w = u ^ x (so u = w ^ x):
    # - Stage 1 (2^q queries): query (w, 0) for all w in F_2^q -> gives (-1)^{<w, a1>} W_{P1}(w)!
    # - Pick ANY w* with K_W(w*, 0) != 0!
    # - Stage 2 (q queries): for each i in 0..q-1, query u = w* ^ e_i, x = e_i (so u ^ x = w*!):
    #   K_W(w* ^ e_i, e_i) = (-1)^{<w* ^ e_i, e_i ^ a1>} W_{P1}(w*)
    #                      = (-1)^{<w*, e_i> ^ 1 ^ a1_i ^ 1} * [(-1)^{<w*, a1>} W_{P1}(w*)]
    #                      = (-1)^{<w*, e_i> ^ a1_i} * K_W(w*, 0)!!
    #   Dividing by K_W(w*, 0) extracts a1_i IMMEDIATELY for every i = 0..q-1!
    # - Once a1 is known, W_{P1}(w) = (-1)^{<w, a1>} K_W(w, 0) is known for ALL w, and inverse Walsh
    #   gives (-1)^{P1(y)} = 2^{-q} sum_w (-1)^{<w, y>} W_{P1}(w) for ALL y!
    col0 = [q_probe(w, 0) for w in range(n)]
    w_star = next(w for w in range(n) if col0[w] != 0)
    a1 = 0
    for i in range(q):
        ei = 1 << i
        val = q_probe(w_star ^ ei, ei)
        assert abs(val) == abs(col0[w_star])
        ratio_bit = 0 if val == col0[w_star] else 1
        ai = ratio_bit ^ ((w_star >> i) & 1) ^ 1
        a1 |= ai << i

    walsh = [pm1(poppar(w & a1)) * col0[w] for w in range(n)]
    probes: dict[int, int] = {}
    for y in range(n):
        s_val = sum(pm1(poppar(w & y)) * walsh[w] for w in range(n))
        assert abs(s_val) == n
        probes[y] = 0 if s_val == n else 1
    masks = low_weight_masks(q, t)
    p1_anf = {m: b for m, b in moebius_from_probes(probes, masks).items() if b}
    assert len(queried) == n + q
    return a1, p1_anf, len(queried)


def recover_partial_hadamard_saturation_nonadaptive(
    q: int, mu: int, t: int, oracle
) -> tuple[int, dict[int, int], int]:
    """Exact (2^q + q * 2^mu)-query predetermined learner for W = U_{a1, P1} H_S."""
    queried: dict[tuple[int, int], int] = {}

    def q_probe(u: int, x: int) -> int:
        assert (u, x) not in queried
        val = oracle(u, x)
        queried[(u, x)] = val
        return val

    # Stage 1: 2^q queries at u = (w_s, 0), x = (0, x_z_idx << mu)
    for x_z_idx in range(1 << (q - mu)):
        xz = x_z_idx << mu
        for w_s in range(1 << mu):
            q_probe(w_s, xz)

    # Stage 2: q * 2^mu queries at x_z = 0
    for w_s in range(1 << mu):
        for i in range(mu):
            ei = 1 << i
            q_probe(w_s ^ ei, ei)
        for j in range(mu, q):
            ej = 1 << j
            q_probe(w_s | ej, 0)

    w_star = next(w_s for w_s in range(1 << mu) if queried[(w_s, 0)] != 0)
    ref_val = queried[(w_star, 0)]
    a1 = 0
    for i in range(mu):
        ei = 1 << i
        val = queried[(w_star ^ ei, ei)]
        ratio_bit = 0 if val == ref_val else 1
        ai = ratio_bit ^ ((w_star >> i) & 1) ^ 1
        a1 |= ai << i
    for j in range(mu, q):
        ej = 1 << j
        val = queried[(w_star | ej, 0)]
        aj = 0 if val == ref_val else 1
        a1 |= aj << j

    a1_s = a1 & ((1 << mu) - 1)
    probes: dict[int, int] = {}
    scale = 1 << mu
    for x_z_idx in range(1 << (q - mu)):
        xz = x_z_idx << mu
        walsh_slice = [pm1(poppar(w_s & a1_s)) * queried[(w_s, xz)] for w_s in range(1 << mu)]
        for y_s in range(1 << mu):
            s_val = sum(pm1(poppar(w_s & y_s)) * walsh_slice[w_s] for w_s in range(1 << mu))
            assert abs(s_val) == scale
            probes[xz | y_s] = 0 if s_val == scale else 1

    masks = low_weight_masks(q, t)
    p1_anf = {m: b for m, b in moebius_from_probes(probes, masks).items() if b}
    assert len(queried) == (1 << q) + q * (1 << mu)
    return a1, p1_anf, len(queried)


def recover_partial_hadamard_universal_adaptive(
    q: int, mu: int, t: int, oracle
) -> tuple[int, dict[int, int], int]:
    """Exact universal adaptive learner in q + D_{t, q-mu} + (2^mu - 1) D_{t-1, q-mu} queries."""
    queried: dict[tuple[int, int], int] = {}

    def q_probe(u: int, x: int) -> int:
        assert (u, x) not in queried
        val = oracle(u, x)
        queried[(u, x)] = val
        return val

    if mu == 0:
        v00 = q_probe(0, 0)
        p0 = 0 if v00 > 0 else 1
        a1 = 0
        for i in range(q):
            vi = q_probe(1 << i, 0)
            ai = (0 if vi > 0 else 1) ^ p0
            a1 |= ai << i
        masks0 = low_weight_masks(q, t)
        probes0 = {0: p0}
        for m in masks0:
            if m != 0:
                vm = q_probe(0, m)
                probes0[m] = 0 if vm > 0 else 1
        p1_anf0 = {m: b for m, b in moebius_from_probes(probes0, masks0).items() if b}
        assert len(queried) == q + rm_dim(t, q)
        return a1, p1_anf0, len(queried)

    z_low = low_weight_masks(q - mu, t - 1)
    z_all = low_weight_masks(q - mu, t)
    z_top = [z for z in z_all if z.bit_count() == t]

    # Stage 1: 2^mu * D_{t-1, q-mu} queries on |x_Z| <= t - 1
    for z in z_low:
        xz = z << mu
        for w_s in range(1 << mu):
            q_probe(w_s, xz)

    # Stage 2: q shift ratio queries on x_Z = 0 at a nonzero w_star
    w_star = next(w_s for w_s in range(1 << mu) if queried[(w_s, 0)] != 0)
    ref_val = queried[(w_star, 0)]
    a1 = 0
    for i in range(mu):
        ei = 1 << i
        val = q_probe(w_star ^ ei, ei)
        ratio_bit = 0 if val == ref_val else 1
        ai = ratio_bit ^ ((w_star >> i) & 1) ^ 1
        a1 |= ai << i
    for j in range(mu, q):
        ej = 1 << j
        val = q_probe(w_star | ej, 0)
        aj = 0 if val == ref_val else 1
        a1 |= aj << j

    a1_s = a1 & ((1 << mu) - 1)
    scale = 1 << mu
    p1_low: dict[tuple[int, int], int] = {}
    r_probes: dict[int, int] = {}
    for z in z_low:
        xz = z << mu
        w_slice = [pm1(poppar(w_s & a1_s)) * queried[(w_s, xz)] for w_s in range(1 << mu)]
        for y_s in range(1 << mu):
            s_val = sum(pm1(poppar(w_s & y_s)) * w_slice[w_s] for w_s in range(1 << mu))
            assert abs(s_val) == scale
            p1_low[(y_s, z)] = 0 if s_val == scale else 1
        r_probes[z] = p1_low[(0, z)]

    ptilde_anf: dict[int, dict[int, int]] = {}
    for y_s in range(1, 1 << mu):
        probes_ys = {z: p1_low[(y_s, z)] ^ p1_low[(0, z)] for z in z_low}
        ptilde_anf[y_s] = {m: b for m, b in moebius_from_probes(probes_ys, z_low).items() if b}

    # Stage 3: 1 constructive query per |x_Z| == t to read R(x_Z)
    for z in z_top:
        xz = z << mu
        pt_slice = [0] + [eval_anf_point(ptilde_anf[y_s], z) for y_s in range(1, 1 << mu)]
        w_pick = None
        w_hat = 0
        for w_s in range(1 << mu):
            wh = sum(pm1(pt_slice[y_s] ^ poppar(w_s & y_s)) for y_s in range(1 << mu))
            if wh != 0:
                w_pick = w_s
                w_hat = wh
                break
        assert w_pick is not None
        obs = q_probe(w_pick, xz)
        expected_pos = pm1(poppar(w_pick & a1_s)) * w_hat
        assert abs(obs) == abs(expected_pos)
        r_probes[z] = 0 if obs == expected_pos else 1

    r_anf_z = {m: b for m, b in moebius_from_probes(r_probes, z_all).items() if b}
    q_masks = low_weight_masks(q, t)
    full_probes: dict[int, int] = {}
    for m in q_masks:
        y_s = m & ((1 << mu) - 1)
        z = m >> mu
        rz = eval_anf_point(r_anf_z, z)
        pt = 0 if y_s == 0 else eval_anf_point(ptilde_anf[y_s], z)
        full_probes[m] = rz ^ pt
    p1_anf = {m: b for m, b in moebius_from_probes(full_probes, q_masks).items() if b}
    expected = q + rm_dim(t, q - mu) + ((1 << mu) - 1) * rm_dim(t - 1, q - mu)
    assert len(queried) == expected
    return a1, p1_anf, len(queried)


def recover_partial_hadamard_universal_nonadaptive(
    q: int, mu: int, t: int, oracle
) -> tuple[int, dict[int, int], int]:
    """Exact universal predetermined learner in 2^mu * (q + D_{t, q-mu}) queries."""
    queried: dict[tuple[int, int], int] = {}

    def q_probe(u: int, x: int) -> int:
        assert (u, x) not in queried
        val = oracle(u, x)
        queried[(u, x)] = val
        return val

    z_all = low_weight_masks(q - mu, t)
    for z in z_all:
        xz = z << mu
        for w_s in range(1 << mu):
            q_probe(w_s, xz)
    for w_s in range(1 << mu):
        for i in range(mu):
            ei = 1 << i
            q_probe(w_s ^ ei, ei)
        for j in range(mu, q):
            ej = 1 << j
            q_probe(w_s | ej, 0)

    w_star = next(w_s for w_s in range(1 << mu) if queried[(w_s, 0)] != 0)
    ref_val = queried[(w_star, 0)]
    a1 = 0
    for i in range(mu):
        ei = 1 << i
        val = queried[(w_star ^ ei, ei)]
        ratio_bit = 0 if val == ref_val else 1
        ai = ratio_bit ^ ((w_star >> i) & 1) ^ 1
        a1 |= ai << i
    for j in range(mu, q):
        ej = 1 << j
        val = queried[(w_star | ej, 0)]
        aj = 0 if val == ref_val else 1
        a1 |= aj << j

    a1_s = a1 & ((1 << mu) - 1)
    scale = 1 << mu
    slice_anfs: dict[int, dict[int, int]] = {}
    for y_s in range(1 << mu):
        z_probes: dict[int, int] = {}
        for z in z_all:
            xz = z << mu
            s_val = sum(
                pm1(poppar(w_s & (y_s ^ a1_s))) * queried[(w_s, xz)]
                for w_s in range(1 << mu)
            )
            assert abs(s_val) == scale
            z_probes[z] = 0 if s_val == scale else 1
        slice_anfs[y_s] = {m: b for m, b in moebius_from_probes(z_probes, z_all).items() if b}

    q_masks = low_weight_masks(q, t)
    full_probes = {
        m: eval_anf_point(slice_anfs[m & ((1 << mu) - 1)], m >> mu)
        for m in q_masks
    }
    p1_anf = {m: b for m, b in moebius_from_probes(full_probes, q_masks).items() if b}
    assert len(queried) == (1 << mu) * (q + rm_dim(t, q - mu))
    return a1, p1_anf, len(queried)


def recover_known_support_clifford_optimal(q: int, k: int, oracle_bit) -> tuple[dict[int, int], int]:
    """Exact adaptive learner for canonical support u_1 = x_1 (codim k) real-Clifford phase."""
    m = q - k
    s = q + m
    deg2 = low_weight_masks(s, 2)
    coeffs = {mask: 0 for mask in deg2}
    queried: set[int] = set()

    def ask(pt: int) -> int:
        assert pt not in queried
        queried.add(pt)
        return oracle_bit(pt)

    for mask in low_weight_masks(q, 2):
        coeffs[mask] = ask(mask) ^ eval_anf_point(coeffs, mask)
    for small in low_weight_masks(m, 2):
        if small == 0:
            continue
        mask = small << q
        coeffs[mask] = ask(mask) ^ eval_anf_point(coeffs, mask)
    for i in range(k):
        for j in range(m):
            mask = (1 << i) | (1 << (q + j))
            coeffs[mask] = ask(mask) ^ eval_anf_point(coeffs, mask)

    rows: list[int] = []
    for i in range(max(0, m - 1)):
        row = 0
        for j in range(m):
            mask = (1 << (k + i)) | (1 << (q + j))
            bit = ask(mask) ^ eval_anf_point(coeffs, mask)
            coeffs[mask] = bit
            row |= bit << j
        rows.append(row)

    if m > 0:
        rr, pivots = gf2_rref(rows, m)
        assert len(rr) == m - 1
        normal = gf2_nullspace_basis(rows, m)[0]
        omitted = (normal & -normal).bit_length() - 1
        final_row = 0
        for j in range(m):
            if j == omitted:
                continue
            mask = (1 << (k + m - 1)) | (1 << (q + j))
            bit = ask(mask) ^ eval_anf_point(coeffs, mask)
            coeffs[mask] = bit
            final_row |= bit << j
        missing = 1 ^ poppar(final_row & normal)
        coeffs[(1 << (k + m - 1)) | (1 << (q + omitted))] = missing
        final_row |= missing << omitted
        rows.append(final_row)
        assert len(gf2_rref(rows, m)[0]) == m

    expected = rm_dim(2, 2 * q - k) - (1 if k < q else 0)
    assert len(queried) == expected
    return coeffs, len(queried)


def minimax_ternary_depth(obs_rows: list[tuple[int, ...]]) -> int:
    """Exact minimax adaptive scalar-query depth over a finite set of oracle rows."""
    num_queries = len(obs_rows[0])
    memo: dict[frozenset[int], int] = {}

    def solve(cands: frozenset[int]) -> int:
        if len(cands) <= 1:
            return 0
        if cands in memo:
            return memo[cands]
        best = 10**9
        for q_idx in range(num_queries):
            buckets: dict[int, list[int]] = {}
            for c in cands:
                v = obs_rows[c][q_idx]
                buckets.setdefault(v, []).append(c)
            if len(buckets) == 1:
                continue
            sub = 1 + max(solve(frozenset(b)) for b in buckets.values())
            if sub < best:
                best = sub
        memo[cands] = best
        return best

    return solve(frozenset(range(len(obs_rows))))


def verify_multi_hadamard_and_known_support() -> None:
    # Exhaustive partial/full Hadamard affine checks for q = 1..3, mu = 0..q
    for q in range(1, 4):
        masks1 = low_weight_masks(q, 1)
        for mu in range(q + 1):
            max_adapt = 0
            for a1 in range(1 << q):
                for bits in range(1 << len(masks1)):
                    p1 = {m: 1 for idx, m in enumerate(masks1) if (bits >> idx) & 1}
                    oracle = lambda u, x, _q=q, _mu=mu, _a1=a1, _p1=p1: partial_hadamard_weyl_oracle(
                        _q, _mu, _a1, _p1, u, x
                    )
                    ra_a, rp_a, q_a = recover_partial_hadamard_affine_adaptive(q, mu, oracle)
                    ra_n, rp_n, q_n = recover_partial_hadamard_affine_nonadaptive(q, mu, oracle)
                    assert ra_a == a1 and rp_a == p1
                    assert ra_n == a1 and rp_n == p1
                    assert q_n == (1 << mu) * (2 * q - mu + 1)
                    max_adapt = max(max_adapt, q_a)
            assert max_adapt == (1 << mu) + 2 * q - mu

    # Exhaustive full-Hadamard nonlinear recovery at q = 2, t = 2 and seeded q = 3, 4, t = 3
    rng = random.Random(2026120304)
    for q, t, trials in [(2, 2, 0), (3, 3, 20), (4, 3, 20)]:
        masks = low_weight_masks(q, t)
        if trials == 0:
            for a1 in range(1 << q):
                for bits in range(1 << len(masks)):
                    p1 = {m: 1 for idx, m in enumerate(masks) if (bits >> idx) & 1}
                    oracle = lambda u, x, _q=q, _a1=a1, _p1=p1: partial_hadamard_weyl_oracle(
                        _q, _q, _a1, _p1, u, x
                    )
                    ra, rp, qc = recover_full_hadamard_general_adaptive(q, t, oracle)
                    assert ra == a1 and rp == p1 and qc == (1 << q) + q
        else:
            for _ in range(trials):
                a1 = rng.randrange(1 << q)
                p1 = {m: 1 for m in masks if rng.randrange(2)}
                oracle = lambda u, x, _q=q, _a1=a1, _p1=p1: partial_hadamard_weyl_oracle(
                    _q, _q, _a1, _p1, u, x
                )
                ra, rp, qc = recover_full_hadamard_general_adaptive(q, t, oracle)
                assert ra == a1 and rp == p1 and qc == (1 << q) + q

    # Predetermined high-degree saturation (2^q + q * 2^mu) at q = 3, mu = 1, 2, 3, t = 2, 3
    for mu in (1, 2, 3):
        t = 3
        masks3 = low_weight_masks(3, t)
        for _ in range(12):
            a1 = rng.randrange(8)
            p1 = {m: 1 for m in masks3 if rng.randrange(2)}
            oracle = lambda u, x, _mu=mu, _a1=a1, _p1=p1: partial_hadamard_weyl_oracle(
                3, _mu, _a1, _p1, u, x
            )
            ra_s, rp_s, qc_s = recover_partial_hadamard_saturation_nonadaptive(3, mu, t, oracle)
            assert ra_s == a1 and rp_s == p1 and qc_s == 8 + 3 * (1 << mu)

    # Universal all-(q, mu, t) adaptive & predetermined learners across intermediate nonlinear degrees:
    # Exhaustive (q=3, mu=2, t=2) (8 * 128 = 1,024 instances) + seeded intermediate regimes
    masks_3_2 = low_weight_masks(3, 2)
    for a1 in range(8):
        for bits in range(1 << len(masks_3_2)):
            p1 = {m: 1 for idx, m in enumerate(masks_3_2) if (bits >> idx) & 1}
            oracle = lambda u, x, _a1=a1, _p1=p1: partial_hadamard_weyl_oracle(3, 2, _a1, _p1, u, x)
            ra_u, rp_u, qa_u = recover_partial_hadamard_universal_adaptive(3, 2, 2, oracle)
            rn_u, rpn_u, qn_u = recover_partial_hadamard_universal_nonadaptive(3, 2, 2, oracle)
            assert ra_u == a1 and rp_u == p1 and qa_u == 11
            assert rn_u == a1 and rpn_u == p1 and qn_u == 20

    interm_summary: list[tuple[int, int, int, int, int]] = []
    for q_i, mu_i, t_i in [(4, 2, 2), (5, 2, 2), (5, 2, 3), (5, 3, 2)]:
        masks_i = low_weight_masks(q_i, t_i)
        exp_a = q_i + rm_dim(t_i, q_i - mu_i) + ((1 << mu_i) - 1) * rm_dim(t_i - 1, q_i - mu_i)
        exp_n = (1 << mu_i) * (q_i + rm_dim(t_i, q_i - mu_i))
        for _ in range(20):
            a1 = rng.randrange(1 << q_i)
            p1 = {m: 1 for m in masks_i if rng.randrange(2)}
            oracle = lambda u, x, _q=q_i, _m=mu_i, _a=a1, _p=p1: partial_hadamard_weyl_oracle(
                _q, _m, _a, _p, u, x
            )
            ra_u, rp_u, qa_u = recover_partial_hadamard_universal_adaptive(q_i, mu_i, t_i, oracle)
            rn_u, rpn_u, qn_u = recover_partial_hadamard_universal_nonadaptive(q_i, mu_i, t_i, oracle)
            assert ra_u == a1 and rp_u == p1 and qa_u == exp_a
            assert rn_u == a1 and rpn_u == p1 and qn_u == exp_n
        interm_summary.append((q_i, mu_i, t_i, exp_a, exp_n))
    assert interm_summary == [(4, 2, 2, 17, 32), (5, 2, 2, 24, 48), (5, 2, 3, 34, 52), (5, 3, 2, 30, 72)]

    # Exact minimax decision-tree optimality on q = 1, 2 (single & full Hadamard)
    for q, mu, t, expected in [(1, 1, 1, 3), (2, 1, 1, 5), (2, 1, 2, 6), (2, 2, 1, 6)]:
        masks = low_weight_masks(q, t)
        all_ux = [(u, x) for u in range(1 << q) for x in range(1 << q)]
        rows = []
        for a1 in range(1 << q):
            for bits in range(1 << len(masks)):
                p1 = {m: 1 for idx, m in enumerate(masks) if (bits >> idx) & 1}
                rows.append(tuple(partial_hadamard_weyl_oracle(q, mu, a1, p1, u, x) for u, x in all_ux))
        assert minimax_ternary_depth(rows) == expected

    # Known-support unrestricted real-Clifford optimal learner: exhaustive q=1,2 + seeded q=3..8
    ks_trials = 0
    for q in range(1, 9):
        for k in range(q + 1):
            m = q - k
            s = q + m
            deg2 = low_weight_masks(s, 2)
            cross_masks = {(1 << (k + i)) | (1 << (q + j)) for i in range(m) for j in range(m)}
            free_m = [mask for mask in deg2 if mask not in cross_masks]
            for _ in range(8):
                # Sample random invertible m x m binary matrix C
                while True:
                    c_rows = [rng.randrange(1 << m) for _ in range(m)]
                    if len(gf2_rref(c_rows, m)[0]) == m:
                        break
                coeffs = {mask: rng.randrange(2) for mask in free_m}
                for i in range(m):
                    for j in range(m):
                        coeffs[(1 << (k + i)) | (1 << (q + j))] = (c_rows[i] >> j) & 1
                rec, qc = recover_known_support_clifford_optimal(
                    q, k, lambda pt, _c=coeffs: eval_anf_point(_c, pt)
                )
                assert rec == coeffs
                assert qc == rm_dim(2, 2 * q - k) - (1 if k < q else 0)
                ks_trials += 1

    print(
        f"[PASS] Multi-Hadamard all-(q,mu,t) optima & known-support real-Clifford learner: "
        f"exhaustive q=1..3, intermediate (4,2,2)->17/32 & (5,2,2)->24/48, minimax trees, and {ks_trials} known-support runs."
    )


# ---------------------------------------------------------------------------
# 5. Two-Boundary Gauge Torsor & Multi-Seam Nonlocal Gauge Counterexample
# ---------------------------------------------------------------------------

def verify_gauge_torsor_and_multiseam_counterexample() -> None:
    # 1) Exhaustive two-boundary gauge size |H_{H_S}| = 2^{q + mu + D_{t, q-mu}} at q = 2, 3, t = 1, 2
    for q, t in [(2, 1), (2, 2), (3, 1)]:
        n = 1 << q
        masks = low_weight_masks(q, t)
        # Build all G_t matrices as tuples of column-permutation + column-sign
        gt_ops: list[tuple[tuple[int, ...], tuple[int, ...]]] = []
        gt_set: set[tuple[tuple[int, ...], tuple[int, ...]]] = set()
        for a in range(n):
            for bits in range(1 << len(masks)):
                anf = {m: 1 for idx, m in enumerate(masks) if (bits >> idx) & 1}
                perm = tuple(x ^ a for x in range(n))
                signs = tuple(pm1(eval_anf_point(anf, x)) for x in range(n))
                gt_ops.append((perm, signs))
                gt_set.add((perm, signs))

        for mu in range(q + 1):
            # Build H_S matrix
            c_mat = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
            for w in range(mu):
                c_mat = matmul_int(hadamard_wire_mat(w, q), c_mat)
            # Check how many U in G_t satisfy C U = U' C for some U' in G_t, i.e., (1/2^mu) C U C in G_t
            hits = 0
            scale = 1 << mu
            for perm, signs in gt_ops:
                u_mat = [[0] * n for _ in range(n)]
                for x in range(n):
                    u_mat[perm[x]][x] = signs[x]
                conj = matmul_int(c_mat, matmul_int(u_mat, c_mat))
                # Check if conj / scale is a monomial +-1 matrix in gt_set
                ok = True
                p_out = [0] * n
                s_out = [0] * n
                for x in range(n):
                    nz = [y for y in range(n) if conj[y][x] != 0]
                    if len(nz) != 1 or abs(conj[nz[0]][x]) != scale:
                        ok = False
                        break
                    p_out[x] = nz[0]
                    s_out[x] = 1 if conj[nz[0]][x] == scale else -1
                if ok and (tuple(p_out), tuple(s_out)) in gt_set:
                    hits += 1
            assert hits == (1 << (q + mu + rm_dim(t, q - mu)))

    # 2) Exhaustive 3-boundary multi-seam check at q = 2, t = 2:
    # W = U_1 H^{(0)} U_2 H^{(0)} U_3 over |G_2| = 64 -> 64^3 = 262,144 triples!
    q = 2
    n = 4
    masks2 = low_weight_masks(q, 2)
    g2_mats: list[list[list[int]]] = []
    for a in range(n):
        for bits in range(1 << len(masks2)):
            anf = {m: 1 for idx, m in enumerate(masks2) if (bits >> idx) & 1}
            g2_mats.append(phase_gate_mat(a, anf, q))
    assert len(g2_mats) == 64
    h0 = hadamard_wire_mat(0, q)

    # Precompute L[i] = U_i H^{(0)} and R[k] = H^{(0)} U_k
    left_mats = [matmul_int(u, h0) for u in g2_mats]
    right_mats = [matmul_int(h0, u) for u in g2_mats]

    fibers: dict[tuple[int, ...], int] = {}
    for i in range(64):
        li = left_mats[i]
        for j in range(64):
            lij = matmul_int(li, g2_mats[j])
            for k in range(64):
                w_mat = matmul_int(lij, right_mats[k])
                key = tuple(v for row in w_mat for v in row)
                fibers[key] = fibers.get(key, 0) + 1

    assert len(fibers) == 128
    assert set(fibers.values()) == {2048}

    # Local seam stabilizer around H^{(0)}: |H_{H^{(0)}}| = 2^{2 + 1 + D_{2, 1}} = 2^5 = 32,
    # and the two-seam local gauge group H_0 x H_0 acts on (U_1, U_2, U_3) with stabilizer
    # {(V, V) : V in H_0 and H^{(0)-1} V H^{(0)} = V}? Wait: compute exact local orbit size of (I, I, I)!
    # Identify indices g in 0..63 where H^{(0)} g2_mats[g] H^{(0)} / 2 == g2_mats[g']:
    mat_to_idx = {tuple(v for row in m for v in row): idx for idx, m in enumerate(g2_mats)}
    mul_table = [[0] * 64 for _ in range(64)]
    inv_table = [0] * 64
    id_idx = mat_to_idx[(1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1)]
    for i in range(64):
        for j in range(64):
            prod = matmul_int(g2_mats[i], g2_mats[j])
            idx = mat_to_idx[tuple(v for row in prod for v in row)]
            mul_table[i][j] = idx
            if idx == id_idx:
                inv_table[i] = j

    seam_pairs: list[tuple[int, int]] = []  # (V, V_tilde) with V H0 = H0 V_tilde
    for v_idx in range(64):
        conj = matmul_int(h0, matmul_int(g2_mats[v_idx], h0))
        scaled = tuple(v // 2 for row in conj for v in row)
        if scaled in mat_to_idx:
            seam_pairs.append((v_idx, mat_to_idx[scaled]))
    assert len(seam_pairs) == 32

    # Local gauge action of (V1, V2) in H_0 x H_0 on (I, I, I):
    # U_1' = V1^{-1}, U_2' = V1_tilde * V2^{-1}, U_3' = V2_tilde
    orbit_triples = set()
    for v1, v1_t in seam_pairs:
        for v2, v2_t in seam_pairs:
            u1_p = inv_table[v1]
            u2_p = mul_table[v1_t][inv_table[v2]]
            u3_p = v2_t
            orbit_triples.add((u1_p, u2_p, u3_p))
    assert len(orbit_triples) == 1024

    cz_idx = mat_to_idx[tuple(v for row in phase_gate_mat(0, {0b11: 1}, 2) for v in row)]
    assert (cz_idx, id_idx, cz_idx) not in orbit_triples
    w_iii = matmul_int(left_mats[id_idx], matmul_int(g2_mats[id_idx], right_mats[id_idx]))
    w_cz = matmul_int(left_mats[cz_idx], matmul_int(g2_mats[id_idx], right_mats[cz_idx]))
    assert w_iii == w_cz

    # 3) Exact quadratic Clifford gauge formula |H_C| = 2^{2q + 1 + comb(q - rank(beta_C), 2)} at q = 3, t = 2
    q3 = 3
    n3 = 8
    masks3_2 = low_weight_masks(q3, 2)
    g2_q3_set: set[tuple[tuple[int, ...], tuple[int, ...]]] = set()
    g2_q3_ops: list[tuple[tuple[int, ...], tuple[int, ...]]] = []
    for a in range(n3):
        for bits in range(1 << len(masks3_2)):
            anf = {m: 1 for idx, m in enumerate(masks3_2) if (bits >> idx) & 1}
            perm = tuple(x ^ a for x in range(n3))
            signs = tuple(pm1(eval_anf_point(anf, x)) for x in range(n3))
            g2_q3_ops.append((perm, signs))
            g2_q3_set.add((perm, signs))

    def cnot_mat(ctrl: int, targ: int, q_loc: int) -> list[list[int]]:
        nn = 1 << q_loc
        out = [[0] * nn for _ in range(nn)]
        for x in range(nn):
            y = x ^ (1 << targ) if ((x >> ctrl) & 1) else x
            out[y][x] = 1
        return out

    # Test 4 diverse real Clifford cores C at q = 3 covering rank(beta_C) in {0, 1, 2, 3}:
    # (c_mat, scale_sq) where C^T C = scale_sq * I_8
    h0_3 = hadamard_wire_mat(0, q3)
    h1_3 = hadamard_wire_mat(1, q3)
    h2_3 = hadamard_wire_mat(2, q3)
    cnot01 = cnot_mat(0, 1, q3)
    cnot12 = cnot_mat(1, 2, q3)
    cz02 = phase_gate_mat(0, {0b101: 1}, q3)
    clifford_cores = [
        (matmul_int(cnot01, cz02), 1, 0),  # rank(beta) = 0 -> comb(3,2)=3 -> 1024
        (matmul_int(cnot01, matmul_int(h0_3, cnot12)), 2, 1),  # rank(beta) = 1 -> comb(2,2)=1 -> 256
        (matmul_int(h1_3, matmul_int(cnot01, h0_3)), 4, 2),  # rank(beta) = 2 -> comb(1,2)=0 -> 128
        (matmul_int(h2_3, matmul_int(h1_3, h0_3)), 8, 3),  # rank(beta) = 3 -> comb(0,2)=0 -> 128
    ]
    for c_mat, scale_sq, expected_rho in clifford_cores:
        c_t = [[c_mat[r_i][c_i] for r_i in range(n3)] for c_i in range(n3)]
        # Compute beta_C columns from C^T Z_w C / scale_sq = +- X_{beta w} Z_{delta w}
        beta_cols: list[int] = []
        for w_wire in range(q3):
            z_mat = phase_gate_mat(0, {1 << w_wire: 1}, q3)
            conj_z = matmul_int(c_t, matmul_int(z_mat, c_mat))
            nz0 = [y for y in range(n3) if conj_z[y][0] != 0]
            assert len(nz0) == 1 and abs(conj_z[nz0[0]][0]) == scale_sq
            beta_cols.append(nz0[0])
        rho = len(gf2_rref(beta_cols, q3)[0])
        assert rho == expected_rho
        # Count U in G_2 with C U C^T / scale_sq in G_2 (note |G_2 cap C^{-1} G_2 C| == |G_2 cap C G_2 C^{-1}|)
        hits_c = 0
        for perm, signs in g2_q3_ops:
            u_mat = [[0] * n3 for _ in range(n3)]
            for x in range(n3):
                u_mat[perm[x]][x] = signs[x]
            conj_u = matmul_int(c_t, matmul_int(u_mat, c_mat))
            ok = True
            p_out = [0] * n3
            s_out = [0] * n3
            for x in range(n3):
                nz = [y for y in range(n3) if conj_u[y][x] != 0]
                if len(nz) != 1 or abs(conj_u[nz[0]][x]) != scale_sq:
                    ok = False
                    break
                p_out[x] = nz[0]
                s_out[x] = 1 if conj_u[nz[0]][x] == scale_sq else -1
            if ok and (tuple(p_out), tuple(s_out)) in g2_q3_set:
                hits_c += 1
        expected_hits = 1 << (2 * q3 + 1 + math.comb(q3 - rho, 2))
        assert hits_c == expected_hits

    print(
        f"[PASS] Two-boundary gauge torsor & multi-seam counterexample: |H_{{H_S}}| verified on q=2..3, "
        f"and q=2,t=2 262,144 triples -> 128 operators, fiber 2,048 vs local orbit 1,024 (2 orbits/fiber)."
    )


# ---------------------------------------------------------------------------
# 6. Cubic CCZ * H^{otimes 3} Counterexample & Quadratizing Branch Evaluator
# ---------------------------------------------------------------------------

def quadratizing_branch_eval(n: int, anf: dict[int, int], branch_vars: list[int]) -> int:
    """Evaluate sum_{p in F_2^n} (-1)^{f(p)} by branching on S so every restricted form is quadratic."""
    s_mask = sum(1 << v for v in branch_vars)
    rem_vars = [v for v in range(n) if v not in branch_vars]
    pos_of = {v: idx for idx, v in enumerate(rem_vars)}
    m = len(rem_vars)
    for mono, bit in anf.items():
        if bit:
            assert (mono & ~s_mask).bit_count() <= 2, "Not a valid quadratizing set"

    total = 0
    k_s = len(branch_vars)
    for assign in range(1 << k_s):
        sub_anf: dict[int, int] = {}
        s_val = 0
        for idx, v in enumerate(branch_vars):
            if (assign >> idx) & 1:
                s_val |= 1 << v
        for mono, bit in anf.items():
            if not bit:
                continue
            s_part = mono & s_mask
            if (s_val & s_part) != s_part:
                continue
            rem_part = mono & ~s_mask
            new_m = 0
            while rem_part:
                lsb = rem_part & -rem_part
                v = lsb.bit_length() - 1
                new_m |= 1 << pos_of[v]
                rem_part ^= lsb
            sub_anf[new_m] = sub_anf.get(new_m, 0) ^ 1
            if sub_anf[new_m] == 0:
                del sub_anf[new_m]
        # Evaluate quadratic subform via check_single_quadratic_form / direct Gauss law
        _, walsh_sub = check_single_quadratic_form(sub_anf, m)
        total += walsh_sub
    return total


def verify_cubic_ccz_and_quadratizing_branch() -> None:
    q = 3
    ccz_mat = phase_gate_mat(0, {0b111: 1}, q)
    h_all = matmul_int(hadamard_wire_mat(2, q), matmul_int(hadamard_wire_mat(1, q), hadamard_wire_mat(0, q)))
    w_ccz = matmul_int(ccz_mat, h_all)
    chart = dense_weyl_chart(w_ccz, q)
    slice_x0 = [chart[u][0] for u in range(1 << q)]
    assert slice_x0 == [6, 2, 2, -2, 2, -2, -2, 2]
    assert sum(v * v for v in slice_x0) == 64  # Parseval column energy 2^{q+h} = 2^6 = 64

    # Check quadratizing branch evaluator on cubic forms for n = 6 (branching on 1 or 2 variables)
    rng = random.Random(2026120306)
    n = 6
    for _ in range(25):
        # Construct cubic ANF whose degree-3 terms all contain p_0 or p_1
        anf = {m: 1 for m in low_weight_masks(n, 2) if rng.randrange(2)}
        for comb in itertools.combinations(range(n), 3):
            if (0 in comb or 1 in comb) and rng.randrange(2):
                m = (1 << comb[0]) | (1 << comb[1]) | (1 << comb[2])
                anf[m] = 1
        exact = sum(pm1(eval_anf_point(anf, p)) for p in range(1 << n))
        branched = quadratizing_branch_eval(n, anf, [0, 1])
        assert branched == exact

    print(
        f"[PASS] Cubic CCZ*H^{{otimes 3}} witness & quadratizing branch: "
        f"K_W(., 0) = {slice_x0} (modulus 6 != 2^k) and 25 n=6 cubic branch checks."
    )


def main() -> None:
    verify_quadratic_gauss_and_radical_offset()
    verify_path_compiler_and_symplectic_descriptor()
    verify_single_hadamard_sharp_optima()
    verify_multi_hadamard_and_known_support()
    verify_gauge_torsor_and_multiseam_counterexample()
    verify_cubic_ccz_and_quadratizing_branch()
    print("ALL MULTI-HADAMARD WEYL-CHART VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
