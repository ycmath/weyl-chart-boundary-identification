"""Exact Weyl chart execution. Python standard library only.

Gate lists are in chronological application order. H means unscaled Z+X.
Polynomials are ANF sets of monomial bitmasks, with 0 the constant monomial.
No path enumeration is used by compile_circuit or QuadraticKernel.sum.
"""
from __future__ import annotations
from dataclasses import dataclass
from itertools import combinations


def parity(x: int) -> int:
    return x.bit_count() & 1


def bits(mask: int):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


def poly_add(a: set[int], b: set[int]) -> set[int]:
    return a ^ b


def poly_mul(a: set[int], b: set[int]) -> set[int]:
    out: set[int] = set()
    for x in a:
        for y in b:
            z = x | y  # Boolean variables satisfy x*x=x.
            if z in out:
                out.remove(z)
            else:
                out.add(z)
    return out


def poly_eval(poly: set[int], x: int) -> int:
    return sum((m & x) == m for m in poly) & 1


def substitute(poly: set[int], forms: list[set[int]]) -> set[int]:
    out: set[int] = set()
    for monomial in poly:
        term = {0}
        for i in bits(monomial):
            term = poly_mul(term, forms[i])
        out ^= term
    return out


def restrict_inputs(poly: set[int], q: int, x: int) -> set[int]:
    """Fix variables 0..q-1 to x and renumber remaining variables down by q."""
    low = (1 << q) - 1
    out: set[int] = set()
    for m in poly:
        a = m & low
        if (x & a) == a:
            term = m >> q
            if term in out:
                out.remove(term)
            else:
                out.add(term)
    return out


def gf2_rank(vectors: list[int]) -> int:
    pivots: dict[int, int] = {}
    for v in vectors:
        while v:
            p = v.bit_length() - 1
            if p not in pivots:
                pivots[p] = v
                break
            v ^= pivots[p]
    return len(pivots)


@dataclass(frozen=True)
class Gate:
    kind: str
    wire: int = 0
    shift: int = 0
    phase: frozenset[int] = frozenset()

    @staticmethod
    def H(wire: int) -> "Gate":
        return Gate("H", wire=wire)

    @staticmethod
    def U(shift: int, phase) -> "Gate":
        return Gate("U", shift=shift, phase=frozenset(phase))

    def as_dict(self):
        return {"kind": self.kind, "wire": self.wire, "shift": self.shift,
                "phase": sorted(self.phase)}


class QuadraticKernel:
    """A symplectic basis of the polar form, reused across linear terms.

    Construction uses O(n^2) operations on n-bit vectors, including quadratic
    evaluations by upper-adjacency row parities. O(n^3) elementary-bit work is
    a safe bound for this kernel (excluding circuit polynomial construction).
    Each sum query then uses O(n) parity operations on n-bit vectors.
    """
    def __init__(self, n: int, quadratic_terms):
        self.n = n
        self.terms = frozenset(quadratic_terms)
        if any(m.bit_count() != 2 or m >= (1 << n) for m in self.terms):
            raise ValueError("quadratic_terms must be degree-two ANF masks")
        rows = [0] * n
        for m in self.terms:
            i, j = list(bits(m))
            rows[i] ^= 1 << j
            rows[j] ^= 1 << i
        self.rows = rows
        self.upper_rows = [row & ~((1 << (i + 1)) - 1)
                           for i, row in enumerate(rows)]
        pending = [(1 << i, rows[i]) for i in range(n)]
        pairs = []
        radical = []
        while pending:
            # All pending vectors are orthogonal to previously removed pairs.
            # Therefore Bv=0 exactly characterizes the pending radical vectors;
            # remove them now, so a nonradical first vector has a partner.
            radical.extend(v for v, bv in pending if not bv)
            pending = [(v, bv) for v, bv in pending if bv]
            if not pending:
                break
            i = 0
            e, be = pending[0]
            j = next(j for j in range(1, len(pending))
                     if parity(be & pending[j][0]))
            f, bf = pending[j]
            pairs.append((e, f))
            remaining = []
            for a, (v, bv) in enumerate(pending):
                if a in (i, j):
                    continue
                ce = parity(bv & f)
                cf = parity(bv & e)
                if ce:
                    v ^= e
                    bv ^= be
                if cf:
                    v ^= f
                    bv ^= bf
                remaining.append((v, bv))
            pending = remaining
        self.pairs = pairs
        self.radical = radical
        self.rank = 2 * len(pairs)
        self.pair_values = [(e, f, self.homogeneous(e), self.homogeneous(f))
                            for e, f in pairs]
        self.radical_values = [(v, self.homogeneous(v)) for v in self.radical]
        assert self.rank + len(self.radical) == n

    def homogeneous(self, x: int) -> int:
        value = 0
        for i in bits(x):
            value ^= parity(self.upper_rows[i] & x)
        return value

    def bilinear(self, x: int, y: int) -> int:
        v = 0
        for i in bits(x):
            v ^= self.rows[i]
        return parity(v & y)

    def sum(self, linear: int = 0, constant: int = 0) -> int:
        """Return Σ_x (-1)^(Q_hom(x)+linear.x+constant), exactly."""
        for v, qv in self.radical_values:
            if qv ^ parity(linear & v):
                return 0
        sign = constant & 1
        for e, f, qe, qf in self.pair_values:
            sign ^= (qe ^ parity(linear & e)) & (qf ^ parity(linear & f))
        return (-1 if sign else 1) * (1 << (self.n - self.rank // 2))

    def sum_poly(self, poly: set[int]) -> int:
        if {m for m in poly if m.bit_count() == 2} != set(self.terms):
            raise ValueError("quadratic kernel does not match polynomial")
        if any(m.bit_count() > 2 for m in poly):
            raise ValueError("non-quadratic input")
        linear = sum(m for m in poly if m.bit_count() == 1)
        return self.sum(linear, int(0 in poly))


@dataclass
class CompiledCircuit:
    q: int
    h: int
    phase: set[int]
    shift: int
    path_wires: list[int]
    kernel: QuadraticKernel | None

    def endpoint_delta(self, p: int) -> int:
        delta = self.shift
        for j in bits(p):
            delta ^= 1 << self.path_wires[j]
        return delta

    def endpoint_map(self, p: int) -> int:
        return self.endpoint_delta(p) ^ self.shift

    def frequency_lift(self, u: int) -> int:
        return sum(((u >> r) & 1) << j for j, r in enumerate(self.path_wires))

    def path_polynomial(self, x: int, u: int = 0) -> set[int]:
        out = restrict_inputs(self.phase, self.q, x)
        for j in bits(self.frequency_lift(u)):
            out ^= {1 << j}
        if parity(u & self.shift):
            out ^= {0}
        return out

    def chart(self, u: int, x: int) -> int:
        if self.kernel is None:
            raise ValueError("Use sum_by_quadratization for higher-degree phases")
        return self.kernel.sum_poly(self.path_polynomial(x, u))

    def chart_by_paths(self, u: int, x: int) -> int:
        poly = self.path_polynomial(x, u)
        return sum(1 - 2 * poly_eval(poly, p) for p in range(1 << self.h))

    def descriptor(self):
        """Eliminate paths once into affine support and quadratic chart sign.

        Descriptor variables are [x_0..x_q-1,u_0..u_q-1]. Its size depends on q,
        not on 2^h. Evaluating this descriptor takes no path-variable work.
        """
        if self.kernel is None:
            raise ValueError("quadratic circuit required")
        low = (1 << self.q) - 1
        sign = {m for m in self.phase if not (m >> self.q)}
        linear_forms = [set() for _ in range(self.h)]
        for m in self.phase:
            pm = m >> self.q
            if pm.bit_count() == 1:
                linear_forms[pm.bit_length() - 1] ^= {m & low}
        for i in bits(self.shift):
            sign ^= {1 << (self.q + i)}

        def contraction(v, qv):
            out = {0} if qv else set()
            for j in bits(v):
                out ^= linear_forms[j]
            for i in bits(self.endpoint_map(v)):
                out ^= {1 << (self.q + i)}
            return out

        support = [contraction(v, qv) for v, qv in self.kernel.radical_values]
        for e, f, qe, qf in self.kernel.pair_values:
            sign ^= poly_mul(contraction(e, qe), contraction(f, qf))
        assert all(m.bit_count() <= 1 for p in support for m in p)
        assert all(m.bit_count() <= 2 for m in sign)
        return ChartDescriptor(self.q, self.h, self.kernel.rank, support, sign)


@dataclass
class ChartDescriptor:
    q: int
    h: int
    rank: int
    support: list[set[int]]
    sign: set[int]

    @property
    def magnitude(self):
        return 1 << (self.h - self.rank // 2)

    def chart(self, u: int, x: int) -> int:
        z = x | (u << self.q)
        if any(poly_eval(equation, z) for equation in self.support):
            return 0
        return (1 - 2 * poly_eval(self.sign, z)) * self.magnitude

    def as_dict(self):
        return {"q": self.q, "h": self.h, "rank": self.rank,
                "magnitude": str(self.magnitude),
                "variable_order": "x bits then u bits",
                "support_equation_anf_masks": [sorted(p) for p in self.support],
                "sign_anf_masks": sorted(self.sign)}


def compile_circuit(q: int, gates: list[Gate]) -> CompiledCircuit:
    """Compile all inputs simultaneously; variables are [x_0..x_q-1,p_0..]."""
    states = [{1 << i} for i in range(q)]
    phase: set[int] = set()
    path_wires = []
    shift = 0
    for g in gates:
        if g.kind == "H":
            if not 0 <= g.wire < q:
                raise ValueError("Hadamard wire out of range")
            p = 1 << (q + len(path_wires))
            # p=0 selects Z; p=1 selects X. Contribution (1+p)*state.
            phase ^= states[g.wire] ^ poly_mul({p}, states[g.wire])
            states[g.wire] ^= {p}
            path_wires.append(g.wire)
        elif g.kind == "U":
            if not 0 <= g.shift < (1 << q):
                raise ValueError("shift out of range")
            if any(m >= (1 << q) for m in g.phase):
                raise ValueError("phase variable out of range")
            phase ^= substitute(set(g.phase), states)
            shift ^= g.shift
            for i in bits(g.shift):
                states[i] ^= {0}
        else:
            raise ValueError("unknown gate")
    h = len(path_wires)
    path_terms = {m >> q for m in phase if not (m & ((1 << q) - 1))
                  and (m >> q).bit_count() == 2}
    kernel = (QuadraticKernel(h, path_terms)
              if all(m.bit_count() <= 2 for m in phase) else None)
    # Structural endpoint assertion has no path enumeration.
    for i, state in enumerate(states):
        expected = {1 << i}
        if (shift >> i) & 1:
            expected ^= {0}
        expected ^= {1 << (q+j) for j, r in enumerate(path_wires) if r == i}
        assert state == expected
    return CompiledCircuit(q, h, phase, shift, path_wires, kernel)


def dense_operator(q: int, gates: list[Gate]) -> list[list[int]]:
    """Independent exact integer matrix propagation, no path compiler."""
    size = 1 << q
    mat = [[int(y == x) for x in range(size)] for y in range(size)]
    for g in gates:
        nxt = [[0] * size for _ in range(size)]
        if g.kind == "H":
            b = 1 << g.wire
            for y in range(size):
                for x in range(size):
                    nxt[y][x] += (1 - 2 * int(bool(y & b))) * mat[y][x]
                    nxt[y ^ b][x] += mat[y][x]
        else:
            for y in range(size):
                s = 1 - 2 * poly_eval(g.phase, y)
                for x in range(size):
                    nxt[y ^ g.shift][x] = s * mat[y][x]
        mat = nxt
    return mat


def dense_chart(mat: list[list[int]]) -> list[list[int]]:
    size = len(mat)
    return [[sum((1 - 2 * parity(u & (y ^ x))) * mat[y][x]
                  for y in range(size)) for x in range(size)] for u in range(size)]


def column_chart_entry(q: int, gates: list[Gate], u: int, x: int) -> int:
    """Independent state-vector reference: O(2^q * gate_count), no 2^h paths."""
    size = 1 << q
    column = [int(y == x) for y in range(size)]
    for g in gates:
        nxt = [0] * size
        if g.kind == "H":
            b = 1 << g.wire
            for y, amplitude in enumerate(column):
                nxt[y] += (1 - 2 * int(bool(y & b))) * amplitude
                nxt[y ^ b] += amplitude
        else:
            for y, amplitude in enumerate(column):
                nxt[y ^ g.shift] = (1 - 2 * poly_eval(g.phase, y)) * amplitude
        column = nxt
    return sum((1 - 2 * parity(u & (y ^ x))) * amplitude
               for y, amplitude in enumerate(column))


def simulate_path(q: int, gates: list[Gate], x: int, p: int):
    """Independent literal branch walker, for small-instance validation only."""
    y, exponent, j = x, 0, 0
    for g in gates:
        if g.kind == "U":
            exponent ^= poly_eval(g.phase, y)
            y ^= g.shift
        else:
            if (p >> j) & 1:
                y ^= 1 << g.wire
            else:
                exponent ^= (y >> g.wire) & 1
            j += 1
    return y, exponent


def reduce_fixed(poly: set[int], fixed: dict[int, int]):
    """Fix arbitrary variables and compact unfixed variables; returns (poly,n)."""
    original_n = max((m.bit_length() for m in poly), default=0)
    # The caller should supply its ambient n when unused variables matter.
    return restrict_arbitrary(poly, original_n, fixed)


def restrict_arbitrary(poly: set[int], n: int, fixed: dict[int, int]):
    remaining = [i for i in range(n) if i not in fixed]
    renumber = {i: j for j, i in enumerate(remaining)}
    out = set()
    for m in poly:
        if any(((m >> i) & 1) and value == 0 for i, value in fixed.items()):
            continue
        term = sum(1 << renumber[i] for i in bits(m) if i not in fixed)
        out ^= {term}
    return out, len(remaining)


def quadratic_branch_set(poly: set[int]):
    """Greedy variable set S such that every monomial loses all but <=2 vars.

    For cubic inputs S is a hitting set. For higher degree merely hitting each
    hyperedge once is insufficient; at most two variables of each monomial
    may remain outside S.
    No claim of minimum cardinality is made.
    """
    selected = set()
    while True:
        bad = [set(bits(m)) - selected for m in poly
               if len(set(bits(m)) - selected) > 2]
        if not bad:
            return sorted(selected)
        counts = {}
        for edge in bad:
            for i in edge:
                counts[i] = counts.get(i, 0) + 1
        selected.add(max(counts, key=lambda i: (counts[i], -i)))


def sum_by_quadratization(poly: set[int], n: int, selected=None):
    """Exact 2^s branch sum, with a quadratic Gauss sum on every branch.

    Cubic hitting-set branch simulation is prior art: Montanaro,
    arXiv:1607.08473, section 4, Proposition 13. This implementation does not
    claim the algorithm as a new result.
    """
    if selected is None:
        selected = quadratic_branch_set(poly)
    if any(len(set(bits(m)) - set(selected)) > 2 for m in poly):
        raise ValueError("selected variables do not quadratize the ANF")
    total = 0
    for values in range(1 << len(selected)):
        fixed = {i: (values >> j) & 1 for j, i in enumerate(selected)}
        reduced, remaining_n = restrict_arbitrary(poly, n, fixed)
        kernel = QuadraticKernel(remaining_n, {m for m in reduced if m.bit_count() == 2})
        total += kernel.sum_poly(reduced)
    return total, len(selected)
