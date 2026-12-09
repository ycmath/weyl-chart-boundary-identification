# Exact CPU verification

Run from the package root:

```bash
python3 code/run_exact.py
```

Python 3.10+ and the standard library suffice. All mathematical comparisons use exact integers or GF(2). Wall-clock timing alone uses floating point. The frozen result is `exact_summary.json`; complete small-circuit inputs and compact descriptors are in `circuit_cases.json`, and `circuit_summary.csv` gives one row per circuit. Larger circuit gate lists and selected observed entries are stored within `exact_summary.json`.

## Scope and provenance

The user's original 120 circuits and random seed were not supplied. This is an independent replication: a new deterministic seed generates 24 circuits at each h=2,3,4,5,6 for q=3, giving 120 circuits and 7,680 full chart entries. It must not be described as a replay of the user's original samples.

Across all 220 quadratic circuits, the run verifies:

- 38,953 chart entries against independent exact dense operator propagation.
- 27,253 of those entries additionally against a literal Z/X branch walker.
- 29,415 individual literal paths, checking both endpoint and sign against the compiler.
- 2,269 columns and 2,269 rows, each with exact support cardinality and squared norm.
- Equal rank k=h-r of the support's x and u coefficient blocks, and injection of the endpoint map on the polar radical.
- Every compact affine-support/quadratic-sign descriptor against every tested chart entry.
- q=0, no Hadamards, H squared, distinct Hadamard wires, and eight repeated Hadamards explicitly.

Abstract quadratic verification covers all 2,198 Boolean polynomials of degree at most two on n=0..4, with both constants included, plus 180 deterministic random cases at n=5..10. This is exhaustive over those small polynomial spaces, not over all circuits.

Higher degree verification covers 96 random degree-at-most-four polynomials, 192 queried entries of 12 random cubic-phase circuits, and all 64 chart entries of a CCZ-after-three-Hadamards witness. The witness at x=u=0 is 6; its x=0 spectrum is [6,2,2,-2,2,-2,-2,2], proving failure of the quadratic power-of-two law for cubic phases. All branch reductions are checked against independent enumeration or dense operators. Cubic hitting-set branching is established prior art (Montanaro, arXiv:1607.08473, section 4, Proposition 13), implemented here with the extension condition that each degree-d monomial loses at least d-2 variables after conditioning.

## Larger path spaces

The following timings are environment-specific observations, not asymptotic claims. For each row, sixteen outputs were independently checked by exact O(gate_count * 2^q) state-vector propagation. This reference is feasible because q=8. The compiler and compact descriptor never enumerate the 2^h path assignments. The compact descriptor timing excludes its one-time construction.

| q | h | polar rank r | k | compile + kernel (s) | descriptor construction (s) | 16 kernel queries (s) | 16 descriptor queries (s) | 16 independent state-vector queries (s) |
|---|---|---|---|---|---|---|---|---|
| 8 | 64 | 62 | 2 | 0.031121 | 0.002474 | 0.018635 | 0.000091 | 0.565036 |
| 8 | 128 | 128 | 0 | 0.197220 | 0.011577 | 0.083518 | 0.000141 | 1.196823 |
| 8 | 256 | 256 | 0 | 2.013529 | 0.028973 | 0.506205 | 0.000151 | 2.390464 |

Total frozen run wall time: 8.858141 seconds. All checks passed.

## Important implementation distinctions

`QuadraticKernel` preprocesses the polar form into symplectic pairs and radical vectors. A radical vector may have a nonzero homogeneous quadratic value; the condition is Q(v)+linear(v)=0, not simply linear(v)=0. The explicit n=3 witness Q=xy+xz+yz has radical vector 111 with Q(111)=1, so its unshifted sum is zero. Adding x yields sum 4. This guards against a frequent incorrect support formula.

`CompiledCircuit.chart` retains the h-dimensional compiler representation. `CompiledCircuit.descriptor().chart` instead uses only an affine support system and a quadratic sign on the 2q observable variables. The descriptor may contain polynomial terms that vanish on support; it is an executable representation, not a canonical quotient representative.

No external repository was written or modified. No physical measurements or quantum sample-complexity claims were tested.
