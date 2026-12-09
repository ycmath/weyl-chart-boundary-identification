# Multi-Hadamard core Lean lemmas

`MultiHadamardCore.lean` is a checked, standalone core Lean development.
It imports `Std`, requires no Mathlib and contains no added axioms, unfinished
proofs, or `native_decide` proofs. The complete axiom audit is in `axcheck.log`
and the machine-readable outcome in `verification.json`.

Tested compiler: **Lean 4.36.0**. The source paper is pinned to **4.35.0**;
compatibility with its exact toolchain has **not** been tested. The compiling
executable happened to be available locally; no download or installation was
performed.

Run with an installed Lean:

```sh
python3 verify_lean.py --lean /absolute/path/to/lean
```

Or directly:

```sh
lean MultiHadamardCore.lean
```

The strongest checked result is `quadratic_sum_square`: under the exact
quadratic derivative identity, it rewrites the squared signed sum as the sum
over the zero polar functionals. `walsh_square_autocorrelation`, arbitrary
dimension character orthogonality and radical-obstruction cancellation are
also fully checked. Two-variable quadratic elimination and concrete quadratic
and cubic counterexamples are included.

The full rank/nullity theorem, the circuit-to-polynomial compiler, observation
geometry, factorization gauges and query optimality are **not** asserted to be
kernel-proved here. See `../theory/LEAN_PLAN.md` for the precise boundary and
next declarations. No precompiled `.olean` is required or distributed.
