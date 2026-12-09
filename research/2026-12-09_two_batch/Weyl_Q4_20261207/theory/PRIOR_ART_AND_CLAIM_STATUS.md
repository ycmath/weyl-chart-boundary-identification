# Prior art, contribution boundaries, and proof status

**2026-12-05 update.** This dated baseline note records the 3 December results. See the [updated theorems](../followup/theory/QUERY_UPDATE_KO.md) for the known-support fixed optimum, unknown-support batch results, and the all-degree solution for a prescribed partial Hadamard layer. The [formalization plan](../followup/theory/LEAN_CANDIDATES_KO.md) covers the additional statements.

Prepared 2026-12-03 KST. This is a substantive independent derivation, not
a claim that every result below is a globally new theorem. The source
paper is explicitly cited, known mathematics is attributed, and the
limited literature search does not establish publication priority.

## 1. Results and their appropriate labels

| Result | Appropriate mathematical status | Evidence in this package |
|---|---|---|
| A quadratic Boolean Walsh sum is 0 or ±2^(h−r/2), with the radical-offset criterion | Classical Walsh/Gauss theorem; direct application settles the amplitude question in §6 | Written proof; exhaustive small forms; core Lean squared-sum identity |
| Clifford/stabilizer amplitudes have affine support and quadratic phase | Established stabilizer structure | Dehaene–De Moor Theorem 5; independent derivation here |
| Polynomial-time evaluation of degree≤2 circuits | Established stabilizer simulation; the package implements the paper's coordinates | Exact compiler, reusable symplectic elimination, compact descriptor |
| Actual frequency arguments are ell(x)+im(Eᵀ), and E restricted to the path radical is injective | Specific formulation and consequence for the source's Z/X branch expansion; elementary consequence of Gauss sums plus unitarity | Full all-size proof; every small and large circuit checks the compatibility constraints |
| Exactly 2^(q−h+r) occupied entries in every row/column, support codimension h−r | Explicit chart corollary of existing stabilizer geometry, with a path-rank proof | Written proof; full finite chart comparisons |
| Single-H anchored optimum q+D_t(q) for adaptive scalar queries | Problem-specific exact query theorem derived in this work; not a claim about quantum oracle calls | Matching upper/adversary lower proofs; 3,304 exact reconstruction cases |
| Single-H nonadaptive optimum 2(q+D_t(q−1)) | Problem-specific exact query theorem; refines the source's predetermined-doublet upper bound | Matching upper/lower proofs and nonadaptive reconstruction checks |
| Partial-H affine optimum 2^m+2q−m, and full-H optimum 2^q+q | Problem-specific exact scalar-query theorems derived here | General upper/lower proofs; finite decision-tree minimax computations for q≤2 |
| Nonadaptive partial-affine/full-H counts | Problem-specific fixed-query benchmarks, not interchangeable with adaptive optima | Disjoint-support lower bounds and predetermined protocols |
| Known-support real-Clifford adaptive optimum D₂(2q−k)−1 for k<q, D₂(q) for k=q | Problem-specific exact query theorem for the entire real-Clifford class with prescribed support; no fixed-skeleton assertion | Phase classification, counting lower bound, explicit optimal learner, 1,430 cases |
| Two-factor fiber is a torsor for G_t∩C⁻¹G_tC | Standard group-action principle; applied and calculated for this gate family | General proof; partial-H closed form; quadratic symplectic intersection implementation |
| Partial-H gauge size 2^(q+m+D_t(q−m)) | Extension of the source's single-H stabilizer calculation to a known partial-H layer | General proof for every t≥1; finite enumerations |
| Several seam gauges can miss nonlocal factorization ambiguity | Explicit limitation/counterexample relevant to the multi-H inverse problem | Two-H/CZ witness and exhaustive q=2 triple-factor fibers |
| Cubic polynomial gap is #P-hard | Established complexity fact | Montanaro Proposition 6; direct constraint-multiplier reduction supplied here |
| Cubic hitting-set conditioning followed by quadratic evaluation | Existing algorithm, Montanaro Proposition 13 | Attributed implementation and exact checks, including stronger degree>3 condition |
| Full nonlinear multi-mixer/tied-library optimum | Not solved | The missing assumptions and remaining cases are stated explicitly |

## 2. Why the preliminary rank observation is not by itself a novelty claim

With Q quadratic, the identity

\[
\left(\sum_p(-1)^{Q(p)+\lambda\cdot p}\right)^2
=2^h\sum_{v\in\ker B}(-1)^{Q(v)+\lambda\cdot v}
\]

already yields the observed magnitude. Carlet's author manuscript gives
this statement explicitly in §5.2.1, Proposition 55 and Eq. (5.10).
The primary quantum literature likewise develops binary quadratic
representations of Clifford operations and polynomial simulation.

The research contribution should therefore be framed around the inverse
problem and its observation model: which Walsh frequencies exist, what
the endpoint sum forgets, which factorizations are equivalent, and what
individual signed coefficient queries can or cannot recover. The
single-H optimality refinement is particularly direct: it improves a
specified result of the source paper and supplies an adversary lower
bound specific to its zero/sign observation structure.

## 3. Oracle distinctions that change the answer

1. **Known circuit, requested entry:** compute it by elimination. No
   unknown-boundary inference is involved.
2. **Unknown circuit, exact signed scalar chart entries:** the model of
   this report. Zero responses can hide a support location for
   exponentially many queries even for affine phases.
3. **A whole frequency slice in one query:** a different, strictly
   stronger accounting convention; none of our scalar counts uses it.
4. **Quantum access to C and C†:** Low (2009) proves an O(q) quantum
   query result for Clifford learning. It does not give an O(q) scalar
   entry-query algorithm in model 2.
5. **Physical samples/probabilities:** signs and global operator phase
   are not supplied. The paper explicitly chooses a stronger signed
   chart oracle; deriving it physically needs a separate measurement
   and phase-reference model.

Adaptive and nonadaptive classical queries also differ. For example,
one-wire q=1 affine identification needs three adaptive entries but
four predetermined entries. The source's four-entry doublet count is
not refuted as a nonadaptive optimum by the three-query adaptive
protocol.

## 4. Source record

### Primary source being extended

- Won Chul Yang, *Native Phase-Polynomial Execution, Optimal Deep
  Boundary Identification, and the Single-Hadamard Mixing Dichotomy
  on the Flat Weyl Operator Chart*, source snapshot pinned to commit
  `3a70a2664be0eec55f54f56d4d2da666494e38d0`.
  <https://github.com/ycmath/weyl-chart-boundary-identification/blob/3a70a2664be0eec55f54f56d4d2da666494e38d0/paper/paper.md>

### Prior mathematics and algorithms

- Claude Carlet, *Boolean Functions for Cryptography and Coding
  Theory*, author manuscript, §5.2.1 Proposition 55 and the adjoining
  Dickson-form discussion. Author-hosted source:
  <https://www.math.univ-paris13.fr/~carlet/book-fcts-Bool-vect-crypt-codes.pdf>
- Jeroen Dehaene and Bart De Moor, *The Clifford group, stabilizer
  states, and linear and quadratic operations over GF(2)*, Physical
  Review A 68, 042318 (2003), especially Theorem 5.
  <https://arxiv.org/abs/quant-ph/0304125>
- Niel de Beaudrap, Vincent Danos, Elham Kashefi and Martin Roetteler,
  *Quadratic Form Expansions for Unitaries*, TQC 2008.
  <https://arxiv.org/abs/0801.2461>
- Scott Aaronson and Daniel Gottesman, *Improved Simulation of
  Stabilizer Circuits*, Physical Review A 70, 052328 (2004).
  <https://arxiv.org/abs/quant-ph/0406196>
- Niel de Beaudrap and Steven Herbert, *Fast Stabiliser Simulation
  with Quadratic Form Expansions*, Quantum 6, 803 (2022).
  <https://arxiv.org/abs/2109.08629>
- Richard A. Low, *Learning and Testing Algorithms for the Clifford
  Group*, Physical Review A 80, 052314 (2009). Its coherent-unitary
  oracle differs from the paper's scalar oracle.
  <https://arxiv.org/abs/0907.2833>
- Ashley Montanaro, *Quantum circuits and low-degree polynomials
  over F₂*, arXiv:1607.08473 (2016), Propositions 6 and 13.
  <https://arxiv.org/html/1607.08473v1>

Searches also explicitly checked combinations of “Clifford”, “matrix
entry”, “oracle”, “known support”, and Boolean Fourier-coefficient
learning. No matching exact scalar-query theorems were identified in
that limited search. This negative search result is not a proof of
novelty. All derived results are presented with complete proofs so
their value does not depend on that priority claim.

## 5. Verification boundaries

- The user's original 120 random circuits and seed were not supplied.
  The package creates **120 new deterministic-seed circuits** at q=3,
  h=2,…,6. It does not claim to have rerun the original dataset.
- Matrix multiplication, path walking, polynomial evaluation and
  symplectic elimination use exact Python integers/F₂ arithmetic.
  Wall-clock times alone use floating-point timers.
- The finite tests do not prove arbitrary-dimension theorems. The
  written arguments are the all-size proofs.
- The Lean file has 29 checked algebraic declarations. The complete
  compiler-to-observation theorem, gauge classification and decision
  tree lower bounds are not yet formalized. Lean 4.36.0 was actually
  used; the source repository's 4.35.0 toolchain was not tested.
- No remote branch, commit, pull request, issue, or repository file
  was created or modified.
