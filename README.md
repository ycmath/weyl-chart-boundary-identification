# Native Phase-Polynomial Execution, Optimal Deep Boundary Identification, and the Single-Hadamard Mixing Dichotomy on the Flat Weyl Operator Chart

**Won Chul Yang** — public edition v1.0 (2026) *(AI-collaborative release)*

DOI: [10.5281/zenodo.24722581](https://doi.org/10.5281/zenodo.24722581)

Part of the [Dual-Rail Carrier Program](https://github.com/ycmath/dual-rail-carrier-program) — the series hub (map, citation DAG, DOIs, release standards). Companion #16, sequel to [#10 (`10.5281/zenodo.21869871`)](https://doi.org/10.5281/zenodo.21869871) and [#15 (`dual-rail-weyl-clifford-atlas`, DOI: `10.5281/zenodo.24722511`)](https://doi.org/10.5281/zenodo.24722511).  
**Lean Toolchain:** `leanprover/lean4:v4.35.0` (core Lean 4 only — **no mathlib, zero `sorry`, zero `native_decide`, zero `Classical.choice`**)

---

## Overview

Companion #15 (`dual-rail-weyl-clifford-atlas`) solved static holographic storage, $J$-coset erasure recovery, and epistemic dual-rail conflict (`CON`) diagnostics for $2^q \times 2^q$ operators. This repository addresses the **dynamic holographic programming and inverse learning** problem:

> *Can deep compositions of reversible/quantum phase-polynomial operators be executed natively in holographic coordinates without unpacking to $2^q \times 2^q$ matrices, and can an unknown $m$-gate library composed inside arbitrary-depth circuits be recovered exactly from terminal boundary measurements without backpropagation, gradients, or intermediate activation storage?*

We answer both questions affirmatively—and establish the exact obstruction-vs-recovery boundary once Hadamard mixing gates are inserted:

1. **Isometric Flat Weyl Operator Chart & Native Execution (`WeylChart.PhasePolyChart`):**  
   For any $T \in \mathbb{R}^{2^q \times 2^q}$, the unscaled flat Weyl operator chart
   $$K_T(u, x) = (-1)^{\langle u, x\rangle_2} \sum_{y \in \mathbb{F}_2^q} (-1)^{\langle u, y\rangle_2} T_{y, x}$$
   maps every Weyl–Pauli basis operator $X_a Z_b$ to a unit-modulus pure 2D Walsh wave $(-1)^{\langle u, a\rangle_2 \oplus \langle b, x\rangle_2} \in \{\pm 1\}$, bridges to the $r = 1$ MUOFI carrier of `WCAtlas` via multiplication by the address chirp $(-1)^{\langle u, x\rangle_2}$, and executes **arbitrary** (Clifford and non-Clifford) phase-polynomial monomial unitaries $U_{a, P}|x\rangle = (-1)^{P(x)}|x \oplus a\rangle$ natively without matrix unpacking:
   $$K_{T U_{a, P}}(u, x) = (-1)^{P(x) \oplus \langle u, a\rangle_2} K_T(u, x \oplus a).$$
   Under Epistemic Dual-Rail Operator Holography (EDROH), each native step acts by address permutation $x \mapsto x \oplus a$ plus monotone zero-negation rail swap $(w^+, w^-) \mapsto (w^-, w^+)$, preserving epistemic collision defects identically (**zero false `CON`**), whereas naive dense matrix-product certificate propagation creates false `CON` defects (`certProd - |valProd| = 2 > 0` on conflict-free inputs).

2. **Optimal $Q = m(q + D_t)$ Deep Boundary Identification (`WeylChart.ReedMullerPeeling`, `WeylChart.BoundaryIdentifiability`):**  
   Let $\{(a_j, P_j)\}_{j=1}^m \subset \mathbb{F}_2^q \times \mathrm{RM}(t, q)$ be an unknown library of $m$ degree-$t$ phase-polynomial gates ($D_t = D_{t, q}$ where $D_{t, n} := \sum_{\ell=0}^{\min(t, n)} \binom{n}{\ell}$), observed **only** through terminal Weyl probes on $m$ circuit words $w_1, \dots, w_m$ of **arbitrary depth $L$**. Even though intermediate gates act at non-abelian path-translated addresses $x \oplus A_{<r}$, we prove symbolically for all $q, t, m, L$ that:
   - $(q + 1)$ probes at $x = 0_q$ extract every word shift $A_{w_p} \in \mathbb{F}_2^q$;
   - Top-degree weight-$d$ ANF coefficients of $P(x \oplus a)$ equal those of $P(x)$, making the top-degree ANF slice of every word phase $Q_{w_p}(x)$ strictly $\mathbb{F}_2$-linear in the word parity incidence matrix $B_{p, j} \equiv \#\{r : i_{p,r} = j\} \pmod 2$;
   - Whenever $\mathrm{rank}_{\mathbb{F}_2}(B) = m$, **exact top-down Reed–Muller degree peeling** recovers every $a_j$ and every $P_j$ across all $2^q$ inputs using **at most $Q = m(q + D_t)$ binary boundary queries**—independent of depth $L$ and matching our adaptive binary decision-tree lower bound with **constant factor $1$**. Conversely, whenever $\ker_{\mathbb{F}_2}(B) \neq \{0\}$, an explicit constant-phase gauge perturbation leaves all $4^q$ Weyl entries of every probe word invariant.

3. **Single-Hadamard Mixing Extension Dichotomy (`WeylChart.HadamardMixing`):**  
   Decomposing the unscaled wire-$r$ Hadamard $\tilde{H}^{(r)} = \sqrt{2} H^{(r)} = Z_{e_r} + X_{e_r}$ yields an unpacking-free 2-point Weyl butterfly $K_{T\tilde{H}^{(r)}}(u, x) = (-1)^{x_r} K_T(u, x) + (-1)^{u_r} K_T(u, x \oplus e_r)$ and a closed-form two-path interference law for $W = U_{a_1, P_1} \tilde{H}^{(r)} U_{a_2, P_2}$ with entries in $\{0, \pm 2\}$. We prove an exact **Impossibility-vs-Recovery Dichotomy**:
   - **Impossibility (Single-Slice Blindness & Non-Abelian Gauge):** Single-$u$ probing (such as $u = 0_q$) suffers destructive-interference zeros on half the domain and fails to distinguish distinct $\mathrm{RM}(1, q)$ gates; moreover, unanchored pairs $(U_1, U_2) \in (\mathbb{F}_2^q \times \mathrm{RM}(t, q))^2$ ($t \ge 1$) carry a **uniform $(q + 1 + D_{t, q-1})$-bit non-abelian gauge fiber** generated by Pauli $X_r \leftrightarrow Z_r$, Pauli $Z_r \leftrightarrow X_r$, and wire-$r$-free monomials $(c, R)$.
   - **Recovery (Paired-Doublet Complementary Support & Anchored Uniqueness):** The paired frequency doublet $(K_W(u_0, x), K_W(u_0 \oplus e_r, x))$ satisfies $K_0^2 + K_1^2 = 4$, eliminates zero-blindness, and whenever $U_2$ is anchored by pure-phase words, $2(q - 1 + D_t) = O(q + q^t)$ low-weight boundary doublets uniquely recover **all $q$ bits of $a_1$ (including wire $r$) and all $2^q$ values of $P_1$**.

---

## Repository Layout

```text
weyl-chart-boundary-identification/
├── CITATION.cff
├── LICENSE
├── LICENSE-text
├── README.md
├── lean/
│   └── weylchart/
│       ├── lean-toolchain                  # leanprover/lean4:v4.35.0
│       ├── lakefile.toml                   # Core Lean 4 only (zero external deps)
│       ├── lake-manifest.json
│       ├── WeylChart.lean
│       ├── axcheck.lean                    # #print axioms audit over all 82 theorems
│       ├── axcheck.log                     # Frozen axiom audit log (0 Classical.choice)
│       └── WeylChart/
│           ├── PhasePolyChart.lean         # Isometry, chirp bridge, native execution, EDROH
│           ├── ReedMullerPeeling.lean      # All-q Moebius involution & shift top-degree law
│           ├── BoundaryIdentifiability.lean# All-q/t/m/L peeling, converse gauge, query bound
│           └── HadamardMixing.lean         # Butterfly, 3 gauge families, doublet recovery
├── verification/
│   ├── replay_weyl_chart_native.py         # Isometry, RM(3,4) depth-40 execution, RM distance
│   ├── WEYL_CHART_NATIVE_RESULTS.out
│   ├── replay_deep_boundary_id.py          # Exact recovery up to q=16 (4.29e9 chart entries)
│   ├── DEEP_BOUNDARY_ID_RESULTS.out
│   ├── replay_hadamard_mixing.py           # Butterfly, exhaustive gauge orbits, doublet ID
│   └── HADAMARD_MIXING_RESULTS.out
└── paper/
    ├── paper.md
    ├── paper.tex
    └── paper.pdf
```

---

## Lean 4 Kernel Summary (`v4.35.0`, Core-Only)

All **82 public theorems** across the four Lean modules compile with **zero warnings, zero `sorry`, zero `native_decide`, and zero `Classical.choice`**:

| Axiom Profile | Count | Representative Theorems |
|---|---:|---|
| **Strictly axiom-free** (`does not depend on any axioms`) | **35** | `pm1_xor`, `bxor_comm`, `bdot_xor_left`, `moebius_involution_all_q`, `bdot_unitBV_left_all_q`, `gf2Dot_delta_left`, `evalWordShift_eq_incidence_all_q` |
| **`[propext]` only** | **13** | `bxor_eq_zero_iff`, `bweight_eq_zero_iff`, `rm_determined_by_low_weight_probes_all_q`, `wordShift_from_boundary_probes_all_q`, `finEq_eq_true_iff`, `incidence_invert_all_m` |
| **`[propext, Quot.sound]`** | **34** | `weylChart_parseval_biorthog_all_q`, `weylChart_word_terminal_all_q`, `edroh_weylChart_defect_transport_all_q`, `shift_rm_and_top_degree_all_q`, `library_unique_of_invertible_B_all_q`, `gauge_indistinguishable_of_singular_B_all_q`, `binary_tree_query_lower_bound`, `weylChart_hadamard_sandwich_all_q`, `hadamard_sandwich_unique_with_anchor_all_q` |
| **`Classical.choice` / `sorryAx` / `Lean.ofReduceBool`** | **0** | None |

---

## Reproduction Commands

```bash
# 1. Verify the core-only Lean 4.35.0 kernel and axiom profile
cd lean/weylchart
lake build
lake env lean axcheck.lean

# 2. Run the stdlib-only exact Python verification suite (zero .pyc emission)
cd ../../verification
python -B -X utf8 replay_weyl_chart_native.py
python -B -X utf8 replay_deep_boundary_id.py
python -B -X utf8 replay_hadamard_mixing.py

# 3. Compile the manuscript PDF (3 passes for stable cross-references)
cd ../paper
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

---

## Companion Releases

- *From the Twisted Carry Defect to the Weyl–Clifford Operator Atlas: Central-Extension Realization, 𝔽₄ Graeco-Latin Interleaving, and Epistemic Dual-Rail Holography*:
  https://github.com/ycmath/dual-rail-weyl-clifford-atlas (DOI: 10.5281/zenodo.24722511) — direct parent release (#15).
- *The One-Hot Law and the Assembly Dichotomy on Odd Flat Carriers*:
  https://github.com/ycmath/onehot-assembly-dichotomy (DOI: 10.5281/zenodo.22069704) (#14).
- *The Dual-Rail Carry and the Bockstein Obstructions of CSS Codes Are Distinct Siblings: a Scoped No-Go*:
  https://github.com/ycmath/carry-qec-distinct-siblings (DOI: 10.5281/zenodo.21869871) — parent release (#10).
- *The Carrier R-Flip: One Degree-One, 2-Primary Obstruction with Three Faces*:
  https://github.com/ycmath/carrier-r-flip (DOI: 10.5281/zenodo.21870654) (#11).
- *Carry and Associator Decouple by Bidegree: the Socle Differential of the Dual-Rail Carrier*:
  https://github.com/ycmath/carry-bidegree-decoupling (DOI: 10.5281/zenodo.21869439) (#9).
- *No Genuine Degree-Three De Morgan Cohomology of the Dual-Rail Carrier, in Either Characteristic*:
  https://github.com/ycmath/demorgan-degree-three-no-go (DOI: 10.5281/zenodo.21868927) (#8).
- *The Resolved-Face Crown of the Dual-Rail Carrier: Self-Dual Completeness, the Exact Count, and One-Constant Completion*:
  https://github.com/ycmath/dual-rail-crown (DOI: 10.5281/zenodo.21866741) (#6).
- *The Price of NOT on D4* (Paper II):
  https://github.com/ycmath/price-of-not-on-d4 (DOI: 10.5281/zenodo.21800033) (#4).
- *Finite-Energy Epistemic Logic with Conservative Pointed Extension and Negation Geometry* (Paper I):
  https://github.com/ycmath/finite-energy-epistemic-logic (DOI: 10.5281/zenodo.21800031) (#3).
- *The Cohomological Price of NOT*:
  https://github.com/ycmath/cohomological-price-of-not (DOI: 10.5281/zenodo.21774597) (#2).

---

## Authorship & Provenance

Won Chul Yang (`wcy0969@gmail.com`), independent researcher (AI-collaborative release). The dual-rail carrier foundations, $T_0$ pointed-zero framework, negation-complexity laws, socle-differential carry, receptor trichotomy, and twisted-tower class $\delta_m(d_m) = xy$ are the author's published programme; the flat Weyl operator chart execution laws, Reed–Muller top-degree shift-peeling identification theorem, single-Hadamard mixing dichotomy, core-only Lean 4 library `WeylChart`, exact Python replay suite, and manuscript were developed collaboratively with AI assistance, with the Lean 4 kernel (`v4.35.0`, `[propext, Quot.sound]`) serving as the acceptance gate. Corrections are invited.

## License

- Lean artifacts and scripts: Apache-2.0 (`LICENSE`)
- Text (paper, README): CC BY 4.0 (`LICENSE-text`)
