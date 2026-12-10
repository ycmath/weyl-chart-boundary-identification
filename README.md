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

3. **Single-Hadamard Mixing Dichotomy & Sharp Anchored Optima (`WeylChart.HadamardMixing`, `WeylChart.MultiHadamard`):**  
   Decomposing the unscaled wire-$r$ Hadamard $\tilde{H}^{(r)} = \sqrt{2} H^{(r)} = Z_{e_r} + X_{e_r}$ yields a chart-native 2-point Weyl butterfly $K_{T\tilde{H}^{(r)}}(u, x) = (-1)^{x_r} K_T(u, x) + (-1)^{u_r} K_T(u, x \oplus e_r)$ and a closed-form two-path interference law for $W = U_{a_1, P_1} \tilde{H}^{(r)} U_{a_2, P_2}$ with entries in $\{0, \pm 2\}$. We prove an exact **Impossibility-vs-Recovery Dichotomy**:
   - **Impossibility (Single-Slice Blindness & Non-Abelian Gauge):** Single-$u$ probing (such as $u = 0_q$) suffers destructive-interference zeros on half the domain and fails to distinguish distinct $\mathrm{RM}(1, q)$ gates; moreover, unanchored pairs $(U_1, U_2) \in (\mathbb{F}_2^q \times \mathrm{RM}(t, q))^2$ ($t \ge 1$) carry a **uniform $2^{q + 1 + D_{t, q-1}}$ non-abelian gauge fiber** generated by Pauli $X_r \leftrightarrow Z_r$, Pauli $Z_r \leftrightarrow X_r$, and wire-$r$-free monomials $(c, R)$.
   - **Optimal Anchored Recovery:** The paired frequency doublet $(K_W(u_0, x), K_W(u_0 \oplus e_r, x))$ satisfies $K_0^2 + K_1^2 = 4$, and constructive support-phase decoupling ($b \oplus b D(z) = u_r b$ on $u_r = b \oplus D(z)$) yields the **exact minimax scalar-query complexities** for all $q \ge 1, t \ge 1$ when $U_2$ is known: **$Q_{\mathrm{adapt}}^*(q, t) = q + D_{t, q}$** (adaptive, matched by an affine-product ternary adversary) and **$Q_{\mathrm{nonadapt}}^*(q, t) = 2(q + D_{t, q-1})$** (predetermined, saving $2(D_{t-1, q-1} - 1)$ probes over $2(D_{t, q} + q - 1)$ for $q, t \ge 2$).

4. **Multi-Hadamard Quadratic Path Observability, Partial/Full Hadamard Optima, & Multi-Seam Gauges (`WeylChart.MultiHadamard`):**  
   For chronological mixed circuits of $G_2$ gates and $h$ unscaled Hadamards $\tilde{H}^{(r_j)}$:
   - **Quadratic Gauss-Sum Law, Radical Injectivity, & Symplectic Elimination:** Every Weyl entry satisfies $|K_W(u, x)| \in \{0, 2^{h - r/2}\}$ with nonvanishing criterion $\forall v \in R,\ Q(v) \oplus \langle Lx \oplus \ell_0 \oplus E^\top u, v\rangle_2 = 0$ ($r = \mathrm{rank}(B)$ even, $k = \dim R = h - r$; $Q|_R$ can be nonzero, witnessed at $h = 3$ by $Q(1,1,1) = 1$). Operator orthogonality $W^\top W = W W^\top = 2^h I_{2^q}$ forces **injectivity of the endpoint map $E|_R$** ($\mathrm{rank}(E|_R) = k \le \min(h, q)$), balanced row and column support of size $2^{q - k}$, and **non-enumerative $O(h^3 + q^2 h + g q^2)$ symplectic pair elimination** to an $O(q^2)$-bit descriptor $K_W(u, x) = 2^{h - r/2}(-1)^{S(u,x)}\mathbf{1}_{Mu \oplus Nx = b}$.
   - **Exact Multi-Hadamard & Known-Support Query Regimes:** Across partial and full Hadamard layers $\tilde{H}_S$ ($0 \le |S| = \mu \le q$, $t \ge 1$), the minimax scalar-query complexities are **$Q_{\mathrm{adapt}}^*(q, \mu, t) = q + D_{t, q-\mu} + (2^\mu - 1)D_{t-1, q-\mu}$** (adaptive, matched by a multi-slice Reed–Muller hidden-spike adversary) and **$Q_{\mathrm{nonadapt}}^*(q, \mu, t) = 2^\mu(q + D_{t, q-\mu})$** (predetermined, matched by a $2^\mu$-fiber disjoint-support adversary), specializing to $2^\mu + 2q - \mu$ and $2^\mu(2q - \mu + 1)$ at $t = 1$, to $2^q + q$ and $2^q(q + 1)$ at $\mu = q$, and saturating at $2^q + q$ iff $t \ge q - \mu + 1$ ($1 \le \mu < q$) and $2^q + q 2^\mu$ iff $t \ge \max(1, q - \mu)$; over unrestricted signed real Cliffords on a known support of codimension $k$, adaptive complexity is $D_{2, q}$ ($k = q$) and $D_{2, 2q - k} - 1$ ($0 \le k < q$).
   - **Two-Boundary Clifford Gauges, Nonlocal Multi-Seam $\mathrm{CZ}$ Equivalence, & Cubic Barrier:** Two-boundary fibers are torsors for $\mathcal{H}_C = G_t \cap C^{-1} G_t C$, with $|\mathcal{H}_{\tilde{H}_S}| = 2^{q + \mu + D_{t, q-\mu}}$ and $|\mathcal{H}_C| = 2^{2q + 1 + \binom{q - \mathrm{rank}(\beta_C)}{2}}$ for any real Clifford $C$ at $t = 2$. Across two $\tilde{H}^{(r)}$ seams ($q \ge 2$), $(\mathrm{CZ}_{r, s}, I, \mathrm{CZ}_{r, s})$ equals $(I, I, I)$ yet pushes locally to $\mathrm{CNOT}_{s \to r} \notin G_t$ (splitting each $2{,}048$-triple fiber at $q = 2, t = 2$ into two $1{,}024$-triple local orbits). At degree $3$, $\mathrm{CCZ} \cdot \tilde{H}^{\otimes 3}$ exhibits column $(6, 2, 2, -2, 2, -2, -2, 2)$ and exact entry evaluation becomes $\mathrm{\#P}$-hard.

---

## Subsequent query-batch research (December 5–10, 2026)

The independent research packets in [research/README_KO.md](research/README_KO.md) extend the sparse q=k=4 identification problem. They establish the two-batch optimum **82**, a three-batch upper bound **72** against lower bound **71**, and fixed-opening lower bounds. The latest packets exclude 71 queries for the specified 48-, 50-, and 46-cell openings even when the last batch jointly identifies support and phase. The earlier verified partial policies for 85 of 90 response classes of the 46-cell opening remain valid, but a lower bound on one remaining class prevents a complete 71-query policy for that opening.

A concrete regression also shows that every candidate pair can admit an 11-query final batch while the entire three-candidate observation fiber requires 15. The final verifier therefore requires one common mask and retains an undetermined state when only necessary bounds have passed.

These research proofs and exact CPU certificates have their own [status and scope](research/STATE.md). Their Lean candidates are separate from the 110-theorem kernel summary below. [Original ZIP files and checksums](archives/README_KO.md) preserve the earlier reports and results.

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
│       ├── axcheck.lean                    # #print axioms audit over all 110 theorems
│       ├── axcheck.log                     # Frozen axiom audit log (0 Classical.choice)
│       └── WeylChart/
│           ├── PhasePolyChart.lean         # Isometry, chirp bridge, native execution, EDROH
│           ├── ReedMullerPeeling.lean      # All-q Moebius involution & shift top-degree law
│           ├── BoundaryIdentifiability.lean# All-q/t/m/L peeling, converse gauge, query bound
│           ├── HadamardMixing.lean         # Butterfly, 3 gauge families, doublet recovery
│           └── MultiHadamard.lean          # Quadratic path Gauss/Parseval, sharp optima, multi-seam gauges
├── verification/
│   ├── replay_weyl_chart_native.py         # Isometry, RM(3,4) depth-40 execution, RM distance
│   ├── WEYL_CHART_NATIVE_RESULTS.out
│   ├── replay_deep_boundary_id.py          # Exact recovery up to q=16 (4.29e9 chart entries)
│   ├── DEEP_BOUNDARY_ID_RESULTS.out
│   ├── replay_hadamard_mixing.py           # Butterfly, exhaustive gauge orbits, doublet ID
│   ├── HADAMARD_MIXING_RESULTS.out
│   ├── replay_multi_hadamard.py            # Quadratic path compiler, sharp optima, multi-seam & cubic checks
│   └── MULTI_HADAMARD_RESULTS.out
└── paper/
    ├── paper.md
    ├── paper.tex
    └── paper.pdf
```

---

## Lean 4 Kernel Summary (`v4.35.0`, Core-Only)

All **110 public theorems** across the five Lean modules compile with **zero warnings, zero `sorry`, zero `native_decide`, and zero `Classical.choice`**:

| Axiom Profile | Count | Representative Theorems |
|---|---:|---|
| **Strictly axiom-free** (`does not depend on any axioms`) | **36** | `pm1_xor`, `bxor_comm`, `bdot_xor_left`, `moebius_involution_all_q`, `bdot_unitBV_left_all_q`, `gf2Dot_delta_left`, `symplectic_pair_elim_all_q` |
| **`[propext]` only** | **17** | `weylChart_pauli_basis_and_chirp_bridge_all_q`, `finEq_eq_true_iff`, `incidence_invert_all_m`, `phaseGateMat_orthog_all_q`, `hadamard_support_phase_decoupling_all_q` |
| **`[propext, Quot.sound]`** | **57** | `weylChart_parseval_biorthog_all_q`, `weylChart_word_terminal_all_q`, `edroh_weylChart_defect_transport_all_q`, `library_unique_of_invertible_B_all_q`, `weylChart_execMixedCircuit_eq_pathSum_all_q`, `weylChart_mixedCircuit_col_row_energy_all_q`, `quadratic_gauss_sq_rm2_all_h`, `hadamard_sandwich_sharp_nonadaptive_unique_all_q`, `hadamard_sandwich_sharp_adaptive_unique_all_q`, `affine_product_ternary_lower_bound_all_dim`, `indexed_disjoint_support_nonadaptive_lower_bound_all_dim`, `multislice_rm_spike_ternary_lower_bound_all_dim`, `two_hadamard_cz_nonlocal_gauge_all_q`, `ccz_hadamard3_weylChart_witness` |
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
python -B -X utf8 replay_multi_hadamard.py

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

Won Chul Yang (`wcy0969@gmail.com`), independent researcher (AI-collaborative release). The dual-rail carrier foundations, $T_0$ pointed-zero framework, negation-complexity laws, socle-differential carry, receptor trichotomy, and twisted-tower class $\delta_m(d_m) = xy$ are the author's published programme; the flat Weyl operator chart execution laws, Reed–Muller top-degree shift-peeling identification theorem, single-Hadamard and multi-Hadamard observability, query-complexity, and gauge theorems, core-only Lean 4 library `WeylChart`, exact Python replay suite, and manuscript were developed collaboratively with AI assistance, with the Lean 4 kernel (`v4.35.0`, `[propext, Quot.sound]`) serving as the acceptance gate. Corrections are invited.

## License

- Lean artifacts and scripts: Apache-2.0 (`LICENSE`)
- Text (paper, README): CC BY 4.0 (`LICENSE-text`)

