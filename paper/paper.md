# Native Phase-Polynomial Execution, Optimal Deep Boundary Identification, and the Single-Hadamard Mixing Dichotomy on the Flat Weyl Operator Chart

**Won Chul Yang** (independent researcher) — wcy0969@gmail.com

**Public edition v1.0 (2026).** *(AI-collaborative release in the Dual-Rail Carrier Program.)*

---

## Abstract

Companion paper #15 (`dual-rail-weyl-clifford-atlas`) [10] constructed a lossless, lesion-tolerant, epistemically self-diagnosing static holographic atlas for linear operators in $\mathbb{R}^{2^q \times 2^q}$. Here we pass from static operator storage to **unpacking-free holographic execution and non-backpropagative deep circuit identification**. First, we show that the unscaled flat Weyl operator chart $K_T(u, x) = (-1)^{\langle u, x\rangle_2} \sum_{y \in \mathbb{F}_2^q} (-1)^{\langle u, y\rangle_2} T_{y, x}$ defines a scaled Frobenius isometry mapping every Weyl–Pauli generator $X_a Z_b$ to the unit-modulus pure 2D Walsh wave $(-1)^{\langle u, a\rangle_2 \oplus \langle b, x\rangle_2} \in \{\pm 1\}$, bridges to the $r = 1$ MUOFI carrier of #15 by the single address chirp $(-1)^{\langle u, x\rangle_2}$, and executes arbitrary (Clifford and non-Clifford) phase-polynomial monomial gates $U_{a, P}|x\rangle = (-1)^{P(x)}|x \oplus a\rangle$ natively via $K_{T U_{a, P}}(u, x) = (-1)^{P(x) \oplus \langle u, a\rangle_2} K_T(u, x \oplus a)$ while preserving Epistemic Dual-Rail Operator Holography (EDROH) collision defects without false `CON` artifacts. Second, for an unknown library of $m$ degree-$t$ Reed–Muller phase-polynomial gates $\{(a_j, P_j)\}_{j=1}^m \subset \mathbb{F}_2^q \times \mathrm{RM}(t, q)$ composed inside $m$ words of **arbitrary depth $L$**, we prove that top-degree weight-$d$ Boolean algebraic normal form (ANF) coefficients are invariant under input translation $x \mapsto x \oplus a$, rendering top-degree word phase slices strictly $\mathbb{F}_2$-linear in the word parity incidence matrix $B \in \mathbb{F}_2^{m \times m}$ despite non-abelian intermediate path shifts. Top-down Reed–Muller degree peeling recovers all $m$ gates across all $2^q$ inputs using **exactly $Q = m(q + D_t)$ terminal binary boundary queries** ($D_t = D_{t, q} = \sum_{\ell=0}^{\min(t, q)} \binom{q}{\ell}$), independent of depth $L$ and matching our adaptive binary decision-tree lower bound with constant factor $1$; conversely, $\ker_{\mathbb{F}_2}(B) \neq \{0\}$ induces an explicit constant-phase gauge ambiguity across all $4^q$ entries. Third, we solve the **Single-Hadamard Mixing Extension Problem**: decomposing the unscaled wire-$r$ Hadamard $\tilde{H}^{(r)} = Z_{e_r} + X_{e_r}$ yields a 2-point Weyl butterfly and an exact dichotomy for $W = U_1 \tilde{H}^{(r)} U_2$ between single-slice zero-blindness plus a uniform $(q + 1 + D_{t, q-1})$-bit non-abelian gauge fiber ($t \ge 1$), and zero-blindness-free $O(q + D_t)$ paired-doublet recovery when anchored by pure-phase words. All 82 theorems are proved in full in the text and machine-checked in core Lean 4 (`v4.35.0`) with zero external dependencies, zero `sorry`, zero `native_decide`, and zero `Classical.choice`.

---

## 1. Introduction

Conventional neural and quantum-inspired operator learning updates internal parameters inside deep compositions $U_w = U_{i_L} \cdots U_{i_1}$ through iterative gradient backpropagation [15], storing $O(L)$ intermediate state activations or enduring barren-plateau variance decay across depth $L$. Classical holographic reduced representations (HRR) and vector symbolic architectures [13, 14] compress bindings into fixed-width vectors at the cost of $O(1/\sqrt{D})$ cross-talk noise, whereas stabilizer/Weyl phase-space formalisms [12, 16] and CNOT+phase synthesis methods [11] study circuit simulation and synthesis rather than information-theoretically optimal inverse identification of deep non-abelian gate libraries from sparse boundary probes.

Within the Dual-Rail Carrier Program [1–10], companion #15 (`dual-rail-weyl-clifford-atlas`) [10] proved that the non-abelian connecting cocycle $c_{\mathrm{WC}} = y \smile x \sim xy \in H^2(V_4; \mathbb{F}_2)$ [7] induces $4^q$ mutually unbiased Weyl–Clifford operator frames on $\mathbb{R}^{2^q \times 2^q}$ together with $T_0$-safe dual-rail epistemic conflict (`CON`) diagnostics over $\mathbb{R}^2 = \mathrm{Fix}(P) \oplus \mathrm{Flip}(P)$ [2, 3, 8]. That work deliberately left open two dynamic questions:

1. **Native Deep Execution & Inverse Identification:** Can non-commuting Clifford and non-Clifford phase-polynomial gates be executed directly in flat holographic coordinates without unpacking to $2^q \times 2^q$ matrices, and can an unknown $m$-gate library composed inside words of arbitrary depth $L$ be recovered **exactly in finite time** from boundary queries alone?
2. **Hadamard Mixing Boundary:** What happens to native chart execution, single-slice boundary observability, and parameter identifiability the moment single-qubit Hadamard gates $H^{(r)}$ are inserted between phase-polynomial blocks?

### Contributions and Formal Verification Profile

Every theorem in §§2–4 is proved completely below and formalized symbolically (universally quantified over register width $q$, Reed–Muller degree $t$, library size $m$, and circuit depth $L$) in core Lean 4 (`leanprover/lean4:v4.35.0`) inside `lean/weylchart/`:

- **§2 (`WeylChart.PhasePolyChart`):** Isometric flat Weyl operator chart $K_T$, exact address-chirp bridge to #15 [10], unpacking-free native right action for arbitrary Boolean phases $P : \mathbb{F}_2^q \to \mathbb{F}_2$ (including non-Clifford $t \ge 3$ gates such as CCZ/Toffoli phases), arbitrary-depth terminal word formula, and EDROH dual-rail defect invariance without false `CON` collisions (Theorems 2.1–2.3).
- **§3 (`WeylChart.ReedMullerPeeling`, `WeylChart.BoundaryIdentifiability`):** Recursive all-$q$ Boolean Möbius involution, low-weight determination of $\mathrm{RM}(t, q)$ [17], Shift Top-Degree ANF Invariance, Top-Degree Word Parity Linearity, the **Optimal $Q = m(q + D_t)$ Deep Boundary Identification Theorem**, converse singular-$B$ gauge indistinguishability, the $M$-bit adaptive binary decision-tree query lower bound, and minimum Weyl-chart operator separation (Theorems 3.1–3.3 and Proposition 3.4).
- **§4 (`WeylChart.HadamardMixing`):** Exact 2-point right Hadamard butterfly on the Weyl chart, closed-form two-path $\{0, \pm 2\}$ sandwich interference law, single-slice zero-blindness, the free $(q + 1 + D_{t, q-1})$-bit non-abelian gauge equivalence group, and $O(q + D_t)$ paired-doublet complementary recovery under anchor access (Theorems 4.1–4.3).

Across all **82 public Lean theorems**, **35** are strictly axiom-free, **13** depend only on `[propext]`, **34** depend only on `[propext, Quot.sound]`, and **0** invoke `Classical.choice`, `sorryAx`, or `Lean.ofReduceBool`.

---

## 2. The Flat Weyl Operator Chart and Unpacking-Free Native Execution

Let $N = 2^q$ and identify computational basis indices with $\mathbb{F}_2^q$ (`BV q`), equipped with bitwise XOR $x \oplus y$ (`bxor`), standard $\mathbb{F}_2$ dot product $\langle u, x\rangle_2 = \bigoplus_{r=0}^{q-1} u_r x_r$ (`bdot`), and character sign $\mathrm{pm1}(b) = (-1)^b \in \{\pm 1\}$. Note the standard character sum $\sum_{v \in \mathbb{F}_2^q} (-1)^{\langle v, w\rangle_2} = 2^q \delta_{w, 0_q}$ (`charSum_eq_all_q`), proved by induction on $q$ via $(1 + (-1)^{w_0}) \sum_{v'} (-1)^{\langle v', w'\rangle_2}$. For an integer operator $T \in \mathbb{Z}^{N \times N}$ with entries $T_{y, x}$, define the **unscaled flat Weyl operator chart** (`weylChart`):
$$K_T(u, x) := (-1)^{\langle u, x\rangle_2} \sum_{y \in \mathbb{F}_2^q} (-1)^{\langle u, y\rangle_2} T_{y, x}, \qquad (u, x) \in \mathbb{F}_2^q \times \mathbb{F}_2^q.$$
Setting $E(T) := \frac{1}{N} K_T$ gives the normalized isometric chart satisfying $\|E(T)\|_F = \|T\|_F$ and exact inverse $T_{y, x} = \frac{1}{N} \sum_{u \in \mathbb{F}_2^q} (-1)^{\langle u, y \oplus x\rangle_2} K_T(u, x)$.

**Theorem 2.1 (Isometric Flat Weyl Chart & Chirp Bridge — `weylChart_id_all_q`, `weylChart_pauli_basis_and_chirp_bridge_all_q`, `weylChart_parseval_biorthog_all_q`).**  
*For every $q \ge 0$ and all $a, b, a_1, b_1, a_2, b_2, u, x \in \mathbb{F}_2^q$, let $(X_a Z_b)_{y, x} = \mathbf{1}_{y = x \oplus a} (-1)^{\langle b, x\rangle_2}$ (`pauliMat`). Then:*
1. *$K_{I_N}(u, x) = 1$ identically across $(\mathbb{F}_2^q)^2$.*
2. *$K_{X_a Z_b}(u, x) = (-1)^{\langle u, a\rangle_2 \oplus \langle b, x\rangle_2} \in \{\pm 1\}$ is a unit-modulus pure 2D Walsh character, and multiplying by the single address chirp $(-1)^{\langle u, x\rangle_2}$ yields*
   $$(-1)^{\langle u, x\rangle_2} K_{X_a Z_b}(u, x) = (-1)^{\langle u, x \oplus a\rangle_2 \oplus \langle x, b\rangle_2},$$
   *recovering the exact $r = 1$ mutually unbiased operator-frame (`wcEntry`) carrier of companion #15 [10].*
3. *Exact Frobenius/Parseval biorthogonality holds:*
   $$\sum_{u \in \mathbb{F}_2^q} \sum_{x \in \mathbb{F}_2^q} K_{X_{a_1} Z_{b_1}}(u, x) K_{X_{a_2} Z_{b_2}}(u, x) = \begin{cases} 4^q & \text{if } a_1 = a_2 \text{ and } b_1 = b_2, \\ 0 & \text{otherwise.} \end{cases}$$

*Proof.* (1) For $T = I_N$, $T_{y, x} = \mathbf{1}_{y = x}$, so $\sum_{y \in \mathbb{F}_2^q} (-1)^{\langle u, y\rangle_2} \mathbf{1}_{y = x} = (-1)^{\langle u, x\rangle_2}$ and $K_{I_N}(u, x) = (-1)^{\langle u, x\rangle_2 \oplus \langle u, x\rangle_2} = (-1)^0 = 1$.  
(2) For $T = X_a Z_b$, only the single index $y = x \oplus a$ contributes to the sum over $y$, yielding
$$K_{X_a Z_b}(u, x) = (-1)^{\langle u, x\rangle_2} (-1)^{\langle u, x \oplus a\rangle_2} (-1)^{\langle b, x\rangle_2} = (-1)^{\langle u, x \oplus (x \oplus a)\rangle_2 \oplus \langle b, x\rangle_2} = (-1)^{\langle u, a\rangle_2 \oplus \langle b, x\rangle_2}.$$
Multiplying by $(-1)^{\langle u, x\rangle_2}$ adds $\langle u, x\rangle_2$ to the exponent; since $\langle u, x\rangle_2 \oplus \langle u, a\rangle_2 = \langle u, x \oplus a\rangle_2$ and $\langle b, x\rangle_2 = \langle x, b\rangle_2$, this equals $(-1)^{\langle u, x \oplus a\rangle_2 \oplus \langle x, b\rangle_2}$.  
(3) By (2), $K_{X_{a_1} Z_{b_1}}(u, x) K_{X_{a_2} Z_{b_2}}(u, x) = (-1)^{\langle u, a_1 \oplus a_2\rangle_2} (-1)^{\langle x, b_1 \oplus b_2\rangle_2}$. Summing independently over $u \in \mathbb{F}_2^q$ and $x \in \mathbb{F}_2^q$ via character orthogonality gives $(2^q \delta_{a_1, a_2})(2^q \delta_{b_1, b_2}) = 4^q \delta_{a_1, a_2} \delta_{b_1, b_2}$. ∎

Now consider any **phase-polynomial monomial unitary** $U_{a, P}$ (`phaseGateMat`), defined for $a \in \mathbb{F}_2^q$ and an arbitrary Boolean phase function $P : \mathbb{F}_2^q \to \mathbb{F}_2$ by
$$(U_{a, P})_{z, x} = \mathbf{1}_{z = x \oplus a} (-1)^{P(x)}, \qquad U_{a, P}|x\rangle = (-1)^{P(x)} |x \oplus a\rangle.$$
When $\deg(P) \le 1$, $U_{a, P}$ spans the Pauli/permutation group; when $\deg(P) \le 2$, $U_{a, P}$ spans the CNOT/CZ/phase Clifford monomial subgroup [11, 12]; when $\deg(P) \ge 3$ (e.g., CCZ with $P(x) = x_0 x_1 x_2$), $U_{a, P}$ is **non-Clifford** and universal when combined with Hadamard gates.

**Theorem 2.2 (Unpacking-Free Native Right Composition & Arbitrary-Depth Word Law — `weylChart_phaseGate_right_all_q`, `weylChart_word_terminal_all_q`).**  
*For every $q \ge 0$, every integer operator $T : \mathbb{F}_2^q \times \mathbb{F}_2^q \to \mathbb{Z}$, every shift $a \in \mathbb{F}_2^q$, and every Boolean function $P : \mathbb{F}_2^q \to \mathbb{F}_2$:*
$$K_{T U_{a, P}}(u, x) = (-1)^{P(x) \oplus \langle u, a\rangle_2} K_T(u, x \oplus a).$$
*Consequently, for any gate word $w = [g_1, \dots, g_L]$ of arbitrary depth $L \ge 0$ with $g_r = (a^{(r)}, P^{(r)})$ acting sequentially on $|x\rangle$ ($U_w = U_{g_L} \cdots U_{g_1}$, formalized via `execWordMat`), define the accumulated shift $A_w := \bigoplus_{r=1}^L a^{(r)}$ (`evalWordShift`) and path-translated word phase $Q_w(x) := \bigoplus_{r=1}^L P^{(r)}(x \oplus A_{<r})$ where $A_{<r} = \bigoplus_{\ell=1}^{r-1} a^{(\ell)}$ (`evalWordPhase`). Then for all $(u, x) \in (\mathbb{F}_2^q)^2$:*
$$K_{U_w}(u, x) = (-1)^{Q_w(x) \oplus \langle u, A_w\rangle_2}.$$

*Proof.* For each $(y, x) \in (\mathbb{F}_2^q)^2$, matrix multiplication gives $(T U_{a, P})_{y, x} = \sum_{z \in \mathbb{F}_2^q} T_{y, z} \mathbf{1}_{z = x \oplus a} (-1)^{P(x)} = (-1)^{P(x)} T_{y, x \oplus a}$. Substituting into $K_{T U_{a, P}}(u, x)$ and factoring out $(-1)^{P(x)}$ yields
$$K_{T U_{a, P}}(u, x) = (-1)^{\langle u, x\rangle_2 \oplus P(x)} \sum_{y \in \mathbb{F}_2^q} (-1)^{\langle u, y\rangle_2} T_{y, x \oplus a} = (-1)^{P(x) \oplus \langle u, a\rangle_2} K_T(u, x \oplus a),$$
since $\langle u, x\rangle_2 = \langle u, a\rangle_2 \oplus \langle u, x \oplus a\rangle_2$. For the arbitrary-depth word formula, we induct on the list $w$: when $w = []$, $U_{[]} = I_N$, $A_{[]} = 0_q$, $Q_{[]}(x) = 0$, and $K_{I_N}(u, x) = 1 = (-1)^0$ by Theorem 2.1(1). For $w = g_1 :: w'$ with $g_1 = (a^{(1)}, P^{(1)})$, sequential execution satisfies $U_{g_1 :: w'} = U_{w'} U_{a^{(1)}, P^{(1)}}$, $A_{g_1 :: w'} = a^{(1)} \oplus A_{w'}$, and $Q_{g_1 :: w'}(x) = P^{(1)}(x) \oplus Q_{w'}(x \oplus a^{(1)})$. Applying the first identity with $T = U_{w'}$ and invoking the induction hypothesis at $(u, x \oplus a^{(1)})$ gives
$$K_{U_{g_1 :: w'}}(u, x) = (-1)^{P^{(1)}(x) \oplus \langle u, a^{(1)}\rangle_2} (-1)^{Q_{w'}(x \oplus a^{(1)}) \oplus \langle u, A_{w'}\rangle_2} = (-1)^{Q_{g_1 :: w'}(x) \oplus \langle u, A_{g_1 :: w'}\rangle_2}. \quad \blacksquare$$

Crucially, native execution in Theorem 2.2 also solves the **epistemic defect transport** problem for superposed holographic memories [2, 3, 4, 8, 9, 10]. Recall from #15 [10] that an EDROH dual-rail cell $w = (w^+, w^-) = (s + p, s - p)$ encodes epistemic support $s \in \mathrm{Fix}(P)$ and signed operator value $p \in \mathrm{Flip}(P)$ [2, 3] with scaled defect $\Delta_2(w) = (w^+ + w^-) - |w^+ - w^-| = 2(s - |p|) \ge 0$. Under dense matrix multiplication $(T U)_{y, x} = \sum_z T_{y, z} U_{z, x}$, naive triangle-inequality certificate propagation $|T||U|$ injects spurious positive defects (`CON` false alarms) whenever multiple nonzero columns interfere. By contrast, on the Weyl chart each gate $U_{a, P}$ acts by a pure address bijection $x \mapsto x \oplus a$ plus conditional monotone rail swap $(w^+, w^-) \mapsto (w^-, w^+)$ (`dualWeylStep`):

**Theorem 2.3 (Exact EDROH Defect Invariance Without False `CON` — `edroh_weylChart_defect_transport_all_q`, `dense_matmul_false_con_witness`).**  
*For every dual-rail Weyl state $W : \mathbb{F}_2^q \times \mathbb{F}_2^q \to \mathbb{Z} \times \mathbb{Z}$, every gate $(a, P)$, and every $(u, x) \in (\mathbb{F}_2^q)^2$, let $W' = \mathrm{dualWeylStep}(W, a, P)$. Then decoded support is strictly transported, decoded polarity transforms by $(-1)^{P(x) \oplus \langle u, a\rangle_2}$, and the epistemic collision defect satisfies*
$$\Delta_2\big(W'(u, x)\big) = \Delta_2\big(W(u, x \oplus a)\big)$$
*with zero arithmetic negations and zero false `CON` creation. Conversely, dense inner-product certificate propagation on $A = (1, 1)$ and $B = (1, -1)^\top$ yields $|1|\cdot|1| + |1|\cdot|-1| - |1\cdot 1 + 1\cdot(-1)| = 2 > 0$ despite conflict-free inputs.*

*Proof.* Write $(w^+, w^-) = W(u, x \oplus a)$ and $\sigma = P(x) \oplus \langle u, a\rangle_2 \in \{0, 1\}$. By definition of `dualWeylStep`, $W'(u, x) = (w^+, w^-)$ if $\sigma = 0$ and $(w^-, w^+)$ if $\sigma = 1$ (a pure coordinate wire permutation with $\mathrm{dec}(P) = 0$ [8]). In either branch, $w'^+ + w'^- = w^+ + w^-$, $w'^+ - w'^- = (-1)^\sigma (w^+ - w^-)$, and $|w'^+ - w'^-| = |w^+ - w^-|$, so $\Delta_2(W'(u, x)) = (w^+ + w^-) - |w^+ - w^-| = \Delta_2(W(u, x \oplus a))$. For $A = (1, 1)$ and $B = (1, -1)^\top$, every scalar input has zero defect ($|a_i| - |a_i| = 0$, $|b_i| - |b_i| = 0$), whereas $|1|\cdot|1| + |1|\cdot|-1| - |1\cdot 1 + 1\cdot(-1)| = 2 - 0 = 2 > 0$. ∎

---

## 3. Optimal $m(q + D_t)$ Deep Boundary Identification via Reed–Muller Peeling

For integers $t, n \ge 0$, write $D_{t, n} := \sum_{\ell=0}^{\min(t, n)} \binom{n}{\ell}$ (using the standard convention $\binom{n}{\ell} = 0$ for $\ell > n$). Suppose an unknown library $\mathcal{L} = \{(a_j, P_j)\}_{j=1}^m$ consists of $m$ gates on $q$ wires whose phase polynomials lie in the $t$-th order binary Reed–Muller space $\mathrm{RM}(t, q)$ [17] of algebraic degree $\le t$, with dimension
$$D_t := D_{t, q} = \sum_{\ell=0}^{\min(t, q)} \binom{q}{\ell}, \qquad M := m(q + D_t) = \log_2 \big|(\mathbb{F}_2^q \times \mathrm{RM}(t, q))^m\big|.$$
An observer cannot inspect individual gates or intermediate circuit layers; instead, for compiled words $w_p = (i_{p, 1}, \dots, i_{p, L_p}) \in \{0, \dots, m-1\}^{L_p}$ of **arbitrary depth $L_p$**, the observer may query binary signs $K_{U_{w_p}}(u, x) \in \{\pm 1\}$ at chosen boundary pairs $(u, x)$.

At first sight, recovering $\{P_j\}$ from deep words looks severely nonlinear: in $Q_{w_p}(x) = \bigoplus_{r=1}^{L_p} P_{i_{p, r}}(x \oplus A_{p, <r})$, each gate polynomial is evaluated at a path-shifted input $x \oplus A_{p, <r}$ that depends on the shifts of all earlier gates in the word, expanding monomials $x^S$ into lower-degree cross-terms $(x \oplus a)^S = \bigoplus_{T \subseteq S} x^T a^{S \setminus T}$. Our key observation is that **the top-degree term $T = S$ has coefficient $a^\emptyset = 1$, independent of the shift $a$**.

### 3.1 Symbolic Boolean Möbius Transform & Shift Top-Degree Invariance

Define the subcube partial order $y \preceq s$ (`bsub`), Hamming weight $|s| \in \{0, \dots, q\}$ (`bweight`), and recursive Boolean Möbius (ANF) transform $\mu(f)(s) = \bigoplus_{y \preceq s} f(y)$ (`moebius`), with $P \in \mathrm{RM}(t, q)$ (`isRM t P`) iff $\mu(P)(s) = 0$ for all $|s| > t$.

**Theorem 3.1 (All-$q$ Boolean Möbius Involution & Low-Weight Uniqueness — `moebius_involution_all_q`, `rm_determined_by_low_weight_probes_all_q`).**  
*For every $q \ge 0$ and every $f : \mathbb{F}_2^q \to \mathbb{F}_2$, $\mu(\mu(f)) = f$ identically. Consequently, for every $t \ge 0$, any two polynomials $P_1, P_2 \in \mathrm{RM}(t, q)$ satisfying $P_1(x) = P_2(x)$ on the $D_t$ low-weight inputs $\{x \in \mathbb{F}_2^q : |x| \le t\}$ satisfy $P_1(x) = P_2(x)$ across all $2^q$ inputs in $\mathbb{F}_2^q$.*

*Proof.* We induct on $q$ for $\mu(\mu(f)) = f$. At $q = 0$, $\mathbb{F}_2^0 = \{()\}$ and $\mu(f)(()) = f(())$. Suppose the claim holds at $q$, and for $f : \mathbb{F}_2^{q+1} \to \mathbb{F}_2$ write $f_b(x') := f(b, x')$ ($b \in \mathbb{F}_2, x' \in \mathbb{F}_2^q$). By recursive definition, $\mu(f)(0, s') = \mu(f_0)(s')$ and $\mu(f)(1, s') = \mu(f_0)(s') \oplus \mu(f_1)(s')$. Applying $\mu$ a second time and using $\mathbb{F}_2$-linearity of $\mu$ together with the induction hypothesis gives $\mu(\mu(f))(0, x') = \mu(\mu(f_0))(x') = f_0(x')$ and
$$\mu(\mu(f))(1, x') = \mu(\mu(f_0))(x') \oplus \big(\mu(\mu(f_0))(x') \oplus \mu(\mu(f_1))(x')\big) = f_0(x') \oplus f_0(x') \oplus f_1(x') = f_1(x').$$
Now let $P_1, P_2 \in \mathrm{RM}(t, q)$ agree on $\{y : |y| \le t\}$. For $|s| \le t$, every submask $y \preceq s$ satisfies $|y| \le |s| \le t$ (`bweight_le_of_bsub`), so $\mu(P_1)(s) = \bigoplus_{y \preceq s} P_1(y) = \bigoplus_{y \preceq s} P_2(y) = \mu(P_2)(s)$; for $|s| > t$, $\mu(P_1)(s) = 0 = \mu(P_2)(s)$ since $P_1, P_2 \in \mathrm{RM}(t, q)$. Thus $\mu(P_1) = \mu(P_2)$, and applying $\mu$ yields $P_1 = \mu(\mu(P_1)) = \mu(\mu(P_2)) = P_2$. ∎

**Theorem 3.2 (Shift Top-Degree Invariance, Degree Drop & Word Parity Linearity — `shift_rm_and_top_degree_all_q`, `directional_derivative_degree_drop_all_q`, `wordPhase_top_degree_linear_all_q`).**  
*For every $q \ge 0$, every degree $d \ge 0$, every $P \in \mathrm{RM}(d, q)$, and every shift $a \in \mathbb{F}_2^q$:*
1. *The translated function $x \mapsto P(x \oplus a)$ belongs to $\mathrm{RM}(d, q)$, and for every top-degree mask $s \in \mathbb{F}_2^q$ with $|s| = d$,*
   $$\mu\big(x \mapsto P(x \oplus a)\big)(s) = \mu(P)(s).$$
2. *For $P \in \mathrm{RM}(d + 1, q)$, the directional derivative $x \mapsto P(x \oplus a) \oplus P(x)$ lies strictly in $\mathrm{RM}(d, q)$.*
3. *For any library $\mathcal{L} : \mathrm{Fin}\; m \to \mathrm{PhaseGate}\; q$ with $P_j \in \mathrm{RM}(d, q)$ and any index word $\mathrm{iw} : \mathrm{List}(\mathrm{Fin}\; m)$ with mod-$2$ gate occurrence vector $\pi(\mathrm{iw})_j \equiv \#\{r : \mathrm{iw}_r = j\} \pmod 2$ (`wordParity`), every weight-$d$ ANF coefficient of the compiled word phase is strictly $\mathbb{F}_2$-linear in $\pi(\mathrm{iw})$:*
   $$\mu(Q_{\mathrm{iw}})(s) = \bigoplus_{j=0}^{m-1} \pi(\mathrm{iw})_j \, \mu(P_j)(s) \qquad (\forall |s| = d).$$

*Proof.* (1) We induct on $q$ universally over $d \ge 0$. At $q = 0$, $a = ()$ so $P(x \oplus a) = P(x)$. For $q + 1$, write $a = (a_0, a')$, $P_b(x') = P(b, x')$, and $\tilde{P}(x) = P(x \oplus a)$ so $\tilde{P}_b(x') = P_{b \oplus a_0}(x' \oplus a')$. From $\mu(P)(0, s') = \mu(P_0)(s')$ and $\mu(P)(1, s') = \mu(P_0 \oplus P_1)(s')$:
- If $d = 0$, $P \in \mathrm{RM}(0, q+1)$ forces $\mu(P_0 \oplus P_1)(s') = 0$ for all $s'$, so $P_0 = P_1 \in \mathrm{RM}(0, q)$ by Theorem 3.1; by induction $P_0(\cdot \oplus a') = P_0$ is constant, hence $\tilde{P} = P$.
- If $d = d' + 1 \ge 1$, then $P_0, P_1 \in \mathrm{RM}(d, q)$ and $D := P_0 \oplus P_1 \in \mathrm{RM}(d', q)$. Since $P_{a_0} \oplus P_{1 \oplus a_0} = D$ for both $a_0 \in \{0, 1\}$, we have $\mu(\tilde{P})(1, s') = \mu(D(\cdot \oplus a'))(s')$, which by the induction hypothesis on $D \in \mathrm{RM}(d', q)$ vanishes for $|(1, s')| = 1 + |s'| > d$ ($|s'| > d'$) and equals $\mu(D)(s') = \mu(P)(1, s')$ when $1 + |s'| = d$ ($|s'| = d'$). On the $0$-slice, $\mu(\tilde{P})(0, s') = \mu(P_{a_0}(\cdot \oplus a'))(s')$ vanishes for $|s'| > d$ by induction on $P_{a_0} \in \mathrm{RM}(d, q)$, and at $|(0, s')| = |s'| = d$ equals $\mu(P_{a_0})(s')$; if $a_0 = 0$ this is $\mu(P_0)(s') = \mu(P)(0, s')$, while if $a_0 = 1$, $|s'| = d > d'$ implies $\mu(P_0 \oplus P_1)(s') = 0$, so $\mu(P_1)(s') = \mu(P_0)(s') = \mu(P)(0, s')$.

(2) For $P \in \mathrm{RM}(d+1, q)$, $\Delta_a P(x) := P(x \oplus a) \oplus P(x) \in \mathrm{RM}(d+1, q)$ by (1) and $\mathbb{F}_2$-linearity of $\mu$. At every $|s| = d + 1$, (1) gives $\mu(\Delta_a P)(s) = \mu(P)(s) \oplus \mu(P)(s) = 0$, so $\mu(\Delta_a P)(s) = 0$ for all $|s| > d$.  
(3) Induct on $\mathrm{iw}$: for `[]`, $Q_{[]} \equiv 0$ and $\pi([])_j = 0$. For $j_0 :: \mathrm{iw}'$, $Q_{j_0 :: \mathrm{iw}'}(x) = P_{j_0}(x) \oplus Q_{\mathrm{iw}'}(x \oplus a_{j_0})$ with $Q_{\mathrm{iw}'} \in \mathrm{RM}(d, q)$ by (1). For $|s| = d$, $\mathbb{F}_2$-linearity of $\mu$, (1), and the induction hypothesis give
$$\mu(Q_{j_0 :: \mathrm{iw}'})(s) = \mu(P_{j_0})(s) \oplus \mu(Q_{\mathrm{iw}'})(s) = \mu(P_{j_0})(s) \oplus \bigoplus_{j=0}^{m-1} \pi(\mathrm{iw}')_j \mu(P_j)(s) = \bigoplus_{j=0}^{m-1} \pi(j_0 :: \mathrm{iw}')_j \mu(P_j)(s). \quad \blacksquare$$

### 3.2 Exact Two-Stage Peeling Algorithm, Converse Necessity, and Query Optimality

Given $k$ probe words $w_0, \dots, w_{k-1}$ with parity incidence matrix $B_{p, j} := \pi(w_p)_j \in \mathbb{F}_2^{k \times m}$ admitting an $\mathbb{F}_2$ left-inverse $B^-$ ($B^- B = I_m$, i.e., $\mathrm{rank}_{\mathbb{F}_2}(B) = m$; when $k = m$, $B^- = B^{-1}$):

- **Stage 1 (Shift Recovery from $m \cdot q$ differential probes + shared origin probe):** For each word $w_p$, query $K_{U_{w_p}}(0_q, 0_q) = (-1)^{Q_{w_p}(0_q)}$ and $K_{U_{w_p}}(e_r, 0_q) = (-1)^{Q_{w_p}(0_q) \oplus (A_{w_p})_r}$ for $r = 0, \dots, q-1$. Their product isolates $(A_{w_p})_r$, and $a_j = \bigoplus_p B^-_{j, p} A_{w_p}$ recovers all $m$ gate shifts exactly.
- **Stage 2 (Top-Down RM Peeling from $m(D_t - 1)$ remaining low-weight probes):** Query $K_{U_{w_p}}(0_q, x) = (-1)^{Q_{w_p}(x)}$ on $0 < |x| \le t$ (reusing $x = 0_q$ from Stage 1). Apply the subcube Möbius transform to obtain $\mu(Q_{w_p})(s)$ for all $|s| \le t$. Peel from $d = t$ down to $d = 0$: at degree $d$, all gate ANF coefficients of weight $> d$ and all gate shifts $\{a_j\}$ are **already known**, so their exact path-shifted contributions to weight-$d$ coefficients along $w_p$ can be subtracted, leaving the purely linear system $\bigoplus_j B_{p, j} \mu(P_j)(s) = \mathrm{res}_p(s)$ solved by $B^-$.

The per-word query count is $D_t$ probes $(0_q, x)$ for $|x| \le t$ (which includes $(0_q, 0_q)$) plus $q$ probes $(e_r, 0_q)$ for $r \in \mathrm{Fin}\; q$, totaling **$(q + D_t)$ binary queries per word**, or **$Q = m(q + D_t)$ queries across $m$ independent words**—strictly equal to the combinatorial parameter bit-count $M = m(q + D_t)$ regardless of circuit depth $L$.

**Theorem 3.3 (Deep Boundary Identification, Converse Gauge Necessity & Adaptive Query Lower Bound — `wordShift_from_boundary_probes_all_q`, `library_unique_of_invertible_B_all_q`, `gauge_indistinguishable_of_singular_B_all_q`, `binary_tree_query_lower_bound`).**  
1. *(Sufficiency, all $q, t, m, k, L$): Let $\mathcal{L}_1, \mathcal{L}_2 : \mathrm{Fin}\; m \to \mathrm{PhaseGate}\; q$ have phases in $\mathrm{RM}(t, q)$, and let $w_0, \dots, w_{k-1}$ have $\mathbb{F}_2$-left-invertible parity matrix $B$. If $\mathcal{L}_1$ and $\mathcal{L}_2$ agree on $(e_r, 0_q)$ ($r \in \mathrm{Fin}\; q$) and $(0_q, x)$ ($|x| \le t$) across $w_0, \dots, w_{k-1}$, then $a^{(1)}_j = a^{(2)}_j$ and $P^{(1)}_j(x) = P^{(2)}_j(x)$ for all $j \in \mathrm{Fin}\; m$ and all $x \in \mathbb{F}_2^q$.*
2. *(Converse Necessity): If $\ker_{\mathbb{F}_2}(B)$ contains a nonzero vector $c \in \mathbb{F}_2^m \setminus \{0\}$, then perturbing $P_j(x) \mapsto P_j(x) \oplus c_j$ produces a distinct library $\mathcal{L}' \neq \mathcal{L}$ in $(\mathbb{F}_2^q \times \mathrm{RM}(t, q))^m$ such that $K_{U'_{w_p}}(u, x) = K_{U_{w_p}}(u, x)$ across **all $4^q$ entries** $(u, x) \in (\mathbb{F}_2^q)^2$ for every probe word $w_p$.*
3. *(Information-Theoretic Optimality): For any query set $\mathcal{Q}$, any binary oracle $\mathcal{O} : \mathrm{BV}\; M \to \mathcal{Q} \to \mathrm{Bool}$, and any adaptive binary decision tree $T$ (`BinDecisionTree`) of query depth $\mathrm{treeDepth}(T) < M$, the number of parameter vectors $\theta \in \mathrm{BV}\; M$ recovered by $T$ is at most $2^{\mathrm{treeDepth}(T)} < 2^M$; hence no adaptive binary query algorithm using fewer than $M = m(q + D_t)$ queries can identify all libraries in $(\mathbb{F}_2^q \times \mathrm{RM}(t, q))^m$.*

*Proof.* (1) By Theorem 2.2, $K_{U_{w_p}}(0_q, 0_q) K_{U_{w_p}}(e_r, 0_q) = (-1)^{\langle e_r, A_{w_p}\rangle_2} = (-1)^{(A_{w_p})_r}$, so agreement at $(0_q, 0_q)$ and $(e_r, 0_q)$ forces $A^{(1)}_{w_p} = A^{(2)}_{w_p}$ for every $p$. Since $A_{w_p} = \bigoplus_{j=0}^{m-1} B_{p, j} a_j$ and $B^- B = I_m$, left-multiplying by $B^-$ yields $a^{(1)}_j = a^{(2)}_j$ for all $j \in \mathrm{Fin}\; m$. Consequently, $\mathcal{L}_1$ and $\mathcal{L}_2$ induce the exact same intermediate path shifts $A_{w_p, <r}$ along every word $w_p$. Endow the difference gate $j$ with shift $a_j := a^{(1)}_j = a^{(2)}_j$ and phase $\delta_j(x) := P^{(1)}_j(x) \oplus P^{(2)}_j(x) \in \mathrm{RM}(t, q)$: then its compiled word phase is $Q^\delta_{w_p}(x) = \bigoplus_{r=1}^{L_p} \delta_{i_{p,r}}(x \oplus A_{w_p, <r}) = Q^{(1)}_{w_p}(x) \oplus Q^{(2)}_{w_p}(x)$. Agreement of $K_{U_{w_p}}(0_q, x) = (-1)^{Q_{w_p}(x)}$ for all $|x| \le t$ implies $Q^\delta_{w_p}(x) = 0$ for all $|x| \le t$, hence $\mu(Q^\delta_{w_p})(s) = 0$ for all $|s| \le t$. By downward induction on $d = t, t-1, \dots, 0$: given $\delta_j \in \mathrm{RM}(d, q)$ for all $j$, Theorem 3.2(3) gives $0 = \mu(Q^\delta_{w_p})(s) = \bigoplus_{j=0}^{m-1} B_{p, j} \mu(\delta_j)(s)$ for every $|s| = d$; applying $B^-$ forces $\mu(\delta_j)(s) = 0$ for all $|s| = d$ and all $j$, lowering the degree bound to $d - 1$ (`peel_step_all_q`) until $\mu(\delta_j)(s) = 0$ for all $s \in \mathbb{F}_2^q$, whence $P^{(1)}_j = P^{(2)}_j$ by Theorem 3.1.  
(2) Choose $j^*$ with $c_{j^*} = 1$ and set $a'_j = a_j$, $P'_j(x) = P_j(x) \oplus c_j$. Since constant functions belong to $\mathrm{RM}(0, q) \subseteq \mathrm{RM}(t, q)$ and $P'_{j^*}(0_q) \neq P_{j^*}(0_q)$, $\mathcal{L}' \neq \mathcal{L}$ lies in $(\mathbb{F}_2^q \times \mathrm{RM}(t, q))^m$. Along each $w_p$, $A'_{w_p} = A_{w_p}$, $A'_{w_p, <r} = A_{w_p, <r}$, and $Q'_{w_p}(x) = Q_{w_p}(x) \oplus \bigoplus_{r=1}^{L_p} c_{i_{p,r}} = Q_{w_p}(x) \oplus \bigoplus_{j=0}^{m-1} B_{p, j} c_j = Q_{w_p}(x)$, so $K_{U'_{w_p}} = K_{U_{w_p}}$ identically on $(\mathbb{F}_2^q)^2$.  
(3) Structural induction on `BinDecisionTree` shows that a tree $T$ of depth $d$ has at most $2^d$ distinct leaf outputs (`leaf`: $1 = 2^0$; `branch q t0 t1`: $\le 2^{d_0} + 2^{d_1} \le 2^{1 + \max(d_0, d_1)}$). Evaluation along $\mathcal{O}(\theta, \cdot)$ maps the set of correctly identified $\theta \in \mathrm{BV}\; M$ injectively into the leaves of $T$; if $d < M$, $2^d < 2^M = |\mathrm{BV}\; M|$, so $T$ cannot recover all $2^M$ parameter vectors. ∎

**Proposition 3.4 (Minimum Weyl-Chart Separation of Compiled Phase-Polynomial Gates).**  
*For any two distinct gates $U_{a, P} \neq U_{a', P'}$ with $P, P' \in \mathrm{RM}(t, q)$ and $0 \le t \le q$, the Weyl charts $K_{U_{a, P}}$ and $K_{U_{a', P'}}$ differ on at least $\min(2^{2q-1},\, 4^q \cdot 2^{-t})$ entries in $(\mathbb{F}_2^q)^2$ (which equals $4^q \cdot 2^{-t}$ whenever $1 \le t \le q$).*

*Proof.* By Theorem 2.2 applied to $T = I_N$, $K_{U_{a, P}}(u, x) \neq K_{U_{a', P'}}(u, x)$ iff $\langle u, a \oplus a'\rangle_2 \oplus P(x) \oplus P'(x) = 1$. If $a \neq a'$, then for every fixed $x \in \mathbb{F}_2^q$ the nonzero linear functional $u \mapsto \langle u, a \oplus a'\rangle_2$ takes both values $0$ and $1$ on $2^{q-1}$ vectors $u$ each, giving $2^q \cdot 2^{q-1} = 2^{2q-1}$ differing entries. If $a = a'$, then $P \oplus P' \in \mathrm{RM}(t, q) \setminus \{0\}$ has Hamming weight $\mathrm{wt}(P \oplus P') \ge 2^{q-t}$ [17, Ch. 13], and every $x$ with $P(x) \neq P'(x)$ flips the sign across all $2^q$ frequencies $u$, giving at least $2^q \cdot 2^{q-t} = 4^q \cdot 2^{-t}$ differing entries (verified exhaustively in `replay_weyl_chart_native.py` across all $2,047$ nonzero codewords of $\mathrm{RM}(2, 4)$ giving $64/256 = 2^{-2}$ and all $32,767$ nonzero codewords of $\mathrm{RM}(3, 4)$ giving $32/256 = 2^{-3}$). ∎

---

## 4. The Single-Hadamard Mixing Extension Dichotomy

Pure phase-polynomial circuits preserve computational basis states up to permutation and sign, keeping $|K_{U_w}(u, x)| = 1$ everywhere. Inserting even a single wire-$r$ Hadamard gate $H^{(r)} = \frac{1}{\sqrt{2}}(Z_{e_r} + X_{e_r})$ creates two-path quantum/Walsh interference. Working with the unscaled integer operator $\tilde{H}^{(r)} := \sqrt{2} H^{(r)} = Z_{e_r} + X_{e_r}$ (`hadamardWireMat`), we obtain an exact unpacking-free butterfly and closed-form sandwich law:

**Theorem 4.1 (Right Hadamard Butterfly & Two-Path Sandwich Interference Law — `hadamard_square_eq_two_id_all_q`, `weylChart_hadamard_right_all_q`, `hadamardSandwich_eq_two_phaseGates_all_q`, `weylChart_hadamard_sandwich_all_q`).**  
*For every $q \ge 0$, every wire $r \in \mathrm{Fin}\; q$, and every operator $T : \mathbb{F}_2^q \times \mathbb{F}_2^q \to \mathbb{Z}$, $(\tilde{H}^{(r)})^2 = 2 I_{2^q}$ and*
$$K_{T \tilde{H}^{(r)}}(u, x) = (-1)^{x_r} K_T(u, x) + (-1)^{u_r} K_T(u, x \oplus e_r).$$
*For the sandwich $W = U_{a_1, P_1} \tilde{H}^{(r)} U_{a_2, P_2}$ (`hadamardSandwichMat`), define the interference routing polynomial and constructive phase*
$$\Delta_r(x) := (x \oplus a_2)_r \oplus P_1(x \oplus a_2) \oplus P_1(x \oplus a_2 \oplus e_r),$$
$$\Phi_W(u, x) := \langle u, a_1 \oplus a_2\rangle_2 \oplus P_2(x) \oplus (x \oplus a_2)_r \oplus P_1(x \oplus a_2).$$
*Then for all $(u, x) \in (\mathbb{F}_2^q)^2$:*
$$K_W(u, x) = \begin{cases} 2 (-1)^{\Phi_W(u, x)} \in \{+2, -2\} & \text{if } u_r = \Delta_r(x), \\ 0 & \text{if } u_r \neq \Delta_r(x). \end{cases}$$

*Proof.* Since $Z_{e_r}^2 = X_{e_r}^2 = I_{2^q}$ and $Z_{e_r} X_{e_r} = -X_{e_r} Z_{e_r}$, expanding $(Z_{e_r} + X_{e_r})^2 = Z_{e_r}^2 + Z_{e_r} X_{e_r} + X_{e_r} Z_{e_r} + X_{e_r}^2$ gives $2 I_{2^q}$. Viewing $Z_{e_r} = U_{0_q, y \mapsto y_r}$ and $X_{e_r} = U_{e_r, 0}$, linearity of $T \mapsto K_T$ and Theorem 2.2 yield
$$K_{T \tilde{H}^{(r)}}(u, x) = K_{T Z_{e_r}}(u, x) + K_{T X_{e_r}}(u, x) = (-1)^{x_r} K_T(u, x) + (-1)^{\langle u, e_r\rangle_2} K_T(u, x \oplus e_r),$$
with $\langle u, e_r\rangle_2 = u_r$. Distributing $W = U_{a_1, P_1} Z_{e_r} U_{a_2, P_2} + U_{a_1, P_1} X_{e_r} U_{a_2, P_2}$ decomposes $W = U_{a_1 \oplus a_2, Q^{(0)}} + U_{a_1 \oplus a_2 \oplus e_r, Q^{(1)}}$, where $Q^{(0)}(x) = P_2(x) \oplus (x \oplus a_2)_r \oplus P_1(x \oplus a_2)$ and $Q^{(1)}(x) = P_2(x) \oplus P_1(x \oplus a_2 \oplus e_r)$. Applying Theorem 2.2 to each summand gives
$$K_W(u, x) = (-1)^{\Phi_W(u, x)} + (-1)^{\Phi_W(u, x) \oplus u_r \oplus \Delta_r(x)} = (-1)^{\Phi_W(u, x)}\big(1 + (-1)^{u_r \oplus \Delta_r(x)}\big),$$
which equals $2(-1)^{\Phi_W(u, x)}$ when $u_r = \Delta_r(x)$ and $0$ when $u_r \neq \Delta_r(x)$. ∎

Theorem 4.1 exposes two immediate obstructions to naive single-slice or unanchored identification, followed by an exact paired-doublet resolution:

**Theorem 4.2 (Single-Slice Zero-Blindness & Exact Non-Abelian Gauge Group — `hadamard_single_slice_blindness_all_q`, `hadamard_pauli_XZ_gauge_all_q`, `hadamard_pauli_ZX_gauge_all_q`, `hadamard_wire_free_gauge_all_q`).**  
1. *(Single-Slice Zero-Blindness): For $P_1 \equiv 0$ and $a_2 = 0_q$, the two distinct $\mathrm{RM}(1, q)$ phase polynomials $P_2(x) \equiv 0$ and $P'_2(x) = x_r$ define distinct operators $W_0 \neq W_1$ (separated at $(u, x) = (e_r, e_r)$), yet satisfy $K_{W_0}(0_q, x) = K_{W_1}(0_q, x)$ across **all $2^q$ inputs** $x \in \mathbb{F}_2^q$ because $K_W(0_q, x) = 0$ on the entire half-space $\{x : x_r = 1\}$.*
2. *(Non-Abelian Operator Gauge Group & Uniform Fiber Size): The full $2^q \times 2^q$ sandwich operator $W = U_{a_1, P_1} \tilde{H}^{(r)} U_{a_2, P_2}$ is strictly invariant across all $4^q$ entries under:*
   - *Pauli $X_r \leftrightarrow Z_r$ swap: $(a_1 \oplus e_r,\; y \mapsto P_1(y \oplus e_r),\; a_2,\; x \mapsto P_2(x) \oplus (x \oplus a_2)_r)$ [1 bit];*
   - *Pauli $Z_r \leftrightarrow X_r$ swap: $(a_1,\; y \mapsto P_1(y) \oplus y_r,\; a_2 \oplus e_r,\; P_2)$ [1 bit];*
   - *Wire-$r$-free monomial commutant: $(a_1 \oplus c,\; y \mapsto P_1(y \oplus c) \oplus R(y \oplus c),\; a_2 \oplus c,\; x \mapsto P_2(x) \oplus R(x \oplus a_2))$ for any $c \in \mathbb{F}_2^q$ with $c_r = 0$ and any $R : \mathbb{F}_2^q \to \mathbb{F}_2$ satisfying $R(y \oplus e_r) = R(y)$ [$(q - 1) + D_{t, q-1}$ bits on $\mathrm{RM}(t, q-1)$].*
   *For every $q \ge 1$ and $t \ge 1$, these transformations generate the complete monomial stabilizer of $W$ in $(\mathbb{F}_2^q \times \mathrm{RM}(t, q))^2$ and act freely with uniform gauge fiber size $2^{q + 1 + D_{t, q-1}}$ and observable log-cardinality $2(q + D_{t, q}) - (q + 1 + D_{t, q-1}) = (q - 1) + D_{t, q} + D_{t-1, q-1}$.*

*Proof.* (1) With $P_1 \equiv 0$ and $a_2 = 0_q$, Theorem 4.1 gives $\Delta_r(x) = x_r$. At $u = 0_q$ ($u_r = 0$), if $x_r = 1$ then $u_r \neq \Delta_r(x)$ so $K_{W_0}(0_q, x) = 0 = K_{W_1}(0_q, x)$; if $x_r = 0$ then $P_2(x) = 0 = x_r = P'_2(x)$, so $K_{W_0}(0_q, x) = 2 = K_{W_1}(0_q, x)$. At $(u, x) = (e_r, e_r)$, $u_r = 1 = \Delta_r(e_r)$, giving $K_{W_0}(e_r, e_r) = 2(-1)^{0 \oplus 0 \oplus 1 \oplus 0} = -2 \neq +2 = K_{W_1}(e_r, e_r)$.  
(2) Since $X_{e_r} \tilde{H}^{(r)} = X_{e_r} Z_{e_r} + I = I - Z_{e_r} X_{e_r} = \tilde{H}^{(r)} Z_{e_r}$, $Z_{e_r} \tilde{H}^{(r)} = \tilde{H}^{(r)} X_{e_r}$, and $U_{c, R} \tilde{H}^{(r)} = \tilde{H}^{(r)} U_{c, R}$ whenever $c_r = 0$ and $R(y \oplus e_r) = R(y)$, inserting $X_{e_r}^2 = I$, $Z_{e_r}^2 = I$, or $U_{c, R}^{-1} U_{c, R} = I$ inside $U_{a_1, P_1} \tilde{H}^{(r)} U_{a_2, P_2}$ yields the three stated transformations, each preserving $(\mathbb{F}_2^q \times \mathrm{RM}(t, q))^2$ for $t \ge 1$. Conversely, two pairs $(U_1, U_2)$ and $(U'_1, U'_2)$ in $(\mathbb{F}_2^q \ltimes \mathrm{RM}(t, q))^2$ satisfy $U'_1 \tilde{H}^{(r)} U'_2 = U_1 \tilde{H}^{(r)} U_2$ iff $G_L := U_1^{-1} U'_1$ and $G_R := U'_2 U_2^{-1}$ satisfy $\frac{1}{2} \tilde{H}^{(r)} G_R \tilde{H}^{(r)} = G_L^{-1}$. Writing $G_R = U_{b, S}$ with $b = \beta e_r \oplus c$ ($c_r = 0, \beta \in \mathbb{F}_2$), Theorem 4.1 applied to $I \cdot \tilde{H}^{(r)} U_{b, S}$ shows that $\frac{1}{2} \tilde{H}^{(r)} U_{b, S} \tilde{H}^{(r)}$ is a monomial matrix iff $S(y) \oplus S(y \oplus e_r)$ is constant $\alpha \in \mathbb{F}_2$ across $y \in \mathbb{F}_2^q$ (otherwise the wire-$r$ two-path interference branches on $y$), which uniquely decomposes $S(y) = \alpha y_r \oplus R'(y)$ with $R'(y \oplus e_r) = R'(y)$ in $\mathrm{RM}(t, q-1)$. Because $(U_1, U_2) \mapsto (U_1 G_L, G_R U_2)$ is free ($G_R U_2 = U_2 \implies G_R = I$), every fiber has exact cardinality $2 \cdot 2 \cdot 2^{q-1} \cdot 2^{D_{t, q-1}} = 2^{q + 1 + D_{t, q-1}}$, and Pascal's identity $D_{t, q} = D_{t, q-1} + D_{t-1, q-1}$ yields the observable exponent $(q - 1) + D_{t, q} + D_{t-1, q-1}$. ∎

To eliminate single-slice zero-blindness—and to break the gauge completely whenever $U_2$ is anchored (known from pure-phase words in the circuit library)—we replace single-frequency probes by the **paired frequency doublet** $\big(K_W(u_0, x), K_W(u_0 \oplus e_r, x)\big)$ with $(u_0)_r = 0$:

**Theorem 4.3 (Paired-Doublet Complementary Recovery & $O(q + D_t)$ Anchored Uniqueness — `hadamard_doublet_complementary_and_extract_all_q`, `hadamard_sandwich_unique_with_anchor_all_q`).**  
1. *(Complementary Energy & Zero-Blindness Elimination): For every $u_0 \in \mathbb{F}_2^q$ with $(u_0)_r = 0$ and every $x \in \mathbb{F}_2^q$, the doublet $(k_0, k_1) := \big(K_W(u_0, x), K_W(u_0 \oplus e_r, x)\big)$ satisfies*
   $$k_0^2 + k_1^2 = 4, \qquad k_0 k_1 = 0, \qquad k_0 + k_1 = 2(-1)^{\Phi_W(u_0 \oplus \Delta_r(x) e_r, x)},$$
   *extracting both $\Delta_r(x)$ (via $\mathbf{1}_{k_0 = 0}$) and the constructive phase without zero-blindness.*
2. *(Polynomial-Query Anchored Uniqueness): For every $t \ge 1$, if $(a_2, P_2) \in \mathbb{F}_2^q \times \mathrm{RM}(t, q)$ is anchored and two left gates $(a_1, P_1), (a'_1, P'_1) \in \mathbb{F}_2^q \times \mathrm{RM}(t, q)$ agree only on the $2(D_t + q - 1)$ input-independent boundary doublet probes:*
   - *$(0_q, x)$ and $(e_r, x)$ for $|x| \le t$ ($2 D_t$ probes), and*
   - *$(e_s, 0_q)$ and $(e_s \oplus e_r, 0_q)$ for $s \neq r$ ($2(q - 1)$ probes),*
   *then $a_1 = a'_1$ (including wire-$r$ shift bit $a_{1, r}$, isolated via the parity identity $\Psi(0_q) \oplus \Psi(e_r) \oplus \Delta_r(a_2) = a_{1, r}$ where $\Psi(y) := P_1(y) \oplus a_{1, r} \Delta_r(y \oplus a_2) \in \mathrm{RM}(t, q)$) and $P_1(y) = P'_1(y)$ across **all $2^q$ inputs** $y \in \mathbb{F}_2^q$.*

*Proof.* (1) Since $(u_0)_r = 0$ and $(u_0 \oplus e_r)_r = 1$, if $\Delta_r(x) = 0$ Theorem 4.1 gives $(k_0, k_1) = (2(-1)^{\Phi_W(u_0, x)}, 0)$, whereas if $\Delta_r(x) = 1$ it gives $(k_0, k_1) = (0, 2(-1)^{\Phi_W(u_0 \oplus e_r, x)})$; in both cases $k_0^2 + k_1^2 = 4$, $k_0 k_1 = 0$, $\mathbf{1}_{k_0 = 0} = \Delta_r(x)$, and $k_0 + k_1 = 2(-1)^{\Phi_W(u_0 \oplus \Delta_r(x) e_r, x)}$.  
(2) For $P_1, P_2 \in \mathrm{RM}(t, q)$ ($t \ge 1$), Theorem 3.2(1)–(2) implies $\Delta_r \in \mathrm{RM}(t - 1, q) \subseteq \mathrm{RM}(t, q)$ and $\theta(x) := \Phi_W(\Delta_r(x) e_r, x) = (a_{1, r} \oplus a_{2, r})\Delta_r(x) \oplus P_2(x) \oplus (x \oplus a_2)_r \oplus P_1(x \oplus a_2) \in \mathrm{RM}(t, q)$. By part (1), the $2 D_t$ probes at $u_0 = 0_q, |x| \le t$ determine $\Delta_r(x)$ and $\theta(x)$ for all $|x| \le t$, hence across **all** $x \in \mathbb{F}_2^q$ by Theorem 3.1. Since $(a_2, P_2)$ is anchored, evaluating $\theta(y \oplus a_2) \oplus a_{2, r}\Delta_r(y \oplus a_2) \oplus P_2(y \oplus a_2) \oplus y_r$ determines $\Psi(y) := P_1(y) \oplus a_{1, r}\Delta_r(y \oplus a_2)$ for every $y \in \mathbb{F}_2^q$. Because $\Delta_r(a_2) = P_1(0_q) \oplus P_1(e_r)$ and $\Delta_r(a_2 \oplus e_r) = 1 \oplus P_1(e_r) \oplus P_1(0_q) = 1 \oplus \Delta_r(a_2)$, we obtain
$$\Psi(0_q) \oplus \Psi(e_r) \oplus \Delta_r(a_2) = \big(P_1(0_q) \oplus P_1(e_r) \oplus \Delta_r(a_2)\big) \oplus a_{1, r}\big(\Delta_r(a_2) \oplus \Delta_r(a_2 \oplus e_r)\big) = a_{1, r},$$
which uniquely determines $a_{1, r}$ and thus $P_1(y) = \Psi(y) \oplus a_{1, r}\Delta_r(y \oplus a_2)$ for all $y \in \mathbb{F}_2^q$. Finally, for each wire $s \neq r$, $(e_s)_r = 0$, so part (1) at $(u_0, x) = (e_s, 0_q)$ determines $\Phi_W(e_s \oplus \Delta_r(0_q) e_r, 0_q) \oplus \theta(0_q) = \langle e_s, a_1 \oplus a_2\rangle_2 = a_{1, s} \oplus a_{2, s}$, uniquely fixing $a_{1, s}$ for all $s \neq r$ and hence $a_1 = a'_1$. ∎

---

## 5. Exact Computational Verification

Three standalone stdlib-only Python 3 scripts in `verification/` replay and stress-test §§2–4 in exact integer and $\mathbb{F}_2$ arithmetic:

| Benchmark / Check | Script | Result |
|---|---|---|
| Parseval biorthogonality & chirp bridge ($q=1,2,3$, all $4^q$ pairs) | `replay_weyl_chart_native.py` | **100% exact** |
| Depth-$40$ non-Clifford $\mathrm{RM}(3, 4)$ native execution vs dense matrices + EDROH defect | `replay_weyl_chart_native.py` | **0 matrix errors, 0 false `CON`** |
| Exhaustive $\mathrm{RM}(2, 4)$ ($2,047$ polys) & $\mathrm{RM}(3, 4)$ ($32,767$ polys) Weyl distance | `replay_weyl_chart_native.py` | **$64/256 = 2^{-2}$** and **$32/256 = 2^{-3}$** |
| Deep boundary ID: $(q=4, t=3, m=12, L=15)$ non-Clifford cubic library | `replay_deep_boundary_id.py` | **228 / 228 bits in 228 queries** |
| Deep boundary ID: $(q=8, t=2, m=25, L=33)$ + $2,048$ unseen $L=65$ test words | `replay_deep_boundary_id.py` | **1,125 / 1,125 bits in 1,125 queries; 0/2,048 test errors** |
| Deep boundary ID: $(q=16, t=2, m=15, L=29)$ ($4^{16} = 4.29 \times 10^9$ chart entries) | `replay_deep_boundary_id.py` | **2,295 / 2,295 bits in 2,295 queries ($5.34 \times 10^{-7}$ ratio)** |
| Exhaustive gauge orbit enumeration $(q, t) \in \{(1,1),(2,1),(2,2),(3,1)\}$ | `replay_hadamard_mixing.py` | **Uniform fiber $2^{q+1+D_{t,q-1}}$** (`8, 32, 32, 128`) |
| Anchored Hadamard doublet recovery ($q=4, t=1,2,3$, $120$ trials) | `replay_hadamard_mixing.py` | **100% exact $(a_1, P_1)$ in $16, 28, 36$ probes** |

### Open Frontier: Multi-Hadamard Sum-Over-Paths Branching

While a single Hadamard gate splits each Weyl column into $2^1 = 2$ non-colliding frequency branches resolved by a size-$2$ doublet, $h$ non-commuting Hadamard layers separated by nonlinear phases induce $2^h$-path Walsh sums whose destructive-interference loci depend on bent/quadratic rank invariants of intermediate phase differences. Characterizing the exact query-complexity phase transition as a function of Hadamard count $h$ vs register width $q$ is a natural next target.

---

## 6. Authorship and Provenance

This release is an AI-collaborative sequel to [7, 10] within Won Chul Yang's Dual-Rail Carrier Program. The foundational dual-rail carrier definitions, $T_0$ epistemic closure framework, negation-complexity filtration, socle-differential carry theory, receptor trichotomy, and twisted-tower cohomology class $\delta_m(d_m) = xy$ are the author's published work [1–9]; the flat Weyl operator chart native execution laws, Reed–Muller shift-peeling deep boundary identification theorem, single-Hadamard mixing dichotomy, core-only Lean 4 library `WeylChart`, exact-arithmetic replay suite, and manuscript were developed collaboratively with AI assistance, with the Lean 4 kernel (`v4.35.0`, `[propext, Quot.sound]`) serving as the acceptance gate for all mechanized claims. Corrections are invited.

---

## References

1. W. C. Yang, *The Cohomological Price of NOT*, Zenodo (2026), GitHub: https://github.com/ycmath/cohomological-price-of-not, DOI: [10.5281/zenodo.21774597](https://doi.org/10.5281/zenodo.21774597).
2. W. C. Yang, *Finite-Energy Epistemic Logic with Conservative Pointed Extension and Negation Geometry*, Zenodo (2026), GitHub: https://github.com/ycmath/finite-energy-epistemic-logic, DOI: [10.5281/zenodo.21800031](https://doi.org/10.5281/zenodo.21800031).
3. W. C. Yang, *The Price of NOT on D4*, Zenodo (2026), GitHub: https://github.com/ycmath/price-of-not-on-d4, DOI: [10.5281/zenodo.21800033](https://doi.org/10.5281/zenodo.21800033).
4. W. C. Yang, *The Resolved-Face Crown of the Dual-Rail Carrier: Self-Dual Completeness, the Exact Count, and One-Constant Completion*, Zenodo (2026), GitHub: https://github.com/ycmath/dual-rail-crown, DOI: [10.5281/zenodo.21866741](https://doi.org/10.5281/zenodo.21866741).
5. W. C. Yang, *No Genuine Degree-Three De Morgan Cohomology of the Dual-Rail Carrier, in Either Characteristic*, Zenodo (2026), GitHub: https://github.com/ycmath/demorgan-degree-three-no-go, DOI: [10.5281/zenodo.21868927](https://doi.org/10.5281/zenodo.21868927).
6. W. C. Yang, *Carry and Associator Decouple by Bidegree: the Socle Differential of the Dual-Rail Carrier*, Zenodo (2026), GitHub: https://github.com/ycmath/carry-bidegree-decoupling, DOI: [10.5281/zenodo.21869439](https://doi.org/10.5281/zenodo.21869439).
7. W. C. Yang, *The Dual-Rail Carry and the Bockstein Obstructions of CSS Codes Are Distinct Siblings: a Scoped No-Go*, Zenodo (2026), GitHub: https://github.com/ycmath/carry-qec-distinct-siblings, DOI: [10.5281/zenodo.21869871](https://doi.org/10.5281/zenodo.21869871).
8. W. C. Yang, *The Carrier R-Flip: One Degree-One, 2-Primary Obstruction with Three Faces*, Zenodo (2026), GitHub: https://github.com/ycmath/carrier-r-flip, DOI: [10.5281/zenodo.21870654](https://doi.org/10.5281/zenodo.21870654).
9. W. C. Yang, *The One-Hot Law and the Assembly Dichotomy on Odd Flat Carriers*, Zenodo (2026), GitHub: https://github.com/ycmath/onehot-assembly-dichotomy, DOI: [10.5281/zenodo.22069704](https://doi.org/10.5281/zenodo.22069704).
10. W. C. Yang, *From the Twisted Carry Defect to the Weyl–Clifford Operator Atlas: Central-Extension Realization, 𝔽₄ Graeco-Latin Interleaving, and Epistemic Dual-Rail Holography*, Dual-Rail Carrier Program Companion #15 (2026), GitHub: https://github.com/ycmath/dual-rail-weyl-clifford-atlas.
11. M. Amy, D. Maslov, and M. Mosca, "Polynomial-time T-depth optimization of Clifford+T circuits via matroid partitioning," *IEEE Trans. Comput.-Aided Des. Integr. Circuits Syst.* **33**(10), 1476–1489 (2014), DOI: [10.1109/TCAD.2014.2341953](https://doi.org/10.1109/TCAD.2014.2341953).
12. S. Aaronson and D. Gottesman, "Improved simulation of stabilizer circuits," *Phys. Rev. A* **70**, 052328 (2004), DOI: [10.1103/PhysRevA.70.052328](https://doi.org/10.1103/PhysRevA.70.052328).
13. T. A. Plate, "Holographic reduced representations," *IEEE Trans. Neural Netw.* **6**(3), 623–641 (1995), DOI: [10.1109/72.377968](https://doi.org/10.1109/72.377968).
14. P. Kanerva, "Hyperdimensional computing: An introduction to computing in distributed representation with high-dimensional random vectors," *Cogn. Comput.* **1**(2), 139–159 (2009), DOI: [10.1007/s12559-009-9009-8](https://doi.org/10.1007/s12559-009-9009-8).
15. J. R. McClean, S. Boixo, V. N. Smelyanskiy, R. Babbush, and H. Neven, "Barren plateaus in quantum neural network training landscapes," *Nat. Commun.* **9**, 4812 (2018), DOI: [10.1038/s41467-018-07090-4](https://doi.org/10.1038/s41467-018-07090-4).
16. D. Gross, "Hudson's theorem for finite-dimensional quantum systems," *J. Math. Phys.* **47**, 122107 (2006), DOI: [10.1063/1.2393152](https://doi.org/10.1063/1.2393152).
17. F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland (1977).
