# Native Phase-Polynomial Execution, Optimal Deep Boundary Identification, and the Single-Hadamard Mixing Dichotomy on the Flat Weyl Operator Chart

Won Chul Yang<br>
Independent Researcher, Republic of Korea<br>
[wcy0969@gmail.com](mailto:wcy0969@gmail.com)

Public edition v1.0 (2026)<br>
Companion Release 16 of the Dual-Rail Carrier Program<br>
Concept DOI [10.5281/zenodo.24722581](https://doi.org/10.5281/zenodo.24722581)

## Abstract

A flat Weyl chart encodes an operator on $q$ binary wires by a Walsh transform of each column. We study which circuit parameters can be inferred from individual entries of this chart. Right multiplication by a signed translation permutes spatial addresses and updates a character sign, while conditional rail exchange transports collision defects cleanly through words of any depth. For an ordered library of $m$ signed translations with Boolean phases of degree at most $t$, let $D_{t,q}$ be the dimension of the binary Reed–Muller code of order $t$ on $q$ variables. When the gate-occurrence parities of the observed words have rank $m$, their terminal signs determine the library in $m(q+D_{t,q})$ binary queries, matching a binary decision-tree lower bound, whereas any nonzero parity kernel yields indistinguishable libraries. Inserting one Hadamard gate creates two-path interference that blinds half of each frequency slice and introduces a factorization fiber of size $2^{q+1+D_{t,q-1}}$. When the right gate is known and $t\ge1$, constructive support-phase decoupling yields the minimax scalar-query complexities $q+D_{t,q}$ for adaptive schedules and $2(q+D_{t,q-1})$ for predetermined schedules. For mixed circuits with $h$ unscaled Hadamards and quadratic phases, each Weyl entry has modulus $0$ or $2^{h-r/2}$, the endpoint map is injective on the $k$-dimensional alternating radical ($k=h-r$), every row and column has $2^{q-k}$ nonzeros, and symplectic pair elimination compiles an $O(q^2)$-bit chart descriptor in $O(h^3)$ operations. Exact query and gauge laws follow for partial and full Hadamard layers, known-support real Cliffords, two-boundary Clifford cores, nonlocal multi-seam controlled-$Z$ equivalences, and cubic $\mathrm{\#P}$-hard path sums.

**Keywords:** Weyl operators, Reed–Muller codes, Boolean Möbius inversion, query complexity, Hadamard interference, quadratic Gauss sums, Clifford group, formal verification.

**MSC 2020:** 81P68 (Primary); 94B05, 68Q12, 03B53, 68V20 (Secondary).

<a id="sec-intro"></a>

## 1. Introduction

The observable in this paper is a signed coordinate of a circuit operator. The order of the gates in each measured word is known, while a library label can denote the same unknown gate at many positions and in several words. A query specifies a word, a frequency and an input address. The answer retains the global sign and integer magnitude of the unscaled chart entry. This oracle models direct access to exact Weyl coordinates. Converting physical state or process measurements into such coordinates is a separate problem.

Companion Release 15 [[10](#ref-yang15)] relates the carry cocycle $c_{\mathrm{WC}}=y\smile x$, representing $xy\in H^2(V_4;\mathbb{F}_2)$ [[7](#ref-yang10)], to a Weyl–Clifford operator atlas. At carrier multiplicity one, its $4^q$ orthogonal signed arrays are flat relative to the coordinate basis. Its two rails carry the support and polarity used here. The dual-rail foundations develop negation cost, resolved epistemic states and the carry obstruction [[1](#ref-yang2), [2](#ref-yang3), [3](#ref-yang4), [4](#ref-yang6), [5](#ref-yang8), [6](#ref-yang9), [8](#ref-yang11), [9](#ref-yang14)]. An address chirp relates the atlas carrier to a chart in which the right action of each signed translation reads one spatial address.

The inverse problem differs from forward stabilizer simulation [[12](#ref-aaronsongottesman2004)], quadratic Boolean normal forms for Clifford operations [[20](#ref-dehaenedemoor2003)], discrete phase-space representation [[16](#ref-gross2006)], and phase-polynomial circuit synthesis [[11](#ref-amymaslovmosca2014)]. Here the word structure is specified and the gate parameters must be inferred from scalar chart probes. Coherent unitary learning of Clifford operators uses quantum state queries [[21](#ref-low2009)], whereas scalar Weyl probing encounters hidden-spike search as soon as a full Hadamard layer disperses an affine phase into a single frequency coordinate. Holographic and hyperdimensional representations use distributed coordinates for binding [[13](#ref-plate1995), [14](#ref-kanerva2009)]. The present coordinates are invertible and the query counts follow from Reed–Muller peeling [[17](#ref-macwilliamssloane1977)] and quadratic Boolean Walsh sums [[19](#ref-carlet2021)]. Gradient concentration in variational circuits [[15](#ref-mcclean2018)] concerns a different observation model.

Beyond a single Hadamard seam, chronological expansion of $h$ unscaled Hadamard gates between quadratic signed translations produces a $2^h$-term Boolean path sum whose alternating polarization is independent of the external Weyl coordinates $(u,x)$. Classical Dickson reduction over $\mathbb{F}_2$ [[17](#ref-macwilliamssloane1977), [19](#ref-carlet2021)] combines with operator orthogonality to force injectivity of the path-endpoint map on the polarization radical, balanced row and column support of size $2^{q-k}$, and non-enumerative symplectic elimination of all $h$ path variables. At degree three, single-modulus structure fails already on three wires and exact Weyl-entry evaluation becomes $\mathrm{\#P}$-hard [[23](#ref-valiant1979), [22](#ref-montanaro2017)].

Section [2](#sec-chart) derives the right action and tracks the two rails. Section [3](#sec-peeling) gives a necessary and sufficient parity condition for deep boundary recovery. Section [4](#sec-hadamard) establishes single-Hadamard interference, the monomial stabilizer, and the optimal adaptive and predetermined scalar-query bounds under a right anchor. Section [5](#sec-multihadamard) develops multi-Hadamard quadratic path sums, partial and full Hadamard query complexity, known-support real-Clifford recovery, two-boundary and multi-seam gauges, and the cubic complexity barrier. Section [6](#sec-formal) records the formal kernel implementation and finite arithmetic replays, and Section [7](#sec-scope) states the remaining open problems.

<a id="sec-chart"></a>

## 2. The flat Weyl chart and its right action

Set $V=\mathbb{F}_2^q$ and $N=2^q$, allowing $q=0$. Write $0_q$ for the zero vector, $e_r$ for the unit vector at wire $0\le r<q$, and $\oplus$ for addition in $V$ or $\mathbb{F}_2$. The pairing is $\langle u,x\rangle_2=\bigoplus_{r=0}^{q-1}u_rx_r$ and $\chi_u(x)=(-1)^{\langle u,x\rangle_2}$. We index a matrix entry by its output row and input column.

<a id="def-chart"></a>

**Definition 1 (Flat Weyl chart).** For $T\in\mathbb{Z}^{N\times N}$, its unscaled chart has entries

<a id="eq-chart"></a>

$$
K_T(u,x)=(-1)^{\langle u,x\rangle_2}\sum_{y\in V}(-1)^{\langle u,y\rangle_2}T_{y,x}
         =\sum_{y\in V}\chi_u(y\oplus x)T_{y,x}.
\tag{2.1}
$$

The same formula extends linearly to real matrices. We use the ordinary Frobenius inner product $\langle S,T\rangle_F=\sum_{y,x}S_{y,x}T_{y,x}$.

<a id="lem-characters"></a>

**Lemma 1 (Character orthogonality).** For $v\in V$, $\sum_{u\in V}\chi_u(v)=N\mathbf{1}_{v=0_q}$.

*Proof.* At $v=0_q$ every summand is one, including on the unique element of $\mathbb{F}_2^0$. Otherwise choose $r$ with $v_r=1$. Pair $u$ with $u\oplus e_r$. The two signs cancel and the pairing has no fixed point. ∎

<a id="thm-isometry"></a>

**Theorem 2.1 (Isometry and the atlas chirp).** Let $(X_aZ_b)_{y,x}=\mathbf{1}_{y=x\oplus a}\chi_b(x)$, where $a,b\in V$. The chart has the following properties.

(i) $K_{I_N}(u,x)=1$ and $K_{X_aZ_b}(u,x)=(-1)^{\langle u,a\rangle_2\oplus\langle b,x\rangle_2}$. Multiplication by the address chirp gives the $r=1$ carrier of Companion Release 15 [[10](#ref-yang15)] through the identity

$$
\chi_u(x)K_{X_aZ_b}(u,x)=(-1)^{\langle u,x\oplus a\rangle_2\oplus\langle x,b\rangle_2}.
$$

(ii) For real $S,T$ the inversion and Parseval formulas are

<a id="eq-parseval"></a>

$$
T_{y,x}=\frac1N\sum_{u\in V}\chi_u(y\oplus x)K_T(u,x),
 \qquad \langle K_S,K_T\rangle_F=N\langle S,T\rangle_F .
\tag{2.2}
$$

In particular, the inner product of the charts of $X_{a_1}Z_{b_1}$ and $X_{a_2}Z_{b_2}$ is $4^q\mathbf{1}_{a_1=a_2}\mathbf{1}_{b_1=b_2}$.

*Proof.* Only $y=x\oplus a$ contributes to the Pauli column in [(2.1)](#eq-chart). Its value is $\chi_u(a)\chi_b(x)$, and $a=b=0_q$ gives the identity. Multiplying by $\chi_u(x)$ proves the chirp formula. For inversion, substitute [(2.1)](#eq-chart) in the sum over $u$. The coefficient of $T_{z,x}$ before division by $N$ is $\sum_u\chi_u(y\oplus z)=N\mathbf{1}_{y=z}$ by Lemma [1](#lem-characters). Expanding $\sum_{u,x}K_S(u,x)K_T(u,x)$ gives the same coefficient multiplying $S_{y,x}T_{z,x}$, proving Parseval. For the Pauli charts the inner product factors as $\sum_u\chi_u(a_1\oplus a_2)\sum_x\chi_x(b_1\oplus b_2)$. Applying the lemma twice gives the stated $4^q$. ∎

<a id="rem-norm"></a>

**Remark 1 (Normalization).** With ordinary Frobenius norms on both spaces the isometric chart is $K_T/\sqrt N$. The earlier normalization $E(T)=K_T/N$ satisfies $\|E(T)\|_F=\|T\|_F/\sqrt N$, so its source norm is the normalized Hilbert–Schmidt norm. Inversion uses the factor $1/N$ in [(2.2)](#eq-parseval).

<a id="def-word"></a>

**Definition 2 (Signed translations and words).** A phase-polynomial monomial gate is the signed translation specified by a shift $a\in V$ and a Boolean function $P:V\to\mathbb{F}_2$ by

<a id="eq-gate"></a>

$$
(U_{a,P})_{z,x}=\mathbf{1}_{z=x\oplus a}(-1)^{P(x)},\qquad
 U_{a,P}|x\rangle=(-1)^{P(x)}|x\oplus a\rangle .
\tag{2.3}
$$

For an ordered library $\mathcal{L}=((a_j,P_j))_{j=0}^{m-1}$ write $U_j=U_{a_j,P_j}$. A word $w=(j_1,\ldots,j_L)$ applies $j_1$ first, so $U_w=U_{j_L}\cdots U_{j_1}$ and $U_\varepsilon=I_N$ for the empty word. Define

<a id="eq-prefix"></a>

$$
A_{<r}=\bigoplus_{\ell<r}a_{j_\ell},\qquad
 A_w=\bigoplus_{r=1}^L a_{j_r},\qquad
 Q_w(x)=\bigoplus_{r=1}^L P_{j_r}(x\oplus A_{<r}).
\tag{2.4}
$$

An empty sum is zero. In particular $U_w=U_{A_w,Q_w}$, since before gate $j_r$ the input address has moved to $x\oplus A_{<r}$. Equivalently, prepending $j_0$ to $w'$ gives $U_{(j_0,w')}=U_{w'}U_{j_0}$, $A_{(j_0,w')}=a_{j_0}\oplus A_{w'}$ and $Q_{(j_0,w')}(x)=P_{j_0}(x)\oplus Q_{w'}(x\oplus a_{j_0})$.

Affine phases give the real Pauli translations up to sign. Quadratic phases include controlled-$Z$. Indeed, conjugating $X_b$ by the diagonal phase gate multiplies its column by $(-1)^{P(x\oplus b)\oplus P(x)}$, an affine phase when $\deg P\le2$, and diagonal gates commute with every $Z_b$. This gives the Clifford property in that range. A monomial of maximal degree at least three has a coordinate derivative with a surviving term of degree at least two, so its phase gate is non-Clifford. For example $P(x)=x_0x_1x_2$ gives controlled-controlled-$Z$, which becomes Toffoli upon Hadamard conjugation on the target. With gates on arbitrary triples, this supplies the Toffoli–Hadamard basis for universal quantum computation [[18](#ref-shi2003)]. All address permutations in [(2.3)](#eq-gate) are translations.

<a id="thm-native-word"></a>

**Theorem 2.2 (Right composition and terminal word).** For every $T\in\mathbb{Z}^{N\times N}$, shift $a$, Boolean phase $P$ and word $w$ of arbitrary finite length, one has

<a id="eq-right"></a>

$$
K_{T U_{a,P}}(u,x)=(-1)^{P(x)\oplus\langle u,a\rangle_2}\,K_T(u,x\oplus a),
\tag{2.5}
$$

<a id="eq-word"></a>

$$
K_{U_w}(u,x)=(-1)^{Q_w(x)\oplus\langle u,A_w\rangle_2}.
\tag{2.6}
$$

*Proof.* Matrix multiplication selects the unique row $z=x\oplus a$ in the gate column and gives $(T U_{a,P})_{y,x}=(-1)^{P(x)}T_{y,x\oplus a}$. In [(2.1)](#eq-chart), $\chi_u(y\oplus x)=\chi_u(a)\chi_u(y\oplus x\oplus a)$, proving [(2.5)](#eq-right). Apply that identity with $T=I_N$ and $(a,P)=(A_w,Q_w)$, using Definition [2](#def-word) and $K_{I_N}=1$. This includes $\varepsilon$. ∎

The rail exchange in Figure [1](#fig-weyl-commutative) encodes the sign in [(2.5)](#eq-right). In epistemic dual-rail operator holography (EDROH) [[2](#ref-yang3), [3](#ref-yang4), [8](#ref-yang11), [10](#ref-yang15)], a cell $w=(w^+,w^-)=(s+p,s-p)$ has support $s$ and polarity $p$. For the exchange $J(w^+,w^-)=(w^-,w^+)$, these are the coordinates in $\mathbb{R}^2=\mathrm{Fix}(J)\oplus\mathrm{Flip}(J)$ along $(1,1)$ and $(1,-1)$. Thus a sign change can be implemented with no arithmetic negation. For nonnegative rails $s\ge |p|$. The scaled collision defect is

$$
\Delta_2(w)=w^++w^–|w^+-w^-|=2(s-|p|).
$$

It measures the support beyond that required by the signed value. For a floor-free sum of signed writes, a positive defect detects both signs of evidence ($\mathrm{CON}$). The unsupported cell is $\mathrm{UNK}$, and the two one-sided states are $\mathrm{TRU}$ and $\mathrm{FAL}$.

<a id="fig-weyl-commutative"></a>

$$
\begin{array}{ccc}
 T\in\mathbb Z^{N\times N}&\xrightarrow{\ \cdot\,U_{a,P}\ }& T U_{a,P}\\
 \big\downarrow K && \big\downarrow K\\
 K_T &\xrightarrow{\ (u,x)\,\mapsto\,(u,x\oplus a),\ (-1)^\sigma\ }&K_{T U_{a,P}}
\end{array}
$$

Here $\sigma=P(x)\oplus\langle u,a\rangle_2$. Multiplying the Pauli character by $(-1)^{\langle u,x\rangle_2}$ gives the atlas carrier at $r=1$. In the dense example $A=(1,1)$ and $B=(1,-1)^\top$ give $|A||B|-|AB|=2$. On the chart $\sigma=1$ exchanges $(w^+,w^-)$, and $\Delta_2(W_w(u,x))=\Delta_2(W(u,x\oplus A_w))$ at any depth.

**Figure 1.** The scaled isometry $\|K_T\|_F=\sqrt N\|T\|_F$ intertwines right multiplication with a signed address permutation. The lower panels give a cancelling dense inner product and the defect transport law for every word length $L$. Each column of $U_{a,P}$ itself has a single contributing term. [Vector figure in the PDF](paper.pdf#page=4)

<a id="thm-edroh"></a>

**Theorem 2.3 (Transport of the dual-rail defect).** Let $W:V^2\to\mathbb{Z}^2$. At $(u,x)$, read $W(u,x\oplus a)$ and exchange its two coordinates if $\sigma=P(x)\oplus\langle u,a\rangle_2$ equals one. The resulting cell $W'(u,x)$ has the source support, the source polarity multiplied by $(-1)^\sigma$, and the source defect. For a word $w$ the corresponding state $W_w$ satisfies

<a id="eq-transport"></a>

$$
\Delta_2(W_w(u,x))=\Delta_2(W(u,x\oplus A_w)).
\tag{2.7}
$$

General dense matrix products can produce a spurious positive collision defect under entrywise modulus propagation.

*Proof.* A rail exchange preserves $w^++w^-$ and changes the sign of $w^+-w^-$. Both choices thus preserve its absolute value and $\Delta_2$. Composing the address permutations adds their shifts, yielding [(2.7)](#eq-transport) including the empty word. For a general dense inner product take $A=(1,1)$ and $B=(1,-1)^\top$. With exact absolute values on the inputs, $|A||B|-|AB|=2-|1-1|=2$. For the multiplier $U_{a,P}$ itself, the single contributing row in every column gives $|T||U_{a,P}|=|T U_{a,P}|$. Thus the cancellation example concerns the general dense rule. ∎

<a id="sec-peeling"></a>

## 3. Boundary identification by Reed–Muller peeling

<a id="sec-coeff"></a>

### 3.1. Boolean coefficients and translation

<a id="def-rm"></a>

**Definition 3 (Boolean Möbius transform and Reed–Muller space).** Identify a mask $s\in V$ with its support. Write $y\preceq s$ for inclusion of supports, $|s|$ for Hamming weight, and $x^s=\prod_{i:s_i=1}x_i$, with $x^\varnothing=1$. The Boolean Möbius transform of $f:V\to\mathbb{F}_2$ and the Reed–Muller space of order $t\ge0$ are

<a id="eq-mobius"></a>

$$
\mu(f)(s)=\bigoplus_{y\preceq s} f(y),\qquad
 \mathrm{RM}(t,q)=\{f:\mu(f)(s)=0\ \text{for every } |s|>t\}.
\tag{3.1}
$$

Set $D_{t,n}=\sum_{\ell=0}^{\min(t,n)}\binom n\ell$ for $n\ge0$ and $D_t=D_{t,q}$.

<a id="thm-moebius"></a>

**Theorem 3.1 (Boolean inversion and low-weight determination).** For every $q\ge0$, $\mu^2 f=f$. The coefficients of the algebraic normal form (ANF) of $f$ are $\mu(f)(s)$. A function in $\mathrm{RM}(t,q)$ is determined on all $2^q$ inputs by its values on $|x|\le t$, and the space has dimension $D_t$.

*Proof.* In $\mu^2 f(x)$ the multiplicity of $f(y)$ for $y\preceq x$ is the number of masks between $y$ and $x$, namely $2^{|x|-|y|}$. Only $y=x$ has odd multiplicity. This argument includes the unique mask in dimension zero. Since $x^s=\mathbf{1}_{s\preceq x}$, inversion reads $f(x)=\bigoplus_s\mu(f)(s)x^s$. The involution gives existence and uniqueness of the coefficient vector. When $|s|\le t$, every value used in $\mu(f)(s)$ belongs to the supplied ball. The remaining coefficients vanish, so inversion gives every value. The coefficients on the $D_t$ masks in the ball may be chosen freely. Splitting masks by one coordinate also gives the recursive transform. If $f_b(y)=f(b,y)$, then $\mu(f)(0,s)=\mu(f_0)(s)$ and $\mu(f)(1,s)=\mu(f_0)(s)\oplus\mu(f_1)(s)$, since only the second sum includes both coordinate slices. ∎

For a word $w=(j_1,\ldots,j_L)$, write $\pi_j(w)=|\{r:j_r=j\}|\bmod 2$. Although translations commute as shifts, their order relative to a gate phase determines its input $x\oplus A_{<r}$.

<a id="thm-shift-top"></a>

**Theorem 3.2 (Translation, degree drop and word parity).** For $q,d\ge0$ and $a\in V$, put $(\tau_a P)(x)=P(x\oplus a)$. Translation has the following effects.

(i) If $P\in\mathrm{RM}(d,q)$, then $\tau_aP\in\mathrm{RM}(d,q)$ and $\mu(\tau_aP)(s)=\mu(P)(s)$ whenever $|s|=d$.

(ii) If $P\in\mathrm{RM}(d+1,q)$, its directional derivative $\tau_aP\oplus P$ belongs to $\mathrm{RM}(d,q)$.

(iii) If every gate phase in $w$ lies in $\mathrm{RM}(d,q)$, then so does $Q_w$, and for $|s|=d$ one has

<a id="eq-top"></a>

$$
\mu(Q_w)(s)=\bigoplus_{j=0}^{m-1}\pi_j(w)\,\mu(P_j)(s).
\tag{3.2}
$$

*Proof.* Distributivity in the Boolean polynomial ring gives

$$
(x\oplus a)^S=\prod_{i\in S}(x_i\oplus a_i)
              =\bigoplus_{R\subseteq S}x^R a^{S\setminus R}.
$$

The term indexed by $R=S$ is $x^S$. Every other term has smaller degree. Applying this expansion to each ANF term proves (i), including constant phases and vacuous layers $d>q$. In the sum of a degree-at-most-$(d+1)$ polynomial and its translate all degree-$(d+1)$ terms cancel, proving (ii). Finally, [(2.4)](#eq-prefix) writes $Q_w$ as a sum of translates of the phases at all occurrences. The transform is linear by [(3.1)](#eq-mobius). At degree $d$ each occurrence of label $j$ contributes the same $\mu(P_j)(s)$ by (i), leaving precisely its parity in [(3.2)](#eq-top). This also proves (iii) for the empty word. ∎

<a id="sec-queries"></a>

### 3.2. A sharp boundary query count

Let $w_p=(j_{p,1},\ldots,j_{p,L_p})$, $0\le p<k$, be known words in an unknown ordered library. Their parity incidence matrix $B\in\mathbb{F}_2^{k\times m}$ has entries $B_{pj}=\pi_j(w_p)$. Denote the shift before occurrence $r$ by $A_{p,<r}$. A boundary query returns the sign $K_{U_{w_p}}(u,x)\in\{-1,1\}$. The $m$ independent gate shifts and coefficient vectors give

<a id="eq-bits"></a>

$$
M=\log_2\big|(V\times\mathrm{RM}(t,q))^m\big|=m(q+D_t)
\tag{3.3}
$$

parameter bits. Global signs, including the constant phase of a gate, are part of this parameterization.

<a id="thm-boundary-id"></a>

**Theorem 3.3 (Identification, converse and optimality).** Let $q,t,m,k\ge0$ and let the word lengths $L_p$ be arbitrary. For libraries in $(V\times\mathrm{RM}(t,q))^m$ the following assertions hold.

(i) If $B$ has a left inverse over $\mathbb{F}_2$, agreement on the entries $(e_r,0_q)$ for $0\le r<q$ and $(0_q,x)$ for $|x|\le t$ on all observed words implies equality of the shifts and of all gate phases at every input. Choosing $m$ independent rows suffices for exact reconstruction in $Q=m(q+D_t)$ queries.

(ii) If $0\ne c\in\ker B$, the distinct library with phases $P'_j=P_j\oplus c_j$ and the same shifts has identical charts on all $4^q$ addresses of every observed word.

(iii) For any binary oracle on $M$ parameter bits and any adaptive binary decision tree of depth $h$, at most $2^h$ parameter vectors are recovered correctly. Thus $M$ queries are necessary in the worst case for exact library identification.

*Proof.* For (i), select $m$ linearly independent rows by Gaussian elimination on the known $B$ and restrict $B$ to this invertible square submatrix. For each selected word write $A_p=A_{w_p}$ and $Q_p=Q_{w_p}$. At the origin the sign is $(-1)^{Q_p(0_q)}$. Multiplying it by the sign at $(e_r,0_q)$ gives $(-1)^{(A_p)_r}$ by [(2.6)](#eq-word). In each shift coordinate $A_p=\bigoplus_j B_{pj}a_j$, so $a=B^{-1}A$. With all $k$ rows, any left inverse $B^-B=I_m$ gives the same formula $a_j=\bigoplus_{p=0}^{k-1}B^-_{jp}A_p$. The recovered shifts determine every $A_{p,<r}$.

The remaining probes at $(0_q,x)$, $0<|x|\le t$, supply $Q_p(x)$. The origin is already known. Theorem [3.2](#thm-shift-top) gives $Q_p\in\mathrm{RM}(t,q)$, and Theorem [3.1](#thm-moebius) determines its coefficients. Descend from $d=t$ to $0$. Suppose the parts $P_j^{>d}=\bigoplus_{|S|>d}\mu(P_j)(S)x^S$ have been recovered. Initially they vanish. Form the residual phase

<a id="eq-residual"></a>

$$
Q_p^{[d]}(x)=Q_p(x)\oplus
 \bigoplus_{r=1}^{L_p}P_{j_{p,r}}^{>d}(x\oplus A_{p,<r}).
\tag{3.4}
$$

It is the word phase for $P_j\oplus P_j^{>d}$ with the original shifts, so has degree at most $d$. For each $|s|=d$, [(3.2)](#eq-top) gives $\mu(Q_p^{[d]})(s)=\bigoplus_j B_{pj}\mu(P_j)(s)$. Applying $B^{-1}$ determines the entire layer and establishes the induction hypothesis at $d-1$. After the constant coefficients are found, inversion recovers every $P_j(x)$. Equal observations therefore reconstruct equal libraries. Per word one uses one origin, $q$ additional frequencies, and $D_t-1$ further spatial addresses. This gives [(3.3)](#eq-bits) even at $q=0$ or $m=0$.

For (ii), a component $c_j=1$ changes that gate's phase at every input. The perturbation of $Q_p(x)$ is $\bigoplus_j B_{pj}c_j=0$ independently of $x$, since the shifts are unchanged. Equation [(2.6)](#eq-word) gives equality at every address. For (iii), a depth-zero tree has one leaf. At depth $h>0$ its two subtrees each have at most $2^{h-1}$ leaves by induction. Each leaf outputs one parameter vector and can be correct for at most one. Recovery of the $2^M$ possible libraries requires $2^h\ge2^M$. ∎

Figure [2](#fig-rm-peeling) displays the queries and the successive systems with matrix $B$. The query addresses are fixed before observing any answers. The word lengths can affect the work of computing the prefix shifts and residuals.

<a id="fig-rm-peeling"></a>

The input consists of unknown gates $(a_j,P_j)\in V\times\mathrm{RM}(t,q)$ and the terminal signs of known words $w_p$ of lengths $L_p$. Select $m$ words with invertible parity matrix $B$.

| Stage | Addresses per word | Recovered data |
|---|---|---|
| 1. Shifts | $(0_q,0_q)$ and $(e_r,0_q)$ for $0\le r<q$ | $q$ sign differences yield $A$. Solving $Ba=A$ gives the gate shifts and hence the prefixes $A_{p,<r}$. |
| 2. Phases | $(0_q,x)$ for $0<\lvert x\rvert\le t$ | The $D_t-1$ new values complete $\mu(Q_{w_p})$. Removing known translated layers gives $\mu(Q_p^{[d]})(s)=\bigoplus_jB_{pj}\mu(P_j)(s)$ at $\lvert s\rvert=d$, for $d=t,\ldots,0$. |

The $m[1+q+(D_t-1)]=m(q+D_t)$ binary answers attain the decision-tree lower bound.

**Figure 2.** Top-down identification from the ends of words of arbitrary lengths $L_p$. The shifts determine each intermediate address $A_{p,<r}$, including its dependence on gate order. On the first layer $Q_p^{[t]}=Q_{w_p}$. At later layers $Q_p^{[d]}$ is the residual word phase. The origin is queried once per word. [Vector figure in the PDF](paper.pdf#page=7)

<a id="prop-rm-dist"></a>

**Proposition 3.4 (Minimum chart separation).** If $0\le t\le q$, distinct gates with phases in $\mathrm{RM}(t,q)$ differ on at least $\min(2^{2q-1},4^q2^{-t})$ Weyl entries. For $1\le t\le q$ the minimum is $4^q2^{-t}$.

*Proof.* The signs differ exactly when $\langle u,a\oplus a'\rangle_2\oplus P(x)\oplus P'(x)=1$. If $a\ne a'$, pairing frequencies along a coordinate on which the shifts differ gives $2^{q-1}$ differences at each $x$, hence $2^{2q-1}$ in total. For equal shifts, put $f=P\oplus P'$. Every nonzero value of $f$ contributes $2^q$ differing entries.

For completeness, a nonzero degree-at-most-$t$ Boolean polynomial on $q$ variables has weight at least $2^{q-t}$ [[17](#ref-macwilliamssloane1977)]. Indeed choose a monomial $x^S$ of maximal degree $d\le t$ with coefficient one. On fixing the variables outside $S$, its coefficient stays one, since no strict superset of $S$ occurs. By [(3.1)](#eq-mobius) the parity of the restricted function on the $S$-cube is one, so each of the $2^{q-d}$ disjoint cubes contains at least one nonzero value. This proves the bound, including $d=0$. A single degree-$t$ monomial has weight exactly $2^{q-t}$ and attains the equal-shift bound. For $t\ge1$ that bound is the smaller one. When $t=0<q$ a shift difference attains half the chart. When $q=t=0$ the two signs differ at the sole address. ∎

<a id="sec-hadamard"></a>

## 4. Identification across a single Hadamard

<a id="sec-twopath"></a>

### 4.1. The two-path interference law

Fix $q\ge1$ and a wire $0\le r<q$. Write $e=e_r$, $Z_r=Z_e$, $X_r=X_e$, and use the integer operator $\widetilde H^{(r)}=Z_r+X_r=\sqrt2\,H^{(r)}$. These conventions keep every observed entry integral. In the sandwich $W=U_{a_1,P_1}\widetilde H^{(r)}U_{a_2,P_2}$ the right gate acts first. Put $y=x\oplus a_2$ and define

<a id="eq-routing"></a>

$$
\begin{aligned}
 \Delta_r(x)&=y_r\oplus P_1(y)\oplus P_1(y\oplus e),\\
 \Phi_W(u,x)&=\langle u,a_1\oplus a_2\rangle_2\oplus P_2(x)\oplus y_r\oplus P_1(y).
 \end{aligned}
\tag{4.1}
$$

Here $\Delta_r$ is a bit indexing interference support, whereas $\Delta_2(w)$ in Section [2](#sec-chart) measures the defect of a rail cell.

<a id="thm-butterfly"></a>

**Theorem 4.1 (Right butterfly and interference).** The unscaled Hadamard satisfies $(\widetilde H^{(r)})^2=2I_N$. For every integer matrix $T$ and arbitrary Boolean phases in $W$, one has

<a id="eq-butterfly"></a>

$$
K_{T\widetilde H^{(r)}}(u,x)
   =(-1)^{x_r}K_T(u,x)+(-1)^{u_r}K_T(u,x\oplus e),
\tag{4.2}
$$

<a id="eq-interference"></a>

$$
K_W(u,x)=
 \begin{cases}
   2(-1)^{\Phi_W(u,x)}, & u_r=\Delta_r(x),\\
   0, & u_r\ne\Delta_r(x).
 \end{cases}
\tag{4.3}
$$

*Proof.* On a basis vector $Z_r$ multiplies by $(-1)^{x_r}$ and $X_r$ flips $x_r$. Thus both square to $I_N$ and $Z_rX_r=-X_rZ_r$. Squaring their sum gives $2I_N$. Linearity of the chart and [(2.5)](#eq-right), first for $Z_r$ and then for $X_r$, gives [(4.2)](#eq-butterfly). Distributing the sandwich gives a sum of two signed translations,

$$
W=U_{a_1\oplus a_2,Q^{(0)}}+U_{a_1\oplus a_2\oplus e,Q^{(1)}},
 \quad
 \begin{aligned}
 Q^{(0)}(x)&=P_2(x)\oplus y_r\oplus P_1(y),\\
 Q^{(1)}(x)&=P_2(x)\oplus P_1(y\oplus e).
 \end{aligned}
$$

The first chart sign is $(-1)^{\Phi_W(u,x)}$. The second differs by $(-1)^{u_r\oplus\Delta_r(x)}$. Their sum is the first sign times $1+(-1)^{u_r\oplus\Delta_r(x)}$, proving [(4.3)](#eq-interference). ∎

<a id="sec-gauges"></a>

### 4.2. Blind slices and equivalent factorizations

For $t\ge1$ write $G_t=\{U_{a,P}:a\in V,\ P\in\mathrm{RM}(t,q)\}$. To see that it is a group, observe that the product of $U_{a,P}$ and $U_{b,S}$ has shift $a\oplus b$ and phase $S\oplus\tau_bP$, and $U_{a,P}^{-1}=U_{a,\tau_aP}$. Closure follows from Theorem [3.2](#thm-shift-top). Factorizations are ordered pairs in $G_t^2$, with global signs retained.

<a id="thm-gauge"></a>

**Theorem 4.2 (Single-slice blindness and the monomial stabilizer).** For $q\ge1$ and the chosen wire $r$, the following two ambiguities occur.

(i) Every fixed frequency slice vanishes on exactly half of $V$. For $P_1=0$, $a_2=0_q$ and any fixed $a_1$, the alternatives $P_2=0$ and $P'_2(x)=x_r$ in $\mathrm{RM}(1,q)$ give distinct operators with identical $u=0_q$ slices.

(ii) The full operator is invariant under each of the following transformations of $(a_1,P_1,a_2,P_2)$. Set $\ell_r(y)=y_r$. The two Pauli interchanges give, respectively,

<a id="eq-pauligauges"></a>

$$
\begin{aligned}
 &(a_1\oplus e,\ \tau_eP_1,\ a_2,\ P_2\oplus\tau_{a_2}\ell_r),\\
 &(a_1,\ P_1\oplus\ell_r,\ a_2\oplus e,\ P_2).
 \end{aligned}
\tag{4.4}
$$

For $c_r=0$ and $\tau_e R=R$, the wire-free transformation gives

<a id="eq-freegauge"></a>

$$
(a_1\oplus c,\ \tau_c(P_1\oplus R),\ a_2\oplus c,\ P_2\oplus\tau_{a_2}R).
\tag{4.5}
$$

These identities hold for arbitrary Boolean phases. Within $G_t^2$, take $R\in\mathrm{RM}(t,q-1)$ on the other wires. For every $t\ge1$ these transformations generate the full stabilizer in the signed-translation gate family. The group is non-abelian and acts freely and transitively on each factorization fiber. The fiber size and the base-two logarithm of the number of distinct operators are

<a id="eq-fiber"></a>

$$
2^{q+1+D_{t,q-1}},\qquad
 2(q+D_{t,q})-(q+1+D_{t,q-1})=(q-1)+D_{t,q}+D_{t-1,q-1}.
\tag{4.6}
$$

*Proof.* In [(4.1)](#eq-routing) the derivative $P_1(y)\oplus P_1(y\oplus e)$ is unchanged when $y$ is replaced by $y\oplus e$. The term $y_r$ changes, so $\Delta_r(x\oplus e)=1\oplus\Delta_r(x)$. Each pair $\{x,x\oplus e\}$ therefore contributes one zero on any fixed frequency slice. For the two phases in (i), $\Delta_r(x)=x_r$. At $u=0_q$ the chart is zero for $x_r=1$ and equals $2$ for $x_r=0$ in both cases. At $(e,e)$ the two entries are $-2(-1)^{a_{1,r}}$ and $2(-1)^{a_{1,r}}$, so the operators differ.

For (ii) use the normalized $H=H^{(r)}$, for which $H^2=I_N$. Equality of two sandwiches is equivalent to the existence of $G=U'_2U_2^{-1}\in G_t$ with

$$
U'_2=G U_2,\qquad U'_1=U_1 H G^{-1}H.
$$

Thus the possible right factors form the group $\{G\in G_t:HGH\in G_t\}$. The identities $HZ_rH=X_r$ and $HX_rH=Z_r$ follow by multiplication using $Z_rX_r=-X_rZ_r$. Taking $G=Z_r,X_r$ gives the two lines of [(4.4)](#eq-pauligauges) by the product rule. A gate $G=U_{c,R}$ with $c_r=0$ and $\tau_eR=R$ commutes with both $Z_r$ and $X_r$. Inserting $G^{-1}$ on the left and $G$ on the right gives [(4.5)](#eq-freegauge). These three identities use no degree restriction.

To prove completeness, write an input as $(b,z)$, with $b$ on wire $r$, and write a general $G=U_{\beta e\oplus c,S}$ with $c_r=0$ and

$$
S(b,z)=R(z)\oplus bD(z),\quad R(z)=S(0,z),\quad
 D(z)=S(0,z)\oplus S(1,z).
$$

At each $z$, $G$ shifts $z$ by $c$ and acts on the remaining bit as $(-1)^{R(z)}X_r^\beta Z_r^{D(z)}$. Conjugating the bit by $H$ gives $(-1)^{R(z)}Z_r^\beta X_r^{D(z)}$. Its output address is $(b\oplus D(z),z\oplus c)$. It lies in the translation family precisely when $D(z)=\alpha$ is constant. Necessity follows from the output address, and sufficiency follows since the new phase $R(z)\oplus\beta(b\oplus\alpha)$ has degree at most $t$ for $t\ge1$. If $D$ varies, conjugation still yields a signed permutation, but the shift of the $r$-bit depends on $z$. The permitted $G$ thus have unique data $(\beta,c,\alpha,R)$ with $R\in\mathrm{RM}(t,q-1)$. Their factorization into $X_r^\beta$, $Z_r^\alpha$ and $U_{c,R}$ gives the listed generators (in that order). The first two anticommute, and the signs distinguish their two products.

The right factor $G=U'_2U_2^{-1}$ is unique, so this action is free. The equivalence above proves transitivity on each fiber. There are $2\cdot 2^{q-1}\cdot2\cdot2^{D_{t,q-1}}$ choices. Dividing $|G_t|^2=2^{2(q+D_{t,q})}$ by this number and using $D_{t,q}=D_{t,q-1}+D_{t-1,q-1}$ proves [(4.6)](#eq-fiber). ∎

<a id="sec-anchor"></a>

### 4.3. Recovery with a known right gate

An anchor supplies the full signed gate $U_2$, for example from words containing only signed translations as in Theorem [3.3](#thm-boundary-id). Figure [3](#fig-hadamard-dichotomy) displays the two observations that resolve interference for each input.

<a id="fig-hadamard-dichotomy"></a>

For the $Z_{e_r}$ and $X_{e_r}$ path signs $z,h$ at $(u_0,x)$, let $\eta=(a_1\oplus a_2)_r$ and $k_i=K_W(u_0\oplus i e_r,x)$. The butterfly and its two possible supports are

$$
\begin{pmatrix}k_0\\(-1)^\eta k_1\end{pmatrix}=
\begin{pmatrix}1&1\\1&-1\end{pmatrix}\begin{pmatrix}z\\h\end{pmatrix},
\qquad
\begin{array}{c|cc}
\Delta_r(x)&k_0&k_1\\\hline
0&\pm2&0\\
1&0&\pm2
\end{array}
$$

At $u=0_q$, inputs with $\Delta_r(x)=1$ are blind. Unanchored fibers have $2^{q+1+D_{t,q-1}}$ factorizations for $t\ge1$. The identities $k_0^2+k_1^2=4$ and $k_0k_1=0$ distinguish routing and sign. Given $U_2$ and $t\ge1$, sharp minimax recovery uses $2(q+D_{t,q-1})$ predetermined or $q+D_{t,q}$ adaptive probes.

**Figure 3.** A single unscaled Hadamard between $U_1$ and $U_2$. The two paths add on the graph $u_r=\Delta_r(x)$ and cancel off it. The occupied member of a doublet gives the routing bit. Its sign gives the constructive value of $\Phi_W$. For $P_1=0$ and $a_2=0_q$ the blind set at $u=0_q$ is the half-space $x_r=1$. [Vector figure in the PDF](paper.pdf#page=9)

<a id="thm-doublet-id"></a>

**Theorem 4.3 (Paired frequencies and anchored uniqueness).** Let $(u_0)_r=0$ and put $k_i=K_W(u_0\oplus i e,x)$ for $i\in\{0,1\}$. The doublet satisfies

<a id="eq-doublet"></a>

$$
k_0^2+k_1^2=4,\qquad k_0k_1=0,\qquad
 k_0+k_1=2(-1)^{\Phi_W(u_0\oplus\Delta_r(x)e,x)} .
\tag{4.7}
$$

It gives $\Delta_r(x)=\mathbf{1}_{k_0=0}$ and the constructive phase. If $t\ge1$, $U_2$ is known and $U_1,U_2\in G_t$, then $2(D_t+q-1)=O(q+D_t)$ predetermined scalar probes determine every bit of $a_1$ and all $2^q$ values of $P_1$. They consist of $D_t$ doublets based at $(0_q,x)$ for $|x|\le t$ and $q-1$ doublets based at $(e_s,0_q)$ for $s\ne r$.

*Proof.* The two frequencies have opposite $r$-bits. Equation [(4.3)](#eq-interference) gives one zero and one entry of magnitude two at the frequency with $r$-bit $\Delta_r(x)$. This proves all parts of [(4.7)](#eq-doublet).

At base frequency $0_q$ the occupied member and its sign determine $\Delta_r(x)$ and

<a id="eq-theta"></a>

$$
\theta(x)=\Phi_W(\Delta_r(x)e,x)
  =(a_{1,r}\oplus a_{2,r})\Delta_r(x)\oplus P_2(x)\oplus y_r\oplus P_1(y),
 \qquad y=x\oplus a_2 .
\tag{4.8}
$$

The derivative of $P_1$ has degree at most $t-1$, so [(4.1)](#eq-routing) gives $\deg\Delta_r\le\max(1,t-1)\le t$. The coefficient of $\Delta_r$ in [(4.8)](#eq-theta) is a constant. Thus both $\Delta_r$ and $\theta$ lie in $\mathrm{RM}(t,q)$ and are determined everywhere by their values on the low-weight ball. With $x=y\oplus a_2$, the known anchor gives

<a id="eq-psi"></a>

$$
\Psi(y)=\theta(x)\oplus a_{2,r}\Delta_r(x)\oplus P_2(x)\oplus y_r
        =P_1(y)\oplus a_{1,r}\Delta_r(y\oplus a_2).
\tag{4.9}
$$

Now $\Delta_r(a_2)=P_1(0_q)\oplus P_1(e)$ and $\Delta_r(a_2\oplus e)=1\oplus\Delta_r(a_2)$. Adding the two instances of [(4.9)](#eq-psi) at $0_q$ and $e$ therefore gives

$$
a_{1,r}=\Psi(0_q)\oplus\Psi(e)\oplus\Delta_r(a_2),\qquad
 P_1(y)=\Psi(y)\oplus a_{1,r}\Delta_r(y\oplus a_2).
$$

For $s\ne r$, compare the occupied sign in the doublet based at $(e_s,0_q)$ with that in the origin doublet. Their exponents differ by $\langle e_s,a_1\oplus a_2\rangle_2=a_{1,s}\oplus a_{2,s}$. The known $a_{2,s}$ gives $a_{1,s}$. This determines all parameters, hence also $\Phi_W$ in [(4.1)](#eq-routing). The $D_t+q-1$ doublets use exactly twice as many scalar entries. ∎

<a id="rem-degree"></a>

**Remark 2 (Degree at the affine endpoint).** An earlier proof assigned degree at most $t-1$ to the routing bit itself. That bound applies to the derivative in [(4.1)](#eq-routing). At $t=1$, $P_1=0$ and $a_2=0_q$ give $\Delta_r(x)=x_r$. The low-weight reconstruction uses the valid bound $\deg\Delta_r\le t$.

Isolating the coordinate on wire $r$ removes the remaining slack in the doublet schedule and yields exact minimax query complexities for both predetermined and adaptive learners. Write $y=x\oplus a_2=b e\oplus\iota(z)$ with $b=y_r\in\mathbb{F}_2$ and $z\in\mathbb{F}_2^{q-1}$ on the other $q-1$ wires. Every $P_1\in\mathrm{RM}(t,q)$ decomposes uniquely as

<a id="eq-p1-split"></a>

$$
\begin{aligned}
 P_1(b,z)&=R(z)\oplus b D(z),\qquad R(z)=P_1(0,z)\in\mathrm{RM}(t,q-1),\\
 D(z)&=P_1(0,z)\oplus P_1(1,z)\in\mathrm{RM}(t-1,q-1).
\end{aligned}
\tag{4.10}
$$

<a id="lem-decoupling"></a>

**Lemma 2 (Constructive support-phase decoupling).** Under the decomposition [(4.10)](#eq-p1-split), the routing bit is $\Delta_r(x)=b\oplus D(z)$. At every pair $(u,x)$ on the constructive support $u_r=\Delta_r(x)$, the constructive phase exponent satisfies

<a id="eq-decoupled-phase"></a>

$$
\Phi_W(u,x)=\langle u,a_1\oplus a_2\rangle_2\oplus P_2(x)\oplus u_r b\oplus R(z).
\tag{4.11}
$$

In particular, on the constructive support the exponent $\Phi_W(u,x)$ depends on $(a_1,R)$ and is independent of the derivative polynomial $D$.

*Proof.* Substituting [(4.10)](#eq-p1-split) into [(4.1)](#eq-routing) gives $\Delta_r(x)=b\oplus D(z)$. On the constructive branch $u_r=b\oplus D(z)$, one has $D(z)=b\oplus u_r$, whence $b\oplus P_1(b,z)=b\oplus R(z)\oplus b(b\oplus u_r)=R(z)\oplus u_r b$ because $b^2=b$ in $\mathbb{F}_2$. Inserting this identity into [(4.1)](#eq-routing) yields [(4.11)](#eq-decoupled-phase). ∎

<a id="thm-sharp-single-h"></a>

**Theorem 4.4 (Optimal adaptive and predetermined anchored recovery).** Fix $q\ge1$, $t\ge1$, a wire $0\le r<q$, and a known right gate $U_{a_2,P_2}\in G_t$. Over all unknown left gates $U_{a_1,P_1}\in G_t$ in $W=U_{a_1,P_1}\widetilde H^{(r)}U_{a_2,P_2}$, the worst-case scalar-query complexities of exact parameter recovery are

<a id="eq-single-h-opt"></a>

$$
Q_{\mathrm{nonadapt}}^*(q,t)=2(q+D_{t,q-1}),\qquad
Q_{\mathrm{adapt}}^*(q,t)=q+D_{t,q}.
\tag{4.12}
$$

For $q\ge2$ and $t\ge2$, the predetermined bound saves $2(D_{t-1,q-1}-1)>0$ scalar probes relative to Theorem [4.3](#thm-doublet-id), while the two bounds coincide at $4q$ when $t=1$.

*Proof.* We establish the two upper bounds and the two matching lower bounds in turn.

*Predetermined upper bound.* Fix the $q+D_{t,q-1}$ frequency-input doublets consisting of: (a) the $D_{t,q-1}$ slice doublets $\{(0_q,\iota(z)\oplus a_2),(e,\iota(z)\oplus a_2)\}$ for $z\in\mathbb{F}_2^{q-1}$ with $|z|\le t$, (b) one wire-$r$ doublet $\{(0_q,e\oplus a_2),(e,e\oplus a_2)\}$ at $y=e$, and (c) the $q-1$ off-wire doublets $\{(e_s,a_2),(e_s\oplus e,a_2)\}$ for $s\ne r$ at $y=0_q$. This schedule uses $2(q+D_{t,q-1})$ predetermined scalar queries. On each doublet in (a), $b=0$ so $\Delta_r=D(z)$ and Lemma [2](#lem-decoupling) gives the constructive exponent $\langle\Delta_r e,a_1\oplus a_2\rangle_2\oplus P_2(x)\oplus R(z)$. Subtracting the known terms $a_{2,r}D(z)\oplus P_2(x)$ yields both $D(z)$ for all $|z|\le t$ (which determines $D\in\mathrm{RM}(t-1,q-1)$ everywhere since $t-1\le t$) and $S(z)=R(z)\oplus a_{1,r}D(z)$ for all $|z|\le t$. On the doublet in (b), $b=1$ and $z=0_{q-1}$, so $\Delta_r=1\oplus D(0_{q-1})$. When $D(0_{q-1})=0$, the constructive entry lies at $u=e$ with exponent $a_{1,r}\oplus a_{2,r}\oplus P_2(e\oplus a_2)\oplus 1\oplus R(0_{q-1})$, and combining this with $S(0_{q-1})=R(0_{q-1})$ determines $a_{1,r}$. When $D(0_{q-1})=1$, the constructive entry lies at $u=0_q$ with exponent $P_2(e\oplus a_2)\oplus R(0_{q-1})$, which gives $R(0_{q-1})$ and hence $a_{1,r}=S(0_{q-1})\oplus R(0_{q-1})$. Knowing $a_{1,r}$ and $D$ recovers $R(z)=S(z)\oplus a_{1,r}D(z)$ for all $|z|\le t$, determining $R\in\mathrm{RM}(t,q-1)$ everywhere. On each doublet in (c), comparing the constructive exponent at $u_0=e_s$ with $R(0_{q-1})$ and $a_{1,r}$ extracts $a_{1,s}$ for every $s\ne r$.

*Predetermined lower bound.* Consider the two subfamilies $\mathcal{F}_0=\{U_{a_1,R(z)}\}$ ($D\equiv 0$) and $\mathcal{F}_1=\{U_{a_1,R(z)\oplus b}\}$ ($D\equiv 1$), where $a_1\in V$ and $R\in\mathrm{RM}(t,q-1)$ (valid since $t-1\ge0$). Every operator in $\mathcal{F}_0$ is supported on $\mathcal{S}_0=\{(u,x):u_r=y_r\}$ and vanishes on $\mathcal{S}_1=\{(u,x):u_r=1\oplus y_r\}$, whereas every operator in $\mathcal{F}_1$ is supported on $\mathcal{S}_1$ and vanishes on $\mathcal{S}_0$. Within $\mathcal{F}_\varepsilon$ ($\varepsilon\in\{0,1\}$), all $2^{q+D_{t,q-1}}$ parameter pairs produce distinct operators because $\widetilde H^{(r)}U_{a_2,P_2}$ is invertible, and every query in $\mathcal{S}_\varepsilon$ takes only the two values $\pm2$. Any predetermined query set $\mathcal{Q}$ that distinguishes $\mathcal{F}_\varepsilon$ must therefore satisfy $|\mathcal{Q}\cap\mathcal{S}_\varepsilon|\ge q+D_{t,q-1}$ by the binary pigeonhole bound. Because $\mathcal{S}_0\cap\mathcal{S}_1=\emptyset$, we obtain $|\mathcal{Q}|\ge|\mathcal{Q}\cap\mathcal{S}_0|+|\mathcal{Q}\cap\mathcal{S}_1|\ge 2(q+D_{t,q-1})$.

*Adaptive upper bound.* Stage 1 queries $(0_q,\iota(z)\oplus a_2)$ for all $z\in\mathbb{F}_2^{q-1}$ with $|z|\le t-1$ ($D_{t-1,q-1}$ queries). Here $b=0$, so $K_W(0_q,\iota(z)\oplus a_2)=0$ holds if and only if $D(z)=1$. These zero tests determine $D\in\mathrm{RM}(t-1,q-1)$ everywhere by Theorem [3.1](#thm-moebius). Moreover, whenever $D(z)=0$, the Stage 1 answer is nonzero and [(4.11)](#eq-decoupled-phase) already gives $R(z)$ at no additional query cost. Stage 2 queries $(0_q,D(z)e\oplus\iota(z)\oplus a_2)$ for those $|z|\le t-1$ with $D(z)=1$ and for all $|z|=t$. At each such point $b=D(z)$, so $\Delta_r=D(z)\oplus D(z)=0=u_r$ and $u_r b=0$, giving a guaranteed $\pm2$ entry whose sign yields $R(z)$ directly. Stage 2 uses at most $D_{t-1,q-1}+\binom{q-1}{t}=D_{t,q-1}$ queries (attained when $D\equiv 1$) and completes $R(z)$ on $|z|\le t$, determining $R\in\mathrm{RM}(t,q-1)$. Stage 3 recovers $a_1$ in $q$ guaranteed nonzero queries: $(e_s,D(0_{q-1})e\oplus a_2)$ for $s\ne r$ (where $u_r=0=\Delta_r$) and $(e,(1\oplus D(0_{q-1}))e\oplus a_2)$ for $s=r$ (where $u_r=1=\Delta_r$). Using Pascal's identity $D_{t-1,q-1}+D_{t,q-1}=D_{t,q}$, the total query count is at most $q+D_{t,q}$.

*Adaptive lower bound.* Parameterize $D$ by its ANF vector $\alpha\in\mathbb{F}_2^{M_D}$ ($M_D=D_{t-1,q-1}$) and $(a_1,R)$ by $\beta\in\mathbb{F}_2^{M_\theta}$ ($M_\theta=q+D_{t,q-1}$). At any query $(u,x)$, both the routing equality $u_r=b\oplus D(z)$ and the constructive sign bit in [(4.11)](#eq-decoupled-phase) are $\mathbb{F}_2$-affine functionals, say $\varphi(\alpha)=c_1$ on $\mathbb{F}_2^{M_D}$ and $\psi(\beta)=c_2$ on $\mathbb{F}_2^{M_\theta}$. We maintain an adversary state $A_D\times A_\theta$ where $A_D\subseteq\mathbb{F}_2^{M_D}$ and $A_\theta\subseteq\mathbb{F}_2^{M_\theta}$ are nonempty affine subspaces, initially of total dimension $M_D+M_\theta=q+D_{t,q}$. If $\varphi$ is nonconstant on $A_D$, an affine hyperplane splits $A_D$ into two affine cosets of dimension $\dim A_D-1$, and answering $0$ transitions to the coset where $u_r\ne b\oplus D(z)$ while leaving $A_\theta$ unchanged (total dimension drops by $1$). If $\varphi$ is constant on $A_D$ and takes the destructive value, answering $0$ leaves $A_D\times A_\theta$ unchanged. If $\varphi$ is constant on $A_D$ and takes the constructive value, then either $\psi$ is constant on $A_\theta$ (no dimension drop) or $\psi$ splits $A_\theta$ into two affine cosets of dimension $\dim A_\theta-1$ corresponding to answers $+2$ and $-2$ (total dimension drops by $1$). After $Q$ adaptive queries, a surviving affine product subspace of dimension at least $q+D_{t,q}-Q$ remains consistent with the transcript. Unique identification requires dimension zero, forcing $Q\ge q+D_{t,q}$. ∎

<a id="sec-multihadamard"></a>

## 5. Multi-Hadamard Path Sums, Observability, and Seam Gauges

<a id="sec-quad-path"></a>

### 5.1. Quadratic path compilation, radical injectivity, and symplectic elimination

Consider a chronological mixed circuit $W=M_L\cdots M_2 M_1$ on $q$ wires composed of signed translations $U_{a_g,P_g}$ and $h\ge0$ unscaled single-wire Hadamard gates $\widetilde H^{(r_1)},\dots,\widetilde H^{(r_h)}$. Writing each Hadamard in time order as $\widetilde H^{(r_j)}=Z_{r_j}+X_{r_j}=\sum_{p_j\in\mathbb{F}_2}X_{r_j}^{p_j}Z_{r_j}^{1\oplus p_j}$ indexes the $2^h$ computational paths by $p=(p_0,\dots,p_{h-1})\in\mathbb{F}_2^h$. On input $x\in V$, let $y^{(0)}(x,p)=x$. Passing through $U_{a_g,P_g}$ adds $P_g(y)$ to the path phase and updates $y\mapsto y\oplus a_g$. Passing through the $j$-th Hadamard adds $(1\oplus p_j)y_{r_j}$ to the path phase and updates $y\mapsto y\oplus p_j e_{r_j}$. By induction on circuit depth, the wire vector at every intermediate step is an $\mathbb{F}_2$-affine function of $(x,p)$ whose $x$-linear part is the identity on $V$. Consequently the terminal output address takes the affine form

<a id="eq-terminal-endpoint"></a>

$$
y_{\mathrm{out}}(x,p)=x\oplus a\oplus E p,\qquad a\in V,\qquad E\in\mathbb{F}_2^{q\times h},
\tag{5.1}
$$

and Definition [1](#def-chart) expands every Weyl entry as the $2^h$-term exponential sum

<a id="eq-path-weyl"></a>

$$
K_W(u,x)=(-1)^{\langle u,a\rangle_2}\sum_{p\in\mathbb{F}_2^h}(-1)^{F(x,p)\oplus\langle E^\top u,p\rangle_2}.
\tag{5.2}
$$

When every translation phase satisfies $P_g\in\mathrm{RM}(2,q)$, substituting the intermediate affine wire states into quadratic monomials and into the bilinear Hadamard terms $(1\oplus p_j)y_{r_j}$ produces a joint phase $F(x,p)\in\mathrm{RM}(2,q+h)$ [[20](#ref-dehaenedemoor2003)]. Collecting terms by degree in $p$ yields

<a id="eq-joint-quad"></a>

$$
F(x,p)=c(x)\oplus\langle\ell(x),p\rangle_2\oplus Q(p),\qquad \ell(x)=Lx\oplus\ell_0,
\tag{5.3}
$$

where $c\in\mathrm{RM}(2,q)$, $L\in\mathbb{F}_2^{h\times q}$, $\ell_0\in\mathbb{F}_2^h$, and $Q\in\mathrm{RM}(2,h)$ satisfies $Q(0_h)=0$ and depends only on the circuit, independent of both $u$ and $x$. Its alternating polarization

$$
B(p,p')=Q(p\oplus p')\oplus Q(p)\oplus Q(p')
$$

is $\mathbb{F}_2$-bilinear with $B(p,p)=0$ for all $p\in\mathbb{F}_2^h$. Write $R=\{v\in\mathbb{F}_2^h:B(p,v)=0\text{ for all }p\in\mathbb{F}_2^h\}$ for the radical of $B$, $k=\dim_{\mathbb{F}_2}R$, and $r=h-k$ for the rank of $B$.

<a id="thm-quad-weyl"></a>

**Theorem 5.1 (Quadratic Weyl observability, balanced support, and symplectic reduction).** Let $W$ be a mixed circuit of $g$ gates in $G_2$ and $h$ unscaled single-wire Hadamards on $q$ wires, with path data $(a,E,c,L,\ell_0,Q)$, radical $R$, $k=\dim R$, and $r=h-k$.

(i) *Modulus and radical-offset criterion.* The polarization rank $r=2s$ is even, and for every $(u,x)\in V\times V$ one has $|K_W(u,x)|\in\{0,2^{h-r/2}\}$ with

<a id="eq-rad-criterion"></a>

$$
K_W(u,x)\ne 0
\iff
\forall v\in R,\quad Q(v)\oplus\langle Lx\oplus\ell_0\oplus E^\top u,v\rangle_2=0.
\tag{5.4}
$$

The term $Q(v)$ on $R$ can be nonzero: at $h=3$, $Q(p_0,p_1,p_2)=p_0p_1\oplus p_0p_2\oplus p_1p_2$ has $R=\{0_3,(1,1,1)\}$ with $Q(1,1,1)=1$, so $\sum_{p\in\mathbb{F}_2^3}(-1)^{Q(p)}=0$.

(ii) *Endpoint radical injectivity and balanced support.* The restriction $E|_R:R\to V$ is injective, so $\mathrm{rank}(E|_R)=k$, $0\le k\le\mathrm{rank}(E)\le\min(h,q)$, and $k\equiv h\pmod2$. Choosing a basis $v_1,\dots,v_k$ of $R$ defines $M\in\mathbb{F}_2^{k\times q}$, $N\in\mathbb{F}_2^{k\times q}$, and $b\in\mathbb{F}_2^k$ by $M_{i,\cdot}=(Ev_i)^\top$, $N_{i,\cdot}=v_i^\top L$, and $b_i=Q(v_i)\oplus\langle\ell_0,v_i\rangle_2$. The support $\mathcal{S}=\{(u,x)\in V\times V:Mu\oplus Nx=b\}$ satisfies $\mathrm{rank}(M)=\mathrm{rank}(N)=k$, every column $x$ contains $2^{q-k}$ nonzero entries, every row $u$ contains $2^{q-k}$ nonzero entries, and $|\mathcal{S}|=2^{2q-k}$.

(iii) *Symplectic pair elimination.* In $O(h^3+q^2 h+g q^2)$ bit operations and without enumerating the $2^h$ paths, iterative pair elimination reduces [(5.2)](#eq-path-weyl) to an $O(q^2)$-bit closed-form descriptor

<a id="eq-symplectic-desc"></a>

$$
K_W(u,x)=2^{h-r/2}(-1)^{S(u,x)}\mathbf{1}_{Mu\oplus Nx=b},\qquad S\in\mathrm{RM}(2,2q),
\tag{5.5}
$$

from which any individual entry $K_W(u,x)$ is evaluated in $O(q^2)$ bit operations.

*Proof.* For (i), fix $(u,x)$ and put $f(p)=Q(p)\oplus\langle w,p\rangle_2$ with $w=Lx\oplus\ell_0\oplus E^\top u$. Squaring $S_f=\sum_{p\in\mathbb{F}_2^h}(-1)^{f(p)}$ and substituting $p'=p\oplus v$ gives the classical Walsh autocorrelation identity [[17](#ref-macwilliamssloane1977), [19](#ref-carlet2021)]

$$
S_f^2=\sum_{v\in\mathbb{F}_2^h}(-1)^{f(v)}\sum_{p\in\mathbb{F}_2^h}(-1)^{B(p,v)}
     =2^h\sum_{v\in R}(-1)^{Q(v)\oplus\langle w,v\rangle_2},
$$

because $p\mapsto B(p,v)$ is linear and vanishes identically if and only if $v\in R$. On $R$, the polarization identity $Q(v\oplus v')=Q(v)\oplus Q(v')\oplus B(v,v')=Q(v)\oplus Q(v')$ shows that $v\mapsto Q(v)\oplus\langle w,v\rangle_2$ is an $\mathbb{F}_2$-linear functional on $R$. Its character sum over $R$ equals $2^k$ when that functional vanishes on $R$ and equals $0$ otherwise. Since $S_f$ is a nonzero integer whenever $S_f^2=2^{h+k}$, the exponent $h+k=2h-r$ must be even, so $r=2s$ is even and $|K_W(u,x)|=|S_f|\in\{0,2^{h-r/2}\}$, proving [(5.4)](#eq-rad-criterion). Direct evaluation on $\mathbb{F}_2^3$ verifies the witness $Q(p_0,p_1,p_2)=p_0p_1\oplus p_0p_2\oplus p_1p_2$, where seven inputs give $(-1)^{Q(p)}=-1$ or $+1$ in four-to-four cancellation.

For (ii), each translation $U_{a_g,P_g}$ is orthogonal and each unscaled Hadamard satisfies $(\widetilde H^{(r_j)})^\top\widetilde H^{(r_j)}=\widetilde H^{(r_j)}(\widetilde H^{(r_j)})^\top=2I_N$, so $W^\top W=W W^\top=2^h I_N$. Columnwise Parseval on column $x$ gives $\sum_{u\in V}K_W(u,x)^2=N(W^\top W)_{x,x}=2^{q+h}$. Expanding row $u$ likewise gives $\sum_{x\in V}K_W(u,x)^2=\sum_{x,y,z}\chi_u(y\oplus z)W_{y,x}W_{z,x}=\sum_{y,z}\chi_u(y\oplus z)(WW^\top)_{y,z}=2^h\sum_{y\in V}\chi_u(0_q)=2^{q+h}$, so every row and every column has squared $\ell_2$ energy $2^{q+h}$. By (i), every nonzero entry has square $2^{2h-r}=2^{h+k}$. Dividing $2^{q+h}$ by $2^{h+k}$ shows that for every fixed $x\in V$ there are $2^{q-k}$ frequencies $u\in V$ in $\mathcal{S}$, and for every fixed $u\in V$ there are $2^{q-k}$ inputs $x\in V$ in $\mathcal{S}$. Fixing $x=0_q$, the solution set $\{u\in V:Mu=b\oplus N 0_q\}$ is nonempty and has cardinality $2^{q-\mathrm{rank}(M)}$, whence $2^{q-\mathrm{rank}(M)}=2^{q-k}$ and $\mathrm{rank}(M)=k$. Since the rows of $M$ are $(Ev_1)^\top,\dots,(Ev_k)^\top$, these $k$ vectors are linearly independent in $V$, so $E|_R$ is injective and $k\le\mathrm{rank}(E)\le\min(h,q)$. The same cardinality identity at fixed $u=0_q$ gives $\mathrm{rank}(N)=k$, and summing $2^{q-k}$ over $V$ gives $|\mathcal{S}|=2^{2q-k}$.

For (iii), compiling the affine wire masks through $g$ quadratic gates and $h$ Hadamards takes $O(g q^2+q^2 h+h^2 q)$ bit operations. View the exponent in [(5.2)](#eq-path-weyl) as a quadratic polynomial in $(u,x,p)\in\mathbb{F}_2^{2q+h}$. While $Q$ retains a cross monomial $p_i p_j$ ($i\ne j$), write the $p_i$- and $p_j$-dependent part of the exponent as $c_{\mathrm{rest}}\oplus p_i p_j\oplus p_i A\oplus p_j B$, where $A$ and $B$ are $\mathbb{F}_2$-affine forms in all remaining variables. Summing over $(p_i,p_j)\in\mathbb{F}_2^2$ applies the algebraic identity

$$
\sum_{\alpha,\beta\in\mathbb{F}_2}(-1)^{c_{\mathrm{rest}}\oplus\alpha\beta\oplus\alpha A\oplus\beta B}
=(-1)^{c_{\mathrm{rest}}}\bigl(1+(-1)^A+(-1)^B-(-1)^{A\oplus B}\bigr)
=2(-1)^{c_{\mathrm{rest}}\oplus AB},
$$

which eliminates two path variables, multiplies the scalar prefactor by $2$, and replaces the deleted terms by the quadratic product $AB$ in $O((q+h)^2)$ operations. Repeating $s=r/2$ times eliminates $r$ path variables in $O(h(q+h)^2)=O(h^3+q^2 h)$ operations. The remaining $k=h-r$ path variables have no pairwise cross terms, so each appears purely linearly multiplied by an affine form in $(u,x)$. Summing over those $k$ variables multiplies the prefactor by $2^k$ (giving $2^{s+k}=2^{h-r/2}$) and enforces the $k$ linear constraints $Mu\oplus Nx=b$, leaving a residual quadratic phase $S(u,x)\in\mathrm{RM}(2,2q)$ of at most $D_{2,2q}=1+2q+q(2q-1)=O(q^2)$ bits, as summarized in Figure [4](#fig-multihadamard-flow)(a). ∎

<a id="fig-multihadamard-flow"></a>

| (a) Symplectic path reduction ($P_g\in\mathrm{RM}(2,q)$) | (b) Nonlocal multi-seam equivalence ($q\ge2$) |
|---|---|
| Path sum on $\mathbb{F}_2^h$: $F(x,p)=c(x)\oplus\langle\ell(x),p\rangle_2\oplus Q(p)$ | Trivial triple: $I_N\cdot\widetilde H^{(r)}\cdot I_N\cdot\widetilde H^{(r)}\cdot I_N=2I_N$ |
| Polarization $B$ ($\mathrm{rank}\,r=2s$), radical $R$ ($\dim k$): $s$ pairs $\mapsto 2^s(-1)^{AB}$, injective $E\vert_R\mapsto Mu\oplus Nx=b$ | Coupled triple (same operator $2I_N$): $\mathrm{CZ}_{r,s}\cdot\widetilde H^{(r)}\cdot I_N\cdot\widetilde H^{(r)}\cdot\mathrm{CZ}_{r,s}=2I_N$ |
| $K_W(u,x)=2^{h-r/2}(-1)^{S(u,x)}\mathbf{1}_{Mu\oplus Nx=b}$ ($O(q^2)$-bit form, $2^{q-k}$ nonzeros per row and column) | Seam push: $\frac12\widetilde H^{(r)}\mathrm{CZ}_{r,s}\widetilde H^{(r)}=\mathrm{CNOT}_{s\to r}\notin G_t$ (at $(q,t)=(2,2)$: fiber $2{,}048=2\times 1{,}024$ local orbits) |

**Figure 4.** Multi-Hadamard Weyl geometry and multi-seam gauge structure. (a) Symplectic pair elimination collapses $2^h$ paths to an $O(q^2)$-bit affine-supported quadratic form without path enumeration. (b) Across two Hadamards on wire $r$, outer $\mathrm{CZ}_{r,s}$ gates cancel through an intermediate $\mathrm{CNOT}_{s\to r}$ outside $G_t$. [Vector figure in the PDF](paper.pdf#page=14)

<a id="sec-multi-query"></a>

### 5.2. Exact query complexity for multi-Hadamard layers and known Clifford support

For a subset $S\subseteq\{0,\dots,q-1\}$ of cardinality $\mu=|S|$, put $\widetilde H_S=\prod_{r\in S}\widetilde H^{(r)}$ and consider the anchored sandwich $W=U_{a_1,P_1}\widetilde H_S U_{a_2,P_2}$ with known right gate $U_{a_2,P_2}\in G_t$ and unknown left gate $U_{a_1,P_1}\in G_t$. Right multiplication by $U_{a_2,P_2}^{-1}$ shifts $x$ by $a_2$ and removes $P_2(x)$ from the constructive phase, reducing query complexity to $U_{a_2,P_2}=I_N$. Split coordinates as $u=(u_S,u_Z)$ and $x=(x_S,x_Z)$ with $u_S,x_S\in\mathbb{F}_2^\mu$ and $u_Z,x_Z\in\mathbb{F}_2^{q-\mu}$. Expanding $(W)_{z,x}=\mathbf{1}_{z_Z=x_Z\oplus a_{1,Z}}(-1)^{P_1(z_S\oplus a_{1,S},x_Z)\oplus\langle z_S\oplus a_{1,S},x_S\rangle_2}$ in [(2.1)](#eq-chart) gives the partial Walsh factorization

<a id="eq-partial-walsh"></a>

$$
K_W\bigl((u_S,u_Z),(x_S,x_Z)\bigr)
=(-1)^{\langle u_Z,a_{1,Z}\rangle_2\oplus\langle u_S,x_S\oplus a_{1,S}\rangle_2}
 \sum_{y_S\in\mathbb{F}_2^\mu}(-1)^{P_1(y_S,x_Z)\oplus\langle u_S\oplus x_S,y_S\rangle_2}.
\tag{5.6}
$$

<a id="thm-partial-hadamard-query"></a>

**Theorem 5.2 (Anchored query complexity on partial and full Hadamard layers).** Fix $q\ge1$, $t\ge1$, $0\le\mu\le q$, $|S|=\mu$, and a known right gate $U_{a_2,P_2}\in G_t$. Over unknown $U_{a_1,P_1}\in G_t$ in $W=U_{a_1,P_1}\widetilde H_S U_{a_2,P_2}$, the minimax scalar-query complexities are as follows.

(i) *Exact formulas for all $(q,\mu,t)$.* With the convention $D_{0,n}=1$,

$$
Q_{\mathrm{adapt}}^*(q,\mu,t)=q+D_{t,q-\mu}+(2^\mu-1)D_{t-1,q-\mu},\qquad
Q_{\mathrm{nonadapt}}^*(q,\mu,t)=2^\mu\bigl(q+D_{t,q-\mu}\bigr).
$$

(ii) *Affine, single-seam, and full-layer specializations.* At $\mu=0$ both bounds equal $q+D_{t,q}$, and at $\mu=1$ they recover $q+D_{t,q}$ and $2(q+D_{t,q-1})$. At $t=1$ and $0\le\mu\le q$,

$$
Q_{\mathrm{adapt}}^*(q,\mu,1)=2^\mu+2q-\mu,\qquad
Q_{\mathrm{nonadapt}}^*(q,\mu,1)=2^\mu(2q-\mu+1).
$$

At $\mu=q$ and every $t\ge1$, $Q_{\mathrm{adapt}}^*(q,q,t)=2^q+q$ and $Q_{\mathrm{nonadapt}}^*(q,q,t)=2^q(q+1)$.

(iii) *Saturation thresholds.* One has $Q_{\mathrm{nonadapt}}^*(q,\mu,t)=2^q+q\,2^\mu$ if and only if $t\ge\max(1,q-\mu)$. For $1\le\mu<q$, one has $Q_{\mathrm{adapt}}^*(q,\mu,t)=2^q+q$ if and only if $t\ge q-\mu+1$, whereas at $t=q-\mu$ the adaptive optimum is $2^q+q-(2^\mu-1)<2^q+q$.

*Proof.* Without loss of generality take $U_{a_2,P_2}=I_N$. We prove the four bounds in (i), from which (ii) and (iii) follow immediately via $D_{0,n}=1$, $D_{t,0}=1$, $D_{t,q-1}+D_{t-1,q-1}=D_{t,q}$, and the equivalence $D_{d,n}=2^n\iff d\ge n$.

*Predetermined upper bound.* Fix the $2^\mu D_{t,q-\mu}$ slice queries $((w_S,0_{q-\mu}),(0_\mu,x_Z))$ for all $w_S\in\mathbb{F}_2^\mu$ and $|x_Z|\le t$, together with the $q\,2^\mu$ shift-ratio queries $((w_S\oplus e_i,0_{q-\mu}),(e_i,0_{q-\mu}))$ ($i\in S$) and $((w_S,e_j),0_q)$ ($j\notin S$) across all $w_S\in\mathbb{F}_2^\mu$. Because $x_S=e_i\ne0_\mu$ in the first ratio group and $u_Z=e_j\ne0_{q-\mu}$ in the second, all $2^\mu(q+D_{t,q-\mu})$ queries are distinct. By Parseval on slice $x_Z=0_{q-\mu}$, some $w_S^*\in\mathbb{F}_2^\mu$ satisfies $K_W((w_S^*,0_{q-\mu}),0_q)\ne0$. In [(5.6)](#eq-partial-walsh), the $q$ ratio queries indexed by $w_S^*$ share that nonzero Walsh factor and recover every bit of $a_1$. Multiplying the Stage 1 slice entries by $(-1)^{\langle w_S,a_{1,S}\rangle_2}$ and inverting the $\mu$-bit Walsh transform on each $|x_Z|\le t$ recovers $P_1(y_S,x_Z)$ for all $y_S\in\mathbb{F}_2^\mu$ and $|x_Z|\le t$. For each fixed $y_S$, the section $x_Z\mapsto P_1(y_S,x_Z)$ lies in $\mathrm{RM}(t,q-\mu)$, so Theorem [3.1](#thm-moebius) determines $P_1$ everywhere.

*Predetermined lower bound.* Partition any predetermined query set $\mathcal{Q}$ into the $2^\mu$ disjoint fibers $\mathcal{Q}_\gamma=\{(u,x)\in\mathcal{Q}:u_S\oplus x_S=\gamma\}$ ($\gamma\in\mathbb{F}_2^\mu$). For each fixed $\gamma$, consider the subfamily $P_1(y_S,x_Z)=R(x_Z)\oplus\langle\gamma,y_S\rangle_2$ with $a_1\in V$ and $R\in\mathrm{RM}(t,q-\mu)$, which belongs to $\mathrm{RM}(t,q)$ because $t\ge1$. By [(5.6)](#eq-partial-walsh), every operator in this subfamily vanishes outside $\mathcal{Q}_\gamma$ and takes $2^{q+D_{t,q-\mu}}$ distinct $\pm2^\mu$-valued patterns on $\mathcal{Q}_\gamma$, forcing $|\mathcal{Q}_\gamma|\ge q+D_{t,q-\mu}$ for every $\gamma$ and hence $|\mathcal{Q}|\ge 2^\mu(q+D_{t,q-\mu})$.

*Adaptive upper bound.* At $\mu=0$, Theorem [3.3](#thm-boundary-id)(i) uses $q+D_{t,q}$ queries. Assume $1\le\mu\le q$ and write $P_1(y_S,x_Z)=R(x_Z)\oplus\widetilde P(y_S,x_Z)$ with $R(x_Z)=P_1(0_\mu,x_Z)\in\mathrm{RM}(t,q-\mu)$ and $\widetilde P(0_\mu,x_Z)=0$. Every monomial of $\widetilde P$ contains at least one $y_S$ variable, so its $x_Z$-factor has degree at most $t-1$ and $x_Z\mapsto\widetilde P(y_S,x_Z)$ belongs to $\mathrm{RM}(t-1,q-\mu)$ for every $y_S\in\mathbb{F}_2^\mu$. Stage 1 queries $((w_S,0_{q-\mu}),(0_\mu,x_Z))$ across all $w_S\in\mathbb{F}_2^\mu$ and $|x_Z|\le t-1$ ($2^\mu D_{t-1,q-\mu}$ queries). Stage 2 selects a $w_S^*\in\mathbb{F}_2^\mu$ with $K_W((w_S^*,0_{q-\mu}),0_q)\ne0$ and issues the $q$ shift-ratio queries at $w_S^*$ to recover $a_1$. Unchirping and inverting Stage 1 on each slice $|x_Z|\le t-1$ yields $R(x_Z)$ on $|x_Z|\le t-1$ and recovers $\widetilde P(y_S,x_Z)$ on $|x_Z|\le t-1$, which determines $\widetilde P$ on all of $V$ by Theorem [3.1](#thm-moebius). Stage 3 iterates over the $D_{t,q-\mu}-D_{t-1,q-\mu}$ slices of weight $|x_Z|=t$ (empty when $t>q-\mu$). On each such slice, Parseval furnishes a known frequency $w_S^*(x_Z)\in\mathbb{F}_2^\mu$ at which the Walsh sum of $(-1)^{\widetilde P(\cdot,x_Z)}$ is nonzero, and one query $((w_S^*(x_Z),0_{q-\mu}),(0_\mu,x_Z))$ determines $R(x_Z)$. Theorem [3.1](#thm-moebius) then recovers $R$ everywhere in $2^\mu D_{t-1,q-\mu}+q+(D_{t,q-\mu}-D_{t-1,q-\mu})=q+D_{t,q-\mu}+(2^\mu-1)D_{t-1,q-\mu}$ total queries.

*Adaptive lower bound.* Restrict to the subfamily $\mathcal{F}_{\mathrm{lin}}$ with $P_1(y_S,x_Z)=R(x_Z)\oplus\langle\Gamma(x_Z),y_S\rangle_2$, where $a_1\in V$, $R\in\mathrm{RM}(t,q-\mu)$, and $\Gamma\in(\mathrm{RM}(t-1,q-\mu))^\mu$. Since $t\ge1$, each coordinate of $\Gamma$ has degree at most $t-1$, so $\mathcal{F}_{\mathrm{lin}}\subseteq G_t$. By [(5.6)](#eq-partial-walsh),

$$
K_W\bigl((u_S,u_Z),(x_S,x_Z)\bigr)
=2^\mu(-1)^{R(x_Z)\oplus\langle u_Z,a_{1,Z}\rangle_2\oplus\langle u_S,x_S\oplus a_{1,S}\rangle_2}
 \mathbf{1}_{u_S\oplus x_S=\Gamma(x_Z)}.
$$

Given an adaptive ternary decision tree of depth $Q$, walk from the root maintaining a nonempty surviving set $\mathcal{C}\subseteq(\mathrm{RM}(t-1,q-\mu))^\mu$ (initially all of $(\mathrm{RM}(t-1,q-\mu))^\mu$) and a nonempty affine subspace $A_\theta\subseteq\mathbb{F}_2^{q+D_{t,q-\mu}}$ for $\theta=(a_1,R)$. At a query $((u_S,u_Z),(x_S,z))$, put $w=u_S\oplus x_S$. If some $\Gamma\in\mathcal{C}$ satisfies $\Gamma(z)\ne w$, answer $0$, replace $\mathcal{C}$ by $\{\Gamma\in\mathcal{C}:\Gamma(z)\ne w\}$, and keep $A_\theta$ unchanged ($Q_0$ such steps along the walk). Otherwise every $\Gamma\in\mathcal{C}$ satisfies $\Gamma(z)=w$, so the constructive exponent is an $\mathbb{F}_2$-affine functional of $\theta$ alone: choose a consistent sign $\pm2^\mu$ whose affine preimage $A'_\theta\subseteq A_\theta$ is nonempty with $\dim A'_\theta\ge\dim A_\theta-1$, and keep $\mathcal{C}$ unchanged ($Q_1$ such steps, with $Q_0+Q_1\le Q$). At the reached leaf, every pair in $\mathcal{C}_{\mathrm{leaf}}\times A_{\theta,\mathrm{leaf}}$ is consistent with the entire transcript, so exact recovery forces $|A_{\theta,\mathrm{leaf}}|=1$ (hence $Q_1\ge q+D_{t,q-\mu}$) and $\mathcal{C}_{\mathrm{leaf}}=\{\Gamma^*\}$. Because forced-hit steps leave $\mathcal{C}$ unchanged, $\mathcal{C}_{\mathrm{leaf}}$ is cut out solely by the $Q_0$ zero-step exclusions $\Gamma(z_j)\ne w_j$ ($1\le j\le Q_0$). For each $z\in\mathbb{F}_2^{q-\mu}$, set $F_z=\{w_j\oplus\Gamma^*(z_j):1\le j\le Q_0,\ z_j=z\}\subseteq\mathbb{F}_2^\mu\setminus\{0_\mu\}$. Every nonzero $\widetilde\Gamma\in(\mathrm{RM}(t-1,q-\mu))^\mu$ satisfies $\Gamma^*\oplus\widetilde\Gamma\notin\mathcal{C}_{\mathrm{leaf}}$ and thus hits $F_z$ at some $z$. For each $v\in\mathbb{F}_2^\mu\setminus\{0_\mu\}$, let $S_v=\{z\in\mathbb{F}_2^{q-\mu}:v\in F_z\}$. If $|S_v|<D_{t-1,q-\mu}=\dim_{\mathbb{F}_2}\mathrm{RM}(t-1,q-\mu)$, the evaluation map on $S_v$ has a nonzero kernel element $f\in\mathrm{RM}(t-1,q-\mu)$ vanishing on $S_v$, and $\widetilde\Gamma(z)=f(z)v$ is nonzero yet avoids every $F_z$, a contradiction. Therefore $|S_v|\ge D_{t-1,q-\mu}$ for all $2^\mu-1$ nonzero vectors $v$, and double counting gives

$$
Q_0\ge\sum_{z\in\mathbb{F}_2^{q-\mu}}|F_z|
   =\sum_{v\in\mathbb{F}_2^\mu\setminus\{0_\mu\}}|S_v|
   \ge(2^\mu-1)D_{t-1,q-\mu},
$$

whence $Q\ge Q_0+Q_1\ge q+D_{t,q-\mu}+(2^\mu-1)D_{t-1,q-\mu}$. ∎

<a id="rem-clifford-contrast"></a>

**Remark 3 (Contrast with coherent Clifford learning).** For $t\le2$ and $\mu=q$, $W=U_{a_1,P_1}\widetilde H^{\otimes q}$ is a scaled Clifford unitary. With coherent quantum access to $W$ and $W^\dagger$, a Clifford operator on $q$ qubits is learned in $O(q)$ state queries [[21](#ref-low2009)], and forward stabilizer simulation runs in polynomial time [[12](#ref-aaronsongottesman2004)]. Theorem [5.2](#thm-partial-hadamard-query)(ii) shows that scalar Weyl-entry probing requires $2^q+q$ adaptive queries already at $t=1$, because $\widetilde H^{\otimes q}$ concentrates an affine phase into a single nonzero frequency spike. Table [1](#tab-query-regimes) collects the resolved minimax bounds.

<a id="tab-query-regimes"></a>

**Table 1.** Minimax scalar-query complexity across resolved Weyl-chart regimes on $q$ wires. In the anchored Hadamard rows, $|S|=\mu$ and $U_2\in G_t$ is known.

| Circuit / Operator Class | Parameter Regime | $Q_{\mathrm{adapt}}^*$ | $Q_{\mathrm{nonadapt}}^*$ |
|---|---|---|---|
| Deep translation library ($m$ gates) | Full parity rank, $t\ge0$ | $m(q+D_{t,q})$ | $m(q+D_{t,q})$ |
| Single Hadamard $\widetilde H^{(r)}$ | $\mu=1$, $t\ge1$ | $q+D_{t,q}$ | $2(q+D_{t,q-1})$ |
| Partial Hadamard $\widetilde H_S$, general | $0\le\mu\le q$, $t\ge1$ | $q+D_{t,q-\mu}+(2^\mu-1)D_{t-1,q-\mu}$ | $2^\mu(q+D_{t,q-\mu})$ |
| Partial Hadamard $\widetilde H_S$, affine | $0\le\mu\le q$, $t=1$ | $2^\mu+2q-\mu$ | $2^\mu(2q-\mu+1)$ |
| Full Hadamard $\widetilde H^{\otimes q}$ | $\mu=q$, $t\ge1$ | $2^q+q$ | $2^q(q+1)$ |
| Partial Hadamard saturation | $1\le\mu<q$, $t\ge q-\mu+1$ | $2^q+q$ | $2^q+q\,2^\mu$ |
| Known-support real Clifford | Support codim $k=q$ | $D_{2,q}$ | $D_{2,q}$ |
| Known-support real Clifford | Support codim $0\le k<q$ | $D_{2,2q-k}-1$ | $\ge D_{2,2q-k}-1$ |

When the balanced affine support $\mathcal{S}$ of a quadratic mixed operator is already known (for instance from circuit topology via Theorem [5.1](#thm-quad-weyl)(ii)), zero entries carry no further information and queries restrict to $\mathcal{S}$. Over the unrestricted class of signed real Clifford operators with prescribed balanced support of codimension $k$, unitarity removes one final degree of freedom whenever $k<q$.

<a id="thm-known-support"></a>

**Theorem 5.3 (Optimal adaptive recovery for real Cliffords with known support).** Fix $q\ge1$ and $0\le k\le q$, and let $\mathcal{S}\subseteq V\times V$ be a balanced affine support of codimension $k$ ($\mathrm{rank}(M)=\mathrm{rank}(N)=k$). Over the class of all real matrices $W$ satisfying $W^\top W=2^h I_N$ whose Weyl chart has the quadratic form $K_W(u,x)=2^{(h+k)/2}(-1)^{S(u,x)}\mathbf{1}_{(u,x)\in\mathcal{S}}$ with $S\in\mathrm{RM}(2,2q)$, the minimax adaptive query complexity on $\mathcal{S}$ is

<a id="eq-known-support-opt"></a>

$$
Q_{\mathrm{adapt}}^*(q,k)=
\begin{cases}
 D_{2,q}, & k=q,\\
 D_{2,2q-k}-1, & 0\le k<q.
\end{cases}
\tag{5.7}
$$

*Proof.* Invertible linear changes of coordinates on $u$ and $x$ together with affine translations bring $\mathcal{S}$ to canonical form $u_1=x_1\in\mathbb{F}_2^k$, leaving $m=q-k$ unconstrained frequency and input coordinates $u_2,x_2\in\mathbb{F}_2^m$. Multiplying by the known address chirp $\chi_u(x)$ expresses the occupied entries in coordinates $(x_1,x_2,u_2)\in\mathbb{F}_2^{q+m}$ as $2^{(h+k)/2}(-1)^{R(x_1,x_2,u_2)}$ with $R\in\mathrm{RM}(2,2q-k)$. Write

$$
R(x_1,x_2,u_2)=f(x_1,x_2)\oplus g(u_2)\oplus x_1^\top A u_2\oplus x_2^\top C u_2,
$$

where $f\in\mathrm{RM}(2,q)$, $g\in\mathrm{RM}(2,m)$ with $g(0_m)=0$, $A\in\mathbb{F}_2^{k\times m}$, and $C\in\mathbb{F}_2^{m\times m}$. By Fourier inversion [(2.2)](#eq-parseval), $W^\top W=2^h I_N$ holds if and only if for every $x=(x_1,x_2)$ and $x'=(x'_1,x'_2)$ the inner product of columns $x$ and $x'$ vanishes whenever $x\ne x'$. Support equality $u_1=x_1=x'_1$ already forces orthogonality when $x_1\ne x'_1$. When $x_1=x'_1$ and $x_2\ne x'_2$, summing over $u_2\in\mathbb{F}_2^m$ produces $\sum_{u_2}(-1)^{(x_2\oplus x'_2)^\top C u_2}$, which vanishes for all $x_2\ne x'_2$ if and only if $C\in\mathrm{GL}_m(\mathbb{F}_2)$. Every choice of $(f,g,A)\in\mathbb{F}_2^{D_{2,q}+(D_{2,m}-1)+km}$ and $C\in\mathrm{GL}_m(\mathbb{F}_2)$ defines a valid orthogonal operator (realized by a B-form real Clifford circuit [[20](#ref-dehaenedemoor2003)]).

When $k=q$ ($m=0$), $C$ is empty and all $D_{2,q}$ binary parameters of $f$ are unrestricted, giving $Q_{\mathrm{adapt}}^*(q,q)=D_{2,q}$. Assume $m=q-k\ge1$. Notice that $D_{2,q}+(D_{2,m}-1)+km+m^2=D_{2,q+m}=D_{2,2q-k}$. Querying low-weight masks on $(x_1,x_2,0_m)$, $(0_q,u_2)$, and $(e_i,0_m,e_j)$ recovers $(f,g,A)$ in $D_{2,q}+D_{2,m}-1+km$ binary queries, then queries the first $m-1$ rows of $C$ in $(m-1)m$ queries. Because $C\in\mathrm{GL}_m(\mathbb{F}_2)$, those $m-1$ rows are linearly independent and span a hyperplane $H\subset\mathbb{F}_2^m$ with a unique nonzero normal vector $\nu\in\mathbb{F}_2^m$ satisfying $r_\ell^\top\nu=0$ for $1\le\ell\le m-1$. Pick an index $j^*$ with $\nu_{j^*}=1$ and query the $m-1$ entries $C_{m,j}$ for $j\ne j^*$. Since the $m$-th row $r_m$ lies outside $H$, one has $r_m^\top\nu=1$, which determines $C_{m,j^*}=1\oplus\bigoplus_{j\ne j^*}C_{m,j}\nu_j$ without querying $(m,j^*)$. Total queries equal $D_{2,2q-k}-1$. For the lower bound, the number of valid operators is

$$
N_{\mathrm{op}}=2^{D_{2,2q-k}-m^2}\prod_{j=0}^{m-1}(2^m-2^j)
               =2^{D_{2,2q-k}}\prod_{r=1}^m(1-2^{-r}).
$$

Using $1-x>0$ and $(1-a)(1-b)>1-(a+b)$ for $a,b\in(0,1)$, induction gives $\prod_{r=1}^m(1-2^{-r})\ge\frac12\bigl(1-\sum_{r=2}^m 2^{-r}\bigr)>\frac12(1-\frac12)=\frac14$, whence $N_{\mathrm{op}}>2^{D_{2,2q-k}-2}$. Because every query on $\mathcal{S}$ is binary-valued, any adaptive decision tree of depth $Q$ distinguishes at most $2^Q$ operators, forcing $2^Q\ge N_{\mathrm{op}}>2^{D_{2,2q-k}-2}$ and therefore $Q\ge D_{2,2q-k}-1$. ∎

<a id="sec-multiseam"></a>

### 5.3. Two-boundary Clifford gauges and nonlocal multi-seam equivalences

<a id="thm-clifford-gauge"></a>

**Theorem 5.4 (Two-boundary stabilizer and quadratic symplectic formula).** Fix $q\ge1$ and $t\ge1$. Let $C\in\mathbb{R}^{N\times N}$ be an invertible core matrix and consider two-boundary factorizations $W=U_1 C U_2$ with $(U_1,U_2)\in G_t^2$.

(i) One has $U_1 C U_2=U'_1 C U'_2$ if and only if there exists $V\in\mathcal{H}_C:=G_t\cap C^{-1}G_t C$ such that $U'_2=VU_2$ and $U'_1=U_1(CVC^{-1})^{-1}$. The subgroup $\mathcal{H}_C\le G_t$ acts freely and transitively on every factorization fiber.

(ii) For a partial Hadamard layer $C=\widetilde H_S$ with $|S|=\mu$, $\mathcal{H}_{\widetilde H_S}$ consists of those $U_{a,P}\in G_t$ whose phase decomposes on $(y_S,y_Z)$ as $P(y_S,y_Z)=\langle b_S,y_S\rangle_2\oplus R(y_Z)$ with $b_S\in\mathbb{F}_2^\mu$ and $R\in\mathrm{RM}(t,q-\mu)$, so

<a id="eq-partial-h-gauge"></a>

$$
|\mathcal{H}_{\widetilde H_S}|=2^{q+\mu+D_{t,q-\mu}}.
\tag{5.8}
$$

At $\mu=q$ this stabilizer reduces to the $2^{2q+1}$-element signed Pauli group $G_1$ for every $t\ge1$.

(iii) Suppose $t=2$ and $C$ is a scaled real Clifford operator ($C^\top C=\lambda I_N$, $\lambda>0$) satisfying $C^{-1}Z_w C=\pm X_{\beta_C w}Z_{\delta_C w}$ for all $w\in V$, where $\beta_C,\delta_C\in\mathbb{F}_2^{q\times q}$. Then

<a id="eq-clifford-gauge-count"></a>

$$
|\mathcal{H}_C|=2^{2q+1+\binom{q-\mathrm{rank}(\beta_C)}{2}}.
\tag{5.9}
$$

*Proof.* For (i), invertibility of $C$ gives $U_1 C U_2=U'_1 C U'_2\iff C(U'_2U_2^{-1})C^{-1}=U_1^{-1}U'_1$. Putting $V=U'_2U_2^{-1}\in G_t$ requires $CVC^{-1}\in G_t$, that is, $V\in G_t\cap C^{-1}G_t C=\mathcal{H}_C$, and freeness follows from $VU_2=U_2\implies V=I_N$.

For (ii), normalize $H_S=2^{-\mu/2}\widetilde H_S$ so $H_S^{-1}=H_S$. For $V=U_{(a_S,a_Z),P}\in G_t$, compute $(H_S V H_S)_{(u_S,u_Z),(x_S,x_Z)}$: it vanishes unless $u_Z=x_Z\oplus a_Z$, where the $S$-block entry equals $2^{-\mu}(-1)^{\langle u_S,a_S\rangle_2}\sum_{y_S}(-1)^{P(y_S,x_Z)\oplus\langle u_S\oplus x_S,y_S\rangle_2}$. This matrix is a signed permutation in $G_t$ if and only if for each $x_Z$ the Walsh sum in $y_S$ is concentrated on a single shift $\gamma(x_Z)$ independent of $x_Z$ (forcing $P(y_S,x_Z)=\langle b_S,y_S\rangle_2\oplus R(x_Z)$ with constant $b_S=\gamma$) and the resulting phase $\langle x_S\oplus a_S,b_S\rangle_2\oplus R(x_Z)$ lies in $\mathrm{RM}(t,q)$ (forcing $R\in\mathrm{RM}(t,q-\mu)$). Counting $(a_S,a_Z)\in V$, $b_S\in\mathbb{F}_2^\mu$, and $R\in\mathrm{RM}(t,q-\mu)$ gives [(5.8)](#eq-partial-h-gauge).

For (iii), a real Clifford unitary $M$ belongs to $G_2$ if and only if $M Z_w M^{-1}=\pm Z_w$ for all $w\in V$: every $U_{a,P}\in G_2$ satisfies $U_{a,P}Z_w U_{a,P}^{-1}=(-1)^{\langle w,a\rangle_2}Z_w$, and conversely any real Clifford unitary normalizing each $\{\pm Z_w\}$ permutes computational basis states by a single translation $x\mapsto x\oplus a$ with a quadratic $\pm1$ phase. Therefore $V\in G_2$ satisfies $CVC^{-1}\in G_2$ if and only if $V$ centralizes $C^{-1}Z_w C=\pm X_{\beta_C w}Z_{\delta_C w}$ up to $\pm1$ signs for all $w\in V$. Every Pauli gate in $G_1$ ($|G_1|=2^{2q+1}$) centralizes every Pauli operator up to sign, and $G_2/G_1\cong\mathrm{Alt}_q(\mathbb{F}_2)$ via $\mathrm{CZ}_A=U_{0_q,Q_A}$ with $Q_A(x)=\bigoplus_{i<j}A_{ij}x_i x_j$. Conjugating gives $\mathrm{CZ}_A(X_{\beta_C w}Z_{\delta_C w})\mathrm{CZ}_A^{-1}=\pm X_{\beta_C w}Z_{\delta_C w}Z_{A\beta_C w}$, which equals $\pm X_{\beta_C w}Z_{\delta_C w}$ for all $w\in V$ if and only if $A\beta_C=0$. An alternating form $A\in\mathrm{Alt}_q(\mathbb{F}_2)$ vanishes on $\mathrm{colspace}(\beta_C)$ of dimension $\rho=\mathrm{rank}(\beta_C)$ if and only if in a basis extending $\mathrm{colspace}(\beta_C)$ its first $\rho$ rows and columns vanish, leaving an arbitrary element of $\mathrm{Alt}_{q-\rho}(\mathbb{F}_2)$ of dimension $\binom{q-\rho}{2}$. Multiplying by $|G_1|=2^{2q+1}$ yields [(5.9)](#eq-clifford-gauge-count). ∎

Across two or more Hadamard seams, single-seam local gauges cease to generate the full equivalence relation because an intermediate non-translation Clifford gate can propagate across the interior block and re-enter $G_t$ at a later seam, as shown in Figure [4](#fig-multihadamard-flow)(b).

<a id="thm-nonlocal-cz"></a>

**Theorem 5.5 (Incompleteness of local seam gauges across two Hadamards).** For every $q\ge2$, distinct wires $r\ne s$, and degree $t\ge2$, consider three-boundary words $W(U_1,U_2,U_3)=U_1\widetilde H^{(r)}U_2\widetilde H^{(r)}U_3$ with $(U_1,U_2,U_3)\in G_t^3$. Put $\mathrm{CZ}_{r,s}=U_{0_q,x_r x_s}\in G_2$. Then

<a id="eq-nonlocal-cz"></a>

$$
W(\mathrm{CZ}_{r,s},I_N,\mathrm{CZ}_{r,s})=W(I_N,I_N,I_N)=2I_N,
\tag{5.10}
$$

whereas $\frac12\widetilde H^{(r)}\mathrm{CZ}_{r,s}\widetilde H^{(r)}=\mathrm{CNOT}_{s\to r}\notin G_t$. Consequently $(\mathrm{CZ}_{r,s},I_N,\mathrm{CZ}_{r,s})$ lies outside the orbit of $(I_N,I_N,I_N)$ under the product of single-seam local gauge groups $\mathcal{H}_{\widetilde H^{(r)}}\times\mathcal{H}_{\widetilde H^{(r)}}$.

*Proof.* Because $(\widetilde H^{(r)})^2=2I_N$ and $\mathrm{CZ}_{r,s}^2=I_N$, one has $\mathrm{CZ}_{r,s}\widetilde H^{(r)}I_N\widetilde H^{(r)}\mathrm{CZ}_{r,s}=2\,\mathrm{CZ}_{r,s}^2=2I_N=W(I_N,I_N,I_N)$, proving [(5.10)](#eq-nonlocal-cz). On computational basis vectors, $\mathrm{CZ}_{r,s}|x\rangle=(-1)^{x_r x_s}|x\rangle$: when $x_s=0$ it acts as the identity and $\frac12\widetilde H^{(r)}I_N\widetilde H^{(r)}|x\rangle=|x\rangle$, whereas when $x_s=1$ it acts as $Z_r$ and $\frac12\widetilde H^{(r)}Z_r\widetilde H^{(r)}|x\rangle=X_r|x\rangle=|x\oplus e_r\rangle$. Hence $\frac12\widetilde H^{(r)}\mathrm{CZ}_{r,s}\widetilde H^{(r)}|x\rangle=|x\oplus x_s e_r\rangle=\mathrm{CNOT}_{s\to r}|x\rangle$. Its shift $x_s e_r$ depends on $x_s$ ($0_q$ at $x=0_q$ versus $e_r$ at $x=e_s$), so $\mathrm{CNOT}_{s\to r}\notin G_t$ for every $t$. Any local two-seam gauge element $(V_1,V_2)\in\mathcal{H}_{\widetilde H^{(r)}}\times\mathcal{H}_{\widetilde H^{(r)}}$ maps $(I_N,I_N,I_N)$ to $(V_1^{-1},\widetilde V_1 V_2^{-1},\widetilde V_2)$ with $V_1\in\mathcal{H}_{\widetilde H^{(r)}}$, whereas $\mathrm{CZ}_{r,s}^{-1}=\mathrm{CZ}_{r,s}\notin\mathcal{H}_{\widetilde H^{(r)}}$. Thus the two triples lie in distinct local-gauge orbits. ∎

<a id="sec-cubic-barrier"></a>

### 5.4. Cubic path phases and the `#P`-hardness boundary

<a id="prop-cubic-barrier"></a>

**Proposition 5.6 (Cubic multi-modulus witness and `#P`-hardness).** At degree $t=3$ (realized by Toffoli-phase gates $\mathrm{CCZ}\in G_3$ [[18](#ref-shi2003)]), quadratic single-modulus geometry breaks down as follows.

(i) On $q=3$ wires with $\mathrm{CCZ}=U_{0_3,x_0 x_1 x_2}\in G_3$ and $W=\mathrm{CCZ}\cdot\widetilde H^{\otimes 3}$, the $x=0_3$ column of $K_W$ equals $(6,2,2,-2,2,-2,-2,2)$, which has two distinct nonzero magnitudes ($6$ and $2$, with $6^2+7\cdot 2^2=64=2^{q+h}$).

(ii) Exact evaluation of the single entry $K_W(0_q,0_q)$ for circuits composed of $G_3$ gates and unscaled Hadamards is $\mathrm{\#P}$-hard [[23](#ref-valiant1979), [22](#ref-montanaro2017)].

(iii) At a given query $(u,x)\in V\times V$, write $f_{u,x}(p)=F(x,p)\oplus\langle E^\top u,p\rangle_2$ for the path phase in [(5.2)](#eq-path-weyl). If $S_{\mathrm{br}}\subseteq\{0,\dots,h-1\}$ quadratizes $f_{u,x}$ in the sense that $|m\setminus S_{\mathrm{br}}|\le2$ for every monomial $m$ in the ANF of $f_{u,x}$, then branching over $p_{S_{\mathrm{br}}}\in\mathbb{F}_2^{|S_{\mathrm{br}}|}$ and eliminating pairs and radical variables on each restricted quadratic form evaluates $K_W(u,x)$ in $2^{|S_{\mathrm{br}}|}\mathrm{poly}(h,q,|f_{u,x}|)$ bit operations [[22](#ref-montanaro2017)].

*Proof.* For (i), [(5.6)](#eq-partial-walsh) at $\mu=q=3$ gives $K_W(u,0_3)=\sum_{y\in\mathbb{F}_2^3}(-1)^{y_0 y_1 y_2\oplus\langle u,y\rangle_2}=\sum_y(-1)^{\langle u,y\rangle_2}-2(-1)^{u_0\oplus u_1\oplus u_2}=8\mathbf{1}_{u=0_3}-2(-1)^{u_0\oplus u_1\oplus u_2}$, yielding $6$ at $u=0_3$ and $\pm2$ at $u\ne0_3$.

For (ii), counting independent sets $|\mathcal{I}(\Gamma)|$ of a simple graph $\Gamma=([n],E)$ with $|E|=m$ edges is $\mathrm{\#P}$-complete [[23](#ref-valiant1979)]. On $q=n+m$ wires $(v_1,\dots,v_n,y_1,\dots,y_m)$, let $P(v,y)=\bigoplus_{e=(a,b)\in E}y_e v_a v_b\in\mathrm{RM}(3,q)$, which is a product of $m$ commuting $\mathrm{CCZ}$ gates in $G_3$, and put $W=U_{0_q,P}\widetilde H^{\otimes q}$. Evaluating at $(0_q,0_q)$ gives

$$
K_W(0_q,0_q)=\sum_{v\in\mathbb{F}_2^n}\prod_{e=(a,b)\in E}\Bigl(\sum_{y_e\in\mathbb{F}_2}(-1)^{y_e v_a v_b}\Bigr)
=2^m\sum_{v\in\mathbb{F}_2^n}\prod_{e=(a,b)\in E}\mathbf{1}_{v_a v_b=0}
=2^m|\mathcal{I}(\Gamma)|.
$$

Dividing $K_W(0_q,0_q)$ by $2^m$ recovers $|\mathcal{I}(\Gamma)|$ in polynomial time.

For (iii), fixing $p_{S_{\mathrm{br}}}\in\mathbb{F}_2^{|S_{\mathrm{br}}|}$ substitutes constants for all variables in $S_{\mathrm{br}}$ in $O(|f_{u,x}|)$ operations and reduces every monomial $m$ to degree $|m\setminus S_{\mathrm{br}}|\le2$ on the remaining $h'=h-|S_{\mathrm{br}}|$ path variables. Iterative pair elimination as in the proof of Theorem [5.1](#thm-quad-weyl)(iii) followed by radical character summation evaluates each of the $2^{|S_{\mathrm{br}}|}$ restricted quadratic sums in $O(h'^3)$ operations. ∎

<a id="sec-formal"></a>

## 6. Formal Mechanization and Reproducibility

<a id="sec-kernel"></a>

### 6.1. Kernel statements and their scope

The release uses core Lean 4, pinned to `leanprover/lean4:v4.35.0`. Its 110 public theorems span five modules: `WeylChart.PhasePolyChart` (30), `WeylChart.ReedMullerPeeling` (11), `WeylChart.BoundaryIdentifiability` (25), `WeylChart.HadamardMixing` (16), and `WeylChart.MultiHadamard` (28). The axiom audit records 36 axiom-free declarations, 17 depending on `[propext]`, and 57 depending on `[propext, Quot.sound]`. No theorem depends on `Classical.choice`, `sorryAx`, or `Lean.ofReduceBool`. The sources use neither `sorry` nor `native_decide`. The project in `lean/weylchart/` includes `axcheck.lean` and its frozen output `axcheck.log`.

Table [2](#tab-lean) maps the mathematical results to their primary kernel declarations and also notes the continuous scaling, minimum-distance, subspace-rank, and subgroup-enumeration formulas proved in the text.

<a id="tab-lean"></a>

**Table 2.** Theorem-to-Lean crosswalk (`WeylChart.*`; `0` = no axioms, `P` = `[propext]`, `PQ` = `[propext, Quot.sound]`).

| Theorem / Result | Lean 4 Module | Primary Kernel Declarations | Axioms |
|---|---|---|---|
| Lemma [1](#lem-characters) | PhasePolyChart | `charSum_eq_all_q` | PQ |
| Thm. [2.1](#thm-isometry), carrier | PhasePolyChart | `weylChart_id_all_q`<br>`weylChart_pauli_basis_and_chirp_bridge_all_q` | P |
| Thm. [2.1](#thm-isometry), Parseval | PhasePolyChart | `weylChart_parseval_biorthog_all_q` | PQ |
| Thm. [2.2](#thm-native-word), action, word | PhasePolyChart | `weylChart_phaseGate_right_all_q`<br>`weylChart_word_terminal_all_q` | PQ |
| Thm. [2.3](#thm-edroh), rails | PhasePolyChart | `edroh_weylChart_defect_transport_all_q` | PQ |
| Dense witness | PhasePolyChart | `dense_matmul_false_con_witness` | 0 |
| Thm. [3.1](#thm-moebius), inversion | ReedMullerPeeling | `moebius_involution_all_q` | 0 |
| Thms. [3.1](#thm-moebius), [3.2](#thm-shift-top), ball, shift | ReedMullerPeeling | `rm_determined_by_low_weight_probes_all_q`<br>`shift_rm_and_top_degree_all_q`<br>`directional_derivative_degree_drop_all_q` | PQ |
| Thm. [3.2](#thm-shift-top), word layer | BoundaryIdentifiability | `wordPhase_top_degree_linear_all_q` | PQ |
| Thm. [3.3](#thm-boundary-id), recovery | BoundaryIdentifiability | `wordShift_from_boundary_probes_all_q`<br>`library_unique_of_invertible_B_all_q` | PQ |
| Thm. [3.3](#thm-boundary-id), converse, bound | BoundaryIdentifiability | `gauge_indistinguishable_of_singular_B_all_q`<br>`binary_tree_query_lower_bound` | PQ |
| Thm. [4.1](#thm-butterfly), two paths | HadamardMixing | `hadamard_square_eq_two_id_all_q`<br>`weylChart_hadamard_right_all_q`<br>`hadamardSandwich_eq_two_phaseGates_all_q`<br>`weylChart_hadamard_sandwich_all_q` | PQ |
| Thm. [4.2](#thm-gauge), blindness, gauges | HadamardMixing | `hadamard_single_slice_blindness_all_q`<br>`hadamard_pauli_XZ_gauge_all_q`<br>`hadamard_pauli_ZX_gauge_all_q`<br>`hadamard_wire_free_gauge_all_q` | PQ |
| Thm. [4.3](#thm-doublet-id), doublets, anchor | HadamardMixing | `hadamard_doublet_complementary_and_extract_all_q`<br>`hadamard_sandwich_unique_with_anchor_all_q` | PQ |
| Lem. [2](#lem-decoupling), decoupling | MultiHadamard | `hadamard_support_phase_decoupling_all_q` | P |
| Thm. [4.4](#thm-sharp-single-h), sharp single-H | MultiHadamard | `hadamard_sandwich_sharp_nonadaptive_unique_all_q`<br>`hadamard_sandwich_sharp_adaptive_unique_all_q`<br>`disjoint_support_nonadaptive_lower_bound`<br>`affine_product_ternary_lower_bound_all_dim` | PQ |
| Thm. [5.1](#thm-quad-weyl)(i)–(ii), Gauss | MultiHadamard | `weylChart_execMixedCircuit_eq_pathSum_all_q`<br>`weylChart_mixedCircuit_col_row_energy_all_q`<br>`quadratic_gauss_sq_rm2_all_h`<br>`radical_obstruction_cancels_rm2_all_h`<br>`triangle_radical_offset_witness` | PQ |
| Thm. [5.1](#thm-quad-weyl)(iii), pair elim. | MultiHadamard | `symplectic_pair_elim_all_q` | 0 |
| Thm. [5.2](#thm-partial-hadamard-query), partial-H | MultiHadamard | `hidden_spike_ternary_lower_bound_all_dim`<br>`indexed_disjoint_support_nonadaptive_lower_bound_all_dim`<br>`multislice_rm_spike_ternary_lower_bound_all_dim` | PQ |
| Thms. [5.4](#thm-clifford-gauge), [5.5](#thm-nonlocal-cz), gauges | MultiHadamard | `two_boundary_gauge_invariance_all_q`<br>`two_hadamard_cz_nonlocal_gauge_all_q` | PQ |
| Prop. [5.6](#prop-cubic-barrier)(i), witness | MultiHadamard | `ccz_hadamard3_weylChart_witness` | PQ |
| Text-proved clauses | Text proofs | Eq. [(2.2)](#eq-parseval) scaling, Prop. [3.4](#prop-rm-dist) distance, Thm. [5.1](#thm-quad-weyl) rank, Thm. [5.3](#thm-known-support) $\mathrm{GL}_m(\mathbb{F}_2)$ bound, Eqs. [(5.8)](#eq-partial-h-gauge)–[(5.9)](#eq-clifford-gauge-count) stabilizer sizes, Prop. [5.6](#prop-cubic-barrier)(ii)–(iii) $\mathrm{\#P}$ reduction. | n/a |

Coordinates use `BV`, `MatBV`, `bxor`, and `bdot`. In `weylChart`, the Pauli input `pauliMat` gives the chirp bridge to `wcEntry` in the atlas [[10](#ref-yang15)]. The gate and word objects are `phaseGateMat`, `execWordMat`, `evalWordShift`, and `evalWordPhase`, with `dualWeylStep` for the rails. The Boolean cube uses `bsub`, `bweight`, `moebius`, and `isRM` for order, weight, transform, and degree. Word parity is `wordParity` and the decision tree types are `BinDecisionTree` and `TernaryDecisionTree`. Mixing circuits use `hadamardWireMat`, `hadamardSandwichMat`, and `MixedGate` with `execMixedCircuit`, `circuitShift`, `endpointMap`, and `pathPhase`.

<a id="sec-replay"></a>

### 6.2. Exact arithmetic replays

<a id="fact-replays"></a>

**Fact 1 (Finite verification).** The four standard-library Python replays reproduce the outcomes in Table [3](#tab-verif) with exact integer arithmetic and linear algebra over $\mathbb{F}_2$. Every parameter recovery reported there agrees bit-for-bit with the generating circuit or operator.

In `verification/`, the four deterministic replay suites are `replay_weyl_chart_native.py`, `replay_deep_boundary_id.py`, `replay_hadamard_mixing.py`, and `replay_multi_hadamard.py`, paired with their frozen outputs `WEYL_CHART_NATIVE_RESULTS.out`, `DEEP_BOUNDARY_ID_RESULTS.out`, `HADAMARD_MIXING_RESULTS.out`, and `MULTI_HADAMARD_RESULTS.out`.

<a id="tab-verif"></a>

**Table 3.** Exact Python replays. Boundary tuples give $(q,t,m,L)$. Parentheses after the query counts give $Q/4^q$. Each Hadamard and multi-Hadamard probe counts one scalar Weyl entry.

| Replay | Instance | Exact result |
|---|---|---|
| Native | Pauli charts and chirp, $q=1,2,3$ | All labels and all pairwise inner products exact |
| Native | $\mathrm{RM}(3,4)$ word of depth 40 | Exact dense product, 0 new rail defects |
| Native | $\mathrm{RM}(2,4)$ and $\mathrm{RM}(3,4)$ | 2,047 and 32,767 nonzero phases, minima $64/256$ and $32/256$ |
| Boundary | $(3,1,5,9)$, $(4,1,7,11)$, $(4,2,5,9)$, $(4,3,12,15)$ | 35, 63, 75, and 228 exact bits in $m(q+D_{t,q})$ queries |
| Boundary | $(8,2,25,33)$ and $(16,2,15,29)$ | 1,125 queries ($1.72\times10^{-2}$) and 2,295 queries ($5.34\times10^{-7}$) |
| Boundary | Unseen depth-65 words ($q=8$) and passive $(6,2,14)$ | 0/2,048 terminal errors; exact stream recovery in 392 queries |
| Boundary | Singular parity matrix, $q=4$ | All 256 entries agree on each of four words |
| Hadamard | Butterfly, gauges, exhaustive $(1,1)$, $(2,1)$, $(2,2)$, $(3,1)$ | Uniform fiber size $2^{q+1+D_{t,q-1}}$ across all $64$–$16{,}384$ pairs |
| Hadamard | Theorem [4.3](#thm-doublet-id) schedule at $q=4$, $t=1,2,3$ | 40/40 trials per order in 16, 28, 36 scalar probes |
| Multi-Hadamard | Quadratic Gauss law, $n=0,\dots,4$ and $n=5,\dots,10$ | All 2,198 exhaustive + 180 seeded forms + $Q(1,1,1)=1$ witness exact |
| Multi-Hadamard | Symplectic compiler, $q=3$ ($h=2,\dots,6$) and $q=8$ ($h\le256$) | All 7,680 dense/path entries + 192 deep state-vector probes exact |
| Multi-Hadamard | Sharp single-Hadamard, $q=1,2$ exhaustive and $q=3,4$ | $q=4$, $t=1,2,3$: adaptive max $(9,15,19)$, predetermined $(16,22,24)$ |
| Multi-Hadamard | All-$(q,\mu,t)$ $\widetilde H_S$, minimax trees, known support $q\le8$ | Exhaustive $q\le3$, $(4,2,2)\mapsto 17/32$, $(5,2,2)\mapsto 24/48$, 352 $\mathrm{GL}_{q-k}(\mathbb{F}_2)$ runs exact |
| Multi-Hadamard | Clifford gauges ($q=3,t=2$) and 3-boundary $(q,t)=(2,2)$ | $|\mathcal{H}_C|\in\{1024,256,128\}$ exact; 262,144 triples $\mapsto$ fiber 2,048 vs orbit 1,024 |
| Multi-Hadamard | Cubic $\mathrm{CCZ}\cdot\widetilde H^{\otimes 3}$ and $n=6$ quadratizing branch | Column $(6,2,2,-2,2,-2,-2,2)$ and 25 cubic branch sums exact |

<a id="sec-scope"></a>

## 7. Scope Boundaries and Open Problems

The query bounds in Sections [3](#sec-peeling)–[5](#sec-multihadamard) assume oracle access to exact integer Weyl entries of known circuit words. Rank deficiency in the gate-occurrence parity matrix leaves a constant-phase ambiguity even with full chart access, and unanchored mixed factorizations are identifiable only modulo their gauge stabilizers. Theorem [5.3](#thm-known-support) characterizes the unrestricted signed real-Clifford class on a known balanced support. Fixed multi-layer circuit skeletons can impose stricter parameter constraints than general real-Clifford orthogonality.

Three concrete problems remain open beyond the regimes resolved here. First, while Theorem [5.2](#thm-partial-hadamard-query) resolves anchored two-block sandwiches across all $(q,\mu,t)$ and Theorem [5.3](#thm-known-support) settles adaptive recovery on known Clifford supports, extending minimax scalar-query bounds to fixed multi-seam skeletons with unknown interior layers (and determining whether predetermined schedules on known support of codimension $0\le k<q$ attain $D_{2,2q-k}-1$ or require $D_{2,2q-k}$ probes) remains open. Second, characterizing the full nonlocal multi-seam equivalence group when the same unknown gate label recurs across multiple Hadamard seams (extending Theorem [5.5](#thm-nonlocal-cz)) remains open. Third, identifying structural subclasses of degree-three circuits with bounded quadratization width and establishing sample complexity under noisy physical Weyl estimation remain open directions.

## Authorship, Availability, and Provenance

Won Chul Yang developed the published dual-rail carrier foundations, the $T_0$ pointed-zero framework, negation-complexity filtration, socle-differential carry, receptor trichotomy, and twisted-tower class $\delta_m(d_m)=xy$ [[1](#ref-yang2), [2](#ref-yang3), [3](#ref-yang4), [4](#ref-yang6), [5](#ref-yang8), [6](#ref-yang9), [7](#ref-yang10), [8](#ref-yang11), [9](#ref-yang14), [10](#ref-yang15)]. The chart execution laws, shift-peeling identification theorem, single-Hadamard and multi-Hadamard observability and query theorems, formal proofs, exact replays, and manuscript were developed with AI assistance. The kernel audit and replay artifacts identify the verifiable claims of this release. Correspondence may be sent to [wcy0969@gmail.com](mailto:wcy0969@gmail.com).

Manuscript and artifacts, Concept DOI [10.5281/zenodo.24722581](https://doi.org/10.5281/zenodo.24722581).<br>
[github.com/ycmath/weyl-chart-boundary-identification](https://github.com/ycmath/weyl-chart-boundary-identification)<br>
Series repository, [github.com/ycmath/dual-rail-carrier-program](https://github.com/ycmath/dual-rail-carrier-program).

## References

1. <a id="ref-yang2"></a>W. C. Yang, *The Cohomological Price of NOT*, Dual-Rail Carrier Program, Companion Release 2, Zenodo (2026). Concept DOI [10.5281/zenodo.21774597](https://doi.org/10.5281/zenodo.21774597). [github.com/ycmath/cohomological-price-of-not](https://github.com/ycmath/cohomological-price-of-not).
2. <a id="ref-yang3"></a>W. C. Yang, *Finite-Energy Epistemic Logic with Conservative Pointed Extension and Negation Geometry*, Dual-Rail Carrier Program, Companion Release 3, Zenodo (2026). Concept DOI [10.5281/zenodo.21800031](https://doi.org/10.5281/zenodo.21800031). [github.com/ycmath/finite-energy-epistemic-logic](https://github.com/ycmath/finite-energy-epistemic-logic).
3. <a id="ref-yang4"></a>W. C. Yang, *The Price of NOT on D4*, Dual-Rail Carrier Program, Companion Release 4, Zenodo (2026). Concept DOI [10.5281/zenodo.21800033](https://doi.org/10.5281/zenodo.21800033). [github.com/ycmath/price-of-not-on-d4](https://github.com/ycmath/price-of-not-on-d4).
4. <a id="ref-yang6"></a>W. C. Yang, *The Resolved-Face Crown of the Dual-Rail Carrier: Self-Dual Completeness, the Exact Count, and One-Constant Completion*, Dual-Rail Carrier Program, Companion Release 6, Zenodo (2026). Concept DOI [10.5281/zenodo.21866741](https://doi.org/10.5281/zenodo.21866741). [github.com/ycmath/dual-rail-crown](https://github.com/ycmath/dual-rail-crown).
5. <a id="ref-yang8"></a>W. C. Yang, *No Genuine Degree-Three De Morgan Cohomology of the Dual-Rail Carrier, in Either Characteristic*, Dual-Rail Carrier Program, Companion Release 8, Zenodo (2026). Concept DOI [10.5281/zenodo.21868927](https://doi.org/10.5281/zenodo.21868927). [github.com/ycmath/demorgan-degree-three-no-go](https://github.com/ycmath/demorgan-degree-three-no-go).
6. <a id="ref-yang9"></a>W. C. Yang, *Carry and Associator Decouple by Bidegree: the Socle Differential of the Dual-Rail Carrier*, Dual-Rail Carrier Program, Companion Release 9, Zenodo (2026). Concept DOI [10.5281/zenodo.21869439](https://doi.org/10.5281/zenodo.21869439). [github.com/ycmath/carry-bidegree-decoupling](https://github.com/ycmath/carry-bidegree-decoupling).
7. <a id="ref-yang10"></a>W. C. Yang, *The Dual-Rail Carry and the Bockstein Obstructions of CSS Codes Are Distinct Siblings: a Scoped No-Go*, Dual-Rail Carrier Program, Companion Release 10, Zenodo (2026). Concept DOI [10.5281/zenodo.21869871](https://doi.org/10.5281/zenodo.21869871). [github.com/ycmath/carry-qec-distinct-siblings](https://github.com/ycmath/carry-qec-distinct-siblings).
8. <a id="ref-yang11"></a>W. C. Yang, *The Carrier R-Flip: One Degree-One, 2-Primary Obstruction with Three Faces*, Dual-Rail Carrier Program, Companion Release 11, Zenodo (2026). Concept DOI [10.5281/zenodo.21870654](https://doi.org/10.5281/zenodo.21870654). [github.com/ycmath/carrier-r-flip](https://github.com/ycmath/carrier-r-flip).
9. <a id="ref-yang14"></a>W. C. Yang, *The One-Hot Law and the Assembly Dichotomy on Odd Flat Carriers*, Dual-Rail Carrier Program, Companion Release 14, Zenodo (2026). Concept DOI [10.5281/zenodo.22069704](https://doi.org/10.5281/zenodo.22069704). [github.com/ycmath/onehot-assembly-dichotomy](https://github.com/ycmath/onehot-assembly-dichotomy).
10. <a id="ref-yang15"></a>W. C. Yang, *From the Twisted Carry Defect to the Weyl–Clifford Operator Atlas: Central-Extension Realization, $\mathbb{F}_4$ Graeco-Latin Interleaving, and Epistemic Dual-Rail Holography*, Dual-Rail Carrier Program, Companion Release 15, Zenodo (2026). Concept DOI [10.5281/zenodo.24722511](https://doi.org/10.5281/zenodo.24722511). [github.com/ycmath/dual-rail-weyl-clifford-atlas](https://github.com/ycmath/dual-rail-weyl-clifford-atlas).
11. <a id="ref-amymaslovmosca2014"></a>M. Amy, D. Maslov and M. Mosca, *Polynomial-time $T$-depth optimization of Clifford+$T$ circuits via matroid partitioning*, IEEE Trans. Comput.-Aided Des. Integr. Circuits Syst. **33** (2014), no. 10, 1476–1489. DOI [10.1109/TCAD.2014.2341953](https://doi.org/10.1109/TCAD.2014.2341953).
12. <a id="ref-aaronsongottesman2004"></a>S. Aaronson and D. Gottesman, *Improved simulation of stabilizer circuits*, Phys. Rev. A **70** (2004), 052328. DOI [10.1103/PhysRevA.70.052328](https://doi.org/10.1103/PhysRevA.70.052328).
13. <a id="ref-plate1995"></a>T. A. Plate, *Holographic reduced representations*, IEEE Trans. Neural Netw. **6** (1995), no. 3, 623–641. DOI [10.1109/72.377968](https://doi.org/10.1109/72.377968).
14. <a id="ref-kanerva2009"></a>P. Kanerva, *Hyperdimensional computing: An introduction to computing in distributed representation with high-dimensional random vectors*, Cogn. Comput. **1** (2009), no. 2, 139–159. DOI [10.1007/s12559-009-9009-8](https://doi.org/10.1007/s12559-009-9009-8).
15. <a id="ref-mcclean2018"></a>J. R. McClean, S. Boixo, V. N. Smelyanskiy, R. Babbush and H. Neven, *Barren plateaus in quantum neural network training landscapes*, Nat. Commun. **9** (2018), 4812. DOI [10.1038/s41467-018-07090-4](https://doi.org/10.1038/s41467-018-07090-4).
16. <a id="ref-gross2006"></a>D. Gross, *Hudson's theorem for finite-dimensional quantum systems*, J. Math. Phys. **47** (2006), 122107. DOI [10.1063/1.2393152](https://doi.org/10.1063/1.2393152).
17. <a id="ref-macwilliamssloane1977"></a>F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland Mathematical Library **16**, North-Holland (1977), Ch. 13, 370–405. Chapter DOI [10.1016/S0924-6509(08)70538-5](https://doi.org/10.1016/S0924-6509(08)70538-5).
18. <a id="ref-shi2003"></a>Y. Shi, *Both Toffoli and controlled-NOT need little help to do universal quantum computing*, Quantum Inf. Comput. **3** (2003), no. 1, 84–92. DOI [10.26421/QIC3.1-7](https://doi.org/10.26421/QIC3.1-7).
19. <a id="ref-carlet2021"></a>C. Carlet, *Boolean Functions for Cryptography and Coding Theory*, Cambridge University Press (2021), Sec. 5.2. DOI [10.1017/9781108606806](https://doi.org/10.1017/9781108606806).
20. <a id="ref-dehaenedemoor2003"></a>J. Dehaene and B. De Moor, *The Clifford group, stabilizer states, and linear and quadratic operations over $\mathrm{GF}(2)$*, Phys. Rev. A **68** (2003), 042318. DOI [10.1103/PhysRevA.68.042318](https://doi.org/10.1103/PhysRevA.68.042318).
21. <a id="ref-low2009"></a>R. A. Low, *Learning and testing algorithms for the Clifford group*, Phys. Rev. A **80** (2009), 052314. DOI [10.1103/PhysRevA.80.052314](https://doi.org/10.1103/PhysRevA.80.052314).
22. <a id="ref-montanaro2017"></a>A. Montanaro, *Quantum circuits and low-degree polynomials over $\mathbb{F}_2$*, J. Phys. A: Math. Theor. **50** (2017), no. 8, 084002. DOI [10.1088/1751-8121/aa565f](https://doi.org/10.1088/1751-8121/aa565f).
23. <a id="ref-valiant1979"></a>L. G. Valiant, *The complexity of enumeration and reliability problems*, SIAM J. Comput. **8** (1979), no. 3, 410–421. DOI [10.1137/0208032](https://doi.org/10.1137/0208032).
