# Native Phase-Polynomial Execution, Optimal Deep Boundary Identification, and the Single-Hadamard Mixing Dichotomy on the Flat Weyl Operator Chart

Won Chul Yang<br>
Independent Researcher, Republic of Korea<br>
[wcy0969@gmail.com](mailto:wcy0969@gmail.com)

Public edition v1.0 (2026)<br>
Companion Release 16 of the Dual-Rail Carrier Program<br>
Concept DOI [10.5281/zenodo.24722581](https://doi.org/10.5281/zenodo.24722581)

## Abstract

A flat Weyl chart encodes an operator on $q$ binary wires by a Walsh transform of each column. We study which circuit parameters can be inferred from individual entries of this chart. Right multiplication by a signed translation permutes spatial addresses and changes a character sign. On a dual-rail encoding, a conditional exchange of the rails implements the sign and transports the collision defect exactly through words of any depth. For an ordered library of $m$ such gates with Boolean phases of degree at most $t$, let $D_t$ be the dimension of the binary Reed–Muller code of order $t$ on $q$ variables. If the known gate-occurrence parities of the observed words have rank $m$, their terminal signs determine the entire library in exactly $m(q+D_t)$ binary queries. Frequency differences determine the shifts, after which translation invariance of the highest remaining degree permits successive recovery of the phase coefficients. A binary decision-tree bound proves optimality, and a nonzero parity kernel gives indistinguishable libraries. Inserting one Hadamard between two gates changes the observations. Interference hides half of each frequency slice, and distinct factorizations can give the same operator. For $t\ge1$, complementary frequencies recover the left gate from $2(D_t+q-1)$ scalar entries when the right gate is known. The accompanying core Lean 4 development contains 82 audited theorems. Three exact Python replays test the constructions.

**Keywords:** Weyl operators, Reed–Muller codes, Boolean Möbius inversion, query complexity, Hadamard interference, formal verification.

**MSC 2020:** 81P68 (Primary); 94B05, 68Q12, 03B53, 68V20 (Secondary).

<a id="sec-intro"></a>

## 1. Introduction

The observable in this paper is a signed coordinate of a circuit operator. The order of the gates in each measured word is known, but a library label can denote the same unknown gate at many positions and in several words. A query specifies a word, a frequency and an input address. The answer retains the global sign of the operator. This oracle models access to exact chart coefficients. Converting physical measurements into such coefficients is a separate problem.

Companion Release 15 [[10](#ref-yang15)] relates the carry cocycle $c_{\mathrm{WC}}=y\smile x$, representing $xy\in H^2(V_4;\mathbb{F}_2)$ [[7](#ref-yang10)], to a Weyl–Clifford operator atlas. At carrier multiplicity one, its $4^q$ orthogonal signed arrays are flat relative to the coordinate basis. Its two rails carry the support and polarity used here. The dual-rail foundations develop negation cost, resolved epistemic states and the carry obstruction [[1](#ref-yang2), [2](#ref-yang3), [3](#ref-yang4), [4](#ref-yang6), [5](#ref-yang8), [6](#ref-yang9), [8](#ref-yang11), [9](#ref-yang14)]. An address chirp relates the atlas carrier to a chart in which the right action of each signed translation reads one spatial address.

The inverse problem differs from stabilizer simulation [[12](#ref-aaronsongottesman2004)], discrete phase-space representation [[16](#ref-gross2006)], and phase-polynomial circuit synthesis [[11](#ref-amymaslovmosca2014)]. Here the word is specified and the gate parameters must be inferred. Holographic and hyperdimensional representations use distributed coordinates for binding [[13](#ref-plate1995), [14](#ref-kanerva2009)]. The present coordinates are invertible and the query count follows from the algebra of the gate family. Gradient concentration in variational circuits [[15](#ref-mcclean2018)] concerns a different observation model.

Section [2](#sec-chart) derives the right action and tracks the two rails. Section [3](#sec-peeling) gives a necessary and sufficient parity condition for recovery. Section [4](#sec-hadamard) determines both the information lost at one frequency and the information recovered by pairing two frequencies. Section [5](#sec-formal) records the formal statements and the finite replays.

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

**Figure 2.** Top-down identification from the ends of words of arbitrary lengths $L_p$. The shifts determine each intermediate address $A_{p,<r}$, including its dependence on gate order. On the first layer $Q_p^{[t]}=Q_{w_p}$. At later layers $Q_p^{[d]}$ is the residual word phase. The origin is queried once per word. [Vector figure in the PDF](paper.pdf#page=6)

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

At $u=0_q$, inputs with $\Delta_r(x)=1$ are blind. Unanchored fibers have $2^{q+1+D_{t,q-1}}$ factorizations for $t\ge1$. The identities $k_0^2+k_1^2=4$ and $k_0k_1=0$ distinguish routing and sign. With $U_2$ known, $2(D_t+q-1)$ scalar probes recover the phase, $a_{1,r}$ and all values of $P_1$.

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

<a id="sec-formal"></a>

## 5. Formal Mechanization and Exact Computational Verification

<a id="sec-kernel"></a>

### 5.1. Kernel statements and their scope

The release uses core Lean 4, pinned to `leanprover/lean4:v4.35.0`. Its 82 theorems span `WeylChart.PhasePolyChart` (30), `WeylChart.ReedMullerPeeling` (11), `WeylChart.BoundaryIdentifiability` (25) and `WeylChart.HadamardMixing` (16). The audit records 35 axiom-free, 13 with `[propext]`, and 34 with `[propext, Quot.sound]`. No theorem depends on `Classical.choice`, `sorryAx` or `Lean.ofReduceBool`. The sources use neither `sorry` nor `native_decide`. The project in `lean/weylchart/` includes `axcheck.lean` and its frozen output `axcheck.log`.

The kernel proves Pauli biorthogonality, the stabilizer generators and anchored uniqueness. Table [1](#tab-lean) also identifies the general inversion, distance and fiber-count arguments proved in the text.

<a id="tab-lean"></a>

**Table 1.** Theorem-to-Lean crosswalk. Module names have the prefix `WeylChart.` The final column gives the axiom profile for every declaration in its row. The code 0 denotes no axioms, P denotes `[propext]`, and PQ denotes `[propext, Quot.sound]`.

| Theorem / Result | Lean 4 Module | Primary Kernel Declarations | Axiom Profile |
|---|---|---|---|
| Lemma [1](#lem-characters) | PhasePolyChart | `charSum_eq_all_q` | PQ |
| Thm. [2.1](#thm-isometry), carrier | PhasePolyChart | `weylChart_id_all_q`<br>`weylChart_pauli_basis_and_chirp_bridge_all_q` | P |
| Thm. [2.1](#thm-isometry), Pauli pairing | PhasePolyChart | `weylChart_parseval_biorthog_all_q` | PQ |
| Thm. [2.2](#thm-native-word), action and word | PhasePolyChart | `weylChart_phaseGate_right_all_q`<br>`weylChart_word_terminal_all_q` | PQ |
| Thm. [2.3](#thm-edroh), rails | PhasePolyChart | `edroh_weylChart_defect_transport_all_q` | PQ |
| Dense witness | PhasePolyChart | `dense_matmul_false_con_witness` | 0 |
| Thm. [3.1](#thm-moebius), inversion | ReedMullerPeeling | `moebius_involution_all_q` | 0 |
| Thms. [3.1](#thm-moebius), [3.2](#thm-shift-top), ball and shift | ReedMullerPeeling | `rm_determined_by_low_weight_probes_all_q`<br>`shift_rm_and_top_degree_all_q`<br>`directional_derivative_degree_drop_all_q` | PQ |
| Thm. [3.2](#thm-shift-top), word layer | BoundaryIdentifiability | `wordPhase_top_degree_linear_all_q` | PQ |
| Thm. [3.3](#thm-boundary-id), identification | BoundaryIdentifiability | `wordShift_from_boundary_probes_all_q`<br>`library_unique_of_invertible_B_all_q` | PQ |
| Thm. [3.3](#thm-boundary-id), converse and bound | BoundaryIdentifiability | `gauge_indistinguishable_of_singular_B_all_q`<br>`binary_tree_query_lower_bound` | PQ |
| Thm. [4.1](#thm-butterfly), two paths | HadamardMixing | `hadamard_square_eq_two_id_all_q`<br>`weylChart_hadamard_right_all_q`<br>`hadamardSandwich_eq_two_phaseGates_all_q`<br>`weylChart_hadamard_sandwich_all_q` | PQ |
| Thm. [4.2](#thm-gauge), blindness and generators | HadamardMixing | `hadamard_single_slice_blindness_all_q`<br>`hadamard_pauli_XZ_gauge_all_q`<br>`hadamard_pauli_ZX_gauge_all_q`<br>`hadamard_wire_free_gauge_all_q` | PQ |
| Thm. [4.3](#thm-doublet-id), doublets and anchor | HadamardMixing | `hadamard_doublet_complementary_and_extract_all_q`<br>`hadamard_sandwich_unique_with_anchor_all_q` | PQ |
| Eq. [(2.2)](#eq-parseval), Prop. [3.4](#prop-rm-dist), Eq. [(4.6)](#eq-fiber) | Text proofs | General inversion and scaling, minimum distance, and completeness and count of the stabilizer. | n/a |

Coordinates use `BV`, `bxor` and `bdot`. In `weylChart`, the Pauli input `pauliMat` gives the chirp bridge to `wcEntry` in the atlas [[10](#ref-yang15)]. The gate and word objects are `phaseGateMat`, `execWordMat`, `evalWordShift` and `evalWordPhase`, with `dualWeylStep` for the rails. The Boolean cube uses `bsub`, `bweight`, `moebius` and `isRM` for order, weight, transform and degree. Word parity is `wordParity` and the binary query tree is `BinDecisionTree`. The two mixing operators are `hadamardWireMat` and `hadamardSandwichMat`.

<a id="sec-replay"></a>

### 5.2. Exact arithmetic replays

<a id="fact-replays"></a>

**Fact 1 (Finite verification).** The three standard-library Python replays reproduce the outcomes in Table [2](#tab-verif) with integer arithmetic and arithmetic over $\mathbb{F}_2$. Every parameter recovery reported there agrees with the generating library.

In `verification/`, the native, boundary and Hadamard runs are `replay_weyl_chart_native.py`, `replay_deep_boundary_id.py` and `replay_hadamard_mixing.py`. Their frozen outputs are `WEYL_CHART_NATIVE_RESULTS.out`, `DEEP_BOUNDARY_ID_RESULTS.out` and `HADAMARD_MIXING_RESULTS.out`, respectively. The native run compares the entire terminal chart to a dense product. The large boundary run evaluates individual signs without allocating the $4^{16}=4{,}294{,}967{,}296$ entries of one chart. The gauge counts exhaust all ordered gate pairs at the listed sizes. The anchored runs use ten trials on each of four wires per order.

<a id="tab-verif"></a>

**Table 2.** Exact Python replays. Boundary tuples give $(q,t,m,L)$. Parentheses after the query counts give $Q/4^q$, the fraction of one chart used as a size reference. Each anchored Hadamard probe counts one scalar entry.

| Replay | Instance | Exact result |
|---|---|---|
| Native | Pauli charts and chirp, $q=1,2,3$ | All labels and all pairwise inner products exact |
| Native | $\mathrm{RM}(3,4)$ word of depth 40 | Exact dense product, 0 new rail defects |
| Native | $\mathrm{RM}(2,4)$ and $\mathrm{RM}(3,4)$ | 2,047 and 32,767 nonzero phases, minima $64/256$ and $32/256$ |
| Boundary | $(3,1,5,9)$ | 35/35 bits in 35 queries ($5.47\times10^{-1}$) |
| Boundary | $(4,1,7,11)$ | 63/63 bits in 63 queries ($2.46\times10^{-1}$) |
| Boundary | $(4,2,5,9)$ | 75/75 bits in 75 queries ($2.93\times10^{-1}$) |
| Boundary | $(4,3,12,15)$ | 228/228 bits in 228 queries ($8.91\times10^{-1}$) |
| Boundary | $(8,2,25,33)$ | 1,125/1,125 bits in 1,125 queries ($1.72\times10^{-2}$) |
| Boundary | $(16,2,15,29)$ | 2,295/2,295 bits in 2,295 queries ($5.34\times10^{-7}$) |
| Boundary | New words at $q=8$, depth 65 | 0 errors in 2,048 terminal signs |
| Boundary | Passive stream, $(q,t,m)=(6,2,14)$ | Exact recovery in 392 queries |
| Boundary | Singular parity matrix, $q=4$ | All 256 entries agree on each of four words |
| Hadamard | Butterfly and three gauge families | All checks passed at $q=1,2,3,4$ |
| Hadamard | Exhaustive $(q,t)=(1,1)$ | 64 pairs, 8 operators, fiber size 8 |
| Hadamard | Exhaustive $(q,t)=(2,1)$ | 1,024 pairs, 32 operators, fiber size 32 |
| Hadamard | Exhaustive $(q,t)=(2,2)$ | 4,096 pairs, 128 operators, fiber size 32 |
| Hadamard | Exhaustive $(q,t)=(3,1)$ | 16,384 pairs, 128 operators, fiber size 128 |
| Hadamard | Anchored $q=4$, $t=1,2,3$ | 40/40 trials per order in 16, 28, 36 scalar probes, respectively |

<a id="sec-scope"></a>

## 6. Scope Boundaries and Multi-Hadamard Path Branching

The optimal binary count assumes exact signed observations of known words in a translation library. Rank deficiency leaves a constant-phase ambiguity even with complete access to those words. With one Hadamard, the doublet determines the interference support and constructive sign. Recovering a particular factorization requires additional data such as the right anchor. The count in Theorem [4.3](#thm-doublet-id) covers scalar entries of the mixed word after that anchor has been supplied.

For $h$ interposed unscaled Hadamards, expand each $Z_{e_r}+X_{e_r}$ by distributivity. Every choice of one of its two terms at each of the $h$ positions gives a product of signed translations, hence a signed translation by Definition [2](#def-word). Its chart is a character in frequency with a path-dependent spatial sign. Thus each terminal entry is a sum of $2^h$ signed terms before coincident paths are combined. Already two consecutive Hadamards on one wire give $2I_N$ by Theorem [4.1](#thm-butterfly). With intervening nonlinear phases the path signs can depend on the input. How the Walsh spectra of these path phases, including the ranks of quadratic phases, constrain the observable sums remains open. So does the minimum number of frequency probes as a function of $h$ and $q$.

## Authorship and provenance

Won Chul Yang developed the published dual-rail carrier foundations, the $T_0$ pointed-zero framework, negation-complexity filtration, socle-differential carry, receptor trichotomy and twisted-tower class $\delta_m(d_m)=xy$ [[1](#ref-yang2), [2](#ref-yang3), [3](#ref-yang4), [4](#ref-yang6), [5](#ref-yang8), [6](#ref-yang9), [7](#ref-yang10), [8](#ref-yang11), [9](#ref-yang14), [10](#ref-yang15)]. The chart execution laws, shift-peeling identification theorem, single-Hadamard dichotomy, formal proofs, exact replays and manuscript were developed with AI assistance. The kernel audit and replay artifacts identify the verifiable claims of this release. Correspondence may be sent to [wcy0969@gmail.com](mailto:wcy0969@gmail.com).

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
