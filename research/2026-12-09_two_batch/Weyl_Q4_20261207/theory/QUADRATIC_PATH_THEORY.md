# Quadratic path sums and the actual Weyl observation space

Independent analysis of §6 of Won Chul Yang's *Native Phase-Polynomial
Execution, Optimal Deep Boundary Identification, and the Single-Hadamard
Mixing Dichotomy on the Flat Weyl Operator Chart*.

Source: commit `3a70a2664be0eec55f54f56d4d2da666494e38d0`, retrieved
2026-12-03. The source snapshot is included under `source/`. No remote
repository was changed. Theorems here are written proofs unless the Lean
crosswalk explicitly identifies a kernel-checked statement.

## 1. Model and conventions

All vector spaces, polynomial coefficients, and exponents below are over
F₂. Ordinary sums of signs and matrix entries are integers. Write `+` for
F₂ addition inside exponents. The unscaled chart is

\[
K_W(u,x)=\sum_{y\in\mathbb F_2^q}(-1)^{u\cdot(y+x)}W_{y,x}.
\tag{Q1}
\]

The circuit is a chronological list of signed translations

\[
U_{a,P}|s\rangle=(-1)^{P(s)}|s+a\rangle
\]

and exactly h unscaled single-wire Hadamards
\(\widetilde H_r=Z_r+X_r\). Throughout §§2–6, every P has Boolean ANF
degree at most two. Constants and linear terms are included. The associated
physical real orthogonal operator is \(U=2^{-h/2}W\).

The inverse problem uses the paper's oracle: one query specifies one
coordinate (u,x) of one allowed word and returns its **exact signed scalar
entry**. The global sign is retained. This is not a probability-sampling
oracle, coherent access to a unitary, access to a Pauli transfer matrix, or
access to an entire frequency slice at unit cost. All query theorems must
state separately which circuits/words, anchors, and support information
are supplied.

## 2. Compiling the Z/X expansion without enumerating paths

Number the Hadamards chronologically from 1 to h and let their wires be
\(r_1,\ldots,r_h\). A path bit p_j selects Z when it is zero and X when it
is one. Define the endpoint map

\[
E:\mathbb F_2^h\longrightarrow\mathbb F_2^q,
\qquad Ep=\sum_{j=1}^h p_j e_{r_j},
\qquad a=\sum_{\text{translation gates }g}a_g.
\tag{Q2}
\]

Before every gate, every wire value is an affine function of (x,p): it is
the original input bit plus the accumulated translation bits and the path
bits previously used on that wire. A phase gate adds P evaluated at this
affine wire state. Hadamard j on a wire with current value s adds
\((1+p_j)s\) to the exponent and changes that wire to \(s+p_j\).
Consequently the total exponent F(x,p) has degree at most two jointly in
x and p. The terminal address is x+a+Ep.

Distributivity and (Q1) now give the exact identity

\[
K_W(u,x)=(-1)^{u\cdot a}
\sum_{p\in\mathbb F_2^h}(-1)^{F(x,p)+(E^Tu)\cdot p}.
\tag{Q3}
\]

No distinctness of terminal paths is assumed. Paths ending at the same
address are combined by the sum itself. This matters for repeated
Hadamards: \(\widetilde H_r^2=2I\), although its raw expansion has four
paths.

There is a unique decomposition

\[
F(x,p)=c(x)+\ell(x)\cdot p+Q(p),
\quad Q(p)=\sum_{i<j}B_{ij}p_ip_j,
\tag{Q4}
\]

where c is quadratic in x, \(\ell(x)=Lx+\ell_0\) is affine, and B is
symmetric with zero diagonal. B is the matrix of the polar bilinear form
\(Q(p+v)+Q(p)+Q(v)=p^TBv\). In particular **B and its rank do not depend
on u or x**. Set r=rank B, R=ker B, and k=dim R=h−r. Alternating bilinear
forms have even rank, including over F₂.

This compilation and its Clifford interpretation are applications of
standard binary quadratic representations; see Dehaene–De Moor (2003),
de Beaudrap et al. (2008), and de Beaudrap–Herbert (2022). The implementation
in this package uses the paper's specific Z+X convention.

## 3. The exact rank formula, including its zero criterion

### Theorem Q1 — Quadratic Walsh sum (classical)

For \(Q(0)=0\), polar rank r, and \(\lambda\in\mathbb F_2^h\), put

\[
G(\lambda)=\sum_p(-1)^{Q(p)+\lambda\cdot p}.
\]

Then

\[
G(\lambda)=0\quad\Longleftrightarrow\quad
\exists v\in R:\ Q(v)+\lambda\cdot v=1.
\tag{Q5}
\]

Otherwise \(|G(\lambda)|=2^{h-r/2}\). The set of nonzero Walsh
frequencies is an affine coset of \(R^\perp=\operatorname{im}B\) and has
size \(2^r\).

**Proof.** Change variables from (p,p′) to (p,v=p+p′):

\[
\begin{aligned}
G(\lambda)^2
&=\sum_v(-1)^{Q(v)+\lambda\cdot v}
       \sum_p(-1)^{p^TBv}\\
&=2^h\sum_{v\in R}(-1)^{Q(v)+\lambda\cdot v}.
\end{aligned}
\tag{Q6}
\]

Q restricts to a linear function on R, since its polar form vanishes
there. The final sum is 2^k if that linear function plus \(\lambda\cdot v\)
is zero, and zero otherwise, by character orthogonality. Thus the square
is either zero or \(2^{h+k}=2^{2h-r}\). Every linear functional on R
extends to the ambient space, so the nonzero frequencies form the stated
nonempty affine coset. ∎

This is precisely the standard quadratic Walsh/Gauss sum law, not a new
rank theorem. For an explicit prior statement and proof, see Claude
Carlet's author manuscript, §5.2.1, Proposition 55 and Eq. (5.10),
`https://www.math.univ-paris13.fr/~carlet/book-fcts-Bool-vect-crypt-codes.pdf`.

**Essential offset.** A zero diagonal in B does not imply Q vanishes on
R. For

\[
Q(p)=p_1p_2+p_1p_3+p_2p_3
\]

one has \(R=\langle111\rangle\), \(Q(111)=1\),
\(G(0)=0\), and \(G(e_1)=4\). Replacing (Q5) by
\(\lambda\perp R\) is wrong. This witness is checked both in Python and
Lean.

### Corollary Q2 — The user's amplitude law in the paper's normalization

Apply Q1 with \(\lambda=\ell(x)+E^Tu\) in (Q3). Then

\[
|K_W(u,x)|\in\{0,2^{h-r/2}\},
\quad
K_W(u,x)\ne0\iff
Q(v)+\ell(x)\cdot v+u\cdot Ev=0\quad(\forall v\in R).
\tag{Q7}
\]

The formula is exact for every q, h, input, frequency, and degree≤2
circuit. Finite experiments are checks of the compiler and proof
interpretation; the general assertion is supplied by the proof.

## 4. Restricting to the frequencies that actually exist

The full h-variable Walsh transform allows an arbitrary \(\lambda\in
\mathbb F_2^h\). The Weyl oracle supplies only
\(\lambda=\ell(x)+E^Tu\). If d_E=rank E, there are just \(2^{d_E}\)
distinct such frequencies at fixed x, even when h is much larger than q.
Here d_E is the number of distinct wires that receive a Hadamard.

For arbitrary pairs (Q,E), restricting a Walsh spectrum this way need
not preserve the usual support count. For actual circuits, unitarity
imposes an additional exact compatibility condition.

### Theorem Q3 — Radical visibility and balanced observation support

For a circuit in this model:

1. \(E|_R\) is injective.
2. \(0\le k=h-r\le d_E\le\min(h,q)\) and \(k\equiv h\pmod2\).
3. For each x, exactly \(2^{q-k}\) frequencies u have nonzero K.
   For each u, exactly \(2^{q-k}\) inputs x have nonzero K.
4. The full support in \(\mathbb F_2^q\times\mathbb F_2^q\) is an affine
   subspace of dimension \(2q-k\). In a full-row-rank equation
   \(Mu+Nx=b\), both M and N have rank k.

**Proof.** Let \(\rho=\operatorname{rank}(E|_R)\). Equation (Q7), as
equations in u, has rank \(\rho\). Each input column has a nonzero entry:
the chart transform is invertible and W has no zero column. Its support
therefore contains \(2^{q-\rho}\) entries. On the other hand the column
Parseval identity and \(W^TW=2^hI\) give

\[
\sum_u K_W(u,x)^2=2^q\sum_yW_{y,x}^2=2^{q+h}.
\tag{Q8}
\]

Using (Q7), the left side is
\(2^{q-\rho}2^{2h-r}\). Hence \(\rho=h-r=k\), proving 1–3 for columns.

Choose a basis v₁,…,v_k of R. Equations (Q7) become

\[
(Ev_j)\cdot u+(L^Tv_j)\cdot x=Q(v_j)+\ell_0\cdot v_j.
\tag{Q9}
\]

The u coefficient rows are independent by injectivity, so the full
system has rank k and its solution set has dimension 2q−k. Let
\(F_q=2^{-q/2}((-1)^{u\cdot y})_{u,y}\). Then

\[
(F_qU)_{u,x}=2^{-(q+h)/2}(-1)^{u\cdot x}K_W(u,x).
\tag{Q10}
\]

This is a real orthogonal matrix. Its row norms give the same identity
(Q8) with x summed instead of u. Thus every row has \(2^{q-k}\) nonzero
entries. In (Q9) this forces the x coefficient block also to have rank k.
Parity follows because r is even. ∎

The affine-support and quadratic-sign form is part of stabilizer theory.
The formulation (Q9), its injectivity constraint on the **Z/X path
endpoint map**, and its role in this paper's observation model are the
useful specialization here. It must not be presented as a new
Gottesman–Knill phenomenon.

### Normalization table

| Object | Nonzero absolute value |
|---|---:|
| Paper's unscaled \(K_W\) | \(2^{(h+k)/2}\) |
| Chart of normalized \(U=2^{-h/2}W\) | \(2^{k/2}\) |
| Matrix \(F_qU\) | \(2^{-(q-k)/2}\) |

The chart of U is not a matrix of probability amplitudes, so a value
larger than one is not a violation of normalization. Physical
computational-basis probabilities do not by themselves reveal its signs
or the global sign of U.

## 5. Eliminating all path variables

### Theorem Q4 — A compact exact descriptor

There is a quadratic Boolean polynomial S(u,x) and the affine support
system (Q9) such that

\[
K_W(u,x)=2^{h-r/2}(-1)^{S(u,x)}
\mathbf1_{Mu+Nx=b}.
\tag{Q11}
\]

After the circuit is compiled, this descriptor uses O(q²) bits, apart
from the integer scale/exponent and bookkeeping. It can evaluate a
coordinate in O(q²) elementary Boolean operations, with no dependence
on \(2^h\). Reading or printing the integer output still costs O(h) bits
in the worst case; storing its sign and exponent avoids expanding it.

**Construction.** Perform alternating-form elimination to find a basis

\[
e_1,f_1,\ldots,e_{r/2},f_{r/2},v_1,\ldots,v_k
\]

with \(B(e_i,f_i)=1\) and all other pairings zero. For
\(\lambda=\ell(x)+E^Tu\), set

\[
\alpha_i=Q(e_i)+\lambda\cdot e_i,\quad
\beta_i=Q(f_i)+\lambda\cdot f_i,\quad
\gamma_j=Q(v_j)+\lambda\cdot v_j.
\]

These are affine functions of (u,x). The two-variable identity

\[
\sum_{a,b\in\mathbb F_2}(-1)^{ab+\alpha a+\beta b}
=2(-1)^{\alpha\beta}
\tag{Q12}
\]

and the one-variable cancellation identity show that

\[
S(u,x)=c(x)+u\cdot a+\sum_i\alpha_i(u,x)\beta_i(u,x),
\quad \gamma_1=\cdots=\gamma_k=0.
\tag{Q13}
\]

This proves (Q11). The alternating-form elimination is polynomial time;
O(h³) elementary-bit work is a safe bound for the path kernel alone.
Compiling and manipulating the joint (q+h)-variable polynomial and
constructing the descriptor is also polynomial in its explicit input
size. The implementation uses integer bit vectors and sparse ANF sets.
No claim is made that these constants improve established stabilizer
simulators. ∎

The descriptor is not automatically a canonical representation: two
quadratic polynomials differing by a function that vanishes on the
support describe the same operator. To canonicalize, choose a fixed
affine coordinate system on the support and restrict S to it.

### Examples and invariants

- h=0: R has dimension zero, K has no zeros, recovering the translation
  word case of the paper.
- Two adjacent Hadamards on one wire: h=2, r=2, k=0; K=2 everywhere.
- One Hadamard on each of m distinct wires without intervening gates:
  h=m, r=0, k=m; support is u_S=x_S.
- Inserting an adjacent Hadamard pair multiplies W and K by 2, changes
  h and r by 2, and leaves k and the normalized observation support
  unchanged. Thus h alone is not an intrinsic measure of interference
  sparsity; k is read directly from the support or nonzero magnitude.

## 6. What the endpoint oracle forgets

For **any** Boolean phase degree, define the signed endpoint-fiber sums

\[
A_x(z)=\sum_{p:Ep=z}(-1)^{F(x,p)},\qquad z\in\operatorname{im}E.
\tag{Q14}
\]

Then

\[
(-1)^{u\cdot a}K_W(u,x)
=\sum_{z\in\operatorname{im}E}(-1)^{u\cdot z}A_x(z).
\tag{Q15}
\]

Thus complete frequency data recover A_x by Fourier inversion, but do
not label or recover individual path signs within an endpoint fiber.
For \(v\in\ker E^T\),

\[
K_W(u+v,x)=(-1)^{v\cdot a}K_W(u,x).
\tag{Q16}
\]

With a known a, a transversal of \(\mathbb F_2^q/\ker E^T\) supplies all
distinct endpoint Fourier data in \(2^{d_E}\) entries per input. If a is
unknown, the prefactor in (Q16) is itself unknown; one must not discard
those frequencies when trying to identify shifts. Nor does the dimension
\(2^{d_E}\) give an optimal query count for a promised nonlinear circuit
family: A_x is highly constrained and the target may only be an
equivalence class.

Full chart equality is equivalent to equality of the terminal operator
by (Q1) inversion. It need not imply equality of a circuit factorization
or of its path polynomial. See `OBSERVABILITY_QUERY_GAUGE.md` for exact
gauge fibers, anchored identification, and query optimality theorems.

## 7. Recovering an unknown quadratic chart when its support is not given

This section supplies useful **upper bounds**, not a universal sharp
minimax theorem for an arbitrary fixed gate skeleton.

### A deterministic upper bound

Query all \(2^q\) frequencies at input x=0. This reveals one nonzero
entry, k, and the entire support coset \(u_0+V\), where dim V=q−k.
For each input e_i, the support is another coset of the same V. Search
representatives of its \(2^k\) cosets. After \(2^k-1\) negative answers
the last coset is determined without another query, so at most
\(2^k-1\) probes determine one u_i in that column. The global support is
now the affine span of

\[
(u_0,0),\quad(v,0)\ (v\text{ ranging over a basis of }V),
\quad(u_i+u_0,e_i)\ (1\le i\le q).
\]

Its dimension is 2q−k. Interpolating the sign on this support takes at
most \(D_2(2q-k)=1+(2q-k)+\binom{2q-k}{2}\) additional occupied entries.
Hence

\[
Q_{\rm det}\le 2^q+q(2^k-1)+D_2(2q-k).
\tag{Q17}
\]

The final sign stage can use the sharper known-support protocol in the
companion note. Previously observed values can also be reused; (Q17)
intentionally makes no optimal-constant claim.

### A randomized exact algorithm with an expected query bound

Sample (u,x) uniformly until the first nonzero. Its magnitude determines
k when h is known. Continue sampling until the nonzero points affinely
span dimension d=2q−k. Conditional on being nonzero, each point is uniform
on the support. When the current difference span has dimension j<d, a
fresh ambient query extends it with probability
\(2^{-k}(1-2^{j-d})\). The expected queries for support recovery are

\[
2^k\left(1+\sum_{i=1}^{d}\frac1{1-2^{-i}}\right)
\le 2^k(d+3).
\tag{Q18}
\]

Then interpolate the quadratic sign. This is a Las Vegas algorithm:
every returned answer is exact; the number of queries is random. It is
not a deterministic worst-case bound, and it does not change the
deterministic exponential lower bounds for hidden-support families.

## 8. Prior-art and verification boundaries

The quadratic Walsh magnitude, affine stabilizer support, quadratic
signs, and polynomial-time simulation are existing theory. Their
application does establish the previously open formula in §6. The
problem-specific contributions developed here are the explicit endpoint
restriction and compatibility proof, exact scalar-query benchmarks,
multi-factor gauge analysis, and reproducible compiler/formalization
work. Global publication priority has not been established.

The Python source checks finite instances. The written proofs establish
the all-size statements. `lean/MultiHadamardCore.lean` checks key
algebraic identities in core Lean 4.36.0; it does not yet formalize this
entire chain from circuit syntax through support dimension to optimal
queries. See `LEAN_PLAN.md` and `PRIOR_ART_AND_CLAIM_STATUS.md`.
