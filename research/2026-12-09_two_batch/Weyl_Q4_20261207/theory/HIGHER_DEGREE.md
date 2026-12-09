# Higher-degree phases: exact limits and useful execution parameters

This note uses the chart, circuit convention, and notation of
`QUADRATIC_PATH_THEORY.md`. Its main hardness and cubic-branching facts
are established prior theory, not claims of new quantum simulation.

## H1. What survives for arbitrary degree

For degree≤t phase gates, wire values in the Z/X path expansion remain
affine. Therefore the joint path exponent F(x,p) has degree at most
max(t,2), and the exact endpoint map remains x+a+Ep. Equations (Q3),
(Q14)–(Q16), the chart's invertibility, and integer orthogonality
WᵀW=2^hI remain true.

The following do not survive in general: a single input-independent
polar matrix B, a three-valued spectrum {0,+A,−A}, an affine support, or
a quadratic sign on that support. The diagonal degree bound is a
structural condition, not simply a small perturbation of rank.

## H2. A complete cubic counterexample

Take q=h=3 and

\[
W=D_{z_1z_2z_3}\,\widetilde H_3\widetilde H_2\widetilde H_1.
\]

At x=0, all pre-phase path amplitudes equal +1 and the exponent is
p₁p₂p₃. Hence

\[
K_W(0,0)=7-1=6.
\]

In integer frequency order 0,…,7 the whole x=0 slice is

\[
(6,2,2,-2,2,-2,-2,2).
\]

Its squared norm is 36+7·4=64=2^{q+h}, as required, but there is no
common nonzero amplitude. All 64 chart entries are checked by the
independent dense implementation, and the elementary cubic Walsh
values are also checked in Lean.

## H3. A direct #P-hardness reduction inside this observation model

The following makes the oracle-cost distinction explicit. Given a
classical Boolean circuit C with n inputs, use AND and NOT gates and
introduce one variable z_i for each gate output. Encode gate validity
by equations of degree at most two:

\[
z_i+a b=0\quad(\mathrm{AND}),\qquad
z_i+a+1=0\quad(\mathrm{NOT}),
\]

and append the equation z_out+1=0. Let c₁,…,c_m be these equations,
and introduce multiplier variables y₁,…,y_m. Define a single cubic
Boolean polynomial

\[
f(v,y)=\sum_{i=1}^{m} y_i c_i(v).
\]

For any fixed assignment of v, character orthogonality gives

\[
\sum_y(-1)^{f(v,y)}=
\begin{cases}2^m,&c_1(v)=\cdots=c_m(v)=0,\\0,&\text{otherwise}.\end{cases}
\]

Every satisfying input of C extends uniquely to valid gate values.
Therefore

\[
\sum_{v,y}(-1)^{f(v,y)}=2^m\#\mathrm{SAT}(C).
\tag{H1}
\]

If Q is the total number of v and y variables, the circuit
\(D_f\widetilde H^{\otimes Q}\) has

\[
K(0,0)=2^m\#\mathrm{SAT}(C).
\]

The polynomial and circuit have polynomial size; f is a sum of linear,
quadratic, and cubic monomials, implementable by Z, CZ, CCZ and a
possible global sign. Thus exact evaluation of one specified Weyl
entry for degree-three phases is #P-hard under polynomial-time
reductions. This does not prove unconditional superpolynomial lower
bounds, and it says nothing prohibitive about a restricted structured
subclass. It does show why a universal rank-only polynomial-time
replacement is not expected. Montanaro (2016), §3.1 Proposition 6,
provides the related standard hardness result for cubic polynomial gaps.

This evaluation hardness does not contradict a query theorem that
treats a scalar-entry oracle as given: that theorem accounts for the
number of oracle calls, not the work hidden inside the oracle.

## H4. Branch only on variables needed to reach degree two

For a fixed requested x, let f(p) be its path exponent, including the
frequency term. Choose S⊆{1,…,h} such that every ANF monomial m leaves
at most two variables outside S:

\[
|m\setminus S|\le2\quad\text{for every monomial }m.
\tag{H2}
\]

Then

\[
\sum_p(-1)^{f(p)}
=\sum_{b\in\mathbb F_2^S}
\sum_{p_{\bar S}}(-1)^{f(b,p_{\bar S})}.
\tag{H3}
\]

Every inner sum is quadratic and uses the exact elimination algorithm.
The running time is \(2^{|S|}\operatorname{poly}(h,|f|)\), and the final
addition uses exact integers. This avoids 2^h enumeration when |S|≪h.

For cubic f, condition (H2) is exactly a hitting set for cubic
monomials. This is **Montanaro, §4 Proposition 13**, directly, and is
labelled as such in the code. For degree d>3, hitting each monomial once
is insufficient: at least d−2 of that monomial's variables must be in S.
The code checks the stronger condition, chooses a greedy valid set,
and makes no minimum-cardinality claim.

Branches may have different ranks and may cancel one another. One
cannot sum their absolute values and call that the original amplitude.
This is a natural place to retain exact signed integers throughout.

The relevant nonlinear parameter can be reduced further by an
invertible linear change of path variables before selecting S. Such
changes preserve the signed sum; finding a globally best change or a
smallest quadratizing S is not solved here. It is an optimization
direction, not a theorem of guaranteed efficient preprocessing.

## H5. A second exact execution method with cost exponential in q

For one fixed input x, propagate its integer column through the circuit.
At a phase translation, multiply each amplitude by the corresponding
sign and permute by a. At a Hadamard on wire r, use

\[
v'_y=(-1)^{y_r}v_y+v_{y+e_r}.
\]

Finally compute \(\sum_y(-1)^{u\cdot(y+x)}v_y\). This uses O(2^q)
memory and O(L2^q) elementary amplitude updates, plus explicit phase
evaluation costs, for L gates. It never enumerates 2^h paths. Integer
bit lengths grow with h and must be included in bit-complexity estimates.

This method works at every phase degree. It is often the best reference
method when q is small and h is large, which is why the large-h tests
use it as an independent verification route. Depending on the instance,
one can choose between state-vector propagation, quadratic compilation,
or quadratizing branch evaluation. None of these choices by itself
identifies an unknown gate library.

## H6. Extension agenda with explicit boundaries

1. **Input-restricted quadratic paths.** A high-degree joint F can be
   quadratic in p for a particular x. Evaluate after restricting x
   before paying for nonlinear branches. The polar matrix may then
   depend on x, so the uniform-support theorem cannot be reused without
   further proof.
2. **Partial observations.** Endpoint-fiber aggregation (Q14) remains
   the exact observable quotient. Nonlinear phase information within
   fibers can remain hidden even if every available frequency is read.
3. **Anchored full Fourier identification.** Despite evaluation
   hardness, the exact scalar-oracle query optimum 2^q+q for
   \(U_{a,P}\widetilde H^{\otimes q}\) holds for arbitrary Boolean P:
   it uses full Fourier inversion. The theorem is about calls to an
   exact oracle and classical postprocessing, not a polynomial-time
   implementation for all cubic circuits.
4. **Noise and physical sampling.** All results in this package use
   exact signed observations. Establishing robust noisy reconstruction
   and its physical sample complexity remains a separate unsolved task.
   The deterministic support cancellation identities do not authorize
   treating a measured small value as an exact zero without an error
   model.

## References

- Ashley Montanaro, *Quantum circuits and low-degree polynomials over
  F₂*, arXiv:1607.08473, especially Propositions 6 and 13.
  <https://arxiv.org/html/1607.08473v1>
- Scott Aaronson and Daniel Gottesman, *Improved Simulation of
  Stabilizer Circuits*, Phys. Rev. A 70, 052328 (2004).
  <https://arxiv.org/abs/quant-ph/0406196>
- Niel de Beaudrap and Steven Herbert, *Fast Stabiliser Simulation with
  Quadratic Form Expansions*, Quantum 6, 803 (2022).
  <https://arxiv.org/abs/2109.08629>
