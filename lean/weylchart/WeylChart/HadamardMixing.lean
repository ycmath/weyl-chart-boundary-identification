/-
  WeylChart.HadamardMixing — Exact Solution of the Single-Hadamard Mixing Extension
  Problem on the Flat Weyl Operator Chart:

    1. Unpacking-free 2-point Weyl butterfly for wire-r Hadamard H~^(r) = Z_{e_r} + X_{e_r}:
         K_{T H~^(r)}(u, x) = (-1)^{x_r} K_T(u, x) + (-1)^{u_r} K_T(u, x + e_r),
       together with the exact involution (H~^(r))^2 = 2 I_{2^q}.
    2. Closed-form two-path Weyl interference law for W = U_{a1, P1} H~^(r) U_{a2, P2}
       with entries strictly in {0, +2, -2}, governed by the routing polynomial
         Delta_r(x) = (x + a2)_r + P1(x + a2) + P1(x + a2 + e_r) in RM(max(t-1, 1), q).
    3. Single-Slice Zero-Blindness Theorem: any single frequency slice (e.g. u = 0_q)
       suffers destructive-interference zeros on half the domain and fails to distinguish
       distinct RM(1, q) phase gates with distinct operators W != W'.
    4. Non-Abelian Gauge Equivalence Theorem: explicit operator-level proof of all three
       gauge families leaving U1 H~^(r) U2 strictly invariant across all 4^q entries:
         (a) Pauli X_r <-> Z_r conjugation swap,
         (b) Pauli Z_r <-> X_r conjugation swap,
         (c) Wire-r-free monomial commutant (c_r = 0, R(y + e_r) = R(y)).
    5. Paired-Doublet Complementary Recovery & Anchored Uniqueness Theorem:
       the frequency doublet (K_W(u0, x), K_W(u0 + e_r, x)) satisfies K^2 + K'^2 = 4,
       extracts both Delta_r(x) and the constructive phase without zero-blindness,
       and whenever U2 is anchored, O(q + D_t) low-weight boundary doublets uniquely
       identify BOTH (a1, P1) and (a2, P2) across all 2^q inputs!

  Core Lean 4 only (no mathlib, no sorry, no native_decide, no Classical.choice).
-/
import WeylChart.BoundaryIdentifiability

namespace WeylChart

/-! ### 1. Matrix linearity, monomial composition, and wire-r Hadamard butterfly -/

theorem weylChart_add_all_q {q : Nat} (A B : BV q → BV q → Int) (u x : BV q) :
    weylChart (fun y z => A y z + B y z) u x = weylChart A u x + weylChart B u x := by
  dsimp [weylChart, hadamardLeft]
  have hlin : ∀ y : BV q, pm1 (bdot u y) * (A y x + B y x) =
      pm1 (bdot u y) * A y x + pm1 (bdot u y) * B y x :=
    fun _ => Int.mul_add _ _ _
  rw [sumBV_congr hlin, sumBV_add, Int.mul_add]

theorem matMulBV_add_right_all_q {q : Nat} (T A B : BV q → BV q → Int) (y x : BV q) :
    matMulBV T (fun z w => A z w + B z w) y x = matMulBV T A y x + matMulBV T B y x := by
  dsimp [matMulBV]
  have hlin : ∀ z : BV q, T y z * (A z x + B z x) = T y z * A z x + T y z * B z x :=
    fun _ => Int.mul_add _ _ _
  rw [sumBV_congr hlin, sumBV_add]

theorem matMulBV_add_left_all_q {q : Nat} (A B U : BV q → BV q → Int) (y x : BV q) :
    matMulBV (fun z w => A z w + B z w) U y x = matMulBV A U y x + matMulBV B U y x := by
  dsimp [matMulBV]
  have hlin : ∀ z : BV q, (A y z + B y z) * U z x = A y z * U z x + B y z * U z x :=
    fun _ => Int.add_mul _ _ _
  rw [sumBV_congr hlin, sumBV_add]

/-- Exact groupoid/semidirect composition law of phase-polynomial monomial operators:
      U_{a1, P1} * U_{a2, P2} = U_{a1 + a2, x |-> P2(x) + P1(x + a2)}. -/
theorem phaseGateMat_mul_all_q {q : Nat}
    (a1 : BV q) (P1 : BV q → Bool) (a2 : BV q) (P2 : BV q → Bool) (z x : BV q) :
    matMulBV (phaseGateMat a1 P1) (phaseGateMat a2 P2) z x =
      phaseGateMat (bxor a1 a2) (fun v => xor (P2 v) (P1 (bxor v a2))) z x := by
  dsimp [matMulBV, phaseGateMat]
  have hterm : ∀ y : BV q,
      (if z = bxor y a1 then pm1 (P1 y) else 0) * (if y = bxor x a2 then pm1 (P2 x) else 0) =
      (if y = bxor x a2 then (if z = bxor y a1 then pm1 (P1 y) else 0) * pm1 (P2 x) else 0) := by
    intro y
    by_cases hy : y = bxor x a2
    · simp only [hy, ite_true]
    · simp only [hy, ite_false, Int.mul_zero]
  rw [sumBV_congr hterm, sumBV_delta_all_q (bxor x a2)]
  have hshift : bxor (bxor x a2) a1 = bxor x (bxor a1 a2) := by
    rw [bxor_assoc, bxor_comm a2 a1]
  rw [hshift]
  by_cases hz : z = bxor x (bxor a1 a2)
  · simp only [hz, ite_true, pm1_xor, Int.mul_comm]
  · simp only [hz, ite_false, Int.zero_mul]

/-- Unscaled single-wire Hadamard operator H~^(r) = sqrt(2) * H^(r) = Z_{e_r} + X_{e_r}
    on wire r in Fin q, decomposed into two elementary phase-polynomial gates. -/
def hadamardWireMat {q : Nat} (r : Fin q) (z y : BV q) : Int :=
  phaseGateMat (bzero q) (fun v => bget v r) z y +
  phaseGateMat (unitBV q r) (fun _ => false) z y

/-- Explicit computational-basis entries of H~^(r). -/
theorem hadamardWireMat_entries_all_q {q : Nat} (r : Fin q) (z y : BV q) :
    hadamardWireMat r z y =
      (if z = y then pm1 (bget y r) else 0) +
      (if z = bxor y (unitBV q r) then 1 else 0) := by
  dsimp [hadamardWireMat, phaseGateMat, pm1]
  rw [bxor_zero_right]

/-- Exact Hadamard involution law: (H~^(r))^2 = 2 * I_{2^q} for all q and all wires r. -/
theorem hadamard_square_eq_two_id_all_q {q : Nat} (r : Fin q) (z x : BV q) :
    matMulBV (hadamardWireMat r) (hadamardWireMat r) z x = 2 * idMatBV z x := by
  unfold hadamardWireMat
  rw [matMulBV_add_left_all_q, matMulBV_add_right_all_q, matMulBV_add_right_all_q,
      phaseGateMat_mul_all_q, phaseGateMat_mul_all_q,
      phaseGateMat_mul_all_q, phaseGateMat_mul_all_q]
  simp only [bxor_zero_left, bxor_zero_right, bxor_self]
  dsimp [phaseGateMat, idMatBV]
  rw [bxor_zero_right]
  by_cases hzx : z = x
  · subst hzx
    have hne : z ≠ bxor z (unitBV q r) := by
      intro heq
      have h0 : bxor z z = bxor z (bxor z (unitBV q r)) := congrArg (bxor z) heq
      rw [bxor_self, bxor_cancel_left] at h0
      exact unitBV_ne_bzero_all_q r h0.symm
    simp only [hne, ite_true, ite_false]
    cases bget z r <;> decide
  · simp only [hzx, ite_false]
    by_cases hzx' : z = bxor x (unitBV q r)
    · simp only [hzx', ite_true]
      have hflip : bget (bxor x (unitBV q r)) r = !(bget x r) := by
        rw [bget_bxor_all_q, bget_unitBV_all_q r r, Nat.beq_refl]
        cases bget x r <;> rfl
      rw [hflip]
      cases bget x r <;> decide
    · simp only [hzx', ite_false]
      omega

/-- Symbolic all-q Unpacking-Free Right Hadamard Butterfly on the Weyl Chart:
    for ANY operator T and ANY wire r in Fin q,
      K_{T H~^(r)}(u, x) = (-1)^{x_r} K_T(u, x) + (-1)^{u_r} K_T(u, x + e_r). -/
theorem weylChart_hadamard_right_all_q {q : Nat}
    (T : BV q → BV q → Int) (r : Fin q) (u x : BV q) :
    weylChart (matMulBV T (hadamardWireMat r)) u x =
      pm1 (bget x r) * weylChart T u x +
      pm1 (bget u r) * weylChart T u (bxor x (unitBV q r)) := by
  have hmul : ∀ y z : BV q,
      matMulBV T (hadamardWireMat r) y z =
        matMulBV T (phaseGateMat (bzero q) (fun v => bget v r)) y z +
        matMulBV T (phaseGateMat (unitBV q r) (fun _ => false)) y z :=
    fun y z => matMulBV_add_right_all_q T _ _ y z
  have hcongr : weylChart (matMulBV T (hadamardWireMat r)) u x =
      weylChart (fun y z =>
        matMulBV T (phaseGateMat (bzero q) (fun v => bget v r)) y z +
        matMulBV T (phaseGateMat (unitBV q r) (fun _ => false)) y z) u x := by
    dsimp [weylChart, hadamardLeft]
    rw [sumBV_congr (fun y => by rw [hmul y x])]
  rw [hcongr, weylChart_add_all_q,
      weylChart_phaseGate_right_all_q, weylChart_phaseGate_right_all_q,
      bdot_zero_right, bxor_zero_right, Bool.xor_false, Bool.false_xor,
      bdot_symm u (unitBV q r), bdot_unitBV_left_all_q]

/-! ### 2. Closed-form single-Hadamard sandwich law & zero-blindness vs doublet recovery -/

/-- Sandwich operator W = U_{a1, P1} * H~^(r) * U_{a2, P2} (U2 acts first on |x>). -/
def hadamardSandwichMat {q : Nat} (r : Fin q)
    (a1 : BV q) (P1 : BV q → Bool) (a2 : BV q) (P2 : BV q → Bool) (z x : BV q) : Int :=
  matMulBV (matMulBV (phaseGateMat a1 P1) (hadamardWireMat r)) (phaseGateMat a2 P2) z x

/-- Explicit two-monomial decomposition of W = U1 H~^(r) U2:
      W = U_{a1 + a2, x |-> P2(x) + (x + a2)_r + P1(x + a2)}
        + U_{a1 + a2 + e_r, x |-> P2(x) + P1(x + a2 + e_r)}. -/
theorem hadamardSandwich_eq_two_phaseGates_all_q {q : Nat} (r : Fin q)
    (a1 : BV q) (P1 : BV q → Bool) (a2 : BV q) (P2 : BV q → Bool) (z x : BV q) :
    hadamardSandwichMat r a1 P1 a2 P2 z x =
      phaseGateMat (bxor a1 a2)
        (fun v => xor (P2 v) (xor (bget (bxor v a2) r) (P1 (bxor v a2)))) z x +
      phaseGateMat (bxor (bxor a1 a2) (unitBV q r))
        (fun v => xor (P2 v) (P1 (bxor (bxor v a2) (unitBV q r)))) z x := by
  unfold hadamardSandwichMat hadamardWireMat
  have hleft : ∀ y w : BV q,
      matMulBV (phaseGateMat a1 P1)
        (fun u v => phaseGateMat (bzero q) (fun s => bget s r) u v +
                    phaseGateMat (unitBV q r) (fun _ => false) u v) y w =
      phaseGateMat a1 (fun w' => xor (bget w' r) (P1 w')) y w +
      phaseGateMat (bxor a1 (unitBV q r)) (fun w' => P1 (bxor w' (unitBV q r))) y w := by
    intro y w
    rw [matMulBV_add_right_all_q, phaseGateMat_mul_all_q, phaseGateMat_mul_all_q]
    simp only [bxor_zero_right, Bool.false_xor]
  have hcongr :
      matMulBV (matMulBV (phaseGateMat a1 P1)
        (fun u v => phaseGateMat (bzero q) (fun s => bget s r) u v +
                    phaseGateMat (unitBV q r) (fun _ => false) u v))
        (phaseGateMat a2 P2) z x =
      matMulBV (fun y w =>
        phaseGateMat a1 (fun w' => xor (bget w' r) (P1 w')) y w +
        phaseGateMat (bxor a1 (unitBV q r)) (fun w' => P1 (bxor w' (unitBV q r))) y w)
        (phaseGateMat a2 P2) z x := by
    exact sumBV_congr (fun w => congrArg (fun M => M * phaseGateMat a2 P2 w x) (hleft z w))
  rw [hcongr, matMulBV_add_left_all_q, phaseGateMat_mul_all_q, phaseGateMat_mul_all_q]
  have hsh : bxor (bxor a1 (unitBV q r)) a2 = bxor (bxor a1 a2) (unitBV q r) := by
    rw [bxor_assoc, bxor_comm (unitBV q r) a2, ← bxor_assoc]
  rw [hsh]

/-- Interference routing bit Delta_r(x) = (x + a2)_r + P1(x + a2) + P1(x + a2 + e_r):
    selects whether u_r = 0 or u_r = 1 carries constructive interference (+-2 vs 0). -/
def sandwichRoutingBit {q : Nat} (r : Fin q)
    (P1 : BV q → Bool) (a2 : BV q) (x : BV q) : Bool :=
  xor (bget (bxor x a2) r) (xor (P1 (bxor x a2)) (P1 (bxor (bxor x a2) (unitBV q r))))

/-- Constructive-branch phase exponent Phi_W(u, x) of W = U1 H~^(r) U2. -/
def sandwichPhaseBit {q : Nat} (r : Fin q)
    (a1 : BV q) (P1 : BV q → Bool) (a2 : BV q) (P2 : BV q → Bool) (u x : BV q) : Bool :=
  xor (bdot u (bxor a1 a2))
      (xor (P2 x) (xor (bget (bxor x a2) r) (P1 (bxor x a2))))

/-- Exact Closed-Form Weyl Interference Theorem for W = U1 H~^(r) U2:
      K_W(u, x) = (-1)^{Phi_W(u, x)} * (1 + (-1)^{u_r + Delta_r(x)})
                = 2 * (-1)^{Phi_W(u, x)}   if u_r = Delta_r(x),
                  0                         if u_r != Delta_r(x). -/
theorem weylChart_hadamard_sandwich_all_q {q : Nat} (r : Fin q)
    (a1 : BV q) (P1 : BV q → Bool) (a2 : BV q) (P2 : BV q → Bool) (u x : BV q) :
    weylChart (hadamardSandwichMat r a1 P1 a2 P2) u x =
      (if bget u r = sandwichRoutingBit r P1 a2 x
       then 2 * pm1 (sandwichPhaseBit r a1 P1 a2 P2 u x)
       else 0) := by
  have hcongr :
      weylChart (hadamardSandwichMat r a1 P1 a2 P2) u x =
      weylChart (fun z w =>
        phaseGateMat (bxor a1 a2)
          (fun v => xor (P2 v) (xor (bget (bxor v a2) r) (P1 (bxor v a2)))) z w +
        phaseGateMat (bxor (bxor a1 a2) (unitBV q r))
          (fun v => xor (P2 v) (P1 (bxor (bxor v a2) (unitBV q r)))) z w) u x := by
    dsimp [weylChart, hadamardLeft]
    exact congrArg (fun S => pm1 (bdot u x) * S)
      (sumBV_congr (fun z => by rw [hadamardSandwich_eq_two_phaseGates_all_q]))
  rw [hcongr, weylChart_add_all_q]
  have hpA : ∀ (a : BV q) (P : BV q → Bool),
      weylChart (phaseGateMat a P) u x = pm1 (xor (P x) (bdot u a)) := by
    intro a P
    have hid : ∀ z w : BV q, matMulBV idMatBV (phaseGateMat a P) z w = phaseGateMat a P z w := by
      intro z w
      dsimp [matMulBV, idMatBV]
      have ht : ∀ y : BV q,
          (if z = y then (1 : Int) else 0) * phaseGateMat a P y w =
          (if y = z then phaseGateMat a P y w else 0) := by
        intro y
        by_cases hy : y = z
        · subst hy; simp only [ite_true, Int.one_mul]
        · have hy' : z ≠ y := fun h => hy h.symm
          simp only [hy, hy', ite_false, Int.zero_mul]
      rw [sumBV_congr ht, sumBV_delta_all_q z]
    have hc : weylChart (phaseGateMat a P) u x =
        weylChart (matMulBV idMatBV (phaseGateMat a P)) u x := by
      dsimp [weylChart, hadamardLeft]
      exact congrArg (fun S => pm1 (bdot u x) * S)
        (sumBV_congr (fun z => by rw [hid z x]))
    rw [hc, weylChart_phaseGate_right_all_q, weylChart_id_all_q, Int.mul_one]
  rw [hpA, hpA, bdot_xor_right u (bxor a1 a2) (unitBV q r),
      bdot_symm u (unitBV q r), bdot_unitBV_left_all_q]
  unfold sandwichRoutingBit sandwichPhaseBit
  cases bdot u (bxor a1 a2) <;> cases P2 x <;> cases bget (bxor x a2) r <;>
    cases P1 (bxor x a2) <;> cases P1 (bxor (bxor x a2) (unitBV q r)) <;>
    cases bget u r <;> decide

/-- Single-Slice Zero-Blindness Theorem:
    probing ONLY u = 0_q fails to identify phase gates separated by a wire-r Hadamard!
    Specifically, for P1 = 0 and a2 = 0_q, the two RM(1, q) phase polynomials
    P2(x) = false and P2'(x) = x_r have DISTINCT sandwich operators W != W',
    yet IDENTICAL Weyl slices K_W(0_q, x) = K_{W'}(0_q, x) across ALL 2^q inputs x! -/
theorem hadamard_single_slice_blindness_all_q {q : Nat} (r : Fin q) (a1 : BV q) :
    let W0 := hadamardSandwichMat r a1 (fun _ => false) (bzero q) (fun _ => false)
    let W1 := hadamardSandwichMat r a1 (fun _ => false) (bzero q) (fun x => bget x r)
    (∀ x : BV q, weylChart W0 (bzero q) x = weylChart W1 (bzero q) x) ∧
    weylChart W0 (unitBV q r) (unitBV q r) ≠ weylChart W1 (unitBV q r) (unitBV q r) := by
  refine ⟨?_, ?_⟩
  · intro x
    rw [weylChart_hadamard_sandwich_all_q, weylChart_hadamard_sandwich_all_q]
    unfold sandwichRoutingBit sandwichPhaseBit
    simp only [bget_bzero_all_q, bxor_zero_right, bdot_zero_left]
    cases bget x r <;> decide
  · rw [weylChart_hadamard_sandwich_all_q, weylChart_hadamard_sandwich_all_q]
    unfold sandwichRoutingBit sandwichPhaseBit
    simp only [bget_unitBV_all_q r r, Nat.beq_refl, bxor_zero_right]
    cases bdot (unitBV q r) a1 <;> decide

/-- Paired-Doublet Complementary Support & Exact Invariant Extraction Theorem:
    for ANY baseline frequency u0 with (u0)_r = false and ANY input x in F_2^q,
    let k0 = K_W(u0, x) and k1 = K_W(u0 + e_r, x). Then:
      1. Strictly complementary energy: k0^2 + k1^2 = 4 and k0 * k1 = 0;
      2. Zero-blindness elimination: Delta_r(x) = true iff k0 = 0 (equivalently k1 != 0);
      3. Constructive phase extraction: the unique nonzero entry in {k0, k1} equals
         2 * (-1)^{Phi_W(u, x)} at u = u0 (if Delta_r(x) = false) or u = u0 + e_r (if true). -/
theorem hadamard_doublet_complementary_and_extract_all_q {q : Nat} (r : Fin q)
    (a1 : BV q) (P1 : BV q → Bool) (a2 : BV q) (P2 : BV q → Bool)
    (u0 x : BV q) (hu0 : bget u0 r = false) :
    let k0 := weylChart (hadamardSandwichMat r a1 P1 a2 P2) u0 x
    let k1 := weylChart (hadamardSandwichMat r a1 P1 a2 P2) (bxor u0 (unitBV q r)) x
    k0 * k0 + k1 * k1 = 4 ∧
    k0 * k1 = 0 ∧
    (sandwichRoutingBit r P1 a2 x = false ↔ k1 = 0) ∧
    (sandwichRoutingBit r P1 a2 x = true  ↔ k0 = 0) ∧
    k0 + k1 = 2 * pm1 (sandwichPhaseBit r a1 P1 a2 P2
                        (if sandwichRoutingBit r P1 a2 x then bxor u0 (unitBV q r) else u0) x) := by
  have hu1 : bget (bxor u0 (unitBV q r)) r = true := by
    rw [bget_bxor_all_q, hu0, bget_unitBV_all_q r r, Nat.beq_refl]
    rfl
  dsimp only
  rw [weylChart_hadamard_sandwich_all_q, weylChart_hadamard_sandwich_all_q, hu0, hu1]
  cases hrot : sandwichRoutingBit r P1 a2 x
  · simp only [Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false]
    cases sandwichPhaseBit r a1 P1 a2 P2 u0 x <;> decide
  · simp only [Bool.false_eq_true, ite_true, ite_false]
    cases sandwichPhaseBit r a1 P1 a2 P2 (bxor u0 (unitBV q r)) x <;> decide

/-! ### 3. Exact Non-Abelian Gauge Group of U1 H~^(r) U2 (All 4^q Entries Invariant) -/

/-- Gauge Family 1 (Pauli X_r <-> Z_r Hadamard Conjugation):
    replacing (a1, P1, a2, P2) by
      a1' = a1 + e_r,  P1'(y) = P1(y + e_r),
      a2' = a2,        P2'(x) = P2(x) + (x + a2)_r
    leaves the entire 2^q x 2^q operator U1 H~^(r) U2 strictly identical! -/
theorem hadamard_pauli_XZ_gauge_all_q {q : Nat} (r : Fin q)
    (a1 : BV q) (P1 : BV q → Bool) (a2 : BV q) (P2 : BV q → Bool) (z x : BV q) :
    hadamardSandwichMat r
      (bxor a1 (unitBV q r)) (fun y => P1 (bxor y (unitBV q r)))
      a2 (fun v => xor (P2 v) (bget (bxor v a2) r)) z x =
    hadamardSandwichMat r a1 P1 a2 P2 z x := by
  rw [hadamardSandwich_eq_two_phaseGates_all_q, hadamardSandwich_eq_two_phaseGates_all_q]
  have hsh1 : bxor (bxor a1 (unitBV q r)) a2 = bxor (bxor a1 a2) (unitBV q r) := by
    rw [bxor_assoc, bxor_comm (unitBV q r) a2, ← bxor_assoc]
  have hph1 : (fun v => xor (xor (P2 v) (bget (bxor v a2) r))
                            (xor (bget (bxor v a2) r) (P1 (bxor (bxor v a2) (unitBV q r))))) =
              (fun v => xor (P2 v) (P1 (bxor (bxor v a2) (unitBV q r)))) := by
    funext v
    cases P2 v <;> cases bget (bxor v a2) r <;> cases P1 (bxor (bxor v a2) (unitBV q r)) <;> rfl
  have hph2 : (fun v => xor (xor (P2 v) (bget (bxor v a2) r))
                            (P1 (bxor (bxor (bxor v a2) (unitBV q r)) (unitBV q r)))) =
              (fun v => xor (P2 v) (xor (bget (bxor v a2) r) (P1 (bxor v a2)))) := by
    funext v
    rw [bxor_cancel_right]
    cases P2 v <;> cases bget (bxor v a2) r <;> cases P1 (bxor v a2) <;> rfl
  rw [hsh1, bxor_cancel_right, hph1, hph2, Int.add_comm]

/-- Gauge Family 2 (Pauli Z_r <-> X_r Hadamard Conjugation):
    replacing (a1, P1, a2, P2) by
      a1' = a1,        P1'(y) = P1(y) + y_r,
      a2' = a2 + e_r,  P2'(x) = P2(x)
    leaves the entire 2^q x 2^q operator U1 H~^(r) U2 strictly identical! -/
theorem hadamard_pauli_ZX_gauge_all_q {q : Nat} (r : Fin q)
    (a1 : BV q) (P1 : BV q → Bool) (a2 : BV q) (P2 : BV q → Bool) (z x : BV q) :
    hadamardSandwichMat r
      a1 (fun y => xor (P1 y) (bget y r))
      (bxor a2 (unitBV q r)) P2 z x =
    hadamardSandwichMat r a1 P1 a2 P2 z x := by
  rw [hadamardSandwich_eq_two_phaseGates_all_q, hadamardSandwich_eq_two_phaseGates_all_q]
  have hsh1 : bxor a1 (bxor a2 (unitBV q r)) = bxor (bxor a1 a2) (unitBV q r) := by
    rw [← bxor_assoc]
  have hph1 : (fun v => xor (P2 v)
                            (xor (bget (bxor v (bxor a2 (unitBV q r))) r)
                                 (xor (P1 (bxor v (bxor a2 (unitBV q r))))
                                      (bget (bxor v (bxor a2 (unitBV q r))) r)))) =
              (fun v => xor (P2 v) (P1 (bxor (bxor v a2) (unitBV q r)))) := by
    funext v
    rw [← bxor_assoc v a2 (unitBV q r)]
    cases P2 v <;> cases bget (bxor (bxor v a2) (unitBV q r)) r <;>
      cases P1 (bxor (bxor v a2) (unitBV q r)) <;> rfl
  have hph2 : (fun v => xor (P2 v)
                            (xor (P1 (bxor (bxor v (bxor a2 (unitBV q r))) (unitBV q r)))
                                 (bget (bxor (bxor v (bxor a2 (unitBV q r))) (unitBV q r)) r))) =
              (fun v => xor (P2 v) (xor (bget (bxor v a2) r) (P1 (bxor v a2)))) := by
    funext v
    have hv : bxor (bxor v (bxor a2 (unitBV q r))) (unitBV q r) = bxor v a2 := by
      rw [← bxor_assoc v a2 (unitBV q r), bxor_cancel_right]
    rw [hv]
    cases P2 v <;> cases bget (bxor v a2) r <;> cases P1 (bxor v a2) <;> rfl
  rw [hsh1, bxor_cancel_right, hph1, hph2, Int.add_comm]

/-- Gauge Family 3 (Wire-r-Free Monomial Commutant of Dimension (q - 1) + D_{t, q-1}):
    for ANY shift c with c_r = 0 and ANY phase R independent of wire r (`R(y + e_r) = R(y)`),
    replacing (a1, P1, a2, P2) by
      a1' = a1 + c,  P1'(y) = P1(y + c) + R(y + c),
      a2' = a2 + c,  P2'(x) = P2(x) + R(x + a2)
    leaves the entire 2^q x 2^q operator U1 H~^(r) U2 strictly identical! -/
theorem hadamard_wire_free_gauge_all_q {q : Nat} (r : Fin q)
    (a1 : BV q) (P1 : BV q → Bool) (a2 : BV q) (P2 : BV q → Bool)
    (c : BV q) (hc : bget c r = false)
    (R : BV q → Bool) (hR : ∀ y : BV q, R (bxor y (unitBV q r)) = R y)
    (z x : BV q) :
    hadamardSandwichMat r
      (bxor a1 c) (fun y => xor (P1 (bxor y c)) (R (bxor y c)))
      (bxor a2 c) (fun v => xor (P2 v) (R (bxor v a2))) z x =
    hadamardSandwichMat r a1 P1 a2 P2 z x := by
  rw [hadamardSandwich_eq_two_phaseGates_all_q, hadamardSandwich_eq_two_phaseGates_all_q]
  have hsh : bxor (bxor a1 c) (bxor a2 c) = bxor a1 a2 := by
    calc bxor (bxor a1 c) (bxor a2 c)
        = bxor a1 (bxor c (bxor c a2)) := by rw [bxor_assoc, bxor_comm a2 c]
      _ = bxor a1 a2 := by rw [bxor_cancel_left]
  have hph1 : (fun v => xor (xor (P2 v) (R (bxor v a2)))
                            (xor (bget (bxor v (bxor a2 c)) r)
                                 (xor (P1 (bxor (bxor v (bxor a2 c)) c))
                                      (R (bxor (bxor v (bxor a2 c)) c))))) =
              (fun v => xor (P2 v) (xor (bget (bxor v a2) r) (P1 (bxor v a2)))) := by
    funext v
    have hvc : bxor (bxor v (bxor a2 c)) c = bxor v a2 := by
      rw [← bxor_assoc v a2 c, bxor_cancel_right]
    have hbget : bget (bxor v (bxor a2 c)) r = bget (bxor v a2) r := by
      rw [← bxor_assoc v a2 c, bget_bxor_all_q, hc, Bool.xor_false]
    rw [hvc, hbget]
    cases P2 v <;> cases R (bxor v a2) <;> cases bget (bxor v a2) r <;> cases P1 (bxor v a2) <;> rfl
  have hph2 : (fun v => xor (xor (P2 v) (R (bxor v a2)))
                            (xor (P1 (bxor (bxor (bxor v (bxor a2 c)) (unitBV q r)) c))
                                 (R (bxor (bxor (bxor v (bxor a2 c)) (unitBV q r)) c)))) =
              (fun v => xor (P2 v) (P1 (bxor (bxor v a2) (unitBV q r)))) := by
    funext v
    have hvcr : bxor (bxor (bxor v (bxor a2 c)) (unitBV q r)) c = bxor (bxor v a2) (unitBV q r) := by
      calc bxor (bxor (bxor v (bxor a2 c)) (unitBV q r)) c
          = bxor (bxor (bxor v a2) c) (bxor c (unitBV q r)) := by
              rw [← bxor_assoc v a2 c, bxor_assoc (bxor (bxor v a2) c), bxor_comm (unitBV q r) c]
        _ = bxor (bxor v a2) (bxor c (bxor c (unitBV q r))) := by rw [bxor_assoc (bxor v a2)]
        _ = bxor (bxor v a2) (unitBV q r) := by rw [bxor_cancel_left]
    rw [hvcr, hR (bxor v a2)]
    cases P2 v <;> cases R (bxor v a2) <;> cases P1 (bxor (bxor v a2) (unitBV q r)) <;> rfl
  rw [hsh, hph1, hph2]

/-! ### 4. Anchored Low-Weight Paired-Doublet Uniqueness Theorem -/

/-- Every single-wire coordinate x_r lies in RM(d, q) for all degrees d >= 1. -/
theorem isRM_bget_all_q : {q : Nat} → (d : Nat) → 1 ≤ d → (r : Fin q) →
    isRM d (fun x => bget x r)
  | 0,     _, _,  r          => Fin.elim0 r
  | _ + 1, d, hd, ⟨0, _⟩     => by
      intro ⟨bs, s⟩ hs
      cases bs
      · simp only [moebius, bget]
        exact moebius_const_false_all_q s
      · simp only [moebius, bget, moebius_const_false_all_q s, Bool.false_xor]
        rw [moebius_const_all_q true s]
        have hne : s ≠ bzero _ := by
          intro heq
          rw [heq] at hs
          simp only [bweight, ite_true, bweight_bzero] at hs
          omega
        simp only [hne, ite_false]
  | _ + 1, d, hd, ⟨i + 1, hr⟩ => by
      intro ⟨bs, s⟩ hs
      cases bs
      · simp only [moebius, bget]
        simp only [bweight, Bool.false_eq_true, ite_false, Nat.zero_add] at hs
        exact isRM_bget_all_q d hd ⟨i, Nat.lt_of_succ_lt_succ hr⟩ s hs
      · simp only [moebius, bget]
        cases moebius (fun v => bget v ⟨i, Nat.lt_of_succ_lt_succ hr⟩) s <;> rfl

private theorem isRM_and_const_all_q {q : Nat} (d : Nat) (b : Bool) (f : BV q → Bool)
    (hf : isRM d f) : isRM d (fun x => b && f x) := by
  cases b
  · intro s _
    exact moebius_const_false_all_q s
  · intro s hs
    simpa only [Bool.true_and] using hf s hs

/-- Anchored Low-Weight Paired-Doublet Uniqueness Theorem:
    for ANY degree t >= 1, suppose the right gate (a2, P2) is anchored (known from
    pure-phase words) and two left gates (a1, P1), (a1', P1') in F_2^q x RM(t, q)
    agree ONLY on the input-independent low-weight paired boundary doublets:
      1. (u = 0_q, x) and (u = e_r, x) for Hamming weight |x| <= t (2 * D_t probes),
      2. (u = e_s, 0_q) and (u = e_s + e_r, 0_q) for off-wire s != r (2 * (q - 1) probes).
    Then a1 = a1' (all q shift bits, INCLUDING wire r!) and P1(y) = P1'(y) across
    ALL 2^q inputs! -/
theorem hadamard_sandwich_unique_with_anchor_all_q {q : Nat} (t : Nat) (ht : 1 ≤ t) (r : Fin q)
    (a1 a1' : BV q) (P1 P1' : BV q → Bool)
    (hRM1 : isRM t P1) (hRM1' : isRM t P1')
    (a2 : BV q) (P2 : BV q → Bool) (hRM2 : isRM t P2)
    (hLow0 : ∀ x : BV q, bweight x ≤ t →
      weylChart (hadamardSandwichMat r a1  P1  a2 P2) (bzero q) x =
      weylChart (hadamardSandwichMat r a1' P1' a2 P2) (bzero q) x)
    (hLowR : ∀ x : BV q, bweight x ≤ t →
      weylChart (hadamardSandwichMat r a1  P1  a2 P2) (unitBV q r) x =
      weylChart (hadamardSandwichMat r a1' P1' a2 P2) (unitBV q r) x)
    (hOffWire : ∀ s : Fin q, s ≠ r →
      weylChart (hadamardSandwichMat r a1  P1  a2 P2) (unitBV q s) (bzero q) =
      weylChart (hadamardSandwichMat r a1' P1' a2 P2) (unitBV q s) (bzero q) ∧
      weylChart (hadamardSandwichMat r a1  P1  a2 P2) (bxor (unitBV q s) (unitBV q r)) (bzero q) =
      weylChart (hadamardSandwichMat r a1' P1' a2 P2) (bxor (unitBV q s) (unitBV q r)) (bzero q)) :
    a1 = a1' ∧ (∀ y : BV q, P1 y = P1' y) := by
  let rot  := sandwichRoutingBit r P1  a2
  let rot' := sandwichRoutingBit r P1' a2
  let cph  : BV q → Bool := fun x =>
    sandwichPhaseBit r a1  P1  a2 P2 (if rot  x then unitBV q r else bzero q) x
  let cph' : BV q → Bool := fun x =>
    sandwichPhaseBit r a1' P1' a2 P2 (if rot' x then unitBV q r else bzero q) x
  -- Both routing polynomials and constructive-branch phase polynomials lie in RM(t, q)!
  have hrot_rm : ∀ (P : BV q → Bool), isRM t P → isRM t (sandwichRoutingBit r P a2) := by
    intro P hP s hs
    unfold sandwichRoutingBit
    have hx_rm := (shift_rm_and_top_degree_all_q t (fun v => bget v r) a2 (isRM_bget_all_q t ht r)).1
    have hp1 := (shift_rm_and_top_degree_all_q t P a2 hP).1
    have hp2_raw := (shift_rm_and_top_degree_all_q t P (bxor a2 (unitBV q r)) hP).1 s hs
    have hp2_eq : moebius (fun x => P (bxor (bxor x a2) (unitBV q r))) s =
                  moebius (fun x => P (bxor x (bxor a2 (unitBV q r)))) s :=
      moebius_subcube_congr_all_q s (fun x _ => by rw [bxor_assoc])
    rw [moebius_xor_all_q, moebius_xor_all_q, hx_rm s hs, hp1 s hs, hp2_eq, hp2_raw]
    rfl
  have hcph_rm : ∀ (a : BV q) (P : BV q → Bool), isRM t P →
      isRM t (fun x => sandwichPhaseBit r a P a2 P2
                (if sandwichRoutingBit r P a2 x then unitBV q r else bzero q) x) := by
    intro a P hP
    have hsimp : (fun x => sandwichPhaseBit r a P a2 P2
                    (if sandwichRoutingBit r P a2 x then unitBV q r else bzero q) x) =
                 (fun x => xor (bget (bxor a a2) r && sandwichRoutingBit r P a2 x)
                               (xor (P2 x) (xor (bget (bxor x a2) r) (P (bxor x a2))))) := by
      funext x
      unfold sandwichPhaseBit
      cases sandwichRoutingBit r P a2 x
      · simp only [Bool.false_eq_true, ite_false, bdot_zero_left, Bool.and_false]
      · simp only [ite_true, bdot_unitBV_left_all_q, Bool.and_true]
    rw [hsimp]
    intro s hs
    have h1 := isRM_and_const_all_q t (bget (bxor a a2) r) (sandwichRoutingBit r P a2) (hrot_rm P hP)
    have h3 := (shift_rm_and_top_degree_all_q t (fun v => bget v r) a2 (isRM_bget_all_q t ht r)).1
    have h4 := (shift_rm_and_top_degree_all_q t P a2 hP).1
    rw [moebius_xor_all_q, moebius_xor_all_q, moebius_xor_all_q,
        h1 s hs, hRM2 s hs, h3 s hs, h4 s hs]
    rfl
  -- Low-weight doublet equality forces rot = rot' and cph = cph' on |x| <= t, hence on ALL BV q!
  have hrot_low : ∀ x : BV q, bweight x ≤ t → rot x = rot' x := by
    intro x hx
    have hd  := hadamard_doublet_complementary_and_extract_all_q r a1  P1  a2 P2 (bzero q) x (bget_bzero_all_q r)
    have hd' := hadamard_doublet_complementary_and_extract_all_q r a1' P1' a2 P2 (bzero q) x (bget_bzero_all_q r)
    rw [bxor_zero_left] at hd hd'
    have hk0 := hLow0 x hx
    cases hr0 : rot x <;> cases hr0' : rot' x
    · rfl
    · have hk0_z : weylChart (hadamardSandwichMat r a1' P1' a2 P2) (bzero q) x = 0 := hd'.2.2.2.1.mp hr0'
      rw [← hk0] at hk0_z
      have hbad : rot x = true := hd.2.2.2.1.mpr hk0_z
      rw [hr0] at hbad; cases hbad
    · have hk0_z : weylChart (hadamardSandwichMat r a1 P1 a2 P2) (bzero q) x = 0 := hd.2.2.2.1.mp hr0
      rw [hk0] at hk0_z
      have hbad : rot' x = true := hd'.2.2.2.1.mpr hk0_z
      rw [hr0'] at hbad; cases hbad
    · rfl
  have hrot_all : ∀ x : BV q, rot x = rot' x :=
    rm_determined_by_low_weight_probes_all_q t rot rot' (hrot_rm P1 hRM1) (hrot_rm P1' hRM1') hrot_low
  have hcph_low : ∀ x : BV q, bweight x ≤ t → cph x = cph' x := by
    intro x hx
    have hd  := (hadamard_doublet_complementary_and_extract_all_q r a1  P1  a2 P2 (bzero q) x (bget_bzero_all_q r)).2.2.2.2
    have hd' := (hadamard_doublet_complementary_and_extract_all_q r a1' P1' a2 P2 (bzero q) x (bget_bzero_all_q r)).2.2.2.2
    rw [bxor_zero_left] at hd hd'
    have hsum : 2 * pm1 (cph x) = 2 * pm1 (cph' x) := by
      dsimp [cph, cph', rot, rot']
      rw [← hd, ← hd', hLow0 x hx, hLowR x hx]
    apply pm1_inj
    omega
  have hcph_all : ∀ x : BV q, cph x = cph' x :=
    rm_determined_by_low_weight_probes_all_q t cph cph' (hcph_rm a1 P1 hRM1) (hcph_rm a1' P1' hRM1') hcph_low
  -- Extract wire-r shift bit a1_r = a1'_r by comparing cph at x = a2 and x = a2 + e_r!
  have hpsi_eq : ∀ y : BV q,
      xor (P1 y) (bget a1 r && sandwichRoutingBit r P1 a2 (bxor y a2)) =
      xor (P1' y) (bget a1' r && sandwichRoutingBit r P1 a2 (bxor y a2)) := by
    intro y
    have hc : sandwichPhaseBit r a1 P1 a2 P2
                (if sandwichRoutingBit r P1 a2 (bxor y a2) then unitBV q r else bzero q) (bxor y a2) =
              sandwichPhaseBit r a1' P1' a2 P2
                (if sandwichRoutingBit r P1' a2 (bxor y a2) then unitBV q r else bzero q) (bxor y a2) :=
      hcph_all (bxor y a2)
    have hr_eq : sandwichRoutingBit r P1' a2 (bxor y a2) = sandwichRoutingBit r P1 a2 (bxor y a2) :=
      (hrot_all (bxor y a2)).symm
    rw [hr_eq] at hc
    unfold sandwichPhaseBit at hc
    rw [bxor_cancel_right] at hc
    cases hrb : sandwichRoutingBit r P1 a2 (bxor y a2)
    · rw [hrb] at hc
      simp only [Bool.false_eq_true, ite_false, bdot_zero_left, Bool.and_false] at hc ⊢
      revert hc
      cases P2 (bxor y a2) <;> cases bget y r <;> cases P1 y <;> cases P1' y <;>
        intro hc <;> first | rfl | cases hc
    · rw [hrb] at hc
      simp only [ite_true, bdot_unitBV_left_all_q, bget_bxor_all_q, Bool.and_true] at hc ⊢
      revert hc
      cases bget a1 r <;> cases bget a1' r <;> cases bget a2 r <;>
        cases P2 (bxor y a2) <;> cases bget y r <;> cases P1 y <;> cases P1' y <;>
        intro hc <;> first | rfl | cases hc
  have ha1_r : bget a1 r = bget a1' r := by
    have hp0 := hpsi_eq (bzero q)
    have hp1 := hpsi_eq (unitBV q r)
    have hr0 : sandwichRoutingBit r P1 a2 (bxor (bzero q) a2) =
               sandwichRoutingBit r P1' a2 (bxor (bzero q) a2) := hrot_all (bxor (bzero q) a2)
    have hdel0 : ∀ (P : BV q → Bool),
        sandwichRoutingBit r P a2 (bxor (bzero q) a2) = xor (P (bzero q)) (P (unitBV q r)) := by
      intro P
      unfold sandwichRoutingBit
      rw [bxor_cancel_right, bget_bzero_all_q, bxor_zero_left, Bool.false_xor]
    have hdel1 : sandwichRoutingBit r P1 a2 (bxor (unitBV q r) a2) =
        !(xor (P1 (bzero q)) (P1 (unitBV q r))) := by
      unfold sandwichRoutingBit
      rw [bxor_cancel_right, bget_unitBV_all_q r r, Nat.beq_refl, bxor_self]
      cases P1 (bzero q) <;> cases P1 (unitBV q r) <;> rfl
    rw [hdel0 P1, hdel0 P1'] at hr0
    rw [hdel0 P1] at hp0
    rw [hdel1] at hp1
    revert hr0 hp0 hp1
    cases bget a1 r <;> cases bget a1' r <;>
      cases P1 (bzero q) <;> cases P1' (bzero q) <;>
      cases P1 (unitBV q r) <;> cases P1' (unitBV q r) <;>
      decide
  -- Immediately recover P1(y) = P1'(y) across ALL 2^q inputs!
  have hP1_all : ∀ y : BV q, P1 y = P1' y := by
    intro y
    have hp := hpsi_eq y
    rw [ha1_r] at hp
    revert hp
    cases P1 y <;> cases P1' y <;>
      cases (bget a1' r && sandwichRoutingBit r P1 a2 (bxor y a2)) <;>
      intro hp <;> first | rfl | cases hp
  -- Recover off-wire shift bits a1_s = a1'_s for all s != r from the off-wire doublets at x = 0_q!
  refine ⟨?_, hP1_all⟩
  apply bget_ext_all_q
  intro s
  by_cases hsr : s = r
  · rw [hsr]; exact ha1_r
  · have hus_r : bget (unitBV q s) r = false := by
      rw [bget_unitBV_all_q]
      cases hbeq : Nat.beq s.1 r.1
      · rfl
      · exfalso; exact hsr (Fin.ext (Nat.eq_of_beq_eq_true hbeq))
    obtain ⟨hoff0, hoff1⟩ := hOffWire s hsr
    have hd  := (hadamard_doublet_complementary_and_extract_all_q r a1  P1  a2 P2 (unitBV q s) (bzero q) hus_r).2.2.2.2
    have hd' := (hadamard_doublet_complementary_and_extract_all_q r a1' P1' a2 P2 (unitBV q s) (bzero q) hus_r).2.2.2.2
    have hph_eq :
        sandwichPhaseBit r a1  P1  a2 P2
          (if sandwichRoutingBit r P1  a2 (bzero q) then bxor (unitBV q s) (unitBV q r) else unitBV q s) (bzero q) =
        sandwichPhaseBit r a1' P1' a2 P2
          (if sandwichRoutingBit r P1' a2 (bzero q) then bxor (unitBV q s) (unitBV q r) else unitBV q s) (bzero q) := by
      apply pm1_inj
      rw [hoff0, hoff1] at hd
      have h2 := hd.symm.trans hd'
      omega
    have hr0_eq : sandwichRoutingBit r P1' a2 (bzero q) = sandwichRoutingBit r P1 a2 (bzero q) :=
      (hrot_all (bzero q)).symm
    rw [hr0_eq] at hph_eq
    unfold sandwichPhaseBit at hph_eq
    rw [bxor_zero_left, hP1_all a2] at hph_eq
    cases hrb0 : sandwichRoutingBit r P1 a2 (bzero q)
    · rw [hrb0] at hph_eq
      simp only [Bool.false_eq_true, ite_false, bdot_unitBV_left_all_q, bget_bxor_all_q] at hph_eq
      revert hph_eq
      cases bget a1 s <;> cases bget a1' s <;> cases bget a2 s <;>
        cases P2 (bzero q) <;> cases bget a2 r <;> cases P1' a2 <;>
        intro hph_eq <;> first | rfl | cases hph_eq
    · rw [hrb0] at hph_eq
      simp only [ite_true, bdot_xor_left, bdot_unitBV_left_all_q, bget_bxor_all_q, ha1_r] at hph_eq
      revert hph_eq
      cases bget a1 s <;> cases bget a1' s <;> cases bget a2 s <;>
        cases bget a1' r <;> cases bget a2 r <;>
        cases P2 (bzero q) <;> cases P1' a2 <;>
        intro hph_eq <;> first | rfl | cases hph_eq

end WeylChart
