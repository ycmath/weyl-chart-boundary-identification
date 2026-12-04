/-
  WeylChart.MultiHadamard — Multi-Hadamard Path Expansion, Quadratic Gauss-Sum
  Observability, Sharp Single- and Multi-Hadamard Query Optimality, and Nonlocal
  Multi-Seam Factorization Gauges on the Flat Weyl Operator Chart:

    1. Chronological Mixed-Circuit Compiler & Exact Z/X Path-Sum Law (all q, h):
       for any circuit c of signed translations U_{a, P} and h unscaled Hadamards
       H~^(r) = Z_{e_r} + X_{e_r},
         K_W(u, x) = (-1)^{<u, A_c>_2} * sum_{p in F_2^h} (-1)^{F_c(x, p) + <u, E_c p>_2},
       together with scaled orthogonality W^T W = W W^T = 2^h I_{2^q} and exact
       column/row Parseval energy sum_u K_W(u, x)^2 = sum_x K_W(u, x)^2 = 2^{q+h}.
    2. Symbolic All-h RM(2, h) Polarization, Quadratic Gauss-Sum Squared Identity,
       Radical Cancellation, Parametric Symplectic Pair Elimination, the 3-Variable
       Radical-Offset Witness Q(111) = 1, and the Cubic CCZ * (H~)^{x3} Amplitude-6
       Counterexample (K_W(0, 0) = 6, nonzero frequencies +-2).
    3. Sharp Single-Hadamard Anchored Query Optimality (all q >= 1, t >= 1):
       - Support-phase decoupling on u_r = Delta_r(x);
       - Sharp predetermined uniqueness from 2(q + D_{t, q-1}) scalar probes and sharp
         adaptive uniqueness from q + D_{t, q} scalar probes;
       - Matching disjoint-support predetermined lower bound M_0 + M_1;
       - Matching all-dimension affine-product ternary adaptive lower bound M_D + M_theta.
    4. All-(q, mu, t) Multi-Hadamard Query Optimality & All-q Nonlocal Seam Gauge:
       - Indexed K-fiber disjoint-support predetermined lower bound K * M (yielding
         2^mu(q + D_{t, q-mu}) for all 0 <= mu <= q, t >= 1);
       - Hidden-spike ternary lower bound (K - 1) + M_theta and all-dimension multi-slice
         Reed-Muller hidden-spike adaptive lower bound (2^mu - 1) D_{t-1, q-mu} + (q + D_{t, q-mu});
       - All-q two-Hadamard CZ nonlocal factorization gauge witness:
         CZ_{r,s} H~^(r) I H~^(r) CZ_{r,s} = I H~^(r) I H~^(r) I = 2 I, whereas
         H~^(r) CZ_{r,s} H~^(r) is never a scaled signed translation 2 U_{a, P}.

  Core Lean 4 only (no mathlib, no sorry, no native_decide, no Classical.choice).
-/
import WeylChart.HadamardMixing

namespace WeylChart

/-! ### 1. Multi-Hadamard circuit compiler, Z/X path sum, and Parseval energy -/

/-- Elementary gate in a mixed phase-polynomial / Hadamard circuit on q wires. -/
inductive MixedGate (q : Nat) where
  | trans : BV q → (BV q → Bool) → MixedGate q
  | had   : Fin q → MixedGate q

/-- Matrix realization of a single MixedGate (with unscaled H~^(r) = Z_r + X_r). -/
def mixedGateMat {q : Nat} : MixedGate q → (BV q → BV q → Int)
  | .trans a P => phaseGateMat a P
  | .had r     => hadamardWireMat r

/-- Chronological circuit product (head gate acts first on |x>). -/
def execMixedCircuit {q : Nat} : List (MixedGate q) → (BV q → BV q → Int)
  | []      => idMatBV
  | g :: cs => matMulBV (execMixedCircuit cs) (mixedGateMat g)

/-- Number h of unscaled Hadamard gates in a mixed circuit. -/
def hadCount {q : Nat} : List (MixedGate q) → Nat
  | []             => 0
  | .trans _ _ :: cs => hadCount cs
  | .had _ :: cs     => hadCount cs + 1

/-- Total translation shift a = xor_g a_g in BV q across all translation gates. -/
def circuitShift {q : Nat} : List (MixedGate q) → BV q
  | []             => bzero q
  | .trans a _ :: cs => bxor a (circuitShift cs)
  | .had _ :: cs     => circuitShift cs

/-- Linear endpoint map E : BV h -> BV q sending path bits p to sum_j p_j e_{r_j}. -/
def endpointMap {q : Nat} : (c : List (MixedGate q)) → BV (hadCount c) → BV q
  | [],              ()     => bzero q
  | .trans _ _ :: cs, p     => endpointMap cs p
  | .had r :: cs,    (b, p) =>
      bxor (if b then unitBV q r else bzero q) (endpointMap cs p)

/-- Joint Z/X branch phase polynomial F(x, p) in Bool for input x and path p. -/
def pathPhase {q : Nat} : (c : List (MixedGate q)) → BV q → BV (hadCount c) → Bool
  | [],              _, ()     => false
  | .trans a P :: cs, x, p     => xor (P x) (pathPhase cs (bxor x a) p)
  | .had r :: cs,    x, (b, p) =>
      xor ((!b) && bget x r)
          (pathPhase cs (bxor x (if b then unitBV q r else bzero q)) p)

/-- Symbolic all-(q, h) Weyl-chart Z/X path-sum compilation theorem:
    every mixed circuit's Weyl chart equals the signed sum over its 2^h Hadamard
    branch paths without assuming distinct terminal addresses. -/
theorem weylChart_execMixedCircuit_eq_pathSum_all_q {q : Nat} :
    (c : List (MixedGate q)) → (u x : BV q) →
      weylChart (execMixedCircuit c) u x =
        pm1 (bdot u (circuitShift c)) *
          sumBV (hadCount c) (fun p =>
            pm1 (xor (pathPhase c x p) (bdot u (endpointMap c p))))
  | [], u, x => by
      simp only [execMixedCircuit, circuitShift, hadCount, sumBV, pathPhase, endpointMap,
                 bdot_zero_right, weylChart_id_all_q]
      rfl
  | .trans a P :: cs, u, x => by
      dsimp only [execMixedCircuit, mixedGateMat, circuitShift, hadCount, pathPhase, endpointMap]
      rw [weylChart_phaseGate_right_all_q,
          weylChart_execMixedCircuit_eq_pathSum_all_q cs u (bxor x a),
          bdot_xor_right, pm1_xor (P x) (bdot u a), pm1_xor (bdot u a) (bdot u (circuitShift cs))]
      have hpull : ∀ p : BV (hadCount cs),
          pm1 (xor (xor (P x) (pathPhase cs (bxor x a) p)) (bdot u (endpointMap cs p))) =
          pm1 (P x) * pm1 (xor (pathPhase cs (bxor x a) p) (bdot u (endpointMap cs p))) := by
        intro p
        have hassoc :
            xor (xor (P x) (pathPhase cs (bxor x a) p)) (bdot u (endpointMap cs p)) =
            xor (P x) (xor (pathPhase cs (bxor x a) p) (bdot u (endpointMap cs p))) := by
          cases P x <;> cases pathPhase cs (bxor x a) p <;> cases bdot u (endpointMap cs p) <;> rfl
        rw [hassoc, pm1_xor]
      rw [sumBV_congr hpull, sumBV_scale]
      let S := sumBV (hadCount cs) (fun p =>
        pm1 (xor (pathPhase cs (bxor x a) p) (bdot u (endpointMap cs p))))
      change (pm1 (P x) * pm1 (bdot u a)) * (pm1 (bdot u (circuitShift cs)) * S) =
             (pm1 (bdot u a) * pm1 (bdot u (circuitShift cs))) * (pm1 (P x) * S)
      cases P x <;> cases bdot u a <;> cases bdot u (circuitShift cs) <;> dsimp [pm1] <;> omega
  | .had r :: cs, u, x => by
      dsimp only [execMixedCircuit, mixedGateMat, circuitShift, hadCount, sumBV,
                  pathPhase, endpointMap]
      rw [weylChart_hadamard_right_all_q,
          weylChart_execMixedCircuit_eq_pathSum_all_q cs u x,
          weylChart_execMixedCircuit_eq_pathSum_all_q cs u (bxor x (unitBV q r))]
      have h0 : ∀ p : BV (hadCount cs),
          pm1 (xor (xor ((!false) && bget x r)
                        (pathPhase cs (bxor x (if false then unitBV q r else bzero q)) p))
                   (bdot u (bxor (if false then unitBV q r else bzero q) (endpointMap cs p)))) =
          pm1 (bget x r) * pm1 (xor (pathPhase cs x p) (bdot u (endpointMap cs p))) := by
        intro p
        simp only [Bool.false_eq_true, ite_false, bxor_zero_right, bxor_zero_left]
        have hb : (!false && bget x r) = bget x r := by cases bget x r <;> rfl
        rw [hb]
        have hassoc :
            xor (xor (bget x r) (pathPhase cs x p)) (bdot u (endpointMap cs p)) =
            xor (bget x r) (xor (pathPhase cs x p) (bdot u (endpointMap cs p))) := by
          cases bget x r <;> cases pathPhase cs x p <;> cases bdot u (endpointMap cs p) <;> rfl
        rw [hassoc, pm1_xor]
      have h1 : ∀ p : BV (hadCount cs),
          pm1 (xor (xor ((!true) && bget x r)
                        (pathPhase cs (bxor x (if true then unitBV q r else bzero q)) p))
                   (bdot u (bxor (if true then unitBV q r else bzero q) (endpointMap cs p)))) =
          pm1 (bget u r) *
            pm1 (xor (pathPhase cs (bxor x (unitBV q r)) p)
                     (bdot u (endpointMap cs p))) := by
        intro p
        simp only [ite_true, Bool.not_true, Bool.false_and, Bool.false_xor,
                   bdot_xor_right, bdot_symm u (unitBV q r), bdot_unitBV_left_all_q]
        have hassoc :
            xor (pathPhase cs (bxor x (unitBV q r)) p)
                (xor (bget u r) (bdot u (endpointMap cs p))) =
            xor (bget u r)
                (xor (pathPhase cs (bxor x (unitBV q r)) p) (bdot u (endpointMap cs p))) := by
          cases bget u r <;> cases pathPhase cs (bxor x (unitBV q r)) p <;>
            cases bdot u (endpointMap cs p) <;> rfl
        rw [hassoc, pm1_xor]
      rw [sumBV_congr h0, sumBV_congr h1, sumBV_scale, sumBV_scale]
      let S0 := sumBV (hadCount cs) (fun p => pm1 (xor (pathPhase cs x p) (bdot u (endpointMap cs p))))
      let S1 := sumBV (hadCount cs) (fun p =>
        pm1 (xor (pathPhase cs (bxor x (unitBV q r)) p) (bdot u (endpointMap cs p))))
      change pm1 (bget x r) * (pm1 (bdot u (circuitShift cs)) * S0) +
             pm1 (bget u r) * (pm1 (bdot u (circuitShift cs)) * S1) =
             pm1 (bdot u (circuitShift cs)) * (pm1 (bget x r) * S0 + pm1 (bget u r) * S1)
      cases bget x r <;> cases bget u r <;> cases bdot u (circuitShift cs) <;>
        dsimp [pm1] <;> omega

/-- Matrix transpose on 2^q x 2^q integer operators. -/
def matTransposeBV {q : Nat} (T : BV q → BV q → Int) (y x : BV q) : Int := T x y

private theorem sumBV_scale_right : (q : Nat) → (c : Int) → (f : BV q → Int) →
    sumBV q (fun x => f x * c) = sumBV q f * c
  | 0,     _, _ => rfl
  | q + 1, c, f => by
      simp only [sumBV, sumBV_scale_right q c]
      exact (Int.add_mul _ _ c).symm

/-- Associativity of 2^q x 2^q matrix multiplication over BV q. -/
theorem matMulBV_assoc_all_q {q : Nat}
    (A B C : BV q → BV q → Int) (y x : BV q) :
    matMulBV (matMulBV A B) C y x = matMulBV A (matMulBV B C) y x := by
  dsimp [matMulBV]
  have hl : ∀ z : BV q, sumBV q (fun w => A y w * B w z) * C z x =
      sumBV q (fun w => (A y w * B w z) * C z x) :=
    fun z => (sumBV_scale_right q (C z x) (fun w => A y w * B w z)).symm
  have hr : ∀ w : BV q, A y w * sumBV q (fun z => B w z * C z x) =
      sumBV q (fun z => A y w * (B w z * C z x)) :=
    fun w => (sumBV_scale q (A y w) (fun z => B w z * C z x)).symm
  rw [sumBV_congr hl, sumBV_comm, sumBV_congr hr]
  exact sumBV_congr (fun w => sumBV_congr (fun z => Int.mul_assoc _ _ _))

private theorem matMulBV_id_left {q : Nat} (A : BV q → BV q → Int) (y x : BV q) :
    matMulBV idMatBV A y x = A y x := by
  dsimp [matMulBV, idMatBV]
  have ht : ∀ z : BV q, (if y = z then (1 : Int) else 0) * A z x =
      (if z = y then A z x else 0) := by
    intro z
    by_cases hz : z = y
    · subst hz; simp only [ite_true, Int.one_mul]
    · have hz' : y ≠ z := fun h => hz h.symm
      simp only [hz, hz', ite_false, Int.zero_mul]
  rw [sumBV_congr ht, sumBV_delta_all_q y]

private theorem matMulBV_id_right {q : Nat} (A : BV q → BV q → Int) (y x : BV q) :
    matMulBV A idMatBV y x = A y x := by
  dsimp [matMulBV, idMatBV]
  have ht : ∀ z : BV q, A y z * (if z = x then (1 : Int) else 0) =
      (if z = x then A y z else 0) := by
    intro z
    by_cases hz : z = x
    · subst hz; simp only [ite_true, Int.mul_one]
    · simp only [hz, ite_false, Int.mul_zero]
  rw [sumBV_congr ht, sumBV_delta_all_q x]

private theorem matMulBV_scale_left {q : Nat} (c : Int)
    (A B : BV q → BV q → Int) (y x : BV q) :
    matMulBV (fun z w => c * A z w) B y x = c * matMulBV A B y x := by
  dsimp [matMulBV]
  have ht : ∀ z : BV q, (c * A y z) * B z x = c * (A y z * B z x) :=
    fun _ => Int.mul_assoc _ _ _
  rw [sumBV_congr ht, sumBV_scale]

private theorem matMulBV_scale_right {q : Nat} (c : Int)
    (A B : BV q → BV q → Int) (y x : BV q) :
    matMulBV A (fun z w => c * B z w) y x = c * matMulBV A B y x := by
  dsimp [matMulBV]
  have ht : ∀ z : BV q, A y z * (c * B z x) = c * (A y z * B z x) := by
    intro z
    rw [← Int.mul_assoc, Int.mul_comm (A y z) c, Int.mul_assoc]
  rw [sumBV_congr ht, sumBV_scale]

private theorem matTranspose_mul {q : Nat} (A B : BV q → BV q → Int) (y x : BV q) :
    matTransposeBV (matMulBV A B) y x =
      matMulBV (matTransposeBV B) (matTransposeBV A) y x := by
  dsimp [matTransposeBV, matMulBV]
  exact sumBV_congr (fun z => Int.mul_comm _ _)

/-- Exact orthogonality of signed translations: U^T U = I and U U^T = I. -/
theorem phaseGateMat_orthog_all_q {q : Nat} (a : BV q) (P : BV q → Bool) (y x : BV q) :
    matMulBV (matTransposeBV (phaseGateMat a P)) (phaseGateMat a P) y x = idMatBV y x ∧
    matMulBV (phaseGateMat a P) (matTransposeBV (phaseGateMat a P)) y x = idMatBV y x := by
  refine ⟨?_, ?_⟩
  · dsimp [matMulBV, matTransposeBV, phaseGateMat, idMatBV]
    have ht : ∀ z : BV q,
        (if z = bxor y a then pm1 (P y) else 0) * (if z = bxor x a then pm1 (P x) else 0) =
        (if z = bxor y a then (if z = bxor x a then pm1 (P y) * pm1 (P x) else 0) else 0) := by
      intro z
      by_cases hz : z = bxor y a
      · simp only [hz, ite_true]
        by_cases hbx : bxor y a = bxor x a
        · simp only [hbx, ite_true]
        · simp only [hbx, ite_false, Int.mul_zero]
      · simp only [hz, ite_false, Int.zero_mul]
    rw [sumBV_congr ht, sumBV_delta_all_q (bxor y a)]
    by_cases hyx : y = x
    · subst hyx; simp only [ite_true, pm1_sq]
    · have hne : bxor y a ≠ bxor x a := by
        intro heq
        have h0 : bxor (bxor y a) a = bxor (bxor x a) a := congrArg (fun v => bxor v a) heq
        rw [bxor_cancel_right, bxor_cancel_right] at h0
        exact hyx h0
      simp only [hyx, hne, ite_false]
  · dsimp [matMulBV, matTransposeBV, phaseGateMat, idMatBV]
    have ht : ∀ z : BV q,
        (if y = bxor z a then pm1 (P z) else 0) * (if x = bxor z a then pm1 (P z) else 0) =
        (if z = bxor y a then (if x = bxor z a then pm1 (P z) * pm1 (P z) else 0) else 0) := by
      intro z
      by_cases hz : z = bxor y a
      · subst hz
        rw [bxor_cancel_right]
        simp only [ite_true]
        by_cases hxy : x = y
        · simp only [hxy, ite_true]
        · simp only [hxy, ite_false, Int.mul_zero]
      · have hyz : y ≠ bxor z a := by
          intro heq; subst heq; rw [bxor_cancel_right] at hz; exact hz rfl
        simp only [hz, hyz, ite_false, Int.zero_mul]
    rw [sumBV_congr ht, sumBV_delta_all_q (bxor y a), bxor_cancel_right]
    by_cases hyx : y = x
    · subst hyx; simp only [ite_true, pm1_sq]
    · have hxy : x ≠ y := fun h => hyx h.symm
      simp only [hyx, hxy, ite_false]

/-- Symmetry of the unscaled single-wire Hadamard: (H~^(r))^T = H~^(r). -/
theorem hadamardWireMat_symm_all_q {q : Nat} (r : Fin q) (y x : BV q) :
    matTransposeBV (hadamardWireMat r) y x = hadamardWireMat r y x := by
  dsimp [matTransposeBV]
  rw [hadamardWireMat_entries_all_q, hadamardWireMat_entries_all_q]
  by_cases hyx : y = x
  · subst hyx; rfl
  · have hxy : x ≠ y := fun h => hyx h.symm
    simp only [hyx, hxy, ite_false]
    by_cases h1 : x = bxor y (unitBV q r)
    · have h2 : y = bxor x (unitBV q r) := by rw [h1, bxor_cancel_right]
      have hl : (if x = bxor y (unitBV q r) then (1 : Int) else 0) = 1 := by simp [h1]
      have hr : (if y = bxor x (unitBV q r) then (1 : Int) else 0) = 1 := by simp [h2]
      rw [hl, hr]
    · have h2 : y ≠ bxor x (unitBV q r) := by
        intro heq; apply h1; rw [heq, bxor_cancel_right]
      have hl : (if x = bxor y (unitBV q r) then (1 : Int) else 0) = 0 := by simp [h1]
      have hr : (if y = bxor x (unitBV q r) then (1 : Int) else 0) = 0 := by simp [h2]
      rw [hl, hr]

/-- Scaled orthogonality of every mixed circuit:
    W^T W = 2^h I_{2^q} and W W^T = 2^h I_{2^q}. -/
theorem execMixedCircuit_orthog_all_q {q : Nat} :
    (c : List (MixedGate q)) → (y x : BV q) →
      matMulBV (matTransposeBV (execMixedCircuit c)) (execMixedCircuit c) y x =
        (2 : Int) ^ (hadCount c) * idMatBV y x ∧
      matMulBV (execMixedCircuit c) (matTransposeBV (execMixedCircuit c)) y x =
        (2 : Int) ^ (hadCount c) * idMatBV y x
  | [], y, x => by
      have hidT : ∀ z w : BV q, matTransposeBV idMatBV z w = idMatBV z w := by
        intro z w
        dsimp [matTransposeBV, idMatBV]
        by_cases h : w = z
        · subst h; rfl
        · have h' : z ≠ w := fun heq => h heq.symm
          simp only [h, h', ite_false]
      have hc1 : matMulBV (matTransposeBV idMatBV) idMatBV y x = matMulBV idMatBV idMatBV y x :=
        sumBV_congr (fun z => by rw [hidT y z])
      have hc2 : matMulBV idMatBV (matTransposeBV idMatBV) y x = matMulBV idMatBV idMatBV y x :=
        sumBV_congr (fun z => by rw [hidT z x])
      dsimp [execMixedCircuit, hadCount]
      rw [hc1, hc2, matMulBV_id_left]
      exact ⟨(Int.one_mul _).symm, (Int.one_mul _).symm⟩
  | g :: cs, y, x => by
      have ihL : ∀ z w : BV q,
          matMulBV (matTransposeBV (execMixedCircuit cs)) (execMixedCircuit cs) z w =
            (2 : Int) ^ (hadCount cs) * idMatBV z w :=
        fun z w => (execMixedCircuit_orthog_all_q cs z w).1
      have ihR : ∀ z w : BV q,
          matMulBV (execMixedCircuit cs) (matTransposeBV (execMixedCircuit cs)) z w =
            (2 : Int) ^ (hadCount cs) * idMatBV z w :=
        fun z w => (execMixedCircuit_orthog_all_q cs z w).2
      cases g with
      | trans a P =>
          dsimp [execMixedCircuit, mixedGateMat, hadCount]
          refine ⟨?_, ?_⟩
          · have htr : matMulBV (matTransposeBV (matMulBV (execMixedCircuit cs) (phaseGateMat a P)))
                (matMulBV (execMixedCircuit cs) (phaseGateMat a P)) y x =
              matMulBV (matMulBV (matTransposeBV (phaseGateMat a P)) (matTransposeBV (execMixedCircuit cs)))
                (matMulBV (execMixedCircuit cs) (phaseGateMat a P)) y x :=
              sumBV_congr (fun z => by rw [matTranspose_mul])
            rw [htr, matMulBV_assoc_all_q]
            have hmid : ∀ z : BV q,
                matMulBV (matTransposeBV (execMixedCircuit cs))
                  (matMulBV (execMixedCircuit cs) (phaseGateMat a P)) z x =
                (2 : Int) ^ (hadCount cs) * phaseGateMat a P z x := by
              intro z
              rw [← matMulBV_assoc_all_q]
              have hc : matMulBV (matMulBV (matTransposeBV (execMixedCircuit cs)) (execMixedCircuit cs))
                  (phaseGateMat a P) z x =
                matMulBV (fun u v => (2 : Int) ^ (hadCount cs) * idMatBV u v) (phaseGateMat a P) z x :=
                sumBV_congr (fun w => by rw [ihL z w])
              rw [hc, matMulBV_scale_left, matMulBV_id_left]
            have hc2 : matMulBV (matTransposeBV (phaseGateMat a P))
                (matMulBV (matTransposeBV (execMixedCircuit cs))
                  (matMulBV (execMixedCircuit cs) (phaseGateMat a P))) y x =
              matMulBV (matTransposeBV (phaseGateMat a P))
                (fun z w => (2 : Int) ^ (hadCount cs) * phaseGateMat a P z w) y x :=
              sumBV_congr (fun z => by rw [hmid z])
            rw [hc2, matMulBV_scale_right, (phaseGateMat_orthog_all_q a P y x).1]
          · have htr : matMulBV (matMulBV (execMixedCircuit cs) (phaseGateMat a P))
                (matTransposeBV (matMulBV (execMixedCircuit cs) (phaseGateMat a P))) y x =
              matMulBV (matMulBV (execMixedCircuit cs) (phaseGateMat a P))
                (matMulBV (matTransposeBV (phaseGateMat a P)) (matTransposeBV (execMixedCircuit cs))) y x :=
              sumBV_congr (fun z => by rw [matTranspose_mul])
            rw [htr, matMulBV_assoc_all_q]
            have hmid : ∀ z : BV q,
                matMulBV (phaseGateMat a P)
                  (matMulBV (matTransposeBV (phaseGateMat a P)) (matTransposeBV (execMixedCircuit cs))) z x =
                matTransposeBV (execMixedCircuit cs) z x := by
              intro z
              rw [← matMulBV_assoc_all_q]
              have hc : matMulBV (matMulBV (phaseGateMat a P) (matTransposeBV (phaseGateMat a P)))
                  (matTransposeBV (execMixedCircuit cs)) z x =
                matMulBV idMatBV (matTransposeBV (execMixedCircuit cs)) z x :=
                sumBV_congr (fun w => by rw [(phaseGateMat_orthog_all_q a P z w).2])
              rw [hc, matMulBV_id_left]
            have hc2 : matMulBV (execMixedCircuit cs)
                (matMulBV (phaseGateMat a P)
                  (matMulBV (matTransposeBV (phaseGateMat a P)) (matTransposeBV (execMixedCircuit cs)))) y x =
              matMulBV (execMixedCircuit cs) (matTransposeBV (execMixedCircuit cs)) y x :=
              sumBV_congr (fun z => by rw [hmid z])
            rw [hc2, ihR y x]
      | had r =>
          dsimp [execMixedCircuit, mixedGateMat, hadCount]
          refine ⟨?_, ?_⟩
          · have htr : matMulBV (matTransposeBV (matMulBV (execMixedCircuit cs) (hadamardWireMat r)))
                (matMulBV (execMixedCircuit cs) (hadamardWireMat r)) y x =
              matMulBV (matMulBV (hadamardWireMat r) (matTransposeBV (execMixedCircuit cs)))
                (matMulBV (execMixedCircuit cs) (hadamardWireMat r)) y x :=
              sumBV_congr (fun z => by
                rw [matTranspose_mul]
                exact congrArg (fun M => M * _) (sumBV_congr (fun w => by rw [hadamardWireMat_symm_all_q])))
            rw [htr, matMulBV_assoc_all_q]
            have hmid : ∀ z : BV q,
                matMulBV (matTransposeBV (execMixedCircuit cs))
                  (matMulBV (execMixedCircuit cs) (hadamardWireMat r)) z x =
                (2 : Int) ^ (hadCount cs) * hadamardWireMat r z x := by
              intro z
              rw [← matMulBV_assoc_all_q]
              have hc : matMulBV (matMulBV (matTransposeBV (execMixedCircuit cs)) (execMixedCircuit cs))
                  (hadamardWireMat r) z x =
                matMulBV (fun u v => (2 : Int) ^ (hadCount cs) * idMatBV u v) (hadamardWireMat r) z x :=
                sumBV_congr (fun w => by rw [ihL z w])
              rw [hc, matMulBV_scale_left, matMulBV_id_left]
            have hc2 : matMulBV (hadamardWireMat r)
                (matMulBV (matTransposeBV (execMixedCircuit cs))
                  (matMulBV (execMixedCircuit cs) (hadamardWireMat r))) y x =
              matMulBV (hadamardWireMat r)
                (fun z w => (2 : Int) ^ (hadCount cs) * hadamardWireMat r z w) y x :=
              sumBV_congr (fun z => by rw [hmid z])
            rw [hc2, matMulBV_scale_right, hadamard_square_eq_two_id_all_q, Int.pow_succ, Int.mul_assoc]
          · have htr : matMulBV (matMulBV (execMixedCircuit cs) (hadamardWireMat r))
                (matTransposeBV (matMulBV (execMixedCircuit cs) (hadamardWireMat r))) y x =
              matMulBV (matMulBV (execMixedCircuit cs) (hadamardWireMat r))
                (matMulBV (hadamardWireMat r) (matTransposeBV (execMixedCircuit cs))) y x :=
              sumBV_congr (fun z => by
                rw [matTranspose_mul]
                exact congrArg (fun M => _ * M) (sumBV_congr (fun w => by rw [hadamardWireMat_symm_all_q])))
            rw [htr, matMulBV_assoc_all_q]
            have hmid : ∀ z : BV q,
                matMulBV (hadamardWireMat r)
                  (matMulBV (hadamardWireMat r) (matTransposeBV (execMixedCircuit cs))) z x =
                2 * matTransposeBV (execMixedCircuit cs) z x := by
              intro z
              rw [← matMulBV_assoc_all_q]
              have hc : matMulBV (matMulBV (hadamardWireMat r) (hadamardWireMat r))
                  (matTransposeBV (execMixedCircuit cs)) z x =
                matMulBV (fun u v => 2 * idMatBV u v) (matTransposeBV (execMixedCircuit cs)) z x :=
                sumBV_congr (fun w => by rw [hadamard_square_eq_two_id_all_q])
              rw [hc, matMulBV_scale_left, matMulBV_id_left]
            have hc2 : matMulBV (execMixedCircuit cs)
                (matMulBV (hadamardWireMat r)
                  (matMulBV (hadamardWireMat r) (matTransposeBV (execMixedCircuit cs)))) y x =
              matMulBV (execMixedCircuit cs)
                (fun z w => 2 * matTransposeBV (execMixedCircuit cs) z w) y x :=
              sumBV_congr (fun z => by rw [hmid z])
            rw [hc2, matMulBV_scale_right, ihR y x, Int.pow_succ, ← Int.mul_assoc,
                Int.mul_comm 2 ((2 : Int) ^ (hadCount cs)), Int.mul_assoc]

private theorem pm1_mul_self_cancel (b : Bool) (a : Int) :
    (pm1 b * a) * (pm1 b * a) = a * a := by
  rw [← Int.mul_assoc, Int.mul_comm (pm1 b * a) (pm1 b), ← Int.mul_assoc, pm1_sq, Int.one_mul]

private theorem pm1_mul_pair_int (b1 b2 : Bool) (a c : Int) :
    (pm1 b1 * a) * (pm1 b2 * c) = (pm1 b1 * pm1 b2) * (a * c) := by
  rw [← Int.mul_assoc, Int.mul_assoc (pm1 b1) a (pm1 b2), Int.mul_comm a (pm1 b2),
      ← Int.mul_assoc (pm1 b1) (pm1 b2) a, Int.mul_assoc (pm1 b1 * pm1 b2) a c]

/-- Columnwise Parseval identity on the flat Weyl chart:
    sum_u K_T(u, x)^2 = 2^q * sum_y T_{y, x}^2. -/
theorem weylChart_column_parseval_all_q {q : Nat}
    (T : BV q → BV q → Int) (x : BV q) :
    sumBV q (fun u => weylChart T u x * weylChart T u x) =
      (2 : Int) ^ q * sumBV q (fun y => T y x * T y x) := by
  have hsq : ∀ u : BV q,
      weylChart T u x * weylChart T u x = hadamardLeft T u x * hadamardLeft T u x :=
    fun u => pm1_mul_self_cancel (bdot u x) (hadamardLeft T u x)
  rw [sumBV_congr hsq]
  have hexp : ∀ u : BV q,
      hadamardLeft T u x * hadamardLeft T u x =
      sumBV q (fun y => sumBV q (fun z => pm1 (bdot u (bxor y z)) * (T y x * T z x))) := by
    intro u
    dsimp [hadamardLeft]
    rw [← sumBV_scale_right q (sumBV q (fun z => pm1 (bdot u z) * T z x))]
    refine sumBV_congr (fun y => ?_)
    rw [← sumBV_scale q (pm1 (bdot u y) * T y x)]
    refine sumBV_congr (fun z => ?_)
    rw [bdot_xor_right, pm1_xor]
    exact pm1_mul_pair_int (bdot u y) (bdot u z) (T y x) (T z x)
  rw [sumBV_congr hexp, sumBV_comm]
  have hy : ∀ y : BV q,
      sumBV q (fun u => sumBV q (fun z => pm1 (bdot u (bxor y z)) * (T y x * T z x))) =
      (2 : Int) ^ q * (T y x * T y x) := by
    intro y
    rw [sumBV_comm]
    have hz : ∀ z : BV q,
        sumBV q (fun u => pm1 (bdot u (bxor y z)) * (T y x * T z x)) =
        (if z = y then (2 : Int) ^ q * (T y x * T z x) else 0) := by
      intro z
      rw [sumBV_scale_right, charSum_eq_all_q (bxor y z)]
      by_cases hzy : z = y
      · subst hzy; rw [bxor_self]; simp [Int.mul_comm]
      · have hne : bxor y z ≠ bzero q := fun h0 => hzy ((bxor_eq_zero_iff y z).mp h0).symm
        simp [hzy, hne]
    rw [sumBV_congr hz, sumBV_delta_all_q y (fun z => (2 : Int) ^ q * (T y x * T z x))]
  rw [sumBV_congr hy, ← sumBV_scale]

/-- Rowwise Parseval identity for any operator satisfying T T^T = s * I_{2^q}:
    sum_x K_T(u, x)^2 = 2^q * s. -/
theorem weylChart_row_parseval_of_orthog_all_q {q : Nat}
    (T : BV q → BV q → Int) (s : Int)
    (horth : ∀ y z : BV q, matMulBV T (matTransposeBV T) y z = s * idMatBV y z)
    (u : BV q) :
    sumBV q (fun x => weylChart T u x * weylChart T u x) = (2 : Int) ^ q * s := by
  have hsq : ∀ x : BV q,
      weylChart T u x * weylChart T u x = hadamardLeft T u x * hadamardLeft T u x :=
    fun x => pm1_mul_self_cancel (bdot u x) (hadamardLeft T u x)
  rw [sumBV_congr hsq]
  have hexp : ∀ x : BV q,
      hadamardLeft T u x * hadamardLeft T u x =
      sumBV q (fun y => sumBV q (fun z => pm1 (bdot u (bxor y z)) * (T y x * T z x))) := by
    intro x
    dsimp [hadamardLeft]
    rw [← sumBV_scale_right q (sumBV q (fun z => pm1 (bdot u z) * T z x))]
    refine sumBV_congr (fun y => ?_)
    rw [← sumBV_scale q (pm1 (bdot u y) * T y x)]
    refine sumBV_congr (fun z => ?_)
    rw [bdot_xor_right, pm1_xor]
    exact pm1_mul_pair_int (bdot u y) (bdot u z) (T y x) (T z x)
  rw [sumBV_congr hexp, sumBV_comm]
  have hy : ∀ y : BV q,
      sumBV q (fun x => sumBV q (fun z => pm1 (bdot u (bxor y z)) * (T y x * T z x))) = s := by
    intro y
    rw [sumBV_comm]
    have hz : ∀ z : BV q,
        sumBV q (fun x => pm1 (bdot u (bxor y z)) * (T y x * T z x)) =
        (if z = y then s else 0) := by
      intro z
      rw [sumBV_scale]
      have hmat : sumBV q (fun x => T y x * T z x) = matMulBV T (matTransposeBV T) y z := rfl
      rw [hmat, horth y z]
      dsimp [idMatBV]
      by_cases hzy : z = y
      · subst hzy; rw [bxor_self, bdot_zero_right]; simp [pm1]
      · have hyz : y ≠ z := fun h => hzy h.symm
        simp [hzy, hyz]
    rw [sumBV_congr hz, sumBV_delta_all_q y (fun _ => s)]
  have hconst1 : ∀ n : Nat, sumBV n (fun _ => (1 : Int)) = (2 : Int) ^ n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [sumBV, ih, Int.pow_succ]; omega
  have hys : ∀ y : BV q, s = s * (1 : Int) := fun _ => (Int.mul_one s).symm
  rw [sumBV_congr hy, sumBV_congr hys, sumBV_scale, hconst1 q, Int.mul_comm]

private theorem pow2_add_int : (a b : Nat) → (2 : Int) ^ (a + b) = (2 : Int) ^ a * (2 : Int) ^ b
  | a, 0     => by simp [Int.pow_zero]
  | a, b + 1 => by
      rw [Nat.add_succ, Int.pow_succ, Int.pow_succ, pow2_add_int a b, Int.mul_assoc]

/-- Exact column and row Parseval energy of every mixed circuit:
    sum_u K_W(u, x)^2 = 2^{q + h} and sum_x K_W(u, x)^2 = 2^{q + h}. -/
theorem weylChart_mixedCircuit_col_row_energy_all_q {q : Nat}
    (c : List (MixedGate q)) (u x : BV q) :
    sumBV q (fun u' => weylChart (execMixedCircuit c) u' x * weylChart (execMixedCircuit c) u' x) =
      (2 : Int) ^ (q + hadCount c) ∧
    sumBV q (fun x' => weylChart (execMixedCircuit c) u x' * weylChart (execMixedCircuit c) u x') =
      (2 : Int) ^ (q + hadCount c) := by
  refine ⟨?_, ?_⟩
  · rw [weylChart_column_parseval_all_q]
    have hdiag := (execMixedCircuit_orthog_all_q c x x).1
    dsimp [matMulBV, matTransposeBV, idMatBV] at hdiag
    simp only [ite_true, Int.mul_one] at hdiag
    rw [hdiag, pow2_add_int]
  · rw [weylChart_row_parseval_of_orthog_all_q (execMixedCircuit c) ((2 : Int) ^ (hadCount c))
          (fun y z => (execMixedCircuit_orthog_all_q c y z).2) u, pow2_add_int]

/-! ### 2. All-h RM(2, h) polarization, quadratic Gauss-sum law, and degree-3 counterexample -/

/-- Translation invariance of sumBV under XOR shift on BV h. -/
theorem sumBV_translate_bxor_all_q : {h : Nat} → (v : BV h) → (f : BV h → Int) →
    sumBV h (fun x => f (bxor x v)) = sumBV h f
  | 0,     (),     _ => rfl
  | h + 1, (b, v), f => by
      cases b
      · change sumBV h (fun x => f (false, bxor x v)) +
               sumBV h (fun x => f (true,  bxor x v)) =
               sumBV h (fun x => f (false, x)) + sumBV h (fun x => f (true, x))
        rw [sumBV_translate_bxor_all_q v (fun x => f (false, x)),
            sumBV_translate_bxor_all_q v (fun x => f (true,  x))]
      · change sumBV h (fun x => f (true,  bxor x v)) +
               sumBV h (fun x => f (false, bxor x v)) =
               sumBV h (fun x => f (false, x)) + sumBV h (fun x => f (true, x))
        rw [sumBV_translate_bxor_all_q v (fun x => f (true,  x)),
            sumBV_translate_bxor_all_q v (fun x => f (false, x)), Int.add_comm]

/-- Squared Boolean Walsh sum as full autocorrelation over shifts v in BV h. -/
theorem walsh_autocorr_sq_all_h {h : Nat} (f : BV h → Bool) :
    sumBV h (fun p => pm1 (f p)) * sumBV h (fun p => pm1 (f p)) =
      sumBV h (fun v => sumBV h (fun p => pm1 (xor (f p) (f (bxor p v))))) := by
  rw [← sumBV_scale_right h (sumBV h (fun q0 => pm1 (f q0)))]
  have h1 : ∀ p : BV h,
      pm1 (f p) * sumBV h (fun q0 => pm1 (f q0)) =
      sumBV h (fun v => pm1 (xor (f p) (f (bxor p v)))) := by
    intro p
    rw [← sumBV_translate_bxor_all_q p (fun q0 => pm1 (f q0))]
    have hc : sumBV h (fun v => pm1 (f (bxor v p))) = sumBV h (fun v => pm1 (f (bxor p v))) :=
      sumBV_congr (fun v => by rw [bxor_comm v p])
    rw [hc, ← sumBV_scale h (pm1 (f p))]
    exact sumBV_congr (fun v => (pm1_xor (f p) (f (bxor p v))).symm)
  rw [sumBV_congr h1, sumBV_comm]

/-- Linear gradient vector of an affine (RM(1, h)) Boolean function. -/
def linGrad : {h : Nat} → (BV h → Bool) → BV h
  | 0,     _ => ()
  | h + 1, g =>
      (xor (g (false, bzero h)) (g (true, bzero h)),
       linGrad (fun p => g (false, p)))

/-- Every function g in RM(1, h) has exact affine form g(p) = g(0_h) + <linGrad g, p>_2. -/
theorem isRM1_eq_affine_all_h : {h : Nat} → (g : BV h → Bool) → isRM 1 g →
    ∀ p : BV h, g p = xor (g (bzero h)) (bdot (linGrad g) p)
  | 0,     g, _,  ()      => by dsimp [bzero, bdot]; cases g () <;> rfl
  | h + 1, g, hg, (bp, p) => by
      let g0 : BV h → Bool := fun v => g (false, v)
      let g1 : BV h → Bool := fun v => xor (g (false, v)) (g (true, v))
      have hg0 : isRM 1 g0 := fun s hs =>
        hg (false, s) (by simp only [bweight, Bool.false_eq_true, ite_false, Nat.zero_add]; exact hs)
      have hg1 : isRM 0 g1 := by
        intro s hs
        have htop := hg (true, s) (by simp only [bweight, ite_true]; omega)
        simp only [moebius] at htop
        rw [← moebius_xor_all_q] at htop
        exact htop
      have hc1 : g1 p = g1 (bzero h) :=
        rm_determined_by_low_weight_probes_all_h_aux hg1 p
      have ih0 := isRM1_eq_affine_all_h g0 hg0 p
      dsimp [linGrad, bdot, bzero]
      cases bp
      · change g0 p = _
        rw [ih0]
        dsimp [g0]
        cases g (false, bzero h) <;> cases g (true, bzero h) <;>
          cases bdot (linGrad (fun v => g (false, v))) p <;> rfl
      · have htrue : g (true, p) = xor (g0 p) (g1 p) := by
          dsimp [g0, g1]; cases g (false, p) <;> cases g (true, p) <;> rfl
        rw [htrue, ih0, hc1]
        dsimp [g0, g1]
        cases g (false, bzero h) <;> cases g (true, bzero h) <;>
          cases bdot (linGrad (fun v => g (false, v))) p <;> rfl
where
  rm_determined_by_low_weight_probes_all_h_aux {n : Nat} {fn : BV n → Bool}
      (h0 : isRM 0 fn) (x : BV n) : fn x = fn (bzero n) := by
    apply rm_determined_by_low_weight_probes_all_q 0 fn (fun _ => fn (bzero n)) h0
    · intro s hs
      rw [moebius_const_all_q]
      have hne : s ≠ bzero n := by intro heq; rw [heq, bweight_bzero] at hs; omega
      simp only [hne, ite_false]
    · intro y hy
      have hz : y = bzero n := (bweight_eq_zero_iff y).mp (by omega)
      rw [hz]

/-- Explicit polarization operator B : BV h -> BV h of a quadratic function f in RM(2, h). -/
def polarBV : {h : Nat} → (BV h → Bool) → BV h → BV h
  | 0,     _, ()       => ()
  | h + 1, f, (bv, v)  =>
      let f0 : BV h → Bool := fun p => f (false, p)
      let f1 : BV h → Bool := fun p => xor (f (false, p)) (f (true, p))
      let l1 : BV h := linGrad f1
      (bdot l1 v, bxor (polarBV f0 v) (if bv then l1 else bzero h))

/-- Symbolic all-h Polarization & Alternating Bilinear Law for RM(2, h):
    every f in RM(2, h) satisfies
      1) f(p + v) = f(p) + f(v) + f(0_h) + <polarBV f v, p>_2,
      2) <polarBV f v, v>_2 = false (alternating / zero diagonal),
      3) polarBV f (u + v) = polarBV f u + polarBV f v (F_2-linear). -/
theorem isRM2_polar_law_all_h : {h : Nat} → (f : BV h → Bool) → isRM 2 f →
    (∀ p v : BV h, f (bxor p v) =
      xor (f p) (xor (xor (f v) (f (bzero h))) (bdot (polarBV f v) p))) ∧
    (∀ v : BV h, bdot (polarBV f v) v = false) ∧
    (∀ u v : BV h, polarBV f (bxor u v) = bxor (polarBV f u) (polarBV f v))
  | 0, f, _ => by
      refine ⟨fun () () => ?_, fun () => rfl, fun () () => rfl⟩
      dsimp [bxor, bzero, polarBV, bdot]
      cases f () <;> rfl
  | h + 1, f, hf => by
      let f0 : BV h → Bool := fun p => f (false, p)
      let f1 : BV h → Bool := fun p => xor (f (false, p)) (f (true, p))
      have hf0 : isRM 2 f0 := fun s hs =>
        hf (false, s) (by simp only [bweight, Bool.false_eq_true, ite_false, Nat.zero_add]; exact hs)
      have hf1 : isRM 1 f1 := by
        intro s hs
        have htop := hf (true, s) (by simp only [bweight, ite_true]; omega)
        simp only [moebius] at htop
        rw [← moebius_xor_all_q] at htop
        exact htop
      obtain ⟨ih_der, ih_alt, ih_lin⟩ := isRM2_polar_law_all_h f0 hf0
      have hdecomp : ∀ (b : Bool) (q0 : BV h),
          f (b, q0) = xor (f0 q0) (b && xor (f1 (bzero h)) (bdot (linGrad f1) q0)) := by
        intro b q0
        rw [← isRM1_eq_affine_all_h f1 hf1 q0]
        cases b
        · change f0 q0 = xor (f0 q0) false
          cases f0 q0 <;> rfl
        · dsimp [f0, f1]
          cases f (false, q0) <;> cases f (true, q0) <;> rfl
      refine ⟨?_, ?_, ?_⟩
      · intro ⟨bp, p⟩ ⟨bv, v⟩
        change f (xor bp bv, bxor p v) = _
        rw [hdecomp (xor bp bv) (bxor p v), hdecomp bp p, hdecomp bv v]
        have hf00 : f (bzero (h + 1)) = f0 (bzero h) := rfl
        rw [hf00, ih_der p v, bdot_xor_right (linGrad f1) p v]
        dsimp [polarBV, bdot]
        rw [bdot_xor_left (polarBV f0 v) (if bv then linGrad f1 else bzero h) p]
        cases bv
        · simp only [Bool.false_eq_true, ite_false, bdot_zero_left]
          cases bp <;>
            cases f0 p <;> cases f0 v <;> cases f0 (bzero h) <;>
            cases f1 (bzero h) <;>
            cases bdot (linGrad f1) p <;> cases bdot (linGrad f1) v <;>
            cases bdot (polarBV f0 v) p <;> rfl
        · simp only [ite_true]
          cases bp <;>
            cases f0 p <;> cases f0 v <;> cases f0 (bzero h) <;>
            cases f1 (bzero h) <;>
            cases bdot (linGrad f1) p <;> cases bdot (linGrad f1) v <;>
            cases bdot (polarBV f0 v) p <;> rfl
      · intro ⟨bv, v⟩
        dsimp [polarBV, bdot]
        rw [bdot_xor_left, ih_alt v]
        cases bv
        · simp only [Bool.false_eq_true, ite_false, bdot_zero_left]
          cases bdot (linGrad (fun p => xor (f (false, p)) (f (true, p)))) v <;> rfl
        · simp only [ite_true]
          cases bdot (linGrad (fun p => xor (f (false, p)) (f (true, p)))) v <;> rfl
      · intro ⟨bu, u⟩ ⟨bv, v⟩
        dsimp [polarBV, bxor]
        rw [bdot_xor_right, ih_lin u v]
        apply Prod.ext
        · rfl
        · dsimp only
          cases bu <;> cases bv
          · change bxor (bxor (polarBV f0 u) (polarBV f0 v)) (bzero h) =
                   bxor (bxor (polarBV f0 u) (bzero h)) (bxor (polarBV f0 v) (bzero h))
            rw [bxor_zero_right, bxor_zero_right, bxor_zero_right]
          · change bxor (bxor (polarBV f0 u) (polarBV f0 v)) (linGrad f1) =
                   bxor (bxor (polarBV f0 u) (bzero h)) (bxor (polarBV f0 v) (linGrad f1))
            rw [bxor_zero_right, bxor_assoc]
          · change bxor (bxor (polarBV f0 u) (polarBV f0 v)) (linGrad f1) =
                   bxor (bxor (polarBV f0 u) (linGrad f1)) (bxor (polarBV f0 v) (bzero h))
            rw [bxor_zero_right, bxor_assoc, bxor_assoc, bxor_comm (polarBV f0 v) (linGrad f1)]
          · change bxor (bxor (polarBV f0 u) (polarBV f0 v)) (bzero h) =
                   bxor (bxor (polarBV f0 u) (linGrad f1)) (bxor (polarBV f0 v) (linGrad f1))
            rw [bxor_zero_right, bxor_assoc,
                ← bxor_assoc (linGrad f1) (polarBV f0 v) (linGrad f1),
                bxor_comm (linGrad f1) (polarBV f0 v),
                bxor_assoc (polarBV f0 v) (linGrad f1) (linGrad f1),
                bxor_self, bxor_zero_right]

/-- Symbolic all-h Quadratic Gauss-Sum Squared Identity over RM(2, h):
    for any f in RM(2, h) and any Walsh frequency lambda in BV h,
      (sum_p (-1)^{f(p) + <lambda, p>_2})^2
        = 2^h * sum_{v : polarBV f v = 0_h} (-1)^{f(v) + f(0_h) + <lambda, v>_2}. -/
theorem quadratic_gauss_sq_rm2_all_h {h : Nat}
    (f : BV h → Bool) (hf : isRM 2 f) (lam : BV h) :
    let g : BV h → Bool := fun p => xor (f p) (bdot lam p)
    sumBV h (fun p => pm1 (g p)) * sumBV h (fun p => pm1 (g p)) =
      (2 : Int) ^ h *
        sumBV h (fun v =>
          if polarBV f v = bzero h
          then pm1 (xor (xor (f v) (f (bzero h))) (bdot lam v))
          else 0) := by
  dsimp only
  rw [walsh_autocorr_sq_all_h]
  have hder := (isRM2_polar_law_all_h f hf).1
  have hinner : ∀ v : BV h,
      sumBV h (fun p => pm1 (xor (xor (f p) (bdot lam p)) (xor (f (bxor p v)) (bdot lam (bxor p v))))) =
      (2 : Int) ^ h *
        (if polarBV f v = bzero h
         then pm1 (xor (xor (f v) (f (bzero h))) (bdot lam v))
         else 0) := by
    intro v
    have hpt : ∀ p : BV h,
        pm1 (xor (xor (f p) (bdot lam p)) (xor (f (bxor p v)) (bdot lam (bxor p v)))) =
        pm1 (xor (xor (f v) (f (bzero h))) (bdot lam v)) * pm1 (bdot p (polarBV f v)) := by
      intro p
      rw [hder p v, bdot_xor_right lam p v, bdot_symm (polarBV f v) p]
      have hbool :
          xor (xor (f p) (bdot lam p))
              (xor (xor (f p) (xor (xor (f v) (f (bzero h))) (bdot p (polarBV f v))))
                   (xor (bdot lam p) (bdot lam v))) =
          xor (xor (xor (f v) (f (bzero h))) (bdot lam v)) (bdot p (polarBV f v)) := by
        cases f p <;> cases bdot lam p <;> cases f v <;> cases f (bzero h) <;>
          cases bdot lam v <;> cases bdot p (polarBV f v) <;> rfl
      rw [hbool, pm1_xor]
    rw [sumBV_congr hpt, sumBV_scale, charSum_eq_all_q (polarBV f v)]
    by_cases hv : polarBV f v = bzero h
    · simp only [hv, ite_true, Int.mul_comm]
    · simp only [hv, ite_false, Int.mul_zero]
  rw [sumBV_congr hinner, ← sumBV_scale]

/-- Exact radical cancellation for RM(2, h): if a radical vector v in ker(polarBV f)
    has nonzero offset f(v) + f(0_h) + <lambda, v>_2 = true, the Walsh sum vanishes. -/
theorem radical_obstruction_cancels_rm2_all_h {h : Nat}
    (f : BV h → Bool) (hf : isRM 2 f) (lam v : BV h)
    (hrad : polarBV f v = bzero h)
    (hobs : xor (xor (f v) (f (bzero h))) (bdot lam v) = true) :
    sumBV h (fun p => pm1 (xor (f p) (bdot lam p))) = 0 := by
  have hder := (isRM2_polar_law_all_h f hf).1
  let g : BV h → Bool := fun p => xor (f p) (bdot lam p)
  have htr := sumBV_translate_bxor_all_q v (fun p => pm1 (g p))
  have hflip : ∀ p : BV h, pm1 (g (bxor p v)) = (-1) * pm1 (g p) := by
    intro p
    dsimp [g]
    rw [hder p v, hrad, bdot_zero_left, bdot_xor_right lam p v]
    have hbool :
        xor (xor (f p) (xor (xor (f v) (f (bzero h))) false))
            (xor (bdot lam p) (bdot lam v)) =
        xor (xor (xor (f v) (f (bzero h))) (bdot lam v)) (xor (f p) (bdot lam p)) := by
      cases f p <;> cases f v <;> cases f (bzero h) <;>
        cases bdot lam p <;> cases bdot lam v <;> rfl
    rw [hbool, hobs, pm1_xor]
    rfl
  rw [sumBV_congr hflip, sumBV_scale] at htr
  generalize sumBV h (fun p => pm1 (g p)) = S at htr ⊢
  omega

/-- Parametric 2-variable symplectic pair elimination identity:
    eliminates an alternating pair (s, t) with arbitrary parameter-dependent linear coefficients. -/
theorem symplectic_pair_elim_all_q {α : Type}
    (a b c : α → Bool) (z : α) :
    sumBV 2 (fun st =>
      let s := bget st ⟨0, by decide⟩
      let t := bget st ⟨1, by decide⟩
      pm1 (xor (c z) (xor (s && t) (xor (a z && s) (b z && t))))) =
    2 * pm1 (xor (c z) (a z && b z)) := by
  dsimp [sumBV, bget]
  cases a z <;> cases b z <;> cases c z <;> decide

/-- Homogeneous 3-variable triangle quadratic form Q(p0, p1, p2) = p0 p1 + p0 p2 + p1 p2. -/
def triangleQ (p : BV 3) : Bool :=
  let p0 := bget p ⟨0, by decide⟩
  let p1 := bget p ⟨1, by decide⟩
  let p2 := bget p ⟨2, by decide⟩
  xor (p0 && p1) (xor (p0 && p2) (p1 && p2))

/-- Explicit radical-offset witness on BV 3:
    triangleQ lies in RM(2, 3) and has radical vector 111 with Q(111) = true,
    forcing its zero-frequency Walsh sum to vanish while its e_0-shifted sum equals 4. -/
theorem triangle_radical_offset_witness :
    let v111 : BV 3 := (true, (true, (true, ())))
    let e0   : BV 3 := unitBV 3 ⟨0, by decide⟩
    isRM 2 triangleQ ∧
    polarBV triangleQ v111 = bzero 3 ∧
    triangleQ v111 = true ∧
    sumBV 3 (fun p => pm1 (triangleQ p)) = 0 ∧
    sumBV 3 (fun p => pm1 (xor (triangleQ p) (bdot e0 p))) = 4 := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  intro ⟨b0, b1, b2, ()⟩ hs
  cases b0 <;> cases b1 <;> cases b2 <;>
    dsimp [bweight] at hs <;>
    first | omega | decide

/-- Degree-3 counterexample W = CCZ * H~^(2) * H~^(1) * H~^(0) on q = 3 wires:
    K_W(0_3, 0_3) = 6 and K_W(u, 0_3) in {+2, -2} for all u != 0_3, breaking the
    quadratic constant-nonzero-modulus law {0, +-2^{h - r/2}}. -/
theorem ccz_hadamard3_weylChart_witness :
    let cCCZ : List (MixedGate 3) :=
      [ .had ⟨0, by decide⟩
      , .had ⟨1, by decide⟩
      , .had ⟨2, by decide⟩
      , .trans (bzero 3) (fun x =>
          bget x ⟨0, by decide⟩ && bget x ⟨1, by decide⟩ && bget x ⟨2, by decide⟩) ]
    weylChart (execMixedCircuit cCCZ) (bzero 3) (bzero 3) = 6 ∧
    (∀ u : BV 3, u ≠ bzero 3 →
      weylChart (execMixedCircuit cCCZ) u (bzero 3) = 2 ∨
      weylChart (execMixedCircuit cCCZ) u (bzero 3) = -2) := by
  refine ⟨?_, ?_⟩
  · rw [weylChart_execMixedCircuit_eq_pathSum_all_q]
    decide
  · intro ⟨u0, u1, u2, ()⟩ hne
    rw [weylChart_execMixedCircuit_eq_pathSum_all_q]
    cases u0 <;> cases u1 <;> cases u2
    · exfalso; exact hne rfl
    · left; decide
    · left; decide
    · right; decide
    · left; decide
    · right; decide
    · right; decide
    · left; decide

/-! ### 3. Sharp single-Hadamard predetermined & adaptive query optimality -/

/-- Project wire r of y in BV q to false: zeroAt r y = y + y_r e_r. -/
def zeroAt {q : Nat} (r : Fin q) (y : BV q) : BV q :=
  if bget y r then bxor y (unitBV q r) else y

private theorem bget_zeroAt_self {q : Nat} (r : Fin q) (y : BV q) :
    bget (zeroAt r y) r = false := by
  unfold zeroAt
  cases hy : bget y r
  · exact hy
  · simp only [ite_true, bget_bxor_all_q, hy, bget_unitBV_all_q r r, Nat.beq_refl]; rfl

private theorem zeroAt_bxor_unitBV {q : Nat} (r : Fin q) (y : BV q) :
    zeroAt r (bxor y (unitBV q r)) = zeroAt r y := by
  unfold zeroAt
  rw [bget_bxor_all_q, bget_unitBV_all_q r r, Nat.beq_refl]
  cases bget y r
  · change (if true = true then bxor (bxor y (unitBV q r)) (unitBV q r) else bxor y (unitBV q r)) =
           (if false = true then bxor y (unitBV q r) else y)
    simp only [Bool.false_eq_true, ite_true, ite_false, bxor_cancel_right]
  · change (if false = true then bxor (bxor y (unitBV q r)) (unitBV q r) else bxor y (unitBV q r)) =
           (if true = true then bxor y (unitBV q r) else y)
    simp only [Bool.false_eq_true, ite_true, ite_false]

/-- Support-Phase Decoupling Identity on u_r = Delta_r(x):
    with y = x + a2, the constructive exponent Phi_W(u, x) equals
      <u, a1 + a2>_2 + P2(x) + (u_r && y_r) + P1(zeroAt r y),
    removing the wire-r derivative D from the constructive sign. -/
theorem hadamard_support_phase_decoupling_all_q {q : Nat} (r : Fin q)
    (a1 : BV q) (P1 : BV q → Bool) (a2 : BV q) (P2 : BV q → Bool)
    (u x : BV q) (hsupp : bget u r = sandwichRoutingBit r P1 a2 x) :
    sandwichPhaseBit r a1 P1 a2 P2 u x =
      xor (bdot u (bxor a1 a2))
          (xor (P2 x)
               (xor (bget u r && bget (bxor x a2) r)
                    (P1 (zeroAt r (bxor x a2))))) := by
  unfold sandwichPhaseBit
  unfold sandwichRoutingBit at hsupp
  unfold zeroAt
  cases hy : bget (bxor x a2) r
  · simp only [Bool.false_eq_true, ite_false, Bool.and_false]
  · simp only [ite_true, Bool.and_true]
    rw [hy] at hsupp
    rw [hsupp]
    cases bdot u (bxor a1 a2) <;> cases P2 x <;>
      cases P1 (bxor x a2) <;> cases P1 (bxor (bxor x a2) (unitBV q r)) <;> rfl

private theorem isRM_zeroAt_all_q : {q : Nat} → (d : Nat) → (r : Fin q) →
    (P : BV q → Bool) → isRM d P → isRM d (fun y => P (zeroAt r y))
  | 0,     _, r,           _, _  => Fin.elim0 r
  | q + 1, d, ⟨0, _⟩,      P, hP => by
      have hz0 : ∀ y : BV (q + 1), zeroAt ⟨0, Nat.zero_lt_succ q⟩ y = (false, y.2) := by
        intro ⟨b, v⟩
        unfold zeroAt
        cases b
        · rfl
        · change @bxor (q + 1) (true, v) (true, bzero q) = (false, v)
          dsimp [bxor]; rw [bxor_zero_right]; rfl
      intro ⟨bs, s⟩ hs
      have hsub : moebius (fun y => P (zeroAt ⟨0, Nat.zero_lt_succ q⟩ y)) (bs, s) =
                  moebius (fun y : BV (q + 1) => P (false, y.2)) (bs, s) :=
        moebius_subcube_congr_all_q (bs, s) (fun y _ => congrArg P (hz0 y))
      rw [hsub]
      cases bs
      · exact hP (false, s) hs
      · dsimp [moebius]
        cases moebius (fun v => P (false, v)) s <;> rfl
  | q + 1, d, ⟨i + 1, hr⟩, P, hP => by
      let r' : Fin q := ⟨i, Nat.lt_of_succ_lt_succ hr⟩
      have hzi : ∀ (b : Bool) (v : BV q),
          zeroAt (⟨i + 1, hr⟩ : Fin (q + 1)) (b, v) = (b, zeroAt r' v) := by
        intro b v
        change (if bget v r' = true then (xor b false, bxor v (unitBV q r')) else (b, v)) =
               (b, if bget v r' = true then bxor v (unitBV q r') else v)
        have hb0 : xor b false = b := by cases b <;> rfl
        rw [hb0]
        cases bget v r' <;> rfl
      have hP0 : isRM d (fun v => P (false, v)) := fun s hs =>
        hP (false, s) (by simp only [bweight, Bool.false_eq_true, ite_false, Nat.zero_add]; exact hs)
      have ih0 := isRM_zeroAt_all_q d r' (fun v => P (false, v)) hP0
      intro ⟨bs, s⟩ hs
      cases bs
      · simp only [bweight, Bool.false_eq_true, ite_false, Nat.zero_add] at hs
        have hsub : moebius (fun y => P (zeroAt ⟨i + 1, hr⟩ y)) (false, s) =
                    moebius (fun v => P (false, zeroAt r' v)) s :=
          moebius_subcube_congr_all_q s (fun v _ => congrArg P (hzi false v))
        rw [hsub]
        exact ih0 s hs
      · cases d with
        | zero =>
            have hconst : ∀ y : BV (q + 1), P y = P (bzero (q + 1)) := by
              intro y
              apply rm_determined_by_low_weight_probes_all_q 0 P (fun _ => P (bzero (q + 1))) hP
              · intro s0 hs0
                rw [moebius_const_all_q]
                have hne : s0 ≠ bzero (q + 1) := by intro heq; rw [heq, bweight_bzero] at hs0; omega
                simp only [hne, ite_false]
              · intro y0 hy0
                rw [(bweight_eq_zero_iff y0).mp (by omega)]
            have hsub : moebius (fun y => P (zeroAt ⟨i + 1, hr⟩ y)) (true, s) =
                        moebius (fun _ : BV (q + 1) => P (bzero (q + 1))) (true, s) :=
              moebius_subcube_congr_all_q (true, s) (fun y _ => hconst (zeroAt ⟨i + 1, hr⟩ y))
            rw [hsub, moebius_const_all_q]
            have hne : ((true, s) : BV (q + 1)) ≠ bzero (q + 1) :=
              fun h => Bool.noConfusion (congrArg Prod.fst h)
            simp only [hne, ite_false]
        | succ d' =>
            let P1 : BV q → Bool := fun v => xor (P (false, v)) (P (true, v))
            have hP1 : isRM d' P1 := by
              intro s0 hs0
              have htop := hP (true, s0) (by simp only [bweight, ite_true]; omega)
              simp only [moebius] at htop
              rw [← moebius_xor_all_q] at htop
              exact htop
            have ih1 := isRM_zeroAt_all_q d' r' P1 hP1
            simp only [bweight, ite_true] at hs
            have hsub0 : moebius (fun v => P (zeroAt ⟨i + 1, hr⟩ (false, v))) s =
                         moebius (fun v => P (false, zeroAt r' v)) s :=
              moebius_subcube_congr_all_q s (fun v _ => congrArg P (hzi false v))
            have hsub1 : moebius (fun v => P (zeroAt ⟨i + 1, hr⟩ (true, v))) s =
                         moebius (fun v => P (true, zeroAt r' v)) s :=
              moebius_subcube_congr_all_q s (fun v _ => congrArg P (hzi true v))
            dsimp [moebius]
            rw [hsub0, hsub1, ← moebius_xor_all_q]
            exact ih1 s (by omega)

private theorem bweight_bxor_unitBV_le : {q : Nat} → (r : Fin q) → (y : BV q) →
    bget y r = true → bweight (bxor y (unitBV q r)) ≤ bweight y
  | 0,     r,          _,       _  => Fin.elim0 r
  | q + 1, ⟨0, _⟩,     (b, v),  hb => by
      dsimp [bget] at hb; subst hb
      change (if xor true true then 1 else 0) + bweight (bxor v (bzero q)) ≤ 1 + bweight v
      rw [bxor_zero_right]
      dsimp
      omega
  | _ + 1, ⟨i + 1, h⟩, (b, v),  hb => by
      dsimp [bget] at hb
      have ih := bweight_bxor_unitBV_le ⟨i, Nat.lt_of_succ_lt_succ h⟩ v hb
      change (if xor b false then 1 else 0) + bweight (bxor v (unitBV _ ⟨i, Nat.lt_of_succ_lt_succ h⟩)) ≤
             (if b then 1 else 0) + bweight v
      cases b <;> dsimp <;> omega

private theorem rm_wire_free_determined_all_q {q : Nat} (t : Nat) (r : Fin q)
    (F F' : BV q → Bool)
    (hF : isRM t F) (hF' : isRM t F')
    (hfree  : ∀ y : BV q, F  (bxor y (unitBV q r)) = F  y)
    (hfree' : ∀ y : BV q, F' (bxor y (unitBV q r)) = F' y)
    (hlow : ∀ y : BV q, bget y r = false → bweight y ≤ t → F y = F' y) :
    ∀ y : BV q, F y = F' y := by
  apply rm_determined_by_low_weight_probes_all_q t F F' hF hF'
  intro y hy
  cases hby : bget y r
  · exact hlow y hby hy
  · let y0 := bxor y (unitBV q r)
    have hy0_r : bget y0 r = false := by
      dsimp [y0]; rw [bget_bxor_all_q, hby, bget_unitBV_all_q r r, Nat.beq_refl]; rfl
    have hy0_w : bweight y0 ≤ t := Nat.le_trans (bweight_bxor_unitBV_le r y hby) hy
    have heq0 := hlow y0 hy0_r hy0_w
    dsimp [y0] at heq0
    rw [← hfree y, heq0, hfree' y]

/-- Sharp Predetermined Single-Hadamard Anchored Uniqueness Theorem:
    for ANY q and ANY degree t >= 1, agreement on the 2(q + D_{t, q-1}) predetermined
    scalar entries (D_{t, q-1} doublets on y_r = 0 with |y| <= t, 1 doublet at y = e_r,
    and q - 1 off-wire doublets at y = 0_q, where x = y + a2) uniquely determines
    every bit of a1 and all 2^q values of P1. -/
theorem hadamard_sandwich_sharp_nonadaptive_unique_all_q {q : Nat} (t : Nat) (_ht : 1 ≤ t) (r : Fin q)
    (a1 a1' : BV q) (P1 P1' : BV q → Bool)
    (hRM1 : isRM t P1) (hRM1' : isRM t P1')
    (a2 : BV q) (P2 : BV q → Bool)
    (hSlice : ∀ y : BV q, bget y r = false → bweight y ≤ t →
      weylChart (hadamardSandwichMat r a1  P1  a2 P2) (bzero q)    (bxor y a2) =
      weylChart (hadamardSandwichMat r a1' P1' a2 P2) (bzero q)    (bxor y a2) ∧
      weylChart (hadamardSandwichMat r a1  P1  a2 P2) (unitBV q r) (bxor y a2) =
      weylChart (hadamardSandwichMat r a1' P1' a2 P2) (unitBV q r) (bxor y a2))
    (hExtra :
      weylChart (hadamardSandwichMat r a1  P1  a2 P2) (bzero q)    (bxor (unitBV q r) a2) =
      weylChart (hadamardSandwichMat r a1' P1' a2 P2) (bzero q)    (bxor (unitBV q r) a2) ∧
      weylChart (hadamardSandwichMat r a1  P1  a2 P2) (unitBV q r) (bxor (unitBV q r) a2) =
      weylChart (hadamardSandwichMat r a1' P1' a2 P2) (unitBV q r) (bxor (unitBV q r) a2))
    (hOffWire : ∀ s : Fin q, s ≠ r →
      weylChart (hadamardSandwichMat r a1  P1  a2 P2) (unitBV q s) a2 =
      weylChart (hadamardSandwichMat r a1' P1' a2 P2) (unitBV q s) a2 ∧
      weylChart (hadamardSandwichMat r a1  P1  a2 P2) (bxor (unitBV q s) (unitBV q r)) a2 =
      weylChart (hadamardSandwichMat r a1' P1' a2 P2) (bxor (unitBV q s) (unitBV q r)) a2) :
    a1 = a1' ∧ (∀ y : BV q, P1 y = P1' y) := by
  let D  : BV q → Bool := fun y => xor (P1  y) (P1  (bxor y (unitBV q r)))
  let D' : BV q → Bool := fun y => xor (P1' y) (P1' (bxor y (unitBV q r)))
  let S  : BV q → Bool := fun y => xor (P1  (zeroAt r y)) (bget a1  r && D  y)
  let S' : BV q → Bool := fun y => xor (P1' (zeroAt r y)) (bget a1' r && D' y)
  have hD_rm : ∀ (P : BV q → Bool), isRM t P → isRM t (fun y => xor (P y) (P (bxor y (unitBV q r)))) := by
    intro P hP s hs
    have hp_sh := (shift_rm_and_top_degree_all_q t P (unitBV q r) hP).1 s hs
    rw [moebius_xor_all_q, hP s hs, hp_sh]; rfl
  have hS_rm : ∀ (a : BV q) (P : BV q → Bool), isRM t P →
      isRM t (fun y => xor (P (zeroAt r y)) (bget a r && xor (P y) (P (bxor y (unitBV q r))))) := by
    intro a P hP s hs
    have hR := isRM_zeroAt_all_q t r P hP s hs
    have hD0 := hD_rm P hP s hs
    rw [moebius_xor_all_q, hR, Bool.false_xor]
    cases bget a r
    · have hc : (fun y => false && xor (P y) (P (bxor y (unitBV q r)))) = (fun _ => false) :=
        funext (fun _ => rfl)
      rw [hc, moebius_const_false_all_q]
    · have hc : (fun y => true && xor (P y) (P (bxor y (unitBV q r)))) =
          (fun y => xor (P y) (P (bxor y (unitBV q r)))) :=
        funext (fun y => by cases xor (P y) (P (bxor y (unitBV q r))) <;> rfl)
      rw [hc, hD0]
  have hD_free : ∀ (P : BV q → Bool) (y : BV q),
      xor (P (bxor y (unitBV q r))) (P (bxor (bxor y (unitBV q r)) (unitBV q r))) =
      xor (P y) (P (bxor y (unitBV q r))) := by
    intro P y; rw [bxor_cancel_right]; cases P y <;> cases P (bxor y (unitBV q r)) <;> rfl
  have hS_free : ∀ (a : BV q) (P : BV q → Bool) (y : BV q),
      xor (P (zeroAt r (bxor y (unitBV q r))))
          (bget a r && xor (P (bxor y (unitBV q r))) (P (bxor (bxor y (unitBV q r)) (unitBV q r)))) =
      xor (P (zeroAt r y)) (bget a r && xor (P y) (P (bxor y (unitBV q r)))) := by
    intro a P y; rw [zeroAt_bxor_unitBV, hD_free P y]
  -- Helper extracting routing bit and constructive phase equality from any base-0_q doublet equality
  have hdoublet_extract : ∀ (x : BV q),
      weylChart (hadamardSandwichMat r a1  P1  a2 P2) (bzero q) x =
        weylChart (hadamardSandwichMat r a1' P1' a2 P2) (bzero q) x →
      weylChart (hadamardSandwichMat r a1  P1  a2 P2) (unitBV q r) x =
        weylChart (hadamardSandwichMat r a1' P1' a2 P2) (unitBV q r) x →
      sandwichRoutingBit r P1 a2 x = sandwichRoutingBit r P1' a2 x ∧
      sandwichPhaseBit r a1 P1 a2 P2
        (if sandwichRoutingBit r P1 a2 x then unitBV q r else bzero q) x =
      sandwichPhaseBit r a1' P1' a2 P2
        (if sandwichRoutingBit r P1' a2 x then unitBV q r else bzero q) x := by
    intro x hk0 hk1
    have hd  := hadamard_doublet_complementary_and_extract_all_q r a1  P1  a2 P2 (bzero q) x (bget_bzero_all_q r)
    have hd' := hadamard_doublet_complementary_and_extract_all_q r a1' P1' a2 P2 (bzero q) x (bget_bzero_all_q r)
    rw [bxor_zero_left] at hd hd'
    have hrot_eq : sandwichRoutingBit r P1 a2 x = sandwichRoutingBit r P1' a2 x := by
      cases hr0 : sandwichRoutingBit r P1 a2 x <;> cases hr0' : sandwichRoutingBit r P1' a2 x
      · rfl
      · have hz : weylChart (hadamardSandwichMat r a1' P1' a2 P2) (bzero q) x = 0 := hd'.2.2.2.1.mp hr0'
        rw [← hk0] at hz
        have hbad := hd.2.2.2.1.mpr hz
        rw [hr0] at hbad; cases hbad
      · have hz : weylChart (hadamardSandwichMat r a1 P1 a2 P2) (bzero q) x = 0 := hd.2.2.2.1.mp hr0
        rw [hk0] at hz
        have hbad := hd'.2.2.2.1.mpr hz
        rw [hr0'] at hbad; cases hbad
      · rfl
    refine ⟨hrot_eq, ?_⟩
    apply pm1_inj
    have hsum : 2 * pm1 (sandwichPhaseBit r a1 P1 a2 P2
                  (if sandwichRoutingBit r P1 a2 x then unitBV q r else bzero q) x) =
                2 * pm1 (sandwichPhaseBit r a1' P1' a2 P2
                  (if sandwichRoutingBit r P1' a2 x then unitBV q r else bzero q) x) := by
      rw [← hd.2.2.2.2, ← hd'.2.2.2.2, hk0, hk1]
    omega
  -- Step 1: D = D' everywhere from the D_{t, q-1} doublets on y_r = false, |y| <= t
  have hD_low : ∀ y : BV q, bget y r = false → bweight y ≤ t → D y = D' y := by
    intro y hyr hyw
    obtain ⟨hk0, hk1⟩ := hSlice y hyr hyw
    have hrot := (hdoublet_extract (bxor y a2) hk0 hk1).1
    unfold sandwichRoutingBit at hrot
    rw [bxor_cancel_right, hyr, Bool.false_xor, Bool.false_xor] at hrot
    exact hrot
  have hD_all : ∀ y : BV q, D y = D' y :=
    rm_wire_free_determined_all_q t r D D' (hD_rm P1 hRM1) (hD_rm P1' hRM1')
      (hD_free P1) (hD_free P1') hD_low
  -- Step 2: S = S' everywhere from the same D_{t, q-1} doublets
  have hS_low : ∀ y : BV q, bget y r = false → bweight y ≤ t → S y = S' y := by
    intro y hyr hyw
    obtain ⟨hk0, hk1⟩ := hSlice y hyr hyw
    have ⟨hrot, hcph⟩ := hdoublet_extract (bxor y a2) hk0 hk1
    rw [← hrot] at hcph
    have hrot_val : sandwichRoutingBit r P1 a2 (bxor y a2) = D y := by
      unfold sandwichRoutingBit; rw [bxor_cancel_right, hyr, Bool.false_xor]
    rw [hrot_val] at hcph
    unfold sandwichPhaseBit at hcph
    rw [bxor_cancel_right, hyr] at hcph
    have hz_id : zeroAt r y = y := by unfold zeroAt; rw [hyr]; simp
    dsimp [S, S']
    rw [hz_id, ← hD_all y]
    cases hd0 : D y
    · rw [hd0] at hcph
      simp only [Bool.false_eq_true, ite_false, bdot_zero_left, Bool.and_false] at hcph ⊢
      revert hcph
      cases P2 (bxor y a2) <;> cases P1 y <;> cases P1' y <;> intro hcph <;> first | rfl | cases hcph
    · rw [hd0] at hcph
      simp only [ite_true, bdot_unitBV_left_all_q, bget_bxor_all_q, Bool.and_true] at hcph ⊢
      revert hcph
      cases bget a1 r <;> cases bget a1' r <;> cases bget a2 r <;>
        cases P2 (bxor y a2) <;> cases P1 y <;> cases P1' y <;>
        intro hcph <;> first | rfl | cases hcph
  have hS_all : ∀ y : BV q, S y = S' y :=
    rm_wire_free_determined_all_q t r S S' (hS_rm a1 P1 hRM1) (hS_rm a1' P1' hRM1')
      (hS_free a1 P1) (hS_free a1' P1') hS_low
  -- Step 3: Extra doublet at y = e_r determines bget a1 r = bget a1' r
  have ha1_r : bget a1 r = bget a1' r := by
    have ⟨hrotE, hcphE⟩ := hdoublet_extract (bxor (unitBV q r) a2) hExtra.1 hExtra.2
    rw [← hrotE] at hcphE
    have hrotE_val : sandwichRoutingBit r P1 a2 (bxor (unitBV q r) a2) = !(D (bzero q)) := by
      unfold sandwichRoutingBit
      rw [bxor_cancel_right, bget_unitBV_all_q r r, Nat.beq_refl, bxor_self]
      dsimp [D]; rw [bxor_zero_left]
      cases P1 (bzero q) <;> cases P1 (unitBV q r) <;> rfl
    rw [hrotE_val] at hcphE
    unfold sandwichPhaseBit at hcphE
    rw [bxor_cancel_right, bget_unitBV_all_q r r, Nat.beq_refl] at hcphE
    have hs0 := hS_all (bzero q)
    dsimp [S, S'] at hs0
    have hz0 : zeroAt r (bzero q) = bzero q := by
      unfold zeroAt; rw [bget_bzero_all_q]; simp
    rw [hz0, ← hD_all (bzero q)] at hs0
    have hd0_def : D (bzero q) = xor (P1 (bzero q)) (P1 (unitBV q r)) := by
      dsimp [D]; rw [bxor_zero_left]
    have hd0'_def : D' (bzero q) = xor (P1' (bzero q)) (P1' (unitBV q r)) := by
      dsimp [D']; rw [bxor_zero_left]
    have hd0_eq := hD_all (bzero q)
    rw [hd0_def] at hcphE hs0 hd0_eq
    rw [hd0'_def] at hd0_eq
    revert hcphE hs0 hd0_eq
    cases P1 (bzero q) <;> cases P1 (unitBV q r) <;>
      cases P1' (bzero q) <;> cases P1' (unitBV q r) <;>
      simp (config := { failIfUnchanged := false }) only
        [Bool.not_false, Bool.not_true, Bool.false_eq_true,
         Bool.false_xor, Bool.true_xor, Bool.xor_false, Bool.and_false, Bool.and_true,
         ite_true, ite_false,
         bdot_unitBV_left_all_q, bdot_zero_left, bget_bxor_all_q] <;>
      cases bget a1 r <;> cases bget a1' r <;> cases bget a2 r <;>
      cases P2 (bxor (unitBV q r) a2) <;>
      decide
  -- Step 4: Recover P1(y) = P1'(y) for all y in BV q
  have hP1_all : ∀ y : BV q, P1 y = P1' y := by
    intro y
    have hsy := hS_all y
    dsimp [S, S'] at hsy
    rw [ha1_r, ← hD_all y] at hsy
    have hR_eq : P1 (zeroAt r y) = P1' (zeroAt r y) := by
      revert hsy
      cases P1 (zeroAt r y) <;> cases P1' (zeroAt r y) <;>
        cases (bget a1' r && D y) <;> intro hsy <;> first | rfl | cases hsy
    have hdecompP : ∀ (P : BV q → Bool),
        P y = xor (P (zeroAt r y)) (bget y r && xor (P y) (P (bxor y (unitBV q r)))) := by
      intro P
      unfold zeroAt
      cases hyr : bget y r
      · simp only [Bool.false_eq_true, ite_false, Bool.false_and, Bool.xor_false]
      · simp only [ite_true, Bool.true_and]
        cases P y <;> cases P (bxor y (unitBV q r)) <;> rfl
    rw [hdecompP P1, hdecompP P1', hR_eq]
    change xor (P1' (zeroAt r y)) (bget y r && D y) = xor (P1' (zeroAt r y)) (bget y r && D' y)
    rw [hD_all y]
  -- Step 5: Off-wire doublets at x = a2 (y = 0_q) determine a1_s = a1'_s for all s != r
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
    have hd  := (hadamard_doublet_complementary_and_extract_all_q r a1  P1  a2 P2 (unitBV q s) a2 hus_r).2.2.2.2
    have hd' := (hadamard_doublet_complementary_and_extract_all_q r a1' P1' a2 P2 (unitBV q s) a2 hus_r).2.2.2.2
    have hrot_a2 : sandwichRoutingBit r P1' a2 a2 = sandwichRoutingBit r P1 a2 a2 := by
      unfold sandwichRoutingBit
      rw [hP1_all (bxor a2 a2), hP1_all (bxor (bxor a2 a2) (unitBV q r))]
    have hph_eq :
        sandwichPhaseBit r a1  P1  a2 P2
          (if sandwichRoutingBit r P1  a2 a2 then bxor (unitBV q s) (unitBV q r) else unitBV q s) a2 =
        sandwichPhaseBit r a1' P1' a2 P2
          (if sandwichRoutingBit r P1' a2 a2 then bxor (unitBV q s) (unitBV q r) else unitBV q s) a2 := by
      apply pm1_inj
      rw [hoff0, hoff1] at hd
      have h2 := hd.symm.trans hd'
      omega
    rw [hrot_a2] at hph_eq
    unfold sandwichPhaseBit at hph_eq
    rw [bxor_self, hP1_all (bzero q), bget_bzero_all_q] at hph_eq
    revert hph_eq
    cases sandwichRoutingBit r P1 a2 a2
    · intro hph_eq
      simp only [Bool.false_eq_true, ite_false, bdot_unitBV_left_all_q, bget_bxor_all_q] at hph_eq
      revert hph_eq
      cases bget a1 s <;> cases bget a1' s <;> cases bget a2 s <;>
        cases P2 a2 <;> cases P1' (bzero q) <;>
        intro hph_eq <;> first | rfl | cases hph_eq
    · intro hph_eq
      simp only [ite_true, bdot_xor_left, bdot_unitBV_left_all_q, bget_bxor_all_q, ha1_r] at hph_eq
      revert hph_eq
      cases bget a1 s <;> cases bget a1' s <;> cases bget a2 s <;>
        cases bget a1' r <;> cases bget a2 r <;>
        cases P2 a2 <;> cases P1' (bzero q) <;>
        intro hph_eq <;> first | rfl | cases hph_eq

/-- Sharp Adaptive Single-Hadamard Anchored Uniqueness Theorem:
    for ANY q and ANY degree t = d + 1 >= 1, agreement on the adaptive (q + D_{d+1, q})-probe
    support-decoupled schedule (Stage 1: D_{d, q-1} zero/sign probes at u = 0_q on y_r = 0,
    |y| <= d; Stage 2: constructive sign probes at u = 0_q, y + D(y) e_r on y_r = 0,
    |y| <= d + 1, reusing Stage 1 whenever D(y) = 0; Stage 3: q single-entry constructive
    frequency probes for a1) uniquely determines every bit of a1 and all 2^q values of P1. -/
theorem hadamard_sandwich_sharp_adaptive_unique_all_q {q : Nat} (d : Nat) (r : Fin q)
    (a1 a1' : BV q) (P1 P1' : BV q → Bool)
    (hRM1 : isRM (d + 1) P1) (hRM1' : isRM (d + 1) P1')
    (a2 : BV q) (P2 : BV q → Bool)
    (hStage1 : ∀ y : BV q, bget y r = false → bweight y ≤ d →
      weylChart (hadamardSandwichMat r a1  P1  a2 P2) (bzero q) (bxor y a2) =
      weylChart (hadamardSandwichMat r a1' P1' a2 P2) (bzero q) (bxor y a2))
    (hStage2 : ∀ y : BV q, bget y r = false → bweight y ≤ d + 1 →
      let x2 := bxor (if xor (P1 y) (P1 (bxor y (unitBV q r))) then bxor y (unitBV q r) else y) a2
      weylChart (hadamardSandwichMat r a1  P1  a2 P2) (bzero q) x2 =
      weylChart (hadamardSandwichMat r a1' P1' a2 P2) (bzero q) x2)
    (hStage3Off : ∀ s : Fin q, s ≠ r →
      let xs := bxor (if xor (P1 (bzero q)) (P1 (unitBV q r)) then unitBV q r else bzero q) a2
      weylChart (hadamardSandwichMat r a1  P1  a2 P2) (unitBV q s) xs =
      weylChart (hadamardSandwichMat r a1' P1' a2 P2) (unitBV q s) xs)
    (hStage3On :
      let xr := bxor (if xor (P1 (bzero q)) (P1 (unitBV q r)) then bzero q else unitBV q r) a2
      weylChart (hadamardSandwichMat r a1  P1  a2 P2) (unitBV q r) xr =
      weylChart (hadamardSandwichMat r a1' P1' a2 P2) (unitBV q r) xr) :
    a1 = a1' ∧ (∀ y : BV q, P1 y = P1' y) := by
  let D  : BV q → Bool := fun y => xor (P1  y) (P1  (bxor y (unitBV q r)))
  let D' : BV q → Bool := fun y => xor (P1' y) (P1' (bxor y (unitBV q r)))
  have hD_rm : ∀ (P : BV q → Bool), isRM (d + 1) P →
      isRM d (fun y => xor (P y) (P (bxor y (unitBV q r)))) := by
    intro P hP s hs
    have hdrop := directional_derivative_degree_drop_all_q d P (unitBV q r) hP s hs
    have hcomm : (fun y => xor (P y) (P (bxor y (unitBV q r)))) =
                 (fun y => xor (P (bxor y (unitBV q r))) (P y)) :=
      funext (fun y => by cases P y <;> cases P (bxor y (unitBV q r)) <;> rfl)
    rw [hcomm]
    exact hdrop
  have hD_free : ∀ (P : BV q → Bool) (y : BV q),
      xor (P (bxor y (unitBV q r))) (P (bxor (bxor y (unitBV q r)) (unitBV q r))) =
      xor (P y) (P (bxor y (unitBV q r))) := by
    intro P y; rw [bxor_cancel_right]; cases P y <;> cases P (bxor y (unitBV q r)) <;> rfl
  have hpm1_nz : ∀ b : Bool, 2 * pm1 b ≠ 0 := by
    intro b; cases b <;> decide
  -- Step 1: Stage 1 zero/nonzero responses determine D = D' everywhere
  have hD_low : ∀ y : BV q, bget y r = false → bweight y ≤ d → D y = D' y := by
    intro y hyr hyw
    have hs1 := hStage1 y hyr hyw
    rw [weylChart_hadamard_sandwich_all_q, weylChart_hadamard_sandwich_all_q] at hs1
    unfold sandwichRoutingBit at hs1
    simp only [bxor_cancel_right, hyr, bget_bzero_all_q, Bool.false_xor] at hs1
    change (if false = D y then 2 * pm1 (sandwichPhaseBit r a1 P1 a2 P2 (bzero q) (bxor y a2)) else 0) =
           (if false = D' y then 2 * pm1 (sandwichPhaseBit r a1' P1' a2 P2 (bzero q) (bxor y a2)) else 0) at hs1
    cases hd : D y <;> cases hd' : D' y
    · rfl
    · rw [hd, hd'] at hs1
      simp only [Bool.false_eq_true, ite_true, ite_false] at hs1
      exact absurd hs1 (hpm1_nz _)
    · rw [hd, hd'] at hs1
      simp only [Bool.false_eq_true, ite_true, ite_false] at hs1
      exact absurd hs1.symm (hpm1_nz _)
    · rfl
  have hD_all : ∀ y : BV q, D y = D' y :=
    rm_wire_free_determined_all_q d r D D' (hD_rm P1 hRM1) (hD_rm P1' hRM1')
      (hD_free P1) (hD_free P1') hD_low
  -- Step 2: Stage 2 constructive probes determine P1 (zeroAt r y) = P1' (zeroAt r y), hence P1 = P1'
  have hR_free : ∀ (P : BV q → Bool) (y : BV q),
      P (zeroAt r (bxor y (unitBV q r))) = P (zeroAt r y) :=
    fun P y => congrArg P (zeroAt_bxor_unitBV r y)
  have hR_low : ∀ y : BV q, bget y r = false → bweight y ≤ d + 1 →
      P1 (zeroAt r y) = P1' (zeroAt r y) := by
    intro y hyr hyw
    have hs2 := hStage2 y hyr hyw
    dsimp only at hs2
    let y2 := if D y then bxor y (unitBV q r) else y
    change weylChart (hadamardSandwichMat r a1 P1 a2 P2) (bzero q) (bxor y2 a2) =
           weylChart (hadamardSandwichMat r a1' P1' a2 P2) (bzero q) (bxor y2 a2) at hs2
    have hrot1 : bget (bzero q) r = sandwichRoutingBit r P1 a2 (bxor y2 a2) := by
      unfold sandwichRoutingBit
      rw [bget_bzero_all_q, bxor_cancel_right]
      change false = xor (bget y2 r) (D y2)
      dsimp [y2]
      cases hd : D y
      · simp only [Bool.false_eq_true, ite_false, hyr, hd]; rfl
      · simp only [ite_true, bget_bxor_all_q, hyr, bget_unitBV_all_q r r, Nat.beq_refl]
        have hd2 : D (bxor y (unitBV q r)) = true := by
          dsimp [D]; rw [hD_free P1 y]; exact hd
        rw [hd2]; rfl
    have hrot2 : bget (bzero q) r = sandwichRoutingBit r P1' a2 (bxor y2 a2) := by
      unfold sandwichRoutingBit
      rw [bget_bzero_all_q, bxor_cancel_right]
      change false = xor (bget y2 r) (D' y2)
      rw [← hD_all y2]
      dsimp [y2]
      cases hd : D y
      · simp only [Bool.false_eq_true, ite_false, hyr, hd]; rfl
      · simp only [ite_true, bget_bxor_all_q, hyr, bget_unitBV_all_q r r, Nat.beq_refl]
        have hd2 : D (bxor y (unitBV q r)) = true := by
          dsimp [D]; rw [hD_free P1 y]; exact hd
        rw [hd2]; rfl
    rw [weylChart_hadamard_sandwich_all_q, weylChart_hadamard_sandwich_all_q] at hs2
    simp only [← hrot1, ← hrot2, ite_true] at hs2
    have hph : sandwichPhaseBit r a1 P1 a2 P2 (bzero q) (bxor y2 a2) =
               sandwichPhaseBit r a1' P1' a2 P2 (bzero q) (bxor y2 a2) :=
      pm1_inj (by omega)
    rw [hadamard_support_phase_decoupling_all_q r a1  P1  a2 P2 (bzero q) (bxor y2 a2) hrot1,
        hadamard_support_phase_decoupling_all_q r a1' P1' a2 P2 (bzero q) (bxor y2 a2) hrot2] at hph
    simp only [bdot_zero_left, bget_bzero_all_q, Bool.false_and, bxor_cancel_right] at hph
    have hz2 : zeroAt r y2 = zeroAt r y := by
      dsimp [y2]; cases D y
      · rfl
      · exact zeroAt_bxor_unitBV r y
    rw [hz2] at hph
    revert hph
    cases P2 (bxor y2 a2) <;> cases P1 (zeroAt r y) <;> cases P1' (zeroAt r y) <;>
      intro hph <;> first | rfl | cases hph
  have hR_all : ∀ y : BV q, P1 (zeroAt r y) = P1' (zeroAt r y) :=
    rm_wire_free_determined_all_q (d + 1) r
      (fun y => P1 (zeroAt r y)) (fun y => P1' (zeroAt r y))
      (isRM_zeroAt_all_q (d + 1) r P1 hRM1) (isRM_zeroAt_all_q (d + 1) r P1' hRM1')
      (hR_free P1) (hR_free P1') hR_low
  have hP1_all : ∀ y : BV q, P1 y = P1' y := by
    intro y
    have hdecompP : ∀ (P : BV q → Bool),
        P y = xor (P (zeroAt r y)) (bget y r && xor (P y) (P (bxor y (unitBV q r)))) := by
      intro P; unfold zeroAt
      cases hyr : bget y r
      · simp only [Bool.false_eq_true, ite_false, Bool.false_and, Bool.xor_false]
      · simp only [ite_true, Bool.true_and]; cases P y <;> cases P (bxor y (unitBV q r)) <;> rfl
    rw [hdecompP P1, hdecompP P1', hR_all y]
    change xor (P1' (zeroAt r y)) (bget y r && D y) = xor (P1' (zeroAt r y)) (bget y r && D' y)
    rw [hD_all y]
  -- Step 3: Stage 3 q single-entry probes recover a1 = a1'
  refine ⟨?_, hP1_all⟩
  apply bget_ext_all_q
  intro s
  have hd0_def : xor (P1 (bzero q)) (P1 (unitBV q r)) = D (bzero q) := by
    dsimp [D]; rw [bxor_zero_left]
  by_cases hsr : s = r
  · subst hsr
    have h3 := hStage3On
    dsimp only at h3
    rw [hd0_def] at h3
    let yr := if D (bzero q) then bzero q else unitBV q s
    change weylChart (hadamardSandwichMat s a1 P1 a2 P2) (unitBV q s) (bxor yr a2) =
           weylChart (hadamardSandwichMat s a1' P1' a2 P2) (unitBV q s) (bxor yr a2) at h3
    have hrot1 : bget (unitBV q s) s = sandwichRoutingBit s P1 a2 (bxor yr a2) := by
      unfold sandwichRoutingBit
      rw [bget_unitBV_all_q s s, Nat.beq_refl, bxor_cancel_right]
      change true = xor (bget yr s) (D yr)
      dsimp [yr]
      cases hd0 : D (bzero q)
      · simp only [Bool.false_eq_true, ite_false, bget_unitBV_all_q s s, Nat.beq_refl]
        have hdu : D (unitBV q s) = false := by
          have hf : D (bxor (bzero q) (unitBV q s)) = D (bzero q) := by
            dsimp [D]; exact hD_free P1 (bzero q)
          rw [bxor_zero_left] at hf; rw [hf, hd0]
        rw [hdu]; rfl
      · simp only [ite_true, bget_bzero_all_q, hd0]; rfl
    have hrot2 : bget (unitBV q s) s = sandwichRoutingBit s P1' a2 (bxor yr a2) := by
      have heq_rot : sandwichRoutingBit s P1' a2 (bxor yr a2) = sandwichRoutingBit s P1 a2 (bxor yr a2) := by
        unfold sandwichRoutingBit; rw [hP1_all, hP1_all]
      rw [heq_rot]; exact hrot1
    rw [weylChart_hadamard_sandwich_all_q, weylChart_hadamard_sandwich_all_q] at h3
    simp only [← hrot1, ← hrot2, ite_true] at h3
    have hph : sandwichPhaseBit s a1 P1 a2 P2 (unitBV q s) (bxor yr a2) =
               sandwichPhaseBit s a1' P1' a2 P2 (unitBV q s) (bxor yr a2) :=
      pm1_inj (by omega)
    unfold sandwichPhaseBit at hph
    simp only [bdot_unitBV_left_all_q, bget_bxor_all_q, bxor_cancel_right, hP1_all] at hph
    revert hph
    cases bget a1 s <;> cases bget a1' s <;> cases bget a2 s <;>
      cases P2 (bxor yr a2) <;> cases bget yr s <;> cases P1' yr <;>
      intro hph <;> first | rfl | cases hph
  · have h3 := hStage3Off s hsr
    dsimp only at h3
    rw [hd0_def] at h3
    let ys := if D (bzero q) then unitBV q r else bzero q
    change weylChart (hadamardSandwichMat r a1 P1 a2 P2) (unitBV q s) (bxor ys a2) =
           weylChart (hadamardSandwichMat r a1' P1' a2 P2) (unitBV q s) (bxor ys a2) at h3
    have hus_r : bget (unitBV q s) r = false := by
      rw [bget_unitBV_all_q]
      cases hb : Nat.beq s.1 r.1
      · rfl
      · exfalso; exact hsr (Fin.ext (Nat.eq_of_beq_eq_true hb))
    have hrot1 : bget (unitBV q s) r = sandwichRoutingBit r P1 a2 (bxor ys a2) := by
      unfold sandwichRoutingBit
      rw [hus_r, bxor_cancel_right]
      change false = xor (bget ys r) (D ys)
      dsimp [ys]
      cases hd0 : D (bzero q)
      · simp only [Bool.false_eq_true, ite_false, bget_bzero_all_q, hd0]; rfl
      · simp only [ite_true, bget_unitBV_all_q r r, Nat.beq_refl]
        have hdu : D (unitBV q r) = true := by
          have hf : D (bxor (bzero q) (unitBV q r)) = D (bzero q) := by
            dsimp [D]; exact hD_free P1 (bzero q)
          rw [bxor_zero_left] at hf; rw [hf, hd0]
        rw [hdu]; rfl
    have hrot2 : bget (unitBV q s) r = sandwichRoutingBit r P1' a2 (bxor ys a2) := by
      have heq_rot : sandwichRoutingBit r P1' a2 (bxor ys a2) = sandwichRoutingBit r P1 a2 (bxor ys a2) := by
        unfold sandwichRoutingBit; rw [hP1_all, hP1_all]
      rw [heq_rot]; exact hrot1
    rw [weylChart_hadamard_sandwich_all_q, weylChart_hadamard_sandwich_all_q] at h3
    simp only [← hrot1, ← hrot2, ite_true] at h3
    have hph : sandwichPhaseBit r a1 P1 a2 P2 (unitBV q s) (bxor ys a2) =
               sandwichPhaseBit r a1' P1' a2 P2 (unitBV q s) (bxor ys a2) :=
      pm1_inj (by omega)
    unfold sandwichPhaseBit at hph
    simp only [bdot_unitBV_left_all_q, bget_bxor_all_q, bxor_cancel_right, hP1_all] at hph
    revert hph
    cases bget a1 s <;> cases bget a1' s <;> cases bget a2 s <;>
      cases P2 (bxor ys a2) <;> cases bget ys r <;> cases P1' ys <;>
      intro hph <;> first | rfl | cases hph

/-! #### 3.2. Constructive pigeonhole & disjoint-support predetermined lower bound -/

private def findHit : (M : Nat) → (BV M → Bool) → Option (BV M)
  | 0,     p => if p () then some () else none
  | M + 1, p =>
      match findHit M (fun v => p (false, v)) with
      | some v => some (false, v)
      | none   =>
          match findHit M (fun v => p (true, v)) with
          | some v => some (true, v)
          | none   => none

private theorem findHit_spec : {M : Nat} → (p : BV M → Bool) →
    (∀ u0 : BV M, findHit M p = some u0 → p u0 = true) ∧
    (findHit M p = none → ∀ u : BV M, p u = false)
  | 0, p => by
      dsimp [findHit]
      cases hp : p ()
      · simp only [Bool.false_eq_true, ite_false]
        exact And.intro (fun _ h => nomatch h) (fun _ () => hp)
      · simp only [ite_true]
        exact And.intro (fun () _ => hp) (fun h _ => nomatch h)
  | M + 1, p => by
      obtain ⟨ih0_some, ih0_none⟩ := findHit_spec (fun v => p (false, v))
      obtain ⟨ih1_some, ih1_none⟩ := findHit_spec (fun v => p (true, v))
      dsimp [findHit]
      cases h0 : findHit M (fun v => p (false, v)) with
      | some v0 =>
          refine And.intro ?_ (fun h _ => nomatch h)
          intro u0 hu0
          injection hu0 with hu0'
          rw [← hu0']
          exact ih0_some v0 h0
      | none =>
          cases h1 : findHit M (fun v => p (true, v)) with
          | some v1 =>
              refine And.intro ?_ (fun h _ => nomatch h)
              intro u0 hu0
              injection hu0 with hu0'
              rw [← hu0']
              exact ih1_some v1 h1
          | none =>
              refine And.intro (fun _ h => nomatch h) ?_
              intro _ ⟨bu, u⟩
              cases bu
              · exact ih0_none h0 u
              · exact ih1_none h1 u

private theorem sumBV_const_one_mh : (M : Nat) → sumBV M (fun _ => (1 : Int)) = (2 : Int) ^ M
  | 0     => rfl
  | M + 1 => by simp only [sumBV, sumBV_const_one_mh M, Int.pow_succ]; omega

private theorem sumBV_mono_mh : {M : Nat} → {f g : BV M → Int} →
    (∀ x : BV M, f x ≤ g x) → sumBV M f ≤ sumBV M g
  | 0,     _, _, h => h ()
  | _ + 1, f, g, h => by
      simp only [sumBV]
      have h0 := sumBV_mono_mh (fun v => h (false, v))
      have h1 := sumBV_mono_mh (fun v => h (true,  v))
      omega

private theorem pow2_pos_mh : (n : Nat) → 0 < (2 : Int) ^ n
  | 0     => by decide
  | n + 1 => by have ih := pow2_pos_mh n; simp only [Int.pow_succ]; omega

private theorem pow2_strict_lt_mh {a b : Nat} (hab : a < b) :
    (2 : Int) ^ a < (2 : Int) ^ b := by
  induction b with
  | zero => omega
  | succ n ih =>
      by_cases hle : a < n
      · have h1 := ih hle
        have hp := pow2_pos_mh n
        simp only [Int.pow_succ]; omega
      · have heq : a = n := by omega
        subst heq
        have hp := pow2_pos_mh a
        simp only [Int.pow_succ]; omega

/-- Constructive finite Boolean pigeonhole theorem (zero Classical.choice):
    no function f : BV M -> BV k with k < M can be injective. -/
theorem bv_pigeonhole_lt_all_dim {M k : Nat} (hlt : k < M) (f : BV M → BV k) :
    ¬ (∀ u1 u2 : BV M, f u1 = f u2 → u1 = u2) := by
  intro hinj
  have hfiber : ∀ w : BV k, sumBV M (fun u => if f u = w then (1 : Int) else 0) ≤ 1 := by
    intro w
    let p : BV M → Bool := fun u => decide (f u = w)
    obtain ⟨hsome, hnone⟩ := findHit_spec p
    cases hf : findHit M p with
    | none =>
        have hz : ∀ u : BV M, (if f u = w then (1 : Int) else 0) = 0 := by
          intro u
          have hp0 := hnone hf u
          dsimp [p] at hp0
          by_cases hfw : f u = w
          · simp [hfw] at hp0
          · simp [hfw]
        rw [sumBV_congr hz, sumBV_const_zero]
        decide
    | some u0 =>
        have hp0 := hsome u0 hf
        dsimp [p] at hp0
        have hfu0 : f u0 = w := of_decide_eq_true hp0
        have hdelta : ∀ u : BV M,
            (if f u = w then (1 : Int) else 0) = (if u = u0 then 1 else 0) := by
          intro u
          by_cases hu : u = u0
          · subst hu; simp [hfu0]
          · have hne : f u ≠ w := fun heq => hu (hinj u u0 (heq.trans hfu0.symm))
            simp [hu, hne]
        rw [sumBV_congr hdelta, sumBV_delta_all_q u0 (fun _ => 1)]
        decide
  have htotal : (2 : Int) ^ M =
      sumBV k (fun w => sumBV M (fun u => if f u = w then (1 : Int) else 0)) := by
    rw [← sumBV_comm]
    have hu1 : ∀ u : BV M, sumBV k (fun w => if f u = w then (1 : Int) else 0) = 1 := by
      intro u
      have hc : ∀ w : BV k,
          (if f u = w then (1 : Int) else 0) = (if w = f u then 1 else 0) := by
        intro w
        by_cases hw : w = f u
        · subst hw; simp
        · have hw' : f u ≠ w := fun h => hw h.symm
          simp [hw, hw']
      rw [sumBV_congr hc, sumBV_delta_all_q (f u) (fun _ => 1)]
    rw [sumBV_congr hu1, sumBV_const_one_mh]
  have hbound : sumBV k (fun w => sumBV M (fun u => if f u = w then (1 : Int) else 0)) ≤
      (2 : Int) ^ k := by
    have hm := sumBV_mono_mh hfiber
    rw [sumBV_const_one_mh] at hm
    exact hm
  have hlt2 := pow2_strict_lt_mh hlt
  omega

private def encodeBoolQueries {QType : Type} (bit : QType → Bool) :
    (qs : List QType) → BV qs.length
  | []      => ()
  | q :: qs => (bit q, encodeBoolQueries bit qs)

private theorem encodeBoolQueries_eq_of_forall {QType : Type}
    (b1 b2 : QType → Bool) :
    (qs : List QType) →
    (∀ q, q ∈ qs → b1 q = b2 q) →
    encodeBoolQueries b1 qs = encodeBoolQueries b2 qs
  | [],      _ => rfl
  | q :: qs, h => by
      dsimp [encodeBoolQueries]
      rw [h q (List.Mem.head qs),
          encodeBoolQueries_eq_of_forall b1 b2 qs (fun q' hq' => h q' (List.Mem.tail q hq'))]

private theorem encodeBoolQueries_forall_of_eq {QType : Type}
    (b1 b2 : QType → Bool) :
    (qs : List QType) →
    encodeBoolQueries b1 qs = encodeBoolQueries b2 qs →
    ∀ q, q ∈ qs → b1 q = b2 q
  | [],      _,   _, hmem => nomatch hmem
  | q :: qs, heq, q', hmem => by
      dsimp [encodeBoolQueries] at heq
      have hhead : b1 q = b2 q := congrArg Prod.fst heq
      have htail : encodeBoolQueries b1 qs = encodeBoolQueries b2 qs := congrArg Prod.snd heq
      cases hmem with
      | head _ => exact hhead
      | tail _ hrest => exact encodeBoolQueries_forall_of_eq b1 b2 qs htail q' hrest

/-- Disjoint-Support Predetermined (Non-Adaptive) Query Lower Bound:
    if two subfamilies emb0 : BV M0 -> Param and emb1 : BV M1 -> Param have disjoint
    supports separated by inA0 : QType -> Bool (returning 0 off support and a binary
    sign +-amp on support), no fixed query list qs of length < M0 + M1 can injectively
    distinguish all parameters in Param. -/
theorem disjoint_support_nonadaptive_lower_bound {Param QType : Type} {M0 M1 : Nat}
    (obs : Param → QType → Int) (amp : Int)
    (inA0 : QType → Bool)
    (emb0 : BV M0 → Param) (hinj0 : ∀ u1 u2, emb0 u1 = emb0 u2 → u1 = u2)
    (emb1 : BV M1 → Param) (hinj1 : ∀ v1 v2, emb1 v1 = emb1 v2 → v1 = v2)
    (bit0 : BV M0 → QType → Bool)
    (bit1 : BV M1 → QType → Bool)
    (hobs0 : ∀ (u : BV M0) (q : QType),
      obs (emb0 u) q = (if inA0 q then amp * pm1 (bit0 u q) else 0))
    (hobs1 : ∀ (v : BV M1) (q : QType),
      obs (emb1 v) q = (if inA0 q then 0 else amp * pm1 (bit1 v q)))
    (qs : List QType)
    (hshort : qs.length < M0 + M1) :
    ¬ (∀ p1 p2 : Param, (∀ q, q ∈ qs → obs p1 q = obs p2 q) → p1 = p2) := by
  intro hall
  let qs0 := qs.filter (fun q => inA0 q)
  let qs1 := qs.filter (fun q => !(inA0 q))
  have hpart : ∀ l : List QType,
      (l.filter (fun q => inA0 q)).length + (l.filter (fun q => !(inA0 q))).length = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
        dsimp [List.filter]
        cases inA0 x <;> simp only [Bool.not_false, Bool.not_true, List.length] <;> omega
  have hlen := hpart qs
  change qs0.length + qs1.length = qs.length at hlen
  by_cases h0 : qs0.length < M0
  · apply bv_pigeonhole_lt_all_dim h0 (fun u => encodeBoolQueries (bit0 u) qs0)
    intro u1 u2 henc
    have hbit := encodeBoolQueries_forall_of_eq (bit0 u1) (bit0 u2) qs0 henc
    apply hinj0
    apply hall
    intro q hq
    rw [hobs0 u1 q, hobs0 u2 q]
    cases ha : inA0 q
    · rfl
    · simp only [ite_true]
      have hmem0 : q ∈ qs0 := List.mem_filter.mpr ⟨hq, ha⟩
      rw [hbit q hmem0]
  · have h1 : qs1.length < M1 := by omega
    apply bv_pigeonhole_lt_all_dim h1 (fun v => encodeBoolQueries (bit1 v) qs1)
    intro v1 v2 henc
    have hbit := encodeBoolQueries_forall_of_eq (bit1 v1) (bit1 v2) qs1 henc
    apply hinj1
    apply hall
    intro q hq
    rw [hobs1 v1 q, hobs1 v2 q]
    cases ha : inA0 q
    · simp only [Bool.false_eq_true, ite_false]
      have hmem1 : q ∈ qs1 := List.mem_filter.mpr ⟨hq, by simp [ha]⟩
      rw [hbit q hmem1]
    · rfl

/-! #### 3.3. All-dimension affine-product ternary adaptive query lower bound -/

/-- Adaptive ternary decision tree branching on zero, positive, or negative scalar responses. -/
inductive TernaryDecisionTree (QType Param : Type) where
  | leaf  : Param → TernaryDecisionTree QType Param
  | query : QType →
            TernaryDecisionTree QType Param →
            TernaryDecisionTree QType Param →
            TernaryDecisionTree QType Param →
            TernaryDecisionTree QType Param

/-- Worst-case query depth of a TernaryDecisionTree. -/
def ternaryDepth {QType Param : Type} : TernaryDecisionTree QType Param → Nat
  | .leaf _              => 0
  | .query _ tz tpos tneg =>
      1 + Nat.max (ternaryDepth tz) (Nat.max (ternaryDepth tpos) (ternaryDepth tneg))

/-- Execute a TernaryDecisionTree against a signed integer scalar oracle. -/
def evalTernaryTree {QType Param : Type} (obs : Param → QType → Int) :
    TernaryDecisionTree QType Param → Param → Param
  | .leaf guess,           _ => guess
  | .query q tz tpos tneg, p =>
      let v := obs p q
      if v = 0 then evalTernaryTree obs tz p
      else if 0 < v then evalTernaryTree obs tpos p
      else evalTernaryTree obs tneg p

/-- Constructive affine hyperplane section BV n -> BV (n + 1) solving <g, sub u'>_2 = val. -/
def hyperplaneSub : (n : Nat) → BV (n + 1) → Bool → BV n → BV (n + 1)
  | 0     => fun (bg, ()) val () => if bg then (val, ()) else (false, ())
  | m + 1 => fun (bg, gt) val u' =>
      if bg then (xor val (bdot gt u'), u')
      else (u'.1, hyperplaneSub m gt val u'.2)

private def pullbackConst : (n : Nat) → BV (n + 1) → Bool → BV (n + 1) → Bool
  | 0     => fun (bg, ()) val (bh, ()) => if bg then (bh && val) else false
  | m + 1 => fun (bg, gt) val (bh, ht) =>
      if bg then (bh && val) else pullbackConst m gt val ht

private def pullbackGrad : (n : Nat) → BV (n + 1) → BV (n + 1) → BV n
  | 0     => fun _ _ => ()
  | m + 1 => fun (bg, gt) (bh, ht) =>
      if bg then bxor (if bh then gt else bzero (m + 1)) ht
      else (bh, pullbackGrad m gt ht)

private theorem hyperplaneSub_spec : (n : Nat) → (g : BV (n + 1)) → (hg : g ≠ bzero (n + 1)) →
    (val : Bool) →
    (∀ u1 u2 : BV n, hyperplaneSub n g val u1 = hyperplaneSub n g val u2 → u1 = u2) ∧
    (∀ u' : BV n, bdot g (hyperplaneSub n g val u') = val) ∧
    (∀ (h : BV (n + 1)) (u' : BV n),
      bdot h (hyperplaneSub n g val u') =
        xor (pullbackConst n g val h) (bdot (pullbackGrad n g h) u'))
  | 0, (bg, ()), hg, val => by
      cases bg
      · exact absurd rfl hg
      · refine ⟨fun () () _ => rfl, ?_, ?_⟩
        · intro ()
          cases val <;> rfl
        · intro ⟨bh, ()⟩ ()
          cases bh <;> cases val <;> rfl
  | m + 1, (bg, gt), hg, val => by
      cases bg
      · have hgt : gt ≠ bzero (m + 1) := fun hz => hg (by rw [hz]; rfl)
        obtain ⟨ih_inj, ih_eq, ih_pb⟩ := hyperplaneSub_spec m gt hgt val
        refine ⟨?_, ?_, ?_⟩
        · intro ⟨b1, u1⟩ ⟨b2, u2⟩ heq
          dsimp only [hyperplaneSub] at heq
          have hb : b1 = b2 := congrArg Prod.fst heq
          have hu : u1 = u2 := ih_inj u1 u2 (congrArg Prod.snd heq)
          rw [hb, hu]
        · intro ⟨bu, u''⟩
          change xor (false && bu) (bdot gt (hyperplaneSub m gt val u'')) = val
          rw [ih_eq u'']
          cases val <;> rfl
        · intro ⟨bh, ht⟩ ⟨bu, u''⟩
          change xor (bh && bu) (bdot ht (hyperplaneSub m gt val u'')) =
            xor (pullbackConst m gt val ht) (xor (bh && bu) (bdot (pullbackGrad m gt ht) u''))
          rw [ih_pb ht u'']
          cases (bh && bu) <;> cases pullbackConst m gt val ht <;>
            cases bdot (pullbackGrad m gt ht) u'' <;> rfl
      · refine ⟨?_, ?_, ?_⟩
        · intro u1 u2 heq
          dsimp only [hyperplaneSub] at heq
          exact congrArg Prod.snd heq
        · intro u'
          change xor (true && xor val (bdot gt u')) (bdot gt u') = val
          cases val <;> cases bdot gt u' <;> rfl
        · intro ⟨bh, ht⟩ u'
          change xor (bh && xor val (bdot gt u')) (bdot ht u') =
            xor (bh && val) (bdot (bxor (if bh then gt else bzero (m + 1)) ht) u')
          rw [bdot_xor_left]
          cases bh
          · simp only [Bool.false_eq_true, ite_false, Bool.false_and, bdot_zero_left]
            cases bdot ht u' <;> rfl
          · simp only [ite_true, Bool.true_and]
            cases val <;> cases bdot gt u' <;> cases bdot ht u' <;> rfl

/-- Symbolic All-Dimension Affine-Product Ternary Adaptive Query Lower Bound:
    whenever an oracle's zero/nonzero support is governed by an affine functional on
    BV M_D and its nonzero sign is governed by an independent affine functional on
    BV M_theta (as in W = U_{a1, P1} H~^(r) U_2 with M_D = D_{t-1, q-1} and
    M_theta = q + D_{t, q-1}), no adaptive ternary decision tree of depth < M_D + M_theta
    can recover every parameter pair! -/
theorem affine_product_ternary_lower_bound_all_dim {QType Param : Type} :
    (tree : TernaryDecisionTree QType Param) →
    ∀ {MD MT : Nat}
      (obs : Param → QType → Int)
      (amp : Int) (_hamp : 0 < amp)
      (emb : BV MD → BV MT → Param)
      (_hinj : ∀ u1 v1 u2 v2, emb u1 v1 = emb u2 v2 → u1 = u2 ∧ v1 = v2)
      (cD : QType → Bool) (gD : QType → BV MD)
      (cT : QType → Bool) (gT : QType → BV MT)
      (_hobs : ∀ (u : BV MD) (v : BV MT) (q : QType),
        obs (emb u v) q =
          (if xor (cD q) (bdot (gD q) u)
           then 0
           else amp * pm1 (xor (cT q) (bdot (gT q) v))))
      (_hshort : ternaryDepth tree < MD + MT),
      ¬ (∀ (u : BV MD) (v : BV MT), evalTernaryTree obs tree (emb u v) = emb u v)
  | .leaf guess, MD, MT, obs, _, _, emb, hinj, _, _, _, _, _, hshort => by
      intro hall
      dsimp [ternaryDepth] at hshort
      cases MD with
      | zero =>
          cases MT with
          | zero => omega
          | succ m =>
              have h0 := hall () (false, bzero m)
              have h1 := hall () (true,  bzero m)
              dsimp [evalTernaryTree] at h0 h1
              have heq := hinj () (false, bzero m) () (true, bzero m) (h0.symm.trans h1)
              exact Bool.noConfusion (congrArg Prod.fst heq.2)
      | succ m =>
          have h0 := hall (false, bzero m) (bzero MT)
          have h1 := hall (true,  bzero m) (bzero MT)
          dsimp [evalTernaryTree] at h0 h1
          have heq := hinj (false, bzero m) (bzero MT) (true, bzero m) (bzero MT) (h0.symm.trans h1)
          exact Bool.noConfusion (congrArg Prod.fst heq.1)
  | .query q tz tpos tneg, MD, MT, obs, amp, hamp, emb, hinj, cD, gD, cT, gT, hobs, hshort => by
      intro hall
      dsimp [ternaryDepth] at hshort
      have hdz : ternaryDepth tz ≤ Nat.max (ternaryDepth tz) (Nat.max (ternaryDepth tpos) (ternaryDepth tneg)) :=
        Nat.le_max_left _ _
      have hdpos : ternaryDepth tpos ≤ Nat.max (ternaryDepth tz) (Nat.max (ternaryDepth tpos) (ternaryDepth tneg)) :=
        Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      have hdneg : ternaryDepth tneg ≤ Nat.max (ternaryDepth tz) (Nat.max (ternaryDepth tpos) (ternaryDepth tneg)) :=
        Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
      by_cases hgD : gD q = bzero MD
      · -- Support bit is already constant on BV MD!
        cases hcD : cD q
        · -- Every candidate is on-support (obs != 0); inspect gT q
          by_cases hgT : gT q = bzero MT
          · cases hcT : cT q
            · -- Constant +amp across all (u, v)
              apply affine_product_ternary_lower_bound_all_dim tpos obs amp hamp emb hinj
                      cD gD cT gT hobs (by omega)
              intro u v
              have hstep := hall u v
              dsimp [evalTernaryTree] at hstep
              rw [hobs u v q, hgD, bdot_zero_left, hcD, hgT, bdot_zero_left, hcT] at hstep
              dsimp [pm1] at hstep
              have hnz : amp * 1 ≠ 0 := by omega
              have hgt : 0 < amp * 1 := by omega
              simp only [hnz, hgt, ite_true, ite_false] at hstep
              exact hstep
            · -- Constant -amp across all (u, v)
              apply affine_product_ternary_lower_bound_all_dim tneg obs amp hamp emb hinj
                      cD gD cT gT hobs (by omega)
              intro u v
              have hstep := hall u v
              dsimp [evalTernaryTree] at hstep
              rw [hobs u v q, hgD, bdot_zero_left, hcD, hgT, bdot_zero_left, hcT] at hstep
              dsimp [pm1] at hstep
              have hnz : amp * (-1) ≠ 0 := by omega
              have hng : ¬ (0 < amp * (-1)) := by omega
              simp only [hnz, hng, ite_false] at hstep
              exact hstep
          · -- gT q != bzero MT, so MT = m' + 1; restrict v to the +amp affine hyperplane!
            cases MT with
            | zero => exact absurd rfl hgT
            | succ m' =>
                let val := cT q  -- so xor (cT q) val = false => pm1 false = +1 => +amp
                obtain ⟨sub_inj, sub_eq, sub_pb⟩ := hyperplaneSub_spec m' (gT q) hgT val
                let emb' : BV MD → BV m' → Param := fun u v' => emb u (hyperplaneSub m' (gT q) val v')
                have hinj' : ∀ u1 v1 u2 v2, emb' u1 v1 = emb' u2 v2 → u1 = u2 ∧ v1 = v2 := by
                  intro u1 v1 u2 v2 heq
                  obtain ⟨hu, hv⟩ := hinj u1 _ u2 _ heq
                  exact ⟨hu, sub_inj v1 v2 hv⟩
                let cT' : QType → Bool := fun q' => xor (cT q') (pullbackConst m' (gT q) val (gT q'))
                let gT' : QType → BV m' := fun q' => pullbackGrad m' (gT q) (gT q')
                have hobs' : ∀ (u : BV MD) (v' : BV m') (q' : QType),
                    obs (emb' u v') q' =
                      (if xor (cD q') (bdot (gD q') u)
                       then 0
                       else amp * pm1 (xor (cT' q') (bdot (gT' q') v'))) := by
                  intro u v' q'
                  dsimp [emb', cT', gT']
                  rw [hobs u _ q', sub_pb (gT q') v']
                  have hassoc :
                      xor (cT q') (xor (pullbackConst m' (gT q) val (gT q'))
                                       (bdot (pullbackGrad m' (gT q) (gT q')) v')) =
                      xor (xor (cT q') (pullbackConst m' (gT q) val (gT q')))
                          (bdot (pullbackGrad m' (gT q) (gT q')) v') := by
                    cases cT q' <;> cases pullbackConst m' (gT q) val (gT q') <;>
                      cases bdot (pullbackGrad m' (gT q) (gT q')) v' <;> rfl
                  rw [hassoc]
                apply affine_product_ternary_lower_bound_all_dim tpos obs amp hamp emb' hinj'
                        cD gD cT' gT' hobs' (by omega)
                intro u v'
                have hstep := hall u (hyperplaneSub m' (gT q) val v')
                dsimp [evalTernaryTree] at hstep
                rw [hobs u _ q, hgD, bdot_zero_left, hcD, sub_eq v'] at hstep
                have hself : xor (cT q) val = false := by dsimp [val]; cases cT q <;> rfl
                rw [hself] at hstep
                dsimp [pm1] at hstep
                have hnz : amp * 1 ≠ 0 := by omega
                have hgt : 0 < amp * 1 := by omega
                simp only [hnz, hgt, ite_true, ite_false] at hstep
                exact hstep
        · -- Every candidate is forced off-support (obs = 0)!
          apply affine_product_ternary_lower_bound_all_dim tz obs amp hamp emb hinj
                  cD gD cT gT hobs (by omega)
          intro u v
          have hstep := hall u v
          dsimp [evalTernaryTree] at hstep
          rw [hobs u v q, hgD, bdot_zero_left, hcD] at hstep
          have htrue0 : xor true false = true := rfl
          rw [htrue0] at hstep
          simp only [ite_true] at hstep
          exact hstep
      · -- Support bit is nonconstant on BV MD (MD = m' + 1): adversary answers 0!
        cases MD with
        | zero => exact absurd rfl hgD
        | succ m' =>
            let val := !(cD q)  -- so xor (cD q) val = true => obs = 0!
            obtain ⟨sub_inj, sub_eq, sub_pb⟩ := hyperplaneSub_spec m' (gD q) hgD val
            let emb' : BV m' → BV MT → Param := fun u' v => emb (hyperplaneSub m' (gD q) val u') v
            have hinj' : ∀ u1 v1 u2 v2, emb' u1 v1 = emb' u2 v2 → u1 = u2 ∧ v1 = v2 := by
              intro u1 v1 u2 v2 heq
              obtain ⟨hu, hv⟩ := hinj _ v1 _ v2 heq
              exact ⟨sub_inj u1 u2 hu, hv⟩
            let cD' : QType → Bool := fun q' => xor (cD q') (pullbackConst m' (gD q) val (gD q'))
            let gD' : QType → BV m' := fun q' => pullbackGrad m' (gD q) (gD q')
            have hobs' : ∀ (u' : BV m') (v : BV MT) (q' : QType),
                obs (emb' u' v) q' =
                  (if xor (cD' q') (bdot (gD' q') u')
                   then 0
                   else amp * pm1 (xor (cT q') (bdot (gT q') v))) := by
              intro u' v q'
              dsimp [emb', cD', gD']
              rw [hobs _ v q', sub_pb (gD q') u']
              have hassoc :
                  xor (cD q') (xor (pullbackConst m' (gD q) val (gD q'))
                                   (bdot (pullbackGrad m' (gD q) (gD q')) u')) =
                  xor (xor (cD q') (pullbackConst m' (gD q) val (gD q')))
                      (bdot (pullbackGrad m' (gD q) (gD q')) u') := by
                cases cD q' <;> cases pullbackConst m' (gD q) val (gD q') <;>
                  cases bdot (pullbackGrad m' (gD q) (gD q')) u' <;> rfl
              rw [hassoc]
            apply affine_product_ternary_lower_bound_all_dim tz obs amp hamp emb' hinj'
                    cD' gD' cT gT hobs' (by omega)
            intro u' v
            have hstep := hall (hyperplaneSub m' (gD q) val u') v
            dsimp [evalTernaryTree] at hstep
            rw [hobs _ v q, sub_eq u'] at hstep
            have htrue : xor (cD q) val = true := by dsimp [val]; cases cD q <;> rfl
            rw [htrue] at hstep
            simp only [ite_true] at hstep
            exact hstep

/-! ### 4. Multi-Hadamard hidden-spike lower bound & nonlocal multi-seam gauge -/

/-- Constructive duplicate-free predicate on a finite candidate list. -/
def nodupList {α : Type} : List α → Prop
  | []      => True
  | x :: xs => (∀ y, y ∈ xs → y ≠ x) ∧ nodupList xs

private def filterNe {α : Type} [DecidableEq α] (target : α) : List α → List α
  | []      => []
  | x :: xs => if x = target then filterNe target xs else x :: filterNe target xs

private theorem filterNe_spec {α : Type} [DecidableEq α] (target : α) :
    (xs : List α) → nodupList xs →
    nodupList (filterNe target xs) ∧
    (∀ s, s ∈ filterNe target xs → s ∈ xs ∧ s ≠ target) ∧
    xs.length ≤ (filterNe target xs).length + 1
  | [], _ => And.intro True.intro (And.intro (fun _ h => nomatch h) (by dsimp [filterNe, List.length]; omega))
  | x :: xs, ⟨hne, hnod⟩ => by
      obtain ⟨ih_nod, ih_mem, ih_len⟩ := filterNe_spec target xs hnod
      dsimp [filterNe]
      by_cases hx : x = target
      · subst hx
        simp only [ite_true]
        have hid : filterNe x xs = xs := by
          clear ih_nod ih_mem ih_len hnod
          induction xs with
          | nil => rfl
          | cons y ys ihy =>
              have hy : y ≠ x := hne y (List.Mem.head ys)
              dsimp [filterNe]
              simp only [hy, ite_false]
              rw [ihy (fun z hz => hne z (List.Mem.tail y hz))]
        rw [hid]
        refine ⟨hnod, ?_, by simp⟩
        intro s hs
        exact ⟨List.Mem.tail x hs, hne s hs⟩
      · simp only [hx, ite_false]
        refine ⟨⟨?_, ih_nod⟩, ?_, ?_⟩
        · intro y hy
          exact hne y (ih_mem y hy).1
        · intro s hs
          cases hs with
          | head _ => exact ⟨List.Mem.head xs, hx⟩
          | tail _ hrest =>
              obtain ⟨hm, hnt⟩ := ih_mem s hrest
              exact ⟨List.Mem.tail x hm, hnt⟩
        · dsimp [List.length]; omega

/-- Symbolic Hidden-Spike Adaptive Ternary Query Lower Bound:
    given K >= 1 distinct hidden support offsets in `spikes` and an MT-bit affine
    sign space BV MT on each spike (where each query tests a single candidate spike
    `tested q` and returns 0 on all other spikes), no adaptive ternary decision tree
    of depth < (K - 1) + MT can identify all parameters in spikes x BV MT.
    Specializing to K = 2^mu and MT = 2q - mu + 1 yields 2^mu + 2q - mu (and 2^q + q
    at mu = q). -/
theorem hidden_spike_ternary_lower_bound_all_dim {Spike QType Param : Type}
    [DecidableEq Spike] :
    (tree : TernaryDecisionTree QType Param) →
    ∀ {MT : Nat}
      (spikes : List Spike) (_hnod : nodupList spikes) (_hne : 1 ≤ spikes.length)
      (obs : Param → QType → Int)
      (amp : Int) (_hamp : 0 < amp)
      (emb : Spike → BV MT → Param)
      (_hinj : ∀ s1 v1 s2 v2, emb s1 v1 = emb s2 v2 → s1 = s2 ∧ v1 = v2)
      (tested : QType → Spike)
      (cT : Spike → QType → Bool) (gT : Spike → QType → BV MT)
      (_hobs : ∀ (s : Spike) (v : BV MT) (q : QType),
        s ∈ spikes →
        obs (emb s v) q =
          (if s = tested q
           then amp * pm1 (xor (cT s q) (bdot (gT s q) v))
           else 0))
      (_hshort : ternaryDepth tree < (spikes.length - 1) + MT),
      ¬ (∀ s : Spike, s ∈ spikes → ∀ v : BV MT, evalTernaryTree obs tree (emb s v) = emb s v)
  | tree, MT, [], _, hne, _, _, _, _, _, _, _, _, _, _ => by
      dsimp [List.length] at hne; omega
  | tree, MT, [s0], _, _, obs, amp, hamp, emb, hinj, tested, cT, gT, hobs, hshort => by
      intro hall
      dsimp [List.length] at hshort
      -- Only one spike s0 remains: reduce directly to affine_product_ternary_lower_bound_all_dim with MD = 0!
      let emb0 : BV 0 → BV MT → Param := fun _ v => emb s0 v
      have hinj0 : ∀ u1 v1 u2 v2, emb0 u1 v1 = emb0 u2 v2 → u1 = u2 ∧ v1 = v2 := by
        intro ⟨⟩ v1 ⟨⟩ v2 heq
        exact ⟨rfl, (hinj s0 v1 s0 v2 heq).2⟩
      let cD0 : QType → Bool := fun q => !(decide (s0 = tested q))
      let gD0 : QType → BV 0 := fun _ => ()
      have hobs0 : ∀ (u : BV 0) (v : BV MT) (q : QType),
          obs (emb0 u v) q =
            (if xor (cD0 q) (bdot (gD0 q) u)
             then 0
             else amp * pm1 (xor (cT s0 q) (bdot (gT s0 q) v))) := by
        intro ⟨⟩ v q
        dsimp [emb0, cD0, gD0, bdot]
        rw [hobs s0 v q (List.Mem.head [])]
        by_cases hs : s0 = tested q
        · simp [hs]
        · simp [hs]
      apply affine_product_ternary_lower_bound_all_dim tree obs amp hamp emb0 hinj0
              cD0 gD0 (cT s0) (gT s0) hobs0 (by omega)
      intro ⟨⟩ v
      exact hall s0 (List.Mem.head []) v
  | .leaf guess, MT, s0 :: s1 :: rest, hnod, _, obs, _, _, emb, hinj, _, _, _, _, _ => by
      intro hall
      have h0 := hall s0 (List.Mem.head (s1 :: rest)) (bzero MT)
      have h1 := hall s1 (List.Mem.tail s0 (List.Mem.head rest)) (bzero MT)
      dsimp [evalTernaryTree] at h0 h1
      have heq := hinj s0 (bzero MT) s1 (bzero MT) (h0.symm.trans h1)
      exact hnod.1 s1 (List.Mem.head rest) heq.1.symm
  | .query q tz tpos tneg, MT, s0 :: s1 :: rest, hnod, _, obs, amp, hamp,
      emb, hinj, tested, cT, gT, hobs, hshort => by
      intro hall
      let spikes := s0 :: s1 :: rest
      dsimp [ternaryDepth] at hshort
      have hlen_eq : spikes.length = rest.length + 2 := rfl
      have hshort' : 1 + Nat.max (ternaryDepth tz) (Nat.max (ternaryDepth tpos) (ternaryDepth tneg)) <
          (spikes.length - 1) + MT := hshort
      obtain ⟨rem_nod, rem_mem, rem_len⟩ := filterNe_spec (tested q) spikes hnod
      have hrem_pos : 1 ≤ (filterNe (tested q) spikes).length := by omega
      have hdz : ternaryDepth tz ≤ Nat.max (ternaryDepth tz) (Nat.max (ternaryDepth tpos) (ternaryDepth tneg)) :=
        Nat.le_max_left _ _
      apply hidden_spike_ternary_lower_bound_all_dim tz (filterNe (tested q) spikes)
              rem_nod hrem_pos obs amp hamp emb hinj tested cT gT
              (fun s v q' hs => hobs s v q' (rem_mem s hs).1)
              (by omega)
      intro s hs v
      obtain ⟨hs_in, hs_ne⟩ := rem_mem s hs
      have hstep := hall s hs_in v
      dsimp [evalTernaryTree] at hstep
      rw [hobs s v q hs_in] at hstep
      simp only [hs_ne, ite_false] at hstep
      exact hstep

/-- Symbolic Indexed Multi-Fiber Disjoint-Support Predetermined Lower Bound:
    given K duplicate-free support fibers (`fibers`) partitioned by `whichFiber : QType -> Fiber`,
    where each fiber carries an injective M-bit binary-valued subfamily `BV M -> Param`
    (returning +-amp on its own fiber and 0 on all other fibers), no fixed query list `qs`
    of length < fibers.length * M can injectively distinguish all parameters in `Param`.
    Specializing to K = 2^mu fibers `u_S + x_S = gamma` and M = q + D_{t, q-mu} proves
    Q_nonadapt*(q, mu, t) >= 2^mu (q + D_{t, q-mu}) for all q >= 1, 0 <= mu <= q, t >= 1. -/
theorem indexed_disjoint_support_nonadaptive_lower_bound_all_dim
    {Fiber Param QType : Type} [DecidableEq Fiber] {M : Nat}
    (fibers : List Fiber) (hnod : nodupList fibers)
    (obs : Param → QType → Int) (amp : Int)
    (whichFiber : QType → Fiber)
    (emb : Fiber → BV M → Param)
    (hinj : ∀ f, f ∈ fibers → ∀ u1 u2 : BV M, emb f u1 = emb f u2 → u1 = u2)
    (bit : Fiber → BV M → QType → Bool)
    (hobs : ∀ f, f ∈ fibers → ∀ (u : BV M) (q : QType),
      obs (emb f u) q = (if whichFiber q = f then amp * pm1 (bit f u q) else 0))
    (qs : List QType)
    (hshort : qs.length < fibers.length * M) :
    ¬ (∀ p1 p2 : Param, (∀ q, q ∈ qs → obs p1 q = obs p2 q) → p1 = p2) := by
  intro hall
  have haux : ∀ (fs : List Fiber), nodupList fs →
      (∀ f, f ∈ fs → f ∈ fibers) →
      ∀ (l : List QType), l.length < fs.length * M →
      ¬ (∀ f, f ∈ fs → ∀ u1 u2 : BV M,
          (∀ q, q ∈ l → obs (emb f u1) q = obs (emb f u2) q) → u1 = u2) := by
    intro fs
    induction fs with
    | nil =>
        intro _ _ l hl _
        dsimp [List.length] at hl
        rw [Nat.zero_mul] at hl
        omega
    | cons f rest ih =>
        intro ⟨hne_f, hnod_rest⟩ hsub l hl hdist
        let lf := l.filter (fun q => decide (whichFiber q = f))
        let lr := l.filter (fun q => !(decide (whichFiber q = f)))
        have hpart : ∀ xs : List QType,
            (xs.filter (fun q => decide (whichFiber q = f))).length +
            (xs.filter (fun q => !(decide (whichFiber q = f)))).length = xs.length := by
          intro xs
          induction xs with
          | nil => rfl
          | cons x xs' ihx =>
              dsimp [List.filter]
              cases decide (whichFiber x = f) <;>
                simp only [Bool.not_false, Bool.not_true, List.length] <;> omega
        have hlen : lf.length + lr.length = l.length := hpart l
        have hmul : (f :: rest).length * M = M + rest.length * M := by
          dsimp [List.length]; rw [Nat.succ_mul, Nat.add_comm]
        have hf_in : f ∈ fibers := hsub f (List.Mem.head rest)
        by_cases hf_lt : lf.length < M
        · apply bv_pigeonhole_lt_all_dim hf_lt (fun u => encodeBoolQueries (bit f u) lf)
          intro u1 u2 henc
          have hbit := encodeBoolQueries_forall_of_eq (bit f u1) (bit f u2) lf henc
          apply hdist f (List.Mem.head rest) u1 u2
          intro q hq
          rw [hobs f hf_in u1 q, hobs f hf_in u2 q]
          by_cases hwf : whichFiber q = f
          · simp only [hwf, ite_true]
            have hmem : q ∈ lf := List.mem_filter.mpr ⟨hq, decide_eq_true hwf⟩
            rw [hbit q hmem]
          · simp only [hwf, ite_false]
        · have hr_lt : lr.length < rest.length * M := by omega
          apply ih hnod_rest (fun f' hf' => hsub f' (List.Mem.tail f hf')) lr hr_lt
          intro f' hf' u1 u2 heq_lr
          have hf'_in : f' ∈ fibers := hsub f' (List.Mem.tail f hf')
          have hf'_ne : f' ≠ f := hne_f f' hf'
          apply hdist f' (List.Mem.tail f hf') u1 u2
          intro q hq
          by_cases hwf : whichFiber q = f
          · have hwf' : whichFiber q ≠ f' := fun h => hf'_ne (h.symm.trans hwf)
            rw [hobs f' hf'_in u1 q, hobs f' hf'_in u2 q]
            simp only [hwf', ite_false]
          · have hmem : q ∈ lr := List.mem_filter.mpr ⟨hq, by simp [hwf]⟩
            exact heq_lr q hmem
  apply haux fibers hnod (fun _ h => h) qs hshort
  intro f hf u1 u2 heq
  exact hinj f hf u1 u2 (hall (emb f u1) (emb f u2) heq)

/-! #### 4.2. All-dimension multi-slice Reed-Muller hidden-spike adaptive lower bound -/

/-- Matrix of mu rows of length-D bit vectors, parameterizing Gamma in (RM(t-1, q-mu))^mu. -/
@[reducible] def MatBV : Nat → Nat → Type
  | 0,     _ => Unit
  | m + 1, D => BV D × MatBV m D

private def instDecEqMatBVAux : (mu D : Nat) → DecidableEq (MatBV mu D)
  | 0,     _ => inferInstanceAs (DecidableEq Unit)
  | m + 1, D => @instDecidableEqProd (BV D) (MatBV m D) (instDecEqBVAux D) (instDecEqMatBVAux m D)

instance instDecEqMatBV {mu D : Nat} : DecidableEq (MatBV mu D) := instDecEqMatBVAux mu D

/-- Zero matrix in MatBV mu D. -/
def zeroMat : (mu D : Nat) → MatBV mu D
  | 0,     _ => ()
  | m + 1, D => (bzero D, zeroMat m D)

/-- Entrywise XOR on MatBV mu D. -/
def bxorMat : {mu D : Nat} → MatBV mu D → MatBV mu D → MatBV mu D
  | 0,     _, (),        ()          => ()
  | _ + 1, _, (r1, m1),  (r2, m2)    => (bxor r1 r2, bxorMat m1 m2)

/-- Evaluate Gamma(z) in BV mu from coefficient matrix G in MatBV mu D and basis vector phi(z). -/
def evalMatBV {Slice : Type} : {mu D : Nat} → (Slice → BV D) → MatBV mu D → Slice → BV mu
  | 0,     _, _,   (),        _ => ()
  | _ + 1, _, phi, (r, rest), z => (bdot (phi z) r, evalMatBV phi rest z)

/-- Rank-one outer product v (x) u in MatBV mu D for v in BV mu and u in BV D. -/
def tensorSpikeBV : {mu D : Nat} → BV mu → BV D → MatBV mu D
  | 0,     _, (),      _ => ()
  | _ + 1, D, (b, bs), u => (if b then u else bzero D, tensorSpikeBV bs u)

private theorem bxorMat_tensor_ne_self : {mu D : Nat} → (G : MatBV mu D) →
    (v : BV mu) → (hv : v ≠ bzero mu) → (u : BV D) → (hu : u ≠ bzero D) →
    bxorMat G (tensorSpikeBV v u) ≠ G
  | 0,     _, (),        (),       hv, _, _  => absurd rfl hv
  | m + 1, D, (r, rest), (bv, vs), hv, u, hu => by
      cases bv
      · have hvs : vs ≠ bzero m := fun h => hv (by rw [h]; rfl)
        intro heq
        exact bxorMat_tensor_ne_self rest vs hvs u hu (congrArg Prod.snd heq)
      · intro heq
        have h1 : bxor r u = r := congrArg Prod.fst heq
        have h2 : bxor r (bxor r u) = bxor r r := congrArg (bxor r) h1
        rw [bxor_cancel_left, bxor_self] at h2
        exact hu h2

private theorem evalMatBV_bxor_tensor {Slice : Type} : {mu D : Nat} →
    (phi : Slice → BV D) → (G : MatBV mu D) → (v : BV mu) → (u : BV D) → (z : Slice) →
    evalMatBV phi (bxorMat G (tensorSpikeBV v u)) z =
      bxor (evalMatBV phi G z) (if bdot (phi z) u then v else bzero mu)
  | 0,     _, _,   (),        (),       _, _ => rfl
  | m + 1, D, phi, (r, rest), (bv, vs), u, z => by
      dsimp [evalMatBV, bxorMat, tensorSpikeBV]
      rw [bdot_xor_right, evalMatBV_bxor_tensor phi rest vs u z]
      cases hb : bdot (phi z) u
      · simp only [Bool.false_eq_true, ite_false]
        apply Prod.ext
        · dsimp [bxor, bzero]
          cases bv
          · simp only [Bool.false_eq_true, ite_false, bdot_zero_right]
          · simp only [ite_true, hb]
        · rfl
      · simp only [ite_true]
        apply Prod.ext
        · dsimp [bxor]
          cases bv
          · simp only [Bool.false_eq_true, ite_false, bdot_zero_right]
          · simp only [ite_true, hb]
        · rfl

private def findHitMat : (mu D : Nat) → (MatBV mu D → Bool) → Option (MatBV mu D)
  | 0,     _, p => if p () then some () else none
  | m + 1, D, p =>
      let rowPred : BV D → Bool := fun r =>
        match findHitMat m D (fun rest => p (r, rest)) with
        | some _ => true
        | none   => false
      match findHit D rowPred with
      | none   => none
      | some r =>
          match findHitMat m D (fun rest => p (r, rest)) with
          | some rest => some (r, rest)
          | none      => none

private theorem findHitMat_spec : {mu D : Nat} → (p : MatBV mu D → Bool) →
    (∀ G0 : MatBV mu D, findHitMat mu D p = some G0 → p G0 = true) ∧
    (findHitMat mu D p = none → ∀ G : MatBV mu D, p G = false)
  | 0, _, p => by
      dsimp [findHitMat]
      cases hp : p ()
      · simp only [Bool.false_eq_true, ite_false]
        exact And.intro (fun _ h => nomatch h) (fun _ () => hp)
      · simp only [ite_true]
        exact And.intro (fun () _ => hp) (fun h _ => nomatch h)
  | m + 1, D, p => by
      let rowPred : BV D → Bool := fun r =>
        match findHitMat m D (fun rest => p (r, rest)) with
        | some _ => true
        | none   => false
      obtain ⟨hrow_some, hrow_none⟩ := findHit_spec rowPred
      dsimp [findHitMat]
      cases hr : findHit D rowPred with
      | none =>
          dsimp only
          refine And.intro (fun _ h => nomatch h) ?_
          intro _ ⟨r, rest⟩
          have hrp := hrow_none hr r
          dsimp [rowPred] at hrp
          obtain ⟨_, ih_none⟩ := findHitMat_spec (fun rest' => p (r, rest'))
          cases hm : findHitMat m D (fun rest' => p (r, rest')) with
          | none => exact ih_none hm rest
          | some _ => rw [hm] at hrp; cases hrp
      | some r0 =>
          dsimp only
          have hrp := hrow_some r0 hr
          dsimp [rowPred] at hrp
          obtain ⟨ih_some, _⟩ := findHitMat_spec (fun rest' => p (r0, rest'))
          cases hm : findHitMat m D (fun rest' => p (r0, rest')) with
          | none => rw [hm] at hrp; cases hrp
          | some rest0 =>
              dsimp only
              refine And.intro ?_ (fun h _ => nomatch h)
              intro G0 hG0
              injection hG0 with hG0'
              rw [← hG0']
              exact ih_some rest0 hm

private theorem pow2_ge_one_nat : (m : Nat) → 1 ≤ 2 ^ m
  | 0     => by decide
  | m + 1 => by have ih := pow2_ge_one_nat m; rw [Nat.pow_succ]; omega

private theorem exists_light_nonzero_spike {Slice : Type} :
    {mu : Nat} → (D : Nat) → (diffs : List (Slice × BV mu)) →
    (∀ zw, zw ∈ diffs → zw.2 ≠ bzero mu) →
    diffs.length < (2 ^ mu - 1) * D →
    (∀ v : BV mu, v ≠ bzero mu →
      (diffs.filter (fun zw => decide (zw.2 = v))).length < D → False) →
    False
  | 0, D, diffs, _, hlen, _ => by
      have h0 : 2 ^ 0 - 1 = 0 := rfl
      rw [h0, Nat.zero_mul] at hlen
      omega
  | m + 1, D, diffs, hnz, hlen, hcont => by
      let l10 := diffs.filter (fun zw => decide (zw.2 = (true, bzero m)))
      let f0  := diffs.filter (fun zw => !(zw.2.1))
      let f1  := diffs.filter (fun zw => zw.2.1 && !(decide (zw.2.2 = bzero m)))
      let l0  : List (Slice × BV m) := f0.map (fun zw => (zw.1, zw.2.2))
      let l1  : List (Slice × BV m) := f1.map (fun zw => (zw.1, zw.2.2))
      have hpart : ∀ xs : List (Slice × BV (m + 1)),
          (∀ zw, zw ∈ xs → zw.2 ≠ bzero (m + 1)) →
          (xs.filter (fun zw => decide (zw.2 = (true, bzero m)))).length +
          (xs.filter (fun zw => !(zw.2.1))).length +
          (xs.filter (fun zw => zw.2.1 && !(decide (zw.2.2 = bzero m)))).length = xs.length := by
        intro xs
        induction xs with
        | nil => intros; rfl
        | cons x xs' ih =>
            intro hxs
            have hx_nz : x.2 ≠ (false, bzero m) := hxs x (List.Mem.head xs')
            have ih' := ih (fun zw h => hxs zw (List.Mem.tail x h))
            rcases x with ⟨z, ⟨b, w⟩⟩
            dsimp [List.filter]
            cases b
            · have hdec1 : decide ((false, w) = (true, bzero m)) = false :=
                decide_eq_false (fun h => Bool.noConfusion (congrArg Prod.fst h))
              simp only [hdec1, Bool.not_false, Bool.false_and, List.length]
              omega
            · by_cases hw : w = bzero m
              · subst hw
                simp only [decide_true, Bool.not_true, Bool.and_false, List.length]
                omega
              · have hdec1 : decide ((true, w) = (true, bzero m)) = false :=
                  decide_eq_false (fun h => hw (congrArg Prod.snd h))
                have hdec2 : decide (w = bzero m) = false := decide_eq_false hw
                simp only [hdec1, hdec2, Bool.not_true, Bool.not_false, Bool.and_true, List.length]
                omega
      have htot : l10.length + l0.length + l1.length = diffs.length := by
        dsimp [l0, l1]
        rw [List.length_map, List.length_map]
        exact hpart diffs hnz
      have hp : 1 ≤ 2 ^ m := pow2_ge_one_nat m
      have hpow_split : 2 ^ (m + 1) - 1 = 1 + (2 ^ m - 1) + (2 ^ m - 1) := by
        rw [Nat.pow_succ]; omega
      rw [hpow_split, Nat.add_mul, Nat.add_mul, Nat.one_mul] at hlen
      have hcnt0 : ∀ (v' : BV m) (xs : List (Slice × BV (m + 1))),
          (((xs.filter (fun zw => !(zw.2.1))).map (fun zw => (zw.1, zw.2.2))).filter
            (fun zw => decide (zw.2 = v'))).length =
          (xs.filter (fun zw => decide (zw.2 = (false, v')))).length := by
        intro v' xs
        induction xs with
        | nil => rfl
        | cons x xs' ih =>
            rcases x with ⟨z, ⟨b, w⟩⟩
            cases b
            · simp only [Bool.not_false, List.filter, List.map]
              have hd_eq : decide (w = v') = decide ((false, w) = (false, v')) := by
                by_cases h : w = v'
                · subst h; simp
                · have h2 : ((false, w) : BV (m + 1)) ≠ (false, v') := fun he => h (congrArg Prod.snd he)
                  simp [h, h2]
              rw [hd_eq]
              cases decide ((false, w) = (false, v')) <;> simp [ih]
            · simp only [Bool.not_true, List.filter]
              have hne : ((true, w) : BV (m + 1)) ≠ (false, v') :=
                fun he => Bool.noConfusion (congrArg Prod.fst he)
              simp [hne, ih]
      have hcnt1 : ∀ (v' : BV m), v' ≠ bzero m → ∀ (xs : List (Slice × BV (m + 1))),
          (((xs.filter (fun zw => zw.2.1 && !(decide (zw.2.2 = bzero m)))).map
            (fun zw => (zw.1, zw.2.2))).filter (fun zw => decide (zw.2 = v'))).length =
          (xs.filter (fun zw => decide (zw.2 = (true, v')))).length := by
        intro v' hv' xs
        induction xs with
        | nil => rfl
        | cons x xs' ih =>
            rcases x with ⟨z, ⟨b, w⟩⟩
            cases b
            · simp only [Bool.false_and, List.filter]
              have hne : ((false, w) : BV (m + 1)) ≠ (true, v') :=
                fun he => Bool.noConfusion (congrArg Prod.fst he)
              simp [hne, ih]
            · by_cases hw0 : w = bzero m
              · subst hw0
                simp only [decide_true, Bool.not_true, Bool.and_false, List.filter]
                have hne : ((true, bzero m) : BV (m + 1)) ≠ (true, v') :=
                  fun he => hv' (congrArg Prod.snd he).symm
                simp [hne, ih]
              · have hd0 : decide (w = bzero m) = false := decide_eq_false hw0
                simp only [hd0, Bool.not_false, Bool.true_and, List.filter, List.map]
                have hd_eq : decide (w = v') = decide ((true, w) = (true, v')) := by
                  by_cases h : w = v'
                  · subst h; simp
                  · have h2 : ((true, w) : BV (m + 1)) ≠ (true, v') := fun he => h (congrArg Prod.snd he)
                    simp [h, h2]
                rw [hd_eq]
                cases decide ((true, w) = (true, v')) <;> simp [ih]
      by_cases h10 : l10.length < D
      · exact hcont (true, bzero m) (fun h => Bool.noConfusion (congrArg Prod.fst h)) h10
      · by_cases h0 : l0.length < (2 ^ m - 1) * D
        · apply exists_light_nonzero_spike D l0
          · intro zw hzw
            obtain ⟨orig, horig_in, horig_eq⟩ := List.mem_map.mp hzw
            obtain ⟨horig_d, horig_b⟩ := List.mem_filter.mp horig_in
            have hnz_o := hnz orig horig_d
            rcases orig with ⟨z, ⟨b, w⟩⟩
            cases b
            · rw [← horig_eq]
              intro hw
              dsimp only at hw
              exact hnz_o (by dsimp [bzero]; rw [hw])
            · simp at horig_b
          · exact h0
          · intro v' hv' hflt
            rw [hcnt0 v' diffs] at hflt
            exact hcont (false, v') (fun h => hv' (congrArg Prod.snd h)) hflt
        · have h1 : l1.length < (2 ^ m - 1) * D := by omega
          apply exists_light_nonzero_spike D l1
          · intro zw hzw
            obtain ⟨orig, horig_in, horig_eq⟩ := List.mem_map.mp hzw
            obtain ⟨_, horig_b⟩ := List.mem_filter.mp horig_in
            rcases orig with ⟨z, ⟨b, w⟩⟩
            dsimp at horig_eq horig_b
            rw [← horig_eq]
            intro hw0
            dsimp only at hw0
            rw [decide_eq_true hw0] at horig_b
            cases b <;> cases horig_b
          · exact h1
          · intro v' hv' hflt
            rw [hcnt1 v' hv' diffs] at hflt
            exact hcont (true, v') (fun h => Bool.noConfusion (congrArg Prod.fst h)) hflt

private def avoidsZeroList {Slice : Type} {mu D : Nat}
    (phi : Slice → BV D) (G : MatBV mu D) : List (Slice × BV mu) → Bool
  | []          => true
  | (z, w) :: r => !(decide (evalMatBV phi G z = w)) && avoidsZeroList phi G r

private theorem avoidsZeroList_iff {Slice : Type} {mu D : Nat}
    (phi : Slice → BV D) (G : MatBV mu D) :
    (zs : List (Slice × BV mu)) →
    (avoidsZeroList phi G zs = true ↔ ∀ zw, zw ∈ zs → evalMatBV phi G zw.1 ≠ zw.2)
  | [] => Iff.intro (fun _ _ h => nomatch h) (fun _ => rfl)
  | (z, w) :: r => by
      dsimp [avoidsZeroList]
      obtain ⟨ih1, ih2⟩ := avoidsZeroList_iff phi G r
      constructor
      · intro h zw hmem
        cases hmem with
        | head _ =>
            intro heq
            rw [decide_eq_true heq] at h
            cases h
        | tail _ hr =>
            have htail : avoidsZeroList phi G r = true := by
              revert h
              cases !(decide (evalMatBV phi G z = w)) <;> cases avoidsZeroList phi G r <;>
                intro h <;> first | rfl | cases h
            exact ih1 htail zw hr
      · intro hall
        have hhd : evalMatBV phi G z ≠ w := hall (z, w) (List.Mem.head r)
        have htl : avoidsZeroList phi G r = true :=
          ih2 (fun zw h => hall zw (List.Mem.tail (z, w) h))
        rw [decide_eq_false hhd, htl]
        rfl

private theorem multislice_rm_spike_walk {Slice QType Param : Type} :
    (tree : TernaryDecisionTree QType Param) →
    ∀ {mu D MT : Nat}
      (phi : Slice → BV D)
      (sliceOf : QType → Slice)
      (spikeOf : QType → BV mu)
      (zeroQs : List (Slice × BV mu))
      (G_wit : MatBV mu D)
      (_hwit : ∀ zw, zw ∈ zeroQs → evalMatBV phi G_wit zw.1 ≠ zw.2)
      (obs : Param → QType → Int)
      (amp : Int) (_hamp : 0 < amp)
      (emb : MatBV mu D → BV MT → Param)
      (_hinj : ∀ G1 v1 G2 v2, emb G1 v1 = emb G2 v2 → G1 = G2 ∧ v1 = v2)
      (cT : QType → Bool) (gT : QType → BV MT)
      (_hobs : ∀ (G : MatBV mu D) (v : BV MT) (q : QType),
        obs (emb G v) q =
          (if evalMatBV phi G (sliceOf q) = spikeOf q
           then amp * pm1 (xor (cT q) (bdot (gT q) v))
           else 0))
      (_hshort : zeroQs.length + ternaryDepth tree < (2 ^ mu - 1) * D + MT)
      (_hall : ∀ (G : MatBV mu D),
        (∀ zw, zw ∈ zeroQs → evalMatBV phi G zw.1 ≠ zw.2) →
        ∀ (v : BV MT), evalTernaryTree obs tree (emb G v) = emb G v),
      False
  | .leaf guess, mu, D, MT, phi, _, _, zeroQs, G_wit, hwit, obs, _, _, emb, hinj, _, _, _, hshort, hall => by
      dsimp [ternaryDepth] at hshort
      cases MT with
      | succ m' =>
          have h0 := hall G_wit hwit (false, bzero m')
          have h1 := hall G_wit hwit (true,  bzero m')
          dsimp [evalTernaryTree] at h0 h1
          have heq := hinj G_wit (false, bzero m') G_wit (true, bzero m') (h0.symm.trans h1)
          exact Bool.noConfusion (congrArg Prod.fst heq.2)
      | zero =>
          let diffs : List (Slice × BV mu) :=
            zeroQs.map (fun zw => (zw.1, bxor zw.2 (evalMatBV phi G_wit zw.1)))
          have hdiffs_nz : ∀ dw, dw ∈ diffs → dw.2 ≠ bzero mu := by
            intro dw hdw
            obtain ⟨zw, hzw_in, hzw_eq⟩ := List.mem_map.mp hdw
            rw [← hzw_eq]
            dsimp only
            intro hz
            have heq := (bxor_eq_zero_iff zw.2 (evalMatBV phi G_wit zw.1)).mp hz
            exact hwit zw hzw_in heq.symm
          have hdiffs_len : diffs.length < (2 ^ mu - 1) * D := by
            dsimp [diffs]; rw [List.length_map]; omega
          apply exists_light_nonzero_spike D diffs hdiffs_nz hdiffs_len
          intro v hv hflt
          let Sv : List Slice := (diffs.filter (fun dw => decide (dw.2 = v))).map Prod.fst
          have hSv_len : Sv.length < D := by dsimp [Sv]; rw [List.length_map]; exact hflt
          apply bv_pigeonhole_lt_all_dim hSv_len
                  (fun u : BV D => encodeBoolQueries (fun z => bdot (phi z) u) Sv)
          intro u1 u2 henc
          by_cases hu : u1 = u2
          · exact hu
          · exfalso
            let u := bxor u1 u2
            have hu_nz : u ≠ bzero D := fun hz => hu ((bxor_eq_zero_iff u1 u2).mp hz)
            have hbit := encodeBoolQueries_forall_of_eq
              (fun z => bdot (phi z) u1) (fun z => bdot (phi z) u2) Sv henc
            have hu_van : ∀ z, z ∈ Sv → bdot (phi z) u = false := by
              intro z hz
              dsimp [u]
              rw [bdot_xor_right, hbit z hz]
              cases bdot (phi z) u2 <;> rfl
            let G' := bxorMat G_wit (tensorSpikeBV v u)
            have hG'_ne : G' ≠ G_wit := bxorMat_tensor_ne_self G_wit v hv u hu_nz
            have hG'_av : ∀ zw, zw ∈ zeroQs → evalMatBV phi G' zw.1 ≠ zw.2 := by
              intro zw hzw heq_w
              dsimp [G'] at heq_w
              rw [evalMatBV_bxor_tensor phi G_wit v u zw.1] at heq_w
              cases hb : bdot (phi zw.1) u
              · rw [hb] at heq_w
                simp only [Bool.false_eq_true, ite_false, bxor_zero_right] at heq_w
                exact hwit zw hzw heq_w
              · rw [hb] at heq_w
                simp only [ite_true] at heq_w
                have hv_eq : bxor zw.2 (evalMatBV phi G_wit zw.1) = v := by
                  rw [← heq_w, bxor_comm (evalMatBV phi G_wit zw.1) v, bxor_cancel_right]
                have hdw_in : (zw.1, bxor zw.2 (evalMatBV phi G_wit zw.1)) ∈ diffs :=
                  List.mem_map.mpr ⟨zw, hzw, rfl⟩
                have hflt_in : (zw.1, bxor zw.2 (evalMatBV phi G_wit zw.1)) ∈
                    diffs.filter (fun dw => decide (dw.2 = v)) :=
                  List.mem_filter.mpr ⟨hdw_in, decide_eq_true hv_eq⟩
                have hz_in : zw.1 ∈ Sv :=
                  List.mem_map.mpr ⟨(zw.1, bxor zw.2 (evalMatBV phi G_wit zw.1)), hflt_in, rfl⟩
                have hfalse := hu_van zw.1 hz_in
                rw [hb] at hfalse
                cases hfalse
            have hA := hall G_wit hwit ()
            have hB := hall G' hG'_av ()
            dsimp [evalTernaryTree] at hA hB
            have heqG := (hinj G' () G_wit () (hB.symm.trans hA)).1
            exact hG'_ne heqG
  | .query q tz tpos tneg, mu, D, MT, phi, sliceOf, spikeOf, zeroQs, G_wit, hwit,
      obs, amp, hamp, emb, hinj, cT, gT, hobs, hshort, hall => by
      dsimp [ternaryDepth] at hshort
      have hdz : ternaryDepth tz ≤ Nat.max (ternaryDepth tz) (Nat.max (ternaryDepth tpos) (ternaryDepth tneg)) :=
        Nat.le_max_left _ _
      have hdpos : ternaryDepth tpos ≤ Nat.max (ternaryDepth tz) (Nat.max (ternaryDepth tpos) (ternaryDepth tneg)) :=
        Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      have hdneg : ternaryDepth tneg ≤ Nat.max (ternaryDepth tz) (Nat.max (ternaryDepth tpos) (ternaryDepth tneg)) :=
        Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
      let candPred : MatBV mu D → Bool := fun G =>
        avoidsZeroList phi G zeroQs && !(decide (evalMatBV phi G (sliceOf q) = spikeOf q))
      obtain ⟨hhit_some, hhit_none⟩ := findHitMat_spec candPred
      cases hhit : findHitMat mu D candPred with
      | some G_next =>
          -- Rule A: at least one active candidate misses spikeOf q -> answer 0!
          have hc := hhit_some G_next hhit
          dsimp [candPred] at hc
          have hav_old : avoidsZeroList phi G_next zeroQs = true := by
            revert hc
            cases avoidsZeroList phi G_next zeroQs <;>
              cases !(decide (evalMatBV phi G_next (sliceOf q) = spikeOf q)) <;>
              intro hc <;> first | rfl | cases hc
          have hne_cur : evalMatBV phi G_next (sliceOf q) ≠ spikeOf q := by
            intro heq
            rw [decide_eq_true heq] at hc
            revert hc
            cases avoidsZeroList phi G_next zeroQs <;> intro hc <;> cases hc
          have hwit' : ∀ zw, zw ∈ ((sliceOf q, spikeOf q) :: zeroQs) → evalMatBV phi G_next zw.1 ≠ zw.2 := by
            intro zw hzw
            cases hzw with
            | head _ => exact hne_cur
            | tail _ hr => exact (avoidsZeroList_iff phi G_next zeroQs).mp hav_old zw hr
          have hshort' : ((sliceOf q, spikeOf q) :: zeroQs).length + ternaryDepth tz < (2 ^ mu - 1) * D + MT := by
            dsimp [List.length]; omega
          apply multislice_rm_spike_walk tz phi sliceOf spikeOf ((sliceOf q, spikeOf q) :: zeroQs) G_next hwit'
                  obs amp hamp emb hinj cT gT hobs hshort'
          intro G hG v
          have hG_cur : evalMatBV phi G (sliceOf q) ≠ spikeOf q :=
            hG (sliceOf q, spikeOf q) (List.Mem.head zeroQs)
          have hG_old : ∀ zw, zw ∈ zeroQs → evalMatBV phi G zw.1 ≠ zw.2 :=
            fun zw hr => hG zw (List.Mem.tail (sliceOf q, spikeOf q) hr)
          have hstep := hall G hG_old v
          dsimp [evalTernaryTree] at hstep
          rw [hobs G v q] at hstep
          simp only [hG_cur, ite_false] at hstep
          exact hstep
      | none =>
          -- Rule B: every surviving G satisfies evalMatBV phi G (sliceOf q) = spikeOf q!
          have hforced : ∀ G : MatBV mu D,
              (∀ zw, zw ∈ zeroQs → evalMatBV phi G zw.1 ≠ zw.2) →
              evalMatBV phi G (sliceOf q) = spikeOf q := by
            intro G hG
            have hav : avoidsZeroList phi G zeroQs = true :=
              (avoidsZeroList_iff phi G zeroQs).mpr hG
            have hcp := hhit_none hhit G
            dsimp [candPred] at hcp
            rw [hav, Bool.true_and] at hcp
            by_cases heq : evalMatBV phi G (sliceOf q) = spikeOf q
            · exact heq
            · rw [decide_eq_false heq] at hcp; cases hcp
          by_cases hgT : gT q = bzero MT
          · cases hcT : cT q
            · apply multislice_rm_spike_walk tpos phi sliceOf spikeOf zeroQs G_wit hwit
                      obs amp hamp emb hinj cT gT hobs (by omega)
              intro G hG v
              have hstep := hall G hG v
              dsimp [evalTernaryTree] at hstep
              rw [hobs G v q, hforced G hG, hgT, bdot_zero_left, hcT] at hstep
              dsimp [pm1] at hstep
              have hnz : amp * 1 ≠ 0 := by omega
              have hgt : 0 < amp * 1 := by omega
              simp only [ite_true, hnz, hgt, ite_false] at hstep
              exact hstep
            · apply multislice_rm_spike_walk tneg phi sliceOf spikeOf zeroQs G_wit hwit
                      obs amp hamp emb hinj cT gT hobs (by omega)
              intro G hG v
              have hstep := hall G hG v
              dsimp [evalTernaryTree] at hstep
              rw [hobs G v q, hforced G hG, hgT, bdot_zero_left, hcT] at hstep
              dsimp [pm1] at hstep
              have hnz : amp * (-1) ≠ 0 := by omega
              have hng : ¬ (0 < amp * (-1)) := by omega
              simp only [ite_true, hnz, hng, ite_false] at hstep
              exact hstep
          · cases MT with
            | zero => exact absurd rfl hgT
            | succ m' =>
                let val := cT q
                obtain ⟨sub_inj, sub_eq, sub_pb⟩ := hyperplaneSub_spec m' (gT q) hgT val
                let emb' : MatBV mu D → BV m' → Param :=
                  fun G v' => emb G (hyperplaneSub m' (gT q) val v')
                have hinj' : ∀ G1 v1 G2 v2, emb' G1 v1 = emb' G2 v2 → G1 = G2 ∧ v1 = v2 := by
                  intro G1 v1 G2 v2 heq
                  obtain ⟨hG, hv⟩ := hinj G1 _ G2 _ heq
                  exact ⟨hG, sub_inj v1 v2 hv⟩
                let cT' : QType → Bool := fun q' => xor (cT q') (pullbackConst m' (gT q) val (gT q'))
                let gT' : QType → BV m' := fun q' => pullbackGrad m' (gT q) (gT q')
                have hobs' : ∀ (G : MatBV mu D) (v' : BV m') (q' : QType),
                    obs (emb' G v') q' =
                      (if evalMatBV phi G (sliceOf q') = spikeOf q'
                       then amp * pm1 (xor (cT' q') (bdot (gT' q') v'))
                       else 0) := by
                  intro G v' q'
                  dsimp [emb', cT', gT']
                  rw [hobs G _ q', sub_pb (gT q') v']
                  have hassoc :
                      xor (cT q') (xor (pullbackConst m' (gT q) val (gT q'))
                                       (bdot (pullbackGrad m' (gT q) (gT q')) v')) =
                      xor (xor (cT q') (pullbackConst m' (gT q) val (gT q')))
                          (bdot (pullbackGrad m' (gT q) (gT q')) v') := by
                    cases cT q' <;> cases pullbackConst m' (gT q) val (gT q') <;>
                      cases bdot (pullbackGrad m' (gT q) (gT q')) v' <;> rfl
                  rw [hassoc]
                apply multislice_rm_spike_walk tpos phi sliceOf spikeOf zeroQs G_wit hwit
                        obs amp hamp emb' hinj' cT' gT' hobs' (by omega)
                intro G hG v'
                have hstep := hall G hG (hyperplaneSub m' (gT q) val v')
                dsimp [evalTernaryTree] at hstep
                rw [hobs G _ q, hforced G hG, sub_eq v'] at hstep
                have hself : xor (cT q) val = false := by dsimp [val]; cases cT q <;> rfl
                rw [hself] at hstep
                dsimp [pm1] at hstep
                have hnz : amp * 1 ≠ 0 := by omega
                have hgt : 0 < amp * 1 := by omega
                simp only [ite_true, hnz, hgt, ite_false] at hstep
                exact hstep

/-- Symbolic All-Dimension Multi-Slice Reed-Muller Hidden-Spike Adaptive Lower Bound:
    for ANY mixed-wire count mu, ANY off-wire RM basis dimension D = D_{t-1, q-mu}
    evaluated via `phi : Slice -> BV D`, and ANY constructive sign dimension
    MT = q + D_{t, q-mu}, no adaptive ternary decision tree of depth < (2^mu - 1) * D + MT
    can recover every parameter pair `(G, v) in MatBV mu D x BV MT`!
    Specializing to D = D_{t-1, q-mu} and MT = q + D_{t, q-mu} proves the universal
    all-(q, mu, t) minimax lower bound Q_adapt*(q, mu, t) >= q + D_{t, q-mu} + (2^mu - 1) D_{t-1, q-mu}. -/
theorem multislice_rm_spike_ternary_lower_bound_all_dim {Slice QType Param : Type}
    (tree : TernaryDecisionTree QType Param)
    {mu D MT : Nat}
    (phi : Slice → BV D)
    (sliceOf : QType → Slice)
    (spikeOf : QType → BV mu)
    (obs : Param → QType → Int)
    (amp : Int) (hamp : 0 < amp)
    (emb : MatBV mu D → BV MT → Param)
    (hinj : ∀ G1 v1 G2 v2, emb G1 v1 = emb G2 v2 → G1 = G2 ∧ v1 = v2)
    (cT : QType → Bool) (gT : QType → BV MT)
    (hobs : ∀ (G : MatBV mu D) (v : BV MT) (q : QType),
      obs (emb G v) q =
        (if evalMatBV phi G (sliceOf q) = spikeOf q
         then amp * pm1 (xor (cT q) (bdot (gT q) v))
         else 0))
    (hshort : ternaryDepth tree < (2 ^ mu - 1) * D + MT) :
    ¬ (∀ (G : MatBV mu D) (v : BV MT), evalTernaryTree obs tree (emb G v) = emb G v) := by
  intro hall
  exact multislice_rm_spike_walk tree phi sliceOf spikeOf [] (zeroMat mu D)
    (fun _ h => nomatch h) obs amp hamp emb hinj cT gT hobs
    (by dsimp [List.length]; rw [Nat.zero_add]; exact hshort)
    (fun G _ v => hall G v)

/-- Two-Boundary Group-Intersection Gauge Torsor Theorem:
    for ANY invertible 2^q x 2^q operator C (with left/right inverse Cinv), two
    three-factor products L * C * R and L' * C * R' are equal across all entries
    whenever R' = J * R and L' = L * (C * Jinv * Cinv) with J * Jinv = I = Jinv * J. -/
theorem two_boundary_gauge_invariance_all_q {q : Nat}
    (L C R J Jinv Cinv : BV q → BV q → Int)
    (hJ  : ∀ y x : BV q, matMulBV Jinv J y x = idMatBV y x)
    (hC1 : ∀ y x : BV q, matMulBV Cinv C y x = idMatBV y x)
    (y x : BV q) :
    let L' := matMulBV L (matMulBV C (matMulBV Jinv Cinv))
    let R' := matMulBV J R
    matMulBV (matMulBV L' C) R' y x = matMulBV (matMulBV L C) R y x := by
  dsimp only
  -- Step 1: (L * (C * (Jinv * Cinv))) * C = L * (C * Jinv)
  have h1 : ∀ z w : BV q,
      matMulBV (matMulBV L (matMulBV C (matMulBV Jinv Cinv))) C z w =
      matMulBV L (matMulBV C Jinv) z w := by
    intro z w
    rw [matMulBV_assoc_all_q]
    refine sumBV_congr (fun u => congrArg (fun M => L z u * M) ?_)
    rw [matMulBV_assoc_all_q]
    refine sumBV_congr (fun v => congrArg (fun M => C u v * M) ?_)
    rw [matMulBV_assoc_all_q]
    have hc : matMulBV Jinv (matMulBV Cinv C) v w = matMulBV Jinv idMatBV v w :=
      sumBV_congr (fun t => by rw [hC1 t w])
    rw [hc, matMulBV_id_right]
  have hc1 : matMulBV (matMulBV (matMulBV L (matMulBV C (matMulBV Jinv Cinv))) C) (matMulBV J R) y x =
             matMulBV (matMulBV L (matMulBV C Jinv)) (matMulBV J R) y x :=
    sumBV_congr (fun z => by rw [h1 y z])
  rw [hc1, matMulBV_assoc_all_q]
  have h2 : ∀ z : BV q,
      matMulBV (matMulBV C Jinv) (matMulBV J R) z x = matMulBV C R z x := by
    intro z
    rw [matMulBV_assoc_all_q]
    have hmid : ∀ u : BV q, matMulBV Jinv (matMulBV J R) u x = R u x := by
      intro u
      rw [← matMulBV_assoc_all_q]
      have hc : matMulBV (matMulBV Jinv J) R u x = matMulBV idMatBV R u x :=
        sumBV_congr (fun t => by rw [hJ u t])
      rw [hc, matMulBV_id_left]
    have hc2 : matMulBV C (matMulBV Jinv (matMulBV J R)) z x = matMulBV C R z x :=
      sumBV_congr (fun u => by rw [hmid u])
    exact hc2
  have hc3 : matMulBV L (matMulBV (matMulBV C Jinv) (matMulBV J R)) y x =
             matMulBV L (matMulBV C R) y x :=
    sumBV_congr (fun z => by rw [h2 z])
  rw [hc3, ← matMulBV_assoc_all_q]

/-- Two-qubit / multi-wire controlled-Z phase gate CZ_{r, s} = U_{0_q, x |-> x_r && x_s}. -/
def czGateMat {q : Nat} (r s : Fin q) : BV q → BV q → Int :=
  phaseGateMat (bzero q) (fun x => bget x r && bget x s)

/-- Symbolic All-q Two-Hadamard Nonlocal Factorization Gauge Theorem:
    for ANY q and ANY distinct wires r != s in Fin q:
      1) CZ_{r,s} lies in RM(2, q);
      2) Triple sandwiches (I, I, I) and (CZ_{r,s}, I, CZ_{r,s}) around two wire-r
         Hadamards yield the exact same terminal operator 2 * I_{2^q};
      3) Yet H~^(r) * CZ_{r,s} * H~^(r) is NEVER a scaled signed translation 2 * U_{a, P}
         for ANY shift a in BV q and ANY Boolean phase P : BV q -> Bool, proving that
         single-seam local gauges fail to generate multi-seam factorization fibers! -/
theorem two_hadamard_cz_nonlocal_gauge_all_q {q : Nat} (r s : Fin q) (hrs : r ≠ s) :
    isRM 2 (fun x : BV q => bget x r && bget x s) ∧
    (∀ y x : BV q,
      matMulBV (matMulBV (matMulBV (matMulBV idMatBV (hadamardWireMat r)) idMatBV)
                         (hadamardWireMat r)) idMatBV y x = 2 * idMatBV y x ∧
      matMulBV (matMulBV (matMulBV (matMulBV (czGateMat r s) (hadamardWireMat r)) idMatBV)
                         (hadamardWireMat r)) (czGateMat r s) y x = 2 * idMatBV y x) ∧
    ¬ (∃ (a : BV q) (P : BV q → Bool),
        ∀ y x : BV q,
          matMulBV (matMulBV (hadamardWireMat r) (czGateMat r s)) (hadamardWireMat r) y x =
            2 * phaseGateMat a P y x) := by
  refine ⟨?_, ?_, ?_⟩
  · -- 1) x_r && x_s lies in RM(2, q): let P(x) = x_r && x_s; split on wire r or prove via isRM_bget!
    -- Direct recursive proof that bget x r && bget x s has degree <= 2:
    have hquad : ∀ {n : Nat} (i j : Fin n), isRM 2 (fun x : BV n => bget x i && bget x j) := by
      intro n
      induction n with
      | zero => intro i _; exact Fin.elim0 i
      | succ m ih =>
          intro ⟨i, hi⟩ ⟨j, hj⟩ ⟨bm, sm⟩ hwt
          cases i with
          | zero =>
              cases j with
              | zero =>
                  have heq : (fun x : BV (m + 1) => bget x ⟨0, hi⟩ && bget x ⟨0, hj⟩) =
                      (fun x => bget x ⟨0, hi⟩) :=
                    funext (fun ⟨b, _⟩ => by dsimp [bget]; cases b <;> rfl)
                  rw [heq]
                  exact isRM_bget_all_q 2 (by decide) ⟨0, hi⟩ (bm, sm) hwt
              | succ j' =>
                  let rj : Fin m := ⟨j', Nat.lt_of_succ_lt_succ hj⟩
                  cases bm
                  · change moebius (fun v : BV m => false && bget v rj) sm = false
                    have hc : (fun _ : BV m => false) = (fun v : BV m => false && bget v rj) := rfl
                    rw [← hc, moebius_const_false_all_q]
                  · change xor (moebius (fun v : BV m => false && bget v rj) sm)
                               (moebius (fun v : BV m => true && bget v rj) sm) = false
                    have hc0 : (fun v : BV m => false && bget v rj) = (fun _ => false) := rfl
                    have hc1 : (fun v : BV m => true && bget v rj) = (fun v => bget v rj) :=
                      funext (fun v => by cases bget v rj <;> rfl)
                    rw [hc0, hc1, moebius_const_false_all_q, Bool.false_xor]
                    simp only [bweight, ite_true] at hwt
                    exact isRM_bget_all_q 1 (by decide) rj sm (by omega)
          | succ i' =>
              let ri : Fin m := ⟨i', Nat.lt_of_succ_lt_succ hi⟩
              cases j with
              | zero =>
                  cases bm
                  · change moebius (fun v : BV m => bget v ri && false) sm = false
                    have hc : (fun v : BV m => bget v ri && false) = (fun _ => false) :=
                      funext (fun v => by cases bget v ri <;> rfl)
                    rw [hc, moebius_const_false_all_q]
                  · change xor (moebius (fun v : BV m => bget v ri && false) sm)
                               (moebius (fun v : BV m => bget v ri && true) sm) = false
                    have hc0 : (fun v : BV m => bget v ri && false) = (fun _ => false) :=
                      funext (fun v => by cases bget v ri <;> rfl)
                    have hc1 : (fun v : BV m => bget v ri && true) = (fun v => bget v ri) :=
                      funext (fun v => by cases bget v ri <;> rfl)
                    rw [hc0, hc1, moebius_const_false_all_q, Bool.false_xor]
                    simp only [bweight, ite_true] at hwt
                    exact isRM_bget_all_q 1 (by decide) ri sm (by omega)
              | succ j' =>
                  let rj : Fin m := ⟨j', Nat.lt_of_succ_lt_succ hj⟩
                  cases bm
                  · simp only [bweight, Bool.false_eq_true, ite_false, Nat.zero_add] at hwt
                    exact ih ri rj sm hwt
                  · dsimp [moebius]
                    change xor (moebius (fun v : BV m => bget v ri && bget v rj) sm)
                               (moebius (fun v : BV m => bget v ri && bget v rj) sm) = false
                    cases moebius (fun v : BV m => bget v ri && bget v rj) sm <;> rfl
    exact hquad r s
  · -- 2) Both (I, I, I) and (CZ, I, CZ) equal 2 * I
    have hidL : ∀ M : BV q → BV q → Int, matMulBV idMatBV M = M :=
      fun M => funext (fun y => funext (fun x => matMulBV_id_left M y x))
    have hidR : ∀ M : BV q → BV q → Int, matMulBV M idMatBV = M :=
      fun M => funext (fun y => funext (fun x => matMulBV_id_right M y x))
    have hassocM : ∀ A B C : BV q → BV q → Int,
        matMulBV (matMulBV A B) C = matMulBV A (matMulBV B C) :=
      fun A B C => funext (fun y => funext (fun x => matMulBV_assoc_all_q A B C y x))
    have hHH_fn : matMulBV (hadamardWireMat r) (hadamardWireMat r) =
        (fun y x => 2 * idMatBV y x) :=
      funext (fun y => funext (fun x => hadamard_square_eq_two_id_all_q r y x))
    intro y x
    refine ⟨?_, ?_⟩
    · rw [hidL, hidR, hidR, hHH_fn]
    · rw [hidR, hassocM (czGateMat r s) (hadamardWireMat r) (hadamardWireMat r), hHH_fn]
      have hm1 : matMulBV (czGateMat r s) (fun z w => 2 * idMatBV z w) =
          (fun z w => 2 * czGateMat r s z w) :=
        funext (fun z => funext (fun w => by rw [matMulBV_scale_right, matMulBV_id_right]))
      rw [hm1, matMulBV_scale_left]
      unfold czGateMat
      rw [phaseGateMat_mul_all_q, bxor_zero_left]
      dsimp [phaseGateMat, idMatBV]
      rw [bxor_zero_right]
      by_cases hyx : y = x
      · subst hyx
        have hself : xor (bget y r && bget y s) (bget y r && bget y s) = false := by
          cases (bget y r && bget y s) <;> rfl
        rw [hself]; simp [pm1]
      · simp [hyx]
  · -- 3) H~^(r) * CZ_{r,s} * H~^(r) cannot equal 2 * U_{a, P}
    intro ⟨a, P, heq⟩
    have haddL : ∀ A B U : BV q → BV q → Int,
        matMulBV (fun z w => A z w + B z w) U = (fun z w => matMulBV A U z w + matMulBV B U z w) :=
      fun A B U => funext (fun z => funext (fun w => matMulBV_add_left_all_q A B U z w))
    have haddR : ∀ T A B : BV q → BV q → Int,
        matMulBV T (fun z w => A z w + B z w) = (fun z w => matMulBV T A z w + matMulBV T B z w) :=
      fun T A B => funext (fun z => funext (fun w => matMulBV_add_right_all_q T A B z w))
    have hpmul : ∀ (a1 : BV q) (P1 : BV q → Bool) (a2 : BV q) (P2 : BV q → Bool),
        matMulBV (phaseGateMat a1 P1) (phaseGateMat a2 P2) =
        phaseGateMat (bxor a1 a2) (fun v => xor (P2 v) (P1 (bxor v a2))) :=
      fun a1 P1 a2 P2 => funext (fun z => funext (fun w => phaseGateMat_mul_all_q a1 P1 a2 P2 z w))
    have hexpand : ∀ z x : BV q,
        matMulBV (matMulBV (hadamardWireMat r) (czGateMat r s)) (hadamardWireMat r) z x =
          (if z = x then pm1 (bget z r) * pm1 (bget x r && bget x s) * pm1 (bget x r) +
                         pm1 (xor (bget x r) true && bget (bxor x (unitBV q r)) s)
           else 0) +
          (if z = bxor x (unitBV q r)
           then pm1 (bget x r && bget x s) * pm1 (bget x r) +
                pm1 (bget z r) * pm1 (xor (bget x r) true && bget (bxor x (unitBV q r)) s)
           else 0) := by
      intro z x
      have hHdef : hadamardWireMat r =
          (fun u v => phaseGateMat (bzero q) (fun w => bget w r) u v +
                      phaseGateMat (unitBV q r) (fun _ => false) u v) := rfl
      unfold czGateMat
      rw [hHdef, haddL, hpmul, hpmul, haddL, haddR, haddR, hpmul, hpmul, hpmul, hpmul]
      simp only [bxor_zero_left, bxor_zero_right, bxor_self]
      dsimp [phaseGateMat]
      simp only [bxor_zero_right, Bool.false_xor]
      have hb_flip : bget (bxor x (unitBV q r)) r = xor (bget x r) true := by
        rw [bget_bxor_all_q, bget_unitBV_all_q r r, Nat.beq_refl]
      by_cases hzx : z = x
      · subst hzx
        have hne : z ≠ bxor z (unitBV q r) := by
          intro h0
          have h1 : bxor z z = bxor z (bxor z (unitBV q r)) := congrArg (bxor z) h0
          rw [bxor_self, bxor_cancel_left] at h1
          exact unitBV_ne_bzero_all_q r h1.symm
        simp only [hne, ite_true, ite_false]
        rw [hb_flip]
        cases bget z r <;> cases bget z s <;> cases bget (bxor z (unitBV q r)) s <;> decide
      · simp only [hzx, ite_false]
        by_cases hzx' : z = bxor x (unitBV q r)
        · simp only [hzx', ite_true]
          rw [hb_flip]
          cases bget x r <;> cases bget x s <;> cases bget (bxor x (unitBV q r)) s <;> decide
        · simp only [hzx', ite_false]; omega
    -- Evaluate at z = bzero q, x = bzero q: gives 2 = 2 * phaseGateMat a P (bzero q) (bzero q)
    have h00 := heq (bzero q) (bzero q)
    rw [hexpand (bzero q) (bzero q)] at h00
    have hne0 : bzero q ≠ bxor (bzero q) (unitBV q r) := by
      rw [bxor_zero_left]
      exact fun h => unitBV_ne_bzero_all_q r h.symm
    simp only [hne0, ite_true, ite_false, bget_bzero_all_q,
               bget_bxor_all_q, bget_unitBV_all_q] at h00
    have hrs_beq : Nat.beq r.1 s.1 = false := by
      cases hb : Nat.beq r.1 s.1
      · rfl
      · exfalso; exact hrs (Fin.ext (Nat.eq_of_beq_eq_true hb))
    rw [hrs_beq] at h00
    dsimp [phaseGateMat, pm1] at h00
    rw [bxor_zero_left] at h00
    have ha0 : a = bzero q := by
      by_cases ha : bzero q = a
      · exact ha.symm
      · simp only [ha, ite_false, Int.mul_zero] at h00
        omega
    -- Now evaluate at z = bxor (unitBV q s) (unitBV q r), x = unitBV q s: gives 2 = 0!
    let xs := unitBV q s
    let zs := bxor xs (unitBV q r)
    have h11 := heq zs xs
    rw [hexpand zs xs, ha0] at h11
    have hzs_ne_xs : zs ≠ xs := by
      intro h0
      have h1 : bxor xs zs = bxor xs xs := congrArg (bxor xs) h0
      rw [bxor_cancel_left, bxor_self] at h1
      exact unitBV_ne_bzero_all_q r h1
    have hsr_beq : Nat.beq s.1 r.1 = false := by
      cases hb : Nat.beq s.1 r.1
      · rfl
      · exfalso; exact hrs (Fin.ext (Nat.eq_of_beq_eq_true hb)).symm
    dsimp [zs, xs] at h11 hzs_ne_xs
    simp only [hzs_ne_xs, ite_true, ite_false,
               bget_bxor_all_q, bget_unitBV_all_q, Nat.beq_refl, hrs_beq, hsr_beq] at h11
    dsimp [phaseGateMat, pm1] at h11
    rw [bxor_zero_right] at h11
    simp only [hzs_ne_xs, ite_false, Int.mul_zero] at h11
    omega

end WeylChart

