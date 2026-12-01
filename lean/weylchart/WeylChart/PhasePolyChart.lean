/-
  WeylChart.PhasePolyChart — Isometric flat Weyl operator chart E(T) = K_T / N,
  exact chirp bridge to WCAtlas, unpacking-free native right composition for
  arbitrary (Clifford and non-Clifford) phase-polynomial gates, arbitrary-depth
  word execution law, and EDROH dual-rail defect transport without false CON.

  Core Lean 4 only (no mathlib, no sorry, no native_decide, no Classical.choice).
-/

namespace WeylChart

/-! ### 1. Length-q bit vectors BV q (F_2^q), dot product, and character sums -/

@[reducible] def BV : Nat → Type
  | 0     => Unit
  | q + 1 => Bool × BV q

def instDecEqBVAux : (q : Nat) → DecidableEq (BV q)
  | 0     => inferInstanceAs (DecidableEq Unit)
  | q + 1 => @instDecidableEqProd Bool (BV q) _ (instDecEqBVAux q)

instance instDecEqBV {q : Nat} : DecidableEq (BV q) := instDecEqBVAux q

def bzero : (q : Nat) → BV q
  | 0     => ()
  | q + 1 => (false, bzero q)

def bxor : {q : Nat} → BV q → BV q → BV q
  | 0,     (),     ()     => ()
  | _ + 1, (a, u), (b, v) => (xor a b, bxor u v)

def bdot : {q : Nat} → BV q → BV q → Bool
  | 0,     (),     ()     => false
  | _ + 1, (a, u), (b, v) => xor (a && b) (bdot u v)

def pm1 (b : Bool) : Int := if b then -1 else 1

theorem pm1_xor (a b : Bool) : pm1 (xor a b) = pm1 a * pm1 b := by
  cases a <;> cases b <;> rfl

theorem pm1_sq (a : Bool) : pm1 a * pm1 a = 1 := by
  cases a <;> rfl

theorem pm1_inj {a b : Bool} (h : pm1 a = pm1 b) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem bxor_comm : {q : Nat} → (u v : BV q) → bxor u v = bxor v u
  | 0,     (),     ()     => rfl
  | _ + 1, (a, u), (b, v) => by
      have h : xor a b = xor b a := by cases a <;> cases b <;> rfl
      show (xor a b, bxor u v) = (xor b a, bxor v u)
      rw [h, bxor_comm u v]

theorem bxor_assoc : {q : Nat} → (u v w : BV q) → bxor (bxor u v) w = bxor u (bxor v w)
  | 0,     (),     (),     ()     => rfl
  | _ + 1, (a, u), (b, v), (c, w) => by
      have h : xor (xor a b) c = xor a (xor b c) := by cases a <;> cases b <;> cases c <;> rfl
      show (xor (xor a b) c, bxor (bxor u v) w) = (xor a (xor b c), bxor u (bxor v w))
      rw [h, bxor_assoc u v w]

theorem bxor_zero_left : {q : Nat} → (u : BV q) → bxor (bzero q) u = u
  | 0,     ()     => rfl
  | _ + 1, (a, u) => by
      have h : xor false a = a := by cases a <;> rfl
      show (xor false a, bxor (bzero _) u) = (a, u)
      rw [h, bxor_zero_left u]

theorem bxor_zero_right {q : Nat} (u : BV q) : bxor u (bzero q) = u := by
  rw [bxor_comm, bxor_zero_left]

theorem bxor_self : {q : Nat} → (u : BV q) → bxor u u = bzero q
  | 0,     ()     => rfl
  | _ + 1, (a, u) => by
      have h : xor a a = false := by cases a <;> rfl
      show (xor a a, bxor u u) = (false, bzero _)
      rw [h, bxor_self u]

theorem bxor_cancel_left {q : Nat} (u v : BV q) : bxor u (bxor u v) = v := by
  rw [← bxor_assoc, bxor_self, bxor_zero_left]

theorem bxor_cancel_right {q : Nat} (u v : BV q) : bxor (bxor u v) v = u := by
  rw [bxor_assoc, bxor_self, bxor_zero_right]

theorem bxor_eq_zero_iff : {q : Nat} → (u v : BV q) → (bxor u v = bzero q ↔ u = v)
  | 0,     (),     ()     => ⟨fun _ => rfl, fun _ => rfl⟩
  | q + 1, (a, u), (b, v) => by
      constructor
      · intro h
        have h1 : xor a b = false := congrArg Prod.fst h
        have h2 : bxor u v = bzero q := congrArg Prod.snd h
        have hab : a = b := by cases a <;> cases b <;> first | rfl | contradiction
        have huv : u = v := (bxor_eq_zero_iff u v).mp h2
        rw [hab, huv]
      · intro h; rw [h]; exact @bxor_self (q + 1) (b, v)

theorem bdot_symm : {q : Nat} → (u v : BV q) → bdot u v = bdot v u
  | 0,     (),     ()     => rfl
  | _ + 1, (a, u), (b, v) => by
      have h : (a && b) = (b && a) := by cases a <;> cases b <;> rfl
      show xor (a && b) (bdot u v) = xor (b && a) (bdot v u)
      rw [h, bdot_symm u v]

theorem bdot_zero_left : {q : Nat} → (u : BV q) → bdot (bzero q) u = false
  | 0,     ()     => rfl
  | _ + 1, (_, u) => by
      show xor (false && _) (bdot (bzero _) u) = false
      rw [bdot_zero_left u]; rfl

theorem bdot_zero_right {q : Nat} (u : BV q) : bdot u (bzero q) = false := by
  rw [bdot_symm, bdot_zero_left]

theorem bdot_xor_left : {q : Nat} → (u1 u2 v : BV q) →
    bdot (bxor u1 u2) v = xor (bdot u1 v) (bdot u2 v)
  | 0,     (),       (),       ()     => rfl
  | _ + 1, (a1, u1), (a2, u2), (b, v) => by
      show xor ((xor a1 a2) && b) (bdot (bxor u1 u2) v) =
           xor (xor (a1 && b) (bdot u1 v)) (xor (a2 && b) (bdot u2 v))
      rw [bdot_xor_left u1 u2 v]
      cases a1 <;> cases a2 <;> cases b <;> cases bdot u1 v <;> cases bdot u2 v <;> rfl

theorem bdot_xor_right {q : Nat} (u v1 v2 : BV q) :
    bdot u (bxor v1 v2) = xor (bdot u v1) (bdot u v2) := by
  rw [bdot_symm, bdot_xor_left, bdot_symm v1 u, bdot_symm v2 u]

/-- Exact summation over all 2^q elements of BV q. -/
def sumBV : (q : Nat) → (BV q → Int) → Int
  | 0,     f => f ()
  | q + 1, f => sumBV q (fun v => f (false, v)) + sumBV q (fun v => f (true, v))

theorem sumBV_congr : {q : Nat} → {f g : BV q → Int} →
    (∀ x : BV q, f x = g x) → sumBV q f = sumBV q g
  | 0,     _, _, h => h ()
  | q + 1, _, _, h => by
      simp only [sumBV]
      rw [sumBV_congr (fun v => h (false, v)), sumBV_congr (fun v => h (true, v))]

theorem sumBV_const_zero : (q : Nat) → sumBV q (fun _ => 0) = 0
  | 0     => rfl
  | q + 1 => by simp only [sumBV, sumBV_const_zero q]; rfl

theorem sumBV_scale : (q : Nat) → (c : Int) → (f : BV q → Int) →
    sumBV q (fun x => c * f x) = c * sumBV q f
  | 0,     _, _ => rfl
  | q + 1, c, f => by
      simp only [sumBV, sumBV_scale q c]
      exact (Int.mul_add c _ _).symm

theorem sumBV_add : {q : Nat} → (f g : BV q → Int) →
    sumBV q (fun x => f x + g x) = sumBV q f + sumBV q g
  | 0,     _, _ => rfl
  | q + 1, f, g => by
      simp only [sumBV, sumBV_add (fun v => f (false, v)) (fun v => g (false, v)),
                 sumBV_add (fun v => f (true, v)) (fun v => g (true, v))]
      omega

theorem sumBV_comm : {q1 q2 : Nat} → (f : BV q1 → BV q2 → Int) →
    sumBV q1 (fun x => sumBV q2 (fun y => f x y)) =
    sumBV q2 (fun y => sumBV q1 (fun x => f x y))
  | 0,      _,  _ => rfl
  | _ + 1, q2, f => by
      simp only [sumBV]
      rw [sumBV_comm (fun x y => f (false, x) y),
          sumBV_comm (fun x y => f (true, x) y),
          ← sumBV_add]

/-- Kronecker-delta collapsing sum over BV q for all q >= 0. -/
theorem sumBV_delta_all_q : {q : Nat} → (x0 : BV q) → (f : BV q → Int) →
    sumBV q (fun y => if y = x0 then f y else 0) = f x0
  | 0,     (),       f => rfl
  | q + 1, (b0, v0), f => by
      cases b0
      · show sumBV q (fun v => if ((false, v) : BV (q + 1)) = (false, v0) then f (false, v) else 0) +
             sumBV q (fun v => if ((true,  v) : BV (q + 1)) = (false, v0) then f (true,  v) else 0) =
             f (false, v0)
        have h0 : ∀ v : BV q, (if ((false, v) : BV (q + 1)) = (false, v0) then f (false, v) else 0) =
                              (if v = v0 then f (false, v) else 0) := by
          intro v
          by_cases hv : v = v0
          · subst hv; simp only [ite_true]
          · have hne : ((false, v) : BV (q + 1)) ≠ (false, v0) := fun h => hv (congrArg Prod.snd h)
            simp only [hne, hv, ite_false]
        have h1 : ∀ v : BV q, (if ((true, v) : BV (q + 1)) = (false, v0) then f (true, v) else 0) = 0 := by
          intro v
          have hne : ((true, v) : BV (q + 1)) ≠ (false, v0) := fun h => Bool.noConfusion (congrArg Prod.fst h)
          simp only [hne, ite_false]
        rw [sumBV_congr h0, sumBV_congr h1, sumBV_delta_all_q v0 (fun v => f (false, v)),
            sumBV_const_zero, Int.add_zero]
      · show sumBV q (fun v => if ((false, v) : BV (q + 1)) = (true, v0) then f (false, v) else 0) +
             sumBV q (fun v => if ((true,  v) : BV (q + 1)) = (true, v0) then f (true,  v) else 0) =
             f (true, v0)
        have h0 : ∀ v : BV q, (if ((false, v) : BV (q + 1)) = (true, v0) then f (false, v) else 0) = 0 := by
          intro v
          have hne : ((false, v) : BV (q + 1)) ≠ (true, v0) := fun h => Bool.noConfusion (congrArg Prod.fst h)
          simp only [hne, ite_false]
        have h1 : ∀ v : BV q, (if ((true, v) : BV (q + 1)) = (true, v0) then f (true, v) else 0) =
                              (if v = v0 then f (true, v) else 0) := by
          intro v
          by_cases hv : v = v0
          · subst hv; simp only [ite_true]
          · have hne : ((true, v) : BV (q + 1)) ≠ (true, v0) := fun h => hv (congrArg Prod.snd h)
            simp only [hne, hv, ite_false]
        rw [sumBV_congr h0, sumBV_congr h1, sumBV_const_zero,
            sumBV_delta_all_q v0 (fun v => f (true, v)), Int.zero_add]

theorem charSum_eq_all_q {q : Nat} (w : BV q) :
    sumBV q (fun x => pm1 (bdot x w)) = (if w = bzero q then (2 : Int) ^ q else 0) := by
  induction q with
  | zero => cases w; rfl
  | succ q ih =>
      by_cases hw0 : w = bzero (q + 1)
      · simp only [hw0, ite_true]
        show sumBV q (fun v => pm1 (xor (false && false) (bdot v (bzero q)))) +
             sumBV q (fun v => pm1 (xor (true && false) (bdot v (bzero q)))) =
             (2 : Int) ^ (q + 1)
        have h0 : ∀ v : BV q, pm1 (xor (false && false) (bdot v (bzero q))) = pm1 (bdot v (bzero q)) := by
          intro v; cases bdot v (bzero q) <;> rfl
        have h1 : ∀ v : BV q, pm1 (xor (true && false) (bdot v (bzero q))) = pm1 (bdot v (bzero q)) := by
          intro v; cases bdot v (bzero q) <;> rfl
        rw [sumBV_congr h0, sumBV_congr h1, ih (bzero q)]
        simp only [ite_true, Int.pow_succ]
        omega
      · simp only [hw0, ite_false]
        rcases w with ⟨bw, w'⟩
        cases bw
        · have hw' : w' ≠ bzero q := fun hz => hw0 (by rw [hz]; rfl)
          show sumBV q (fun v => pm1 (xor (false && false) (bdot v w'))) +
               sumBV q (fun v => pm1 (xor (true && false) (bdot v w'))) = 0
          have h0 : ∀ v : BV q, pm1 (xor (false && false) (bdot v w')) = pm1 (bdot v w') := by
            intro v; cases bdot v w' <;> rfl
          have h1 : ∀ v : BV q, pm1 (xor (true && false) (bdot v w')) = pm1 (bdot v w') := by
            intro v; cases bdot v w' <;> rfl
          rw [sumBV_congr h0, sumBV_congr h1, ih w']
          simp only [hw', ite_false]; rfl
        · show sumBV q (fun v => pm1 (xor (false && true) (bdot v w'))) +
               sumBV q (fun v => pm1 (xor (true && true) (bdot v w'))) = 0
          have h0 : ∀ v : BV q, pm1 (xor (false && true) (bdot v w')) = pm1 (bdot v w') := by
            intro v; cases bdot v w' <;> rfl
          have h1 : ∀ v : BV q, pm1 (xor (true && true) (bdot v w')) = (-1) * pm1 (bdot v w') := by
            intro v
            change pm1 (xor true (bdot v w')) = (-1) * pm1 (bdot v w')
            rw [pm1_xor]; rfl
          rw [sumBV_congr h0, sumBV_congr h1, sumBV_scale]
          omega

/-! ### 2. Isometric flat Weyl operator chart K_T and bridge to WCAtlas -/

/-- Matrix multiplication of 2^q x 2^q integer operators indexed by BV q. -/
def matMulBV {q : Nat} (T U : BV q → BV q → Int) (y x : BV q) : Int :=
  sumBV q (fun z => T y z * U z x)

/-- Identity matrix I_{2^q} on BV q. -/
def idMatBV {q : Nat} (y x : BV q) : Int :=
  if y = x then 1 else 0

/-- Weyl-Pauli generator (X_a Z_b)_{y, x} = delta_{y, x + a} * (-1)^{<b, x>_2}. -/
def pauliMat {q : Nat} (a b : BV q) (y x : BV q) : Int :=
  if y = bxor x a then pm1 (bdot b x) else 0

/-- Unscaled left Hadamard transform (sqrt(N) H_N T)_{u, x} = sum_y (-1)^{<u, y>_2} T_{y, x}. -/
def hadamardLeft {q : Nat} (T : BV q → BV q → Int) (u x : BV q) : Int :=
  sumBV q (fun y => pm1 (bdot u y) * T y x)

/-- Unscaled flat Weyl operator chart:
    K_T(u, x) = sqrt(N) * (-1)^{<u, x>_2} * (H_N T)_{u, x} = (-1)^{<u, x>_2} * sum_y (-1)^{<u, y>_2} T_{y, x}. -/
def weylChart {q : Nat} (T : BV q → BV q → Int) (u x : BV q) : Int :=
  pm1 (bdot u x) * hadamardLeft T u x

/-- Exact identity chart: K_{I}(u, x) = 1 across all (u, x) in (F_2^q)^2. -/
theorem weylChart_id_all_q {q : Nat} (u x : BV q) :
    weylChart idMatBV u x = 1 := by
  dsimp [weylChart, hadamardLeft, idMatBV]
  have hterm : ∀ y : BV q,
      pm1 (bdot u y) * (if y = x then (1 : Int) else 0) =
      (if y = x then pm1 (bdot u y) else 0) := by
    intro y
    by_cases hy : y = x
    · simp only [hy, ite_true, Int.mul_one]
    · simp only [hy, ite_false, Int.mul_zero]
  rw [sumBV_congr hterm, sumBV_delta_all_q x (fun y => pm1 (bdot u y)), pm1_sq]

/-- Exact Weyl-Pauli basis law & chirp bridge to WCAtlas:
    1) K_{X_a Z_b}(u, x) = (-1)^{<u, a>_2 + <b, x>_2} in {+-1} (Welch-flat pure 2D Walsh wave);
    2) Multiplying by the address chirp (-1)^{<u, x>_2} recovers the exact r=1 MUOFI
       carrier entry (-1)^{<u, x + a>_2 + <x, b>_2} of WCAtlas! -/
theorem weylChart_pauli_basis_and_chirp_bridge_all_q {q : Nat} (a b u x : BV q) :
    weylChart (pauliMat a b) u x = pm1 (xor (bdot u a) (bdot b x)) ∧
    pm1 (bdot u x) * weylChart (pauliMat a b) u x =
      pm1 (xor (bdot u (bxor x a)) (bdot x b)) := by
  have h1 : weylChart (pauliMat a b) u x = pm1 (xor (bdot u a) (bdot b x)) := by
    dsimp [weylChart, hadamardLeft, pauliMat]
    have hterm : ∀ y : BV q,
        pm1 (bdot u y) * (if y = bxor x a then pm1 (bdot b x) else 0) =
        (if y = bxor x a then pm1 (bdot u y) * pm1 (bdot b x) else 0) := by
      intro y
      by_cases hy : y = bxor x a
      · simp only [hy, ite_true]
      · simp only [hy, ite_false, Int.mul_zero]
    rw [sumBV_congr hterm, sumBV_delta_all_q (bxor x a), bdot_xor_right,
        pm1_xor (bdot u x) (bdot u a), ← Int.mul_assoc (pm1 (bdot u x)),
        ← Int.mul_assoc (pm1 (bdot u x)), pm1_sq, Int.one_mul, ← pm1_xor]
  refine ⟨h1, ?_⟩
  rw [h1, ← pm1_xor, bdot_xor_right, bdot_symm b x]
  cases bdot u x <;> cases bdot u a <;> cases bdot x b <;> rfl

private theorem pow2_mul_pow2 : (q : Nat) → (2 : Int) ^ q * (2 : Int) ^ q = (4 : Int) ^ q
  | 0     => rfl
  | q + 1 => by
      simp only [Int.pow_succ]
      have ih := pow2_mul_pow2 q
      calc ((2 : Int) ^ q * 2) * ((2 : Int) ^ q * 2)
          = (2 : Int) ^ q * (2 * ((2 : Int) ^ q * 2)) := Int.mul_assoc _ _ _
        _ = (2 : Int) ^ q * ((2 * (2 : Int) ^ q) * 2) := by rw [Int.mul_assoc 2]
        _ = (2 : Int) ^ q * (((2 : Int) ^ q * 2) * 2) := by rw [Int.mul_comm 2 ((2 : Int) ^ q)]
        _ = (2 : Int) ^ q * ((2 : Int) ^ q * 4) := by rw [Int.mul_assoc ((2 : Int) ^ q) 2 2]; rfl
        _ = ((2 : Int) ^ q * (2 : Int) ^ q) * 4 := (Int.mul_assoc _ _ _).symm
        _ = (4 : Int) ^ q * 4 := by rw [ih]

/-- Exact Parseval isometry / Frobenius biorthogonality of the Weyl chart for all q >= 0:
    <K_{X_{a1} Z_{b1}}, K_{X_{a2} Z_{b2}}> = 4^q * delta_{a1, a2} * delta_{b1, b2}. -/
theorem weylChart_parseval_biorthog_all_q {q : Nat} (a1 b1 a2 b2 : BV q) :
    sumBV q (fun u => sumBV q (fun x =>
      weylChart (pauliMat a1 b1) u x * weylChart (pauliMat a2 b2) u x)) =
      (if a1 = a2 ∧ b1 = b2 then (4 : Int) ^ q else 0) := by
  have hinner : ∀ u : BV q,
      sumBV q (fun x => weylChart (pauliMat a1 b1) u x * weylChart (pauliMat a2 b2) u x) =
        pm1 (bdot u (bxor a1 a2)) * (if b1 = b2 then (2 : Int) ^ q else 0) := by
    intro u
    have hprod : ∀ x : BV q,
        weylChart (pauliMat a1 b1) u x * weylChart (pauliMat a2 b2) u x =
          pm1 (bdot u (bxor a1 a2)) * pm1 (bdot x (bxor b1 b2)) := by
      intro x
      rw [(weylChart_pauli_basis_and_chirp_bridge_all_q a1 b1 u x).1,
          (weylChart_pauli_basis_and_chirp_bridge_all_q a2 b2 u x).1,
          ← pm1_xor]
      have hlin :
          xor (xor (bdot u a1) (bdot b1 x)) (xor (bdot u a2) (bdot b2 x)) =
          xor (bdot u (bxor a1 a2)) (bdot x (bxor b1 b2)) := by
        rw [bdot_xor_right u a1 a2, bdot_xor_right x b1 b2, bdot_symm b1 x, bdot_symm b2 x]
        cases bdot u a1 <;> cases bdot u a2 <;> cases bdot x b1 <;> cases bdot x b2 <;> rfl
      rw [hlin, pm1_xor]
    rw [sumBV_congr hprod, sumBV_scale, charSum_eq_all_q (bxor b1 b2)]
    by_cases hb : b1 = b2
    · rw [hb, bxor_self]; simp
    · have hne : bxor b1 b2 ≠ bzero q := fun hz => hb ((bxor_eq_zero_iff b1 b2).mp hz)
      simp [hb, hne]
  rw [sumBV_congr hinner]
  by_cases hb : b1 = b2
  · simp only [hb, ite_true]
    have hcomm : ∀ u : BV q,
        pm1 (bdot u (bxor a1 a2)) * (2 : Int) ^ q = (2 : Int) ^ q * pm1 (bdot u (bxor a1 a2)) :=
      fun _ => Int.mul_comm _ _
    rw [sumBV_congr hcomm, sumBV_scale, charSum_eq_all_q (bxor a1 a2)]
    by_cases ha : a1 = a2
    · rw [ha, bxor_self]; simp [pow2_mul_pow2 q]
    · have hne : bxor a1 a2 ≠ bzero q := fun hz => ha ((bxor_eq_zero_iff a1 a2).mp hz)
      simp [ha, hne]
  · simp only [hb, ite_false, and_false, Int.mul_zero, sumBV_const_zero]

/-! ### 3. Unpacking-free native right action & arbitrary-depth word execution -/

/-- General phase-polynomial monomial unitary U_{a, P} |x> = (-1)^{P(x)} |x + a>
    (including non-Clifford Reed-Muller gates of arbitrary degree t >= 3). -/
def phaseGateMat {q : Nat} (a : BV q) (P : BV q → Bool) (z x : BV q) : Int :=
  if z = bxor x a then pm1 (P x) else 0

/-- Symbolic all-q unpacking-free native right composition law on the Weyl chart:
    for ANY integer operator T, ANY shift a in F_2^q, and ANY Boolean phase function P,
      K_{T U_{a, P}}(u, x) = (-1)^{P(x) + <u, a>_2} * K_T(u, x + a). -/
theorem weylChart_phaseGate_right_all_q {q : Nat}
    (T : BV q → BV q → Int) (a : BV q) (P : BV q → Bool) (u x : BV q) :
    weylChart (matMulBV T (phaseGateMat a P)) u x =
      pm1 (xor (P x) (bdot u a)) * weylChart T u (bxor x a) := by
  have hcol : ∀ y : BV q,
      matMulBV T (phaseGateMat a P) y x = T y (bxor x a) * pm1 (P x) := by
    intro y
    dsimp [matMulBV, phaseGateMat]
    have hterm : ∀ z : BV q,
        T y z * (if z = bxor x a then pm1 (P x) else 0) =
        (if z = bxor x a then T y z * pm1 (P x) else 0) := by
      intro z
      by_cases hz : z = bxor x a
      · simp only [hz, ite_true]
      · simp only [hz, ite_false, Int.mul_zero]
    rw [sumBV_congr hterm, sumBV_delta_all_q (bxor x a)]
  dsimp [weylChart, hadamardLeft]
  have hhad : ∀ y : BV q,
      pm1 (bdot u y) * matMulBV T (phaseGateMat a P) y x =
        pm1 (P x) * (pm1 (bdot u y) * T y (bxor x a)) := by
    intro y
    rw [hcol y, ← Int.mul_assoc, Int.mul_comm _ (pm1 (P x))]
  rw [sumBV_congr hhad, sumBV_scale, pm1_xor, bdot_xor_right, pm1_xor]
  let S := sumBV q (fun y => pm1 (bdot u y) * T y (bxor x a))
  change pm1 (bdot u x) * (pm1 (P x) * S) =
         (pm1 (P x) * pm1 (bdot u a)) * ((pm1 (bdot u x) * pm1 (bdot u a)) * S)
  cases P x <;> cases bdot u x <;> cases bdot u a <;>
    dsimp [pm1] <;> omega

/-- A phase-polynomial gate specification (a, P) on q wires. -/
abbrev PhaseGate (q : Nat) := BV q × (BV q → Bool)

/-- Sequential operator product for a word w = [g_1, ..., g_L] (g_1 acts first on |x>). -/
def execWordMat {q : Nat} : List (PhaseGate q) → (BV q → BV q → Int)
  | []      => idMatBV
  | g :: ws => matMulBV (execWordMat ws) (phaseGateMat g.1 g.2)

/-- Accumulated net shift A_w = sum_j a_{i_j} in F_2^q. -/
def evalWordShift {q : Nat} : List (PhaseGate q) → BV q
  | []      => bzero q
  | g :: ws => bxor g.1 (evalWordShift ws)

/-- Accumulated path-translated phase polynomial Q_w(x) = sum_j P_{i_j}(x + A_{<j}). -/
def evalWordPhase {q : Nat} : List (PhaseGate q) → BV q → Bool
  | []      => fun _ => false
  | g :: ws => fun x => xor (g.2 x) (evalWordPhase ws (bxor x g.1))

/-- Symbolic all-q arbitrary-depth terminal Weyl-chart law:
    for ANY gate word w of ANY depth L = w.length, the terminal Weyl chart entry is
      K_{U_w}(u, x) = (-1)^{Q_w(x) + <u, A_w>_2}. -/
theorem weylChart_word_terminal_all_q {q : Nat} :
    (w : List (PhaseGate q)) → (u x : BV q) →
      weylChart (execWordMat w) u x =
        pm1 (xor (evalWordPhase w x) (bdot u (evalWordShift w)))
  | [], u, x => by
      simp only [execWordMat, evalWordPhase, evalWordShift, bdot_zero_right, weylChart_id_all_q]
      rfl
  | g :: ws, u, x => by
      simp only [execWordMat, evalWordPhase, evalWordShift]
      rw [weylChart_phaseGate_right_all_q, weylChart_word_terminal_all_q ws u (bxor x g.1),
          ← pm1_xor, bdot_xor_right]
      have hbool :
          xor (xor (g.2 x) (bdot u g.1)) (xor (evalWordPhase ws (bxor x g.1)) (bdot u (evalWordShift ws))) =
          xor (xor (g.2 x) (evalWordPhase ws (bxor x g.1))) (xor (bdot u g.1) (bdot u (evalWordShift ws))) := by
        cases g.2 x <;> cases bdot u g.1 <;>
          cases evalWordPhase ws (bxor x g.1) <;> cases bdot u (evalWordShift ws) <;> rfl
      rw [hbool]

/-! ### 4. Exact EDROH dual-rail transport without false CON collisions -/

def iabs (x : Int) : Int := if x < 0 then -x else x

def dualEncode (s p : Int) : Int × Int := (s + p, s - p)
def dualDecode2 (w : Int × Int) : Int × Int := (w.1 + w.2, w.1 - w.2)
def dualDefect2 (w : Int × Int) : Int := (dualDecode2 w).1 - iabs (dualDecode2 w).2

/-- Native dual-rail Weyl-chart update for U_{a, P}: address shift x -> x + a on both rails,
    followed by monotone rail swap iff P(x) + <u, a>_2 = 1. -/
def dualWeylStep {q : Nat} (W : BV q → BV q → Int × Int)
    (a : BV q) (P : BV q → Bool) (u x : BV q) : Int × Int :=
  let src := W u (bxor x a)
  if xor (P x) (bdot u a) then (src.2, src.1) else src

/-- Exact EDROH defect invariance under native Weyl-chart execution (zero false CON),
    contrasted with the dense matrix-product false-CON witness A = (1, 1), B = (1, -1)^T. -/
theorem edroh_weylChart_defect_transport_all_q {q : Nat}
    (W : BV q → BV q → Int × Int) (a : BV q) (P : BV q → Bool) (u x : BV q) :
    (dualDecode2 (dualWeylStep W a P u x)).1 = (dualDecode2 (W u (bxor x a))).1 ∧
    (dualDecode2 (dualWeylStep W a P u x)).2 =
      pm1 (xor (P x) (bdot u a)) * (dualDecode2 (W u (bxor x a))).2 ∧
    dualDefect2 (dualWeylStep W a P u x) = dualDefect2 (W u (bxor x a)) := by
  dsimp [dualWeylStep, dualDefect2, dualDecode2]
  rcases W u (bxor x a) with ⟨w1, w2⟩
  cases hbit : xor (P x) (bdot u a)
  · dsimp [pm1]
    refine ⟨rfl, by omega, rfl⟩
  · dsimp [pm1]
    refine ⟨by omega, by omega, ?_⟩
    have hneg : w2 - w1 = -(w1 - w2) := by omega
    rw [hneg]
    unfold iabs
    by_cases h1 : -(w1 - w2) < 0 <;> by_cases h2 : w1 - w2 < 0 <;>
      simp only [h1, h2, ite_true, ite_false] <;> omega

/-- Witness that naive certificate propagation |A| * |B| on general dense matrix products
    creates false CON defects even from conflict-free inputs: for A = [1, 1] and B = [1, -1]^T,
    |1|*|1| + |1|*|-1| = 2 whereas |1*1 + 1*(-1)| = 0 (defect 2 > 0 without multi-write conflict). -/
theorem dense_matmul_false_con_witness :
    let certProd := iabs 1 * iabs 1 + iabs 1 * iabs (-1)
    let valProd  := 1 * 1 + 1 * (-1 : Int)
    certProd = 2 ∧ valProd = 0 ∧ certProd - iabs valProd = 2 := by
  decide

end WeylChart
