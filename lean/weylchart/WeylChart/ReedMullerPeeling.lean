/-
  WeylChart.ReedMullerPeeling — Symbolic all-q Boolean algebraic normal form (ANF)
  Moebius transform, exact involution mu(mu(f)) = f, Reed-Muller spaces RM(t, q),
  determination by Hamming-weight <= t probes, and the Shift Top-Degree Invariance
  Theorem: translating P(x) -> P(x + a) preserves RM(d, q) and acts as the identity
  on all top-degree ANF coefficients of weight d (so P(x + a) + P(x) in RM(d - 1, q)).

  Core Lean 4 only (no mathlib, no sorry, no native_decide, no Classical.choice).
-/
import WeylChart.PhasePolyChart

namespace WeylChart

/-! ### 1. Subcube partial order, Hamming weight, and recursive Boolean Moebius transform -/

/-- Bitwise subset order y <= x on BV q (true iff every 1-bit of y is also 1 in x). -/
def bsub : {q : Nat} → BV q → BV q → Bool
  | 0,     (),     ()     => true
  | _ + 1, (a, u), (b, v) => ((!a) || b) && bsub u v

/-- Hamming weight |x| in {0, ..., q} of a bit-vector x in BV q. -/
def bweight : {q : Nat} → BV q → Nat
  | 0,     ()     => 0
  | _ + 1, (a, u) => (if a then 1 else 0) + bweight u

theorem bweight_bzero : (q : Nat) → bweight (bzero q) = 0
  | 0     => rfl
  | q + 1 => by simp only [bzero, bweight, bweight_bzero q]; rfl

theorem bweight_eq_zero_iff : {q : Nat} → (y : BV q) → (bweight y = 0 ↔ y = bzero q)
  | 0,     ()     => ⟨fun _ => rfl, fun _ => rfl⟩
  | q + 1, (b, u) => by
      cases b
      · dsimp [bweight, bzero]
        rw [Nat.zero_add, bweight_eq_zero_iff u]
        exact ⟨fun h => by rw [h], fun h => congrArg Prod.snd h⟩
      · dsimp [bweight, bzero]
        exact ⟨fun h => by omega, fun h => Bool.noConfusion (congrArg Prod.fst h)⟩

theorem bweight_le_of_bsub : {q : Nat} → (y x : BV q) →
    bsub y x = true → bweight y ≤ bweight x
  | 0,     (),     (),     _ => Nat.le_refl 0
  | _ + 1, (a, u), (b, v), h => by
      simp only [bsub, Bool.and_eq_true] at h
      have ih := bweight_le_of_bsub u v h.2
      cases a <;> cases b
      · dsimp [bweight]; omega
      · dsimp [bweight]; omega
      · cases h.1
      · dsimp [bweight]; omega

/-- Recursive Boolean Moebius / ANF transform over F_2^q:
    (moebius f)(s) = xor_{y <= s} f(y). -/
def moebius : {q : Nat} → (BV q → Bool) → (BV q → Bool)
  | 0,     f, ()         => f ()
  | _ + 1, f, (false, s) => moebius (fun v => f (false, v)) s
  | _ + 1, f, (true,  s) => xor (moebius (fun v => f (false, v)) s)
                                (moebius (fun v => f (true,  v)) s)

/-- Exact F_2-linearity of the Boolean Moebius transform for all q >= 0. -/
theorem moebius_xor_all_q : {q : Nat} → (f g : BV q → Bool) → (s : BV q) →
    moebius (fun x => xor (f x) (g x)) s = xor (moebius f s) (moebius g s)
  | 0,     _, _, ()         => rfl
  | _ + 1, f, g, (false, s) =>
      moebius_xor_all_q (fun v => f (false, v)) (fun v => g (false, v)) s
  | _ + 1, f, g, (true,  s) => by
      simp only [moebius]
      rw [moebius_xor_all_q (fun v => f (false, v)) (fun v => g (false, v)) s,
          moebius_xor_all_q (fun v => f (true,  v)) (fun v => g (true,  v)) s]
      cases moebius (fun v => f (false, v)) s <;>
        cases moebius (fun v => g (false, v)) s <;>
        cases moebius (fun v => f (true,  v)) s <;>
        cases moebius (fun v => g (true,  v)) s <;> rfl

theorem moebius_const_false_all_q : {q : Nat} → (s : BV q) →
    moebius (fun _ : BV q => false) s = false
  | 0,     ()         => rfl
  | _ + 1, (false, s) => moebius_const_false_all_q s
  | _ + 1, (true,  s) => by
      simp only [moebius, moebius_const_false_all_q s]
      rfl

theorem moebius_const_all_q : {q : Nat} → (c : Bool) → (s : BV q) →
    moebius (fun _ : BV q => c) s = (if s = bzero q then c else false)
  | 0,     c, ()         => rfl
  | q + 1, c, s0 => by
      rcases s0 with ⟨bs, s⟩
      cases bs
      · dsimp only [moebius]
        rw [moebius_const_all_q c s]
        by_cases hs : s = bzero q
        · subst hs
          have hz : ((false, bzero q) : BV (q + 1)) = bzero (q + 1) := rfl
          simp only [hz, ite_true]
        · have hne : ((false, s) : BV (q + 1)) ≠ bzero (q + 1) :=
            fun h => hs (congrArg Prod.snd h)
          simp only [hs, hne, ite_false]
      · dsimp only [moebius]
        have hne : ((true, s) : BV (q + 1)) ≠ bzero (q + 1) :=
          fun h => Bool.noConfusion (congrArg Prod.fst h)
        simp only [hne, ite_false]
        cases moebius (fun _ : BV q => c) s <;> rfl

/-- Subcube locality of Moebius coefficients: moebius f s depends exclusively on
    values f(y) at subcube points y <= s (`bsub y s = true`). -/
theorem moebius_subcube_congr_all_q : {q : Nat} → {f g : BV q → Bool} → (s : BV q) →
    (∀ y : BV q, bsub y s = true → f y = g y) →
    moebius f s = moebius g s
  | 0,     _, _, (),         h => h () rfl
  | _ + 1, f, g, (false, s), h => by
      simp only [moebius]
      apply moebius_subcube_congr_all_q s
      intro v hv
      exact h (false, v) (by simp [bsub, hv])
  | _ + 1, f, g, (true,  s), h => by
      simp only [moebius]
      have h0 : moebius (fun v => f (false, v)) s = moebius (fun v => g (false, v)) s :=
        moebius_subcube_congr_all_q s (fun v hv => h (false, v) (by simp [bsub, hv]))
      have h1 : moebius (fun v => f (true,  v)) s = moebius (fun v => g (true,  v)) s :=
        moebius_subcube_congr_all_q s (fun v hv => h (true,  v) (by simp [bsub, hv]))
      rw [h0, h1]

/-- Symbolic all-q Boolean Moebius Involution Theorem:
    moebius(moebius(f)) = f identically on all functions f : F_2^q -> F_2! -/
theorem moebius_involution_all_q : {q : Nat} → (f : BV q → Bool) → (x : BV q) →
    moebius (moebius f) x = f x
  | 0,     f, ()         => rfl
  | _ + 1, f, (false, x) => by
      change moebius (moebius (fun v => f (false, v))) x = f (false, x)
      exact moebius_involution_all_q (fun v => f (false, v)) x
  | _ + 1, f, (true,  x) => by
      change xor (moebius (moebius (fun v => f (false, v))) x)
                 (moebius (fun s => xor (moebius (fun v => f (false, v)) s)
                                        (moebius (fun v => f (true,  v)) s)) x) = f (true, x)
      rw [moebius_xor_all_q,
          moebius_involution_all_q (fun v => f (false, v)) x,
          moebius_involution_all_q (fun v => f (true,  v)) x]
      cases f (false, x) <;> cases f (true, x) <;> rfl

/-! ### 2. Reed-Muller spaces RM(t, q) and low-weight probe determination -/

/-- A Boolean function P : F_2^q -> F_2 belongs to RM(t, q) (algebraic degree <= t)
    iff all Moebius/ANF coefficients of Hamming weight > t vanish. -/
def isRM {q : Nat} (t : Nat) (P : BV q → Bool) : Prop :=
  ∀ s : BV q, t < bweight s → moebius P s = false

/-- Symbolic all-q Low-Weight Probe Uniqueness Theorem for RM(t, q):
    any two polynomials P1, P2 in RM(t, q) that agree on the D_t = sum_{l=0}^t (q choose l)
    inputs of Hamming weight <= t are identically equal on ALL 2^q inputs! -/
theorem rm_determined_by_low_weight_probes_all_q {q : Nat} (t : Nat)
    (P1 P2 : BV q → Bool)
    (h1 : isRM t P1) (h2 : isRM t P2)
    (hlow : ∀ x : BV q, bweight x ≤ t → P1 x = P2 x) :
    ∀ x : BV q, P1 x = P2 x := by
  have hmoeb : ∀ s : BV q, moebius P1 s = moebius P2 s := by
    intro s
    by_cases hle : bweight s ≤ t
    · apply moebius_subcube_congr_all_q s
      intro y hy
      exact hlow y (Nat.le_trans (bweight_le_of_bsub y s hy) hle)
    · have hgt : t < bweight s := by omega
      rw [h1 s hgt, h2 s hgt]
  intro x
  rw [← moebius_involution_all_q P1 x, ← moebius_involution_all_q P2 x]
  exact moebius_subcube_congr_all_q x (fun s _ => hmoeb s)

/-! ### 3. Symbolic all-q Shift Top-Degree Invariance & Degree-Drop Theorem -/

private theorem rm_zero_eq_const {q : Nat} (P : BV q → Bool) (h0 : isRM 0 P) (x : BV q) :
    P x = P (bzero q) := by
  apply rm_determined_by_low_weight_probes_all_q 0 P (fun _ => P (bzero q)) h0
  · intro s hs
    rw [moebius_const_all_q]
    have hne : s ≠ bzero q := by
      intro heq
      rw [heq, bweight_bzero q] at hs
      omega
    simp only [hne, ite_false]
  · intro y hy
    have hz : y = bzero q := (bweight_eq_zero_iff y).mp (by omega)
    rw [hz]

/-- Simultaneous all-q, all-degree Shift Invariance & Top-Degree Identity Theorem:
    for ANY P in RM(d, q) and ANY translation a in F_2^q:
      1. The translated polynomial x |-> P(x + a) still lies in RM(d, q);
      2. Every top-degree ANF coefficient of weight |s| = d is strictly invariant:
           moebius(x |-> P(x + a))(s) = moebius(P)(s). -/
theorem shift_rm_and_top_degree_all_q :
    {q : Nat} → (d : Nat) → (P : BV q → Bool) → (a : BV q) →
      isRM d P →
      isRM d (fun x => P (bxor x a)) ∧
      (∀ s : BV q, bweight s = d → moebius (fun x => P (bxor x a)) s = moebius P s)
  | 0, d, P, (), hP => by
      refine ⟨hP, fun s _ => rfl⟩
  | q + 1, 0, P, a, hP => by
      have hconst : ∀ x : BV (q + 1), P (bxor x a) = P x := by
        intro x
        rw [rm_zero_eq_const P hP (bxor x a), rm_zero_eq_const P hP x]
      have hmoeb : ∀ s : BV (q + 1), moebius (fun x => P (bxor x a)) s = moebius P s :=
        fun s => moebius_subcube_congr_all_q s (fun y _ => hconst y)
      exact ⟨fun s hs => by rw [hmoeb s]; exact hP s hs, fun s _ => hmoeb s⟩
  | q + 1, d + 1, P, (a0, a'), hP => by
      let P0 : BV q → Bool := fun v => P (false, v)
      let P1 : BV q → Bool := fun v => xor (P (false, v)) (P (true, v))
      have hP0 : isRM (d + 1) P0 := by
        intro s hs
        exact hP (false, s) (by simp only [bweight, Bool.false_eq_true, ite_false, Nat.zero_add]; exact hs)
      have hP1 : isRM d P1 := by
        intro s hs
        have htop := hP (true, s) (by simp only [bweight, ite_true]; omega)
        simp only [moebius] at htop
        rw [← moebius_xor_all_q] at htop
        exact htop
      obtain ⟨ih0_rm, ih0_top⟩ := shift_rm_and_top_degree_all_q (d + 1) P0 a' hP0
      obtain ⟨ih1_rm, ih1_top⟩ := shift_rm_and_top_degree_all_q d P1 a' hP1
      cases a0
      · -- Head shift bit a0 = false: branches stay unswapped
        have hbr0 : ∀ s : BV q,
            moebius (fun x => P (bxor x (false, a'))) (false, s) =
            moebius (fun v => P0 (bxor v a')) s := fun _ => rfl
        have hbr1 : ∀ s : BV q,
            moebius (fun x => P (bxor x (false, a'))) (true, s) =
            moebius (fun v => P1 (bxor v a')) s := by
          intro s
          simp only [moebius]
          exact (moebius_xor_all_q (fun v => P (false, bxor v a')) (fun v => P (true, bxor v a')) s).symm
        refine ⟨?_, ?_⟩
        · intro ⟨bs, s⟩ hs
          cases bs
          · rw [hbr0 s]
            exact ih0_rm s (by simp only [bweight, Bool.false_eq_true, ite_false, Nat.zero_add] at hs; exact hs)
          · rw [hbr1 s]
            exact ih1_rm s (by simp only [bweight, ite_true] at hs; omega)
        · intro ⟨bs, s⟩ hs
          cases bs
          · rw [hbr0 s, ih0_top s (by simp only [bweight, Bool.false_eq_true, ite_false, Nat.zero_add] at hs; exact hs)]
            rfl
          · rw [hbr1 s, ih1_top s (by simp only [bweight, ite_true] at hs; omega)]
            simp only [moebius]
            exact moebius_xor_all_q (fun v => P (false, v)) (fun v => P (true, v)) s
      · -- Head shift bit a0 = true: false <-> true branches swap, adding P1 to P0!
        have hswap0 : ∀ v : BV q, P (bxor (false, v) (true, a')) = xor (P0 (bxor v a')) (P1 (bxor v a')) := by
          intro v
          change P (true, bxor v a') = xor (P (false, bxor v a')) (xor (P (false, bxor v a')) (P (true, bxor v a')))
          cases P (false, bxor v a') <;> cases P (true, bxor v a') <;> rfl
        have hswap1 : ∀ v : BV q, P (bxor (true, v) (true, a')) = P0 (bxor v a') := fun _ => rfl
        have hbr0 : ∀ s : BV q,
            moebius (fun x => P (bxor x (true, a'))) (false, s) =
            xor (moebius (fun v => P0 (bxor v a')) s) (moebius (fun v => P1 (bxor v a')) s) := by
          intro s
          change moebius (fun v => P (bxor (false, v) (true, a'))) s = _
          rw [moebius_subcube_congr_all_q s (fun v _ => hswap0 v), moebius_xor_all_q]
        have hbr1 : ∀ s : BV q,
            moebius (fun x => P (bxor x (true, a'))) (true, s) =
            moebius (fun v => P1 (bxor v a')) s := by
          intro s
          change xor (moebius (fun v => P (bxor (false, v) (true, a'))) s)
                     (moebius (fun v => P (bxor (true,  v) (true, a'))) s) = _
          rw [moebius_subcube_congr_all_q s (fun v _ => hswap0 v),
              moebius_subcube_congr_all_q s (fun v _ => hswap1 v),
              moebius_xor_all_q]
          cases moebius (fun v => P0 (bxor v a')) s <;>
            cases moebius (fun v => P1 (bxor v a')) s <;> rfl
        refine ⟨?_, ?_⟩
        · intro ⟨bs, s⟩ hs
          cases bs
          · simp only [bweight, Bool.false_eq_true, ite_false, Nat.zero_add] at hs
            rw [hbr0 s, ih0_rm s hs, ih1_rm s (by omega)]
            rfl
          · simp only [bweight, ite_true] at hs
            rw [hbr1 s]
            exact ih1_rm s (by omega)
        · intro ⟨bs, s⟩ hs
          cases bs
          · simp only [bweight, Bool.false_eq_true, ite_false, Nat.zero_add] at hs
            -- P1 has degree <= d < d + 1 = bweight s, so its shifted Moebius coeff vanishes!
            rw [hbr0 s, ih0_top s hs, ih1_rm s (by omega), Bool.xor_false]
            rfl
          · simp only [bweight, ite_true] at hs
            rw [hbr1 s, ih1_top s (by omega)]
            simp only [moebius]
            exact moebius_xor_all_q (fun v => P (false, v)) (fun v => P (true, v)) s

/-- Corollary (Directional Derivative Degree Drop): for every P in RM(d + 1, q) and
    every shift a in F_2^q, the directional difference x |-> P(x + a) + P(x) lies
    strictly in RM(d, q)! -/
theorem directional_derivative_degree_drop_all_q {q : Nat} (d : Nat)
    (P : BV q → Bool) (a : BV q) (hP : isRM (d + 1) P) :
    isRM d (fun x => xor (P (bxor x a)) (P x)) := by
  obtain ⟨hshift_rm, hshift_top⟩ := shift_rm_and_top_degree_all_q (d + 1) P a hP
  intro s hs
  rw [moebius_xor_all_q]
  by_cases heq : bweight s = d + 1
  · rw [hshift_top s heq]
    cases moebius P s <;> rfl
  · have hgt : d + 1 < bweight s := by omega
    rw [hshift_rm s hgt, hP s hgt]
    rfl

end WeylChart
