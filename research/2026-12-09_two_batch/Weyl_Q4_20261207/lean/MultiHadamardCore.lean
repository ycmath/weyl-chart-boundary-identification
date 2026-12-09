import Std

/-!
Core Lean 4 lemmas for the multi-Hadamard extension.
Checked with Lean 4.36.0.  The source paper uses 4.35.0; compatibility with
that version is not asserted. No Mathlib, added axiom declarations, sorry
proofs, or native_decide. Standard kernel axioms are listed at the end.

This file proves finite-character and elimination ingredients.  It does NOT
claim a formal proof of the full rank theorem or the observation/gauge theorems.
-/

namespace MultiHadamard

def sign (b : Bool) : Int := if b then -1 else 1

theorem sign_xor (a b : Bool) :
    sign (Bool.xor a b) = sign a * sign b := by
  cases a <;> cases b <;> decide

theorem sign_square (a : Bool) : sign a * sign a = 1 := by
  cases a <;> decide

theorem sign_cancel_xor (a b : Bool) :
    sign a * sign (Bool.xor a b) = sign b := by
  cases a <;> cases b <;> decide

theorem sign_not (a : Bool) : sign (!a) = -sign a := by
  cases a <;> decide

theorem pair_cancellation (a : Bool) : sign a + sign (!a) = 0 := by
  cases a <;> decide

def sum1 (f : Bool → Int) : Int := f false + f true

def sum2 (f : Bool → Bool → Int) : Int :=
  f false false + f false true + f true false + f true true

theorem linear_elimination (a c : Bool) :
    sum1 (fun z => sign (Bool.xor c (a && z))) =
      if a then 0 else 2 * sign c := by
  cases a <;> cases c <;> decide

theorem quadratic_pair_elimination (a b c : Bool) :
    sum2 (fun s t =>
      sign (Bool.xor c (Bool.xor (s && t)
        (Bool.xor (a && s) (b && t))))) =
      2 * sign (Bool.xor c (a && b)) := by
  cases a <;> cases b <;> cases c <;> decide

-- This version explicitly allows the coefficients to depend on all remaining
-- variables.  It is the local correctness lemma for symbolic elimination.
theorem quadratic_pair_elimination_parametric {α : Type}
    (a b c : α → Bool) (v : α) :
    sum2 (fun s t =>
      sign (Bool.xor (c v) (Bool.xor (s && t)
        (Bool.xor (a v && s) (b v && t))))) =
      2 * sign (Bool.xor (c v) (a v && b v)) := by
  exact quadratic_pair_elimination (a v) (b v) (c v)

def Cube : Nat → Type
  | 0 => Unit
  | n + 1 => Bool × Cube n

def zero : (n : Nat) → Cube n
  | 0 => ()
  | n + 1 => (false, zero n)

def xor : (n : Nat) → Cube n → Cube n → Cube n
  | 0, _, _ => ()
  | n + 1, (a, x), (b, y) => (Bool.xor a b, xor n x y)

def dot : (n : Nat) → Cube n → Cube n → Bool
  | 0, _, _ => false
  | n + 1, (a, x), (b, y) => Bool.xor (a && b) (dot n x y)

def cubeSum : (n : Nat) → (Cube n → Int) → Int
  | 0, f => f ()
  | n + 1, f => cubeSum n (fun x => f (false, x)) +
      cubeSum n (fun x => f (true, x))

theorem cubeSum_add (n : Nat) (f g : Cube n → Int) :
    cubeSum n (fun x => f x + g x) = cubeSum n f + cubeSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [cubeSum, ih]
    omega

theorem cubeSum_mul_left (n : Nat) (a : Int) (f : Cube n → Int) :
    cubeSum n (fun x => a * f x) = a * cubeSum n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [cubeSum, ih, Int.mul_add]

theorem cubeSum_mul_right (n : Nat) (a : Int) (f : Cube n → Int) :
    cubeSum n (fun x => f x * a) = cubeSum n f * a := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [cubeSum, ih, Int.add_mul]

theorem cubeSum_neg (n : Nat) (f : Cube n → Int) :
    cubeSum n (fun x => -f x) = -cubeSum n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [cubeSum, ih]
    omega

theorem cubeSum_zero (n : Nat) : cubeSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cubeSum, ih]

theorem cubeSum_translate (n : Nat) (v : Cube n) (f : Cube n → Int) :
    cubeSum n (fun x => f (xor n x v)) = cubeSum n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases v with ⟨b, v⟩
    cases b
    · change (cubeSum n (fun x => f (false, xor n x v)) +
        cubeSum n (fun x => f (true, xor n x v))) = _
      rw [ih v (fun x => f (false, x)), ih v (fun x => f (true, x))]
      rfl
    · change (cubeSum n (fun x => f (true, xor n x v)) +
        cubeSum n (fun x => f (false, xor n x v))) = _
      rw [ih v (fun x => f (true, x)), ih v (fun x => f (false, x))]
      exact Int.add_comm _ _

theorem xor_comm (n : Nat) (u v : Cube n) : xor n u v = xor n v u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases u with ⟨a, u⟩
    rcases v with ⟨b, v⟩
    simp only [xor, Bool.xor_comm, ih]
    rfl

theorem cubeSum_swap (n m : Nat) (f : Cube n → Cube m → Int) :
    cubeSum n (fun x => cubeSum m (fun y => f x y)) =
      cubeSum m (fun y => cubeSum n (fun x => f x y)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [cubeSum]
    rw [ih (fun x y => f (false, x) y), ih (fun x y => f (true, x) y)]
    exact (cubeSum_add m _ _).symm

theorem cubeSum_correlation (n : Nat) (f g : Cube n → Int) :
    cubeSum n (fun v => cubeSum n (fun x => f x * g (xor n x v))) =
      cubeSum n f * cubeSum n g := by
  rw [cubeSum_swap]
  have hinner : ∀ x : Cube n,
      cubeSum n (fun v => f x * g (xor n x v)) = f x * cubeSum n g := by
    intro x
    rw [cubeSum_mul_left]
    have ht : cubeSum n (fun v => g (xor n x v)) = cubeSum n g := by
      simp only [xor_comm n x]
      exact cubeSum_translate n x g
    rw [ht]
  simp only [hinner]
  exact cubeSum_mul_right n (cubeSum n g) f

theorem walsh_square_autocorrelation (n : Nat) (f : Cube n → Bool) :
    cubeSum n (fun x => sign (f x)) * cubeSum n (fun x => sign (f x)) =
      cubeSum n (fun v => cubeSum n (fun x =>
        sign (Bool.xor (f x) (f (xor n x v))))) := by
  simp only [sign_xor]
  exact (cubeSum_correlation n (fun x => sign (f x))
    (fun x => sign (f x))).symm

theorem translated_sign_cancellation (n : Nat) (v : Cube n)
    (f : Cube n → Bool)
    (h : ∀ x, f (xor n x v) = !(f x)) :
    cubeSum n (fun x => sign (f x)) = 0 := by
  have ht := cubeSum_translate n v (fun x => sign (f x))
  have hn : cubeSum n (fun x => sign (f (xor n x v))) =
      -cubeSum n (fun x => sign (f x)) := by
    simp only [h, sign_not]
    exact cubeSum_neg n (fun x => sign (f x))
  omega

theorem radical_obstruction_cancels (n : Nat) (v : Cube n)
    (f : Cube n → Bool)
    (hrad : ∀ x, f (xor n x v) =
      Bool.xor (f x) (Bool.xor (f v) (f (zero n))))
    (hobs : Bool.xor (f v) (f (zero n)) = true) :
    cubeSum n (fun x => sign (f x)) = 0 := by
  apply translated_sign_cancellation n v f
  intro x
  rw [hrad x, hobs]
  cases f x <;> rfl

def isZero : (n : Nat) → Cube n → Bool
  | 0, _ => true
  | n + 1, (a, x) => (!a) && isZero n x

theorem cube_character_orthogonality (n : Nat) (u : Cube n) :
    cubeSum n (fun x => sign (dot n u x)) =
      if isZero n u then (2 : Int)^n else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases u with ⟨a, u⟩
    cases a
    · simp only [cubeSum, dot, Bool.false_and, Bool.false_xor]
      rw [ih u]
      cases hz : isZero n u <;> simp [isZero, hz, Int.pow_succ]
      omega
    · simp only [cubeSum, dot, Bool.true_and, Bool.false_xor]
      have hs : ∀ x : Cube n,
          sign (Bool.xor true (dot n u x)) = -sign (dot n u x) := by
        intro x
        cases dot n u x <;> decide
      simp only [hs, cubeSum_neg]
      simp [isZero]
      omega

-- General squared Gauss-sum identity. `b v` is the polar linear functional
-- represented in the standard dot-product coordinates. Linearity of b is
-- not assumed here: the stated derivative identity is the exact hypothesis.
-- The remaining rank/nullity step is deliberately left to the written plan.
theorem quadratic_sum_square (n : Nat) (f : Cube n → Bool)
    (b : Cube n → Cube n)
    (hder : ∀ x v, f (xor n x v) =
      Bool.xor (f x) (Bool.xor (Bool.xor (f v) (f (zero n)))
        (dot n (b v) x))) :
    cubeSum n (fun x => sign (f x)) * cubeSum n (fun x => sign (f x)) =
      cubeSum n (fun v =>
        if isZero n (b v) then
          sign (Bool.xor (f v) (f (zero n))) * (2 : Int)^n
        else 0) := by
  rw [walsh_square_autocorrelation]
  have hinner : ∀ v : Cube n,
      cubeSum n (fun x => sign (Bool.xor (f x) (f (xor n x v)))) =
      if isZero n (b v) then
        sign (Bool.xor (f v) (f (zero n))) * (2 : Int)^n else 0 := by
    intro v
    have hs : ∀ x : Cube n,
        sign (Bool.xor (f x) (f (xor n x v))) =
        sign (Bool.xor (f v) (f (zero n))) * sign (dot n (b v) x) := by
      intro x
      rw [hder x v]
      rw [sign_xor (f x), sign_cancel_xor]
      exact sign_xor _ _
    simp only [hs]
    rw [cubeSum_mul_left, cube_character_orthogonality]
    cases isZero n (b v) <;> simp
  simp only [hinner]

def triangle (a b c : Bool) : Bool :=
  Bool.xor (a && b) (Bool.xor (a && c) (b && c))

def cubeSum3 (f : Bool → Bool → Bool → Int) : Int :=
  sum2 (fun a b => f a b false) + sum2 (fun a b => f a b true)

-- A quadratic ANF can be nonzero on the radical of its polar form.
theorem triangle_at_radical : triangle true true true = true := by decide

theorem triangle_radical_translation (a b c : Bool) :
    triangle (!a) (!b) (!c) = !(triangle a b c) := by
  cases a <;> cases b <;> cases c <;> decide

theorem triangle_polar_radical (a b c : Bool) :
    Bool.xor (triangle (!a) (!b) (!c))
      (Bool.xor (triangle a b c) (triangle true true true)) = false := by
  cases a <;> cases b <;> cases c <;> decide

theorem triangle_zero_walsh :
    cubeSum3 (fun a b c => sign (triangle a b c)) = 0 := by decide

theorem triangle_shifted_walsh :
    cubeSum3 (fun a b c => sign (Bool.xor a (triangle a b c))) = 4 := by
  decide

theorem cubic_walsh_zero :
    cubeSum3 (fun a b c => sign (a && b && c)) = 6 := by decide

theorem cubic_walsh_nonzero (u v w : Bool)
    (h : (u, v, w) ≠ (false, false, false)) :
    let s := cubeSum3 (fun a b c => sign (Bool.xor (a && b && c)
      (Bool.xor (u && a) (Bool.xor (v && b) (w && c)))))
    s = 2 ∨ s = -2 := by
  cases u <;> cases v <;> cases w <;> simp_all [cubeSum3, sum2, sign]

end MultiHadamard

#print axioms MultiHadamard.sign_xor
#print axioms MultiHadamard.sign_square
#print axioms MultiHadamard.sign_cancel_xor
#print axioms MultiHadamard.sign_not
#print axioms MultiHadamard.pair_cancellation
#print axioms MultiHadamard.linear_elimination
#print axioms MultiHadamard.quadratic_pair_elimination
#print axioms MultiHadamard.quadratic_pair_elimination_parametric
#print axioms MultiHadamard.cubeSum_add
#print axioms MultiHadamard.cubeSum_mul_left
#print axioms MultiHadamard.cubeSum_mul_right
#print axioms MultiHadamard.cubeSum_neg
#print axioms MultiHadamard.cubeSum_zero
#print axioms MultiHadamard.cubeSum_translate
#print axioms MultiHadamard.xor_comm
#print axioms MultiHadamard.cubeSum_swap
#print axioms MultiHadamard.cubeSum_correlation
#print axioms MultiHadamard.walsh_square_autocorrelation
#print axioms MultiHadamard.translated_sign_cancellation
#print axioms MultiHadamard.radical_obstruction_cancels
#print axioms MultiHadamard.cube_character_orthogonality
#print axioms MultiHadamard.quadratic_sum_square
#print axioms MultiHadamard.triangle_at_radical
#print axioms MultiHadamard.triangle_radical_translation
#print axioms MultiHadamard.triangle_polar_radical
#print axioms MultiHadamard.triangle_zero_walsh
#print axioms MultiHadamard.triangle_shifted_walsh
#print axioms MultiHadamard.cubic_walsh_zero
#print axioms MultiHadamard.cubic_walsh_nonzero
