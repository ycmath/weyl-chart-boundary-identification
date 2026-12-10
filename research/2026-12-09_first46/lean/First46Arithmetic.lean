import Mathlib

/-!
Candidate only: this file was not compiled in the producing environment.
It certifies a finite arithmetic consequence of the supplied hit-lower table;
it does not prove the table, the geometric lemmas, or the query theorem.
-/
namespace Weyl.First46

def hitLower (m : Nat) : Nat :=
  match m with
  | 9 => 382
  | 10 => 744
  | 11 => 992
  | 12 => 969
  | 13 => 967
  | 14 => 1030
  | 15 => 1014
  | 16 => 1000
  | 17 => 1016
  | _ => 0

def numericFeasible (a b : Nat) : Prop :=
  36 * a + 43 * b ≤ 720 ∧
  3 * ((13 + b + a / 2 + 3) / 4) ≤ 2 * b ∧
  hitLower (a + b) ≤ 96 * a + 40 * b

instance (a b : Nat) : Decidable (numericFeasible a b) :=
  by
    unfold numericFeasible
    infer_instance

-- Bounds a≤20 and b≤16 follow separately from the phase average inequality.
-- This finite lemma remains uncompiled and is provided as a formalization target.
theorem remaining_numeric_case :
    ∀ a : Fin 21, ∀ b : Fin 17,
      numericFeasible a.val b.val → a.val = 6 ∧ b.val = 11 := by
  native_decide

theorem equality_numbers :
    96 * 6 + 40 * 11 = 1016 ∧
    2 * Nat.choose 17 2 + 3 * (384 - Nat.choose 17 2) = 1016 ∧
    Nat.choose 17 2 = 136 := by
  decide

end Weyl.First46
