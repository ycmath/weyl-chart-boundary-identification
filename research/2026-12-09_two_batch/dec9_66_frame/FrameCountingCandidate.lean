import Mathlib

/-!
Arithmetic end of the p = 66 geometry proof.
The inputs record rank demand and multiplicity after fixing one first transcript.
The set-action, rank, and certificate-reflection steps are stated in PROOF_KO.md.
-/

namespace Weyl82

/-- At most one candidate is measured at each address off the shared
hyperplane, and each of four candidates needs four such evaluations. -/
theorem four_translations (n : ℕ) (h : 4 * 4 ≤ n) : 15 < n := by
  omega

/-- Up to k useful common-plane increments per candidate, and at most two
of four surviving candidates per noncommon read. -/
theorem four_survivors (r k t : ℕ) (hr : r ≤ 2) (hk : k + r ≤ 4)
    (demand : 4 * (11-r) ≤ 4*k + 2*t) : 15 < k+t := by
  omega

/-- The corresponding bound for all six permutation candidates. -/
theorem six_survivors (r k t : ℕ) (hr : r ≤ 3) (hk : k + r ≤ 4)
    (demand : 6 * (11-r) ≤ 6*k + 2*t) : 21 < k+t := by
  omega

/-- Parseval and integrality force every occupied output to be simple. -/
theorem strip_second_moment (moment : ℕ) (sum_lb : 12 ≤ moment)
    (parseval_bound : 16*moment ≤ 12^2 + 15*2^2) : moment=12 := by
  omega

end Weyl82
