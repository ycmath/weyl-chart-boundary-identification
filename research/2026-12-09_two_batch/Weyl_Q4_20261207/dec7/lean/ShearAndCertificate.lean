import Std

/- Candidate arithmetic kernels for the December 7 finite proof.
   Their mathematical premises are proved in the companion report.
   This added file has not been checked by a Lean kernel in this release. -/
namespace WeylFour

/-- Shared rank s costs at least s-r new addresses. Outside the fixed
    flat, any address helps at most half the family. -/
theorem balancedBound (D r c s t b : Nat)
    (fixed : s ≤ c) (incidence : 2 * D ≤ 2 * s + t)
    (budget : s + t ≤ b + r) : 2 * D ≤ b + r + c := by
  omega

theorem fourShears (b : Nat) (h : 2 * 11 ≤ b + 4 + 4) : 14 ≤ b := by
  omega

theorem eightShears (b : Nat) (h : 2 * 11 ≤ b + 2 + 2) : 18 ≤ b := by
  omega

/-- Exact ceiling step after integer coverage weights and the address
    overload corrections have been summed. -/
theorem zeroReply (n : Nat) (h : 115011364 ≤ 1000000 * n) : 116 ≤ n := by
  omega

/-- Integer separator after evaluating the minimum column coefficient
    separately on probability mass and two cell-count distributions. -/
theorem noMarkedDistribution (weighted lower rhs : Int)
    (hLower : lower ≤ weighted) (hUpper : weighted ≤ rhs)
    (gap : rhs < lower) : False := by
  omega

end WeylFour
