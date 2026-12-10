import Std.Tactic

/- Arithmetic interfaces for a future formalization. The hypotheses in
   intervalClosed and fourSurvivors identify the unformalized combinatorics. -/
namespace WeylTwoBatch

theorem intervalClosed (n : Nat) (lower : 81 < n) (upper : n ≤ 82) : n = 82 := by
  omega

theorem squareContradiction (s : Int) (lower : 1306 ≤ s) (upper : s ≤ 1276) : False := by
  omega

theorem fourSurvivors (common outside : Nat)
    (commonRank : common ≤ 2)
    (rankDemand : 36 ≤ 4 * common + 2 * outside) :
    16 ≤ common + outside := by
  omega

theorem fourDisjointResiduals (outside : Nat) (demand : 4 * 4 ≤ outside) :
    15 < outside := by omega

theorem frameCoverage (inside outside : Nat)
    (small : outside ≤ 2) (three : inside + outside = 3) (oneOutside : 1 ≤ outside) :
    12 * inside + 8 * outside < 35 := by omega

end WeylTwoBatch
