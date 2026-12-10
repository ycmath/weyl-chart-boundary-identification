import Std.Tactic

/- Arithmetic consequences of the opening-rank theorem. The hypotheses record
   the unformalized support-isolation and independent-phase requirements.
   This file is an uncompiled Lean candidate for the current research packet. -/
namespace WeylOpening

theorem fixed56Lower (negative positive total : Nat)
    (rankDebt : 54 + 8 ≤ negative)
    (quadraticRank : 11 ≤ positive)
    (count : negative + positive ≤ total) : 73 ≤ total := by
  omega

theorem fixed52Lower (negative positive total : Nat)
    (rankDebt : 51 + 10 ≤ negative)
    (quadraticRank : 11 ≤ positive)
    (count : negative + positive ≤ total) : 72 ≤ total := by
  omega

theorem plane48SingleHitUpper (rank second third : Nat)
    (initialAndForcedRank : 2 ≤ rank)
    (secondCount : second = 14)
    (completion : third + rank ≤ 11) : 48 + second + third ≤ 71 := by
  omega

end WeylOpening
