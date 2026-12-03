import TargetSums.Statements
import TargetSums.RangeCheck

/-- The range from 1517 to 2209 from its 9 targets. The kernel computes that every other number of the range has a proper
divisor of 48 or more or has no divisor from 2 to 47. -/
theorem TargetSums.composites_1517_2209_by_target
    (h1517 : TargetSums.composite_1517.Statement)
    (h1591 : TargetSums.composite_1591.Statement)
    (h1681 : TargetSums.composite_1681.Statement)
    (h1739 : TargetSums.composite_1739.Statement)
    (h1763 : TargetSums.composite_1763.Statement)
    (h1849 : TargetSums.composite_1849.Statement)
    (h1927 : TargetSums.composite_1927.Statement)
    (h2021 : TargetSums.composite_2021.Statement)
    (h2209 : TargetSums.composite_2209.Statement) :
    TargetSums.composites_1517_2209.Statement :=
  TargetSums.RangeCheck.range_sound (fun n => ¬TargetSums.Avoidable n 3) 1517 2209 [1517, 1591, 1681, 1739, 1763, 1849, 1927, 2021, 2209] (by decide)
    (by
      intro t ht
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h1517
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h1591
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h1681
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h1739
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h1763
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h1849
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h1927
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h2021
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h2209
      exact (TargetSums.RangeCheck.memB_nil ht).elim)
    (by decide +kernel)
