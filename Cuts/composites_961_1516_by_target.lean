import TargetSums.Statements
import TargetSums.RangeCheck

/-- The range from 961 to 1516 from its 12 targets. The kernel computes that every other number of the range has a proper
divisor of 48 or more or has no divisor from 2 to 47. -/
theorem TargetSums.composites_961_1516_by_target
    (h961 : TargetSums.composite_961.Statement)
    (h989 : TargetSums.composite_989.Statement)
    (h1073 : TargetSums.composite_1073.Statement)
    (h1081 : TargetSums.composite_1081.Statement)
    (h1147 : TargetSums.composite_1147.Statement)
    (h1189 : TargetSums.composite_1189.Statement)
    (h1247 : TargetSums.composite_1247.Statement)
    (h1271 : TargetSums.composite_1271.Statement)
    (h1333 : TargetSums.composite_1333.Statement)
    (h1363 : TargetSums.composite_1363.Statement)
    (h1369 : TargetSums.composite_1369.Statement)
    (h1457 : TargetSums.composite_1457.Statement) :
    TargetSums.composites_961_1516.Statement :=
  TargetSums.RangeCheck.range_sound (fun n => ¬TargetSums.Avoidable n 3) 961 1516 [961, 989, 1073, 1081, 1147, 1189, 1247, 1271, 1333, 1363, 1369, 1457] (by decide)
    (by
      intro t ht
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h961
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h989
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h1073
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h1081
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h1147
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h1189
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h1247
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h1271
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h1333
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h1363
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h1369
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h1457
      exact (TargetSums.RangeCheck.memB_nil ht).elim)
    (by decide +kernel)
