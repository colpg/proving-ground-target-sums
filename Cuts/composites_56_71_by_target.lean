import TargetSums.Statements
import TargetSums.RangeCheck

/-- The range from 56 to 71 from its 12 targets. The kernel computes that every other number of the range has a proper
divisor of 48 or more or has no divisor from 2 to 47. -/
theorem TargetSums.composites_56_71_by_target
    (h56 : TargetSums.composite_56.Statement)
    (h57 : TargetSums.composite_57.Statement)
    (h58 : TargetSums.composite_58.Statement)
    (h60 : TargetSums.composite_60.Statement)
    (h62 : TargetSums.composite_62.Statement)
    (h63 : TargetSums.composite_63.Statement)
    (h64 : TargetSums.composite_64.Statement)
    (h65 : TargetSums.composite_65.Statement)
    (h66 : TargetSums.composite_66.Statement)
    (h68 : TargetSums.composite_68.Statement)
    (h69 : TargetSums.composite_69.Statement)
    (h70 : TargetSums.composite_70.Statement) :
    TargetSums.composites_56_71.Statement :=
  TargetSums.RangeCheck.range_sound (fun n => ¬TargetSums.Avoidable n 3) 56 71 [56, 57, 58, 60, 62, 63, 64, 65, 66, 68, 69, 70] (by decide)
    (by
      intro t ht
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h56
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h57
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h58
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h60
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h62
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h63
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h64
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h65
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h66
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h68
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h69
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h70
      exact (TargetSums.RangeCheck.memB_nil ht).elim)
    (by decide +kernel)
