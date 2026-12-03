import TargetSums.Statements
import TargetSums.RangeCheck

/-- The range from 72 to 86 from its 12 targets. The kernel computes that every other number of the range has a proper
divisor of 48 or more or has no divisor from 2 to 47. -/
theorem TargetSums.composites_72_86_by_target
    (h72 : TargetSums.composite_72.Statement)
    (h74 : TargetSums.composite_74.Statement)
    (h75 : TargetSums.composite_75.Statement)
    (h76 : TargetSums.composite_76.Statement)
    (h77 : TargetSums.composite_77.Statement)
    (h78 : TargetSums.composite_78.Statement)
    (h80 : TargetSums.composite_80.Statement)
    (h81 : TargetSums.composite_81.Statement)
    (h82 : TargetSums.composite_82.Statement)
    (h84 : TargetSums.composite_84.Statement)
    (h85 : TargetSums.composite_85.Statement)
    (h86 : TargetSums.composite_86.Statement) :
    TargetSums.composites_72_86.Statement :=
  TargetSums.RangeCheck.range_sound (fun n => ¬TargetSums.Avoidable n 3) 72 86 [72, 74, 75, 76, 77, 78, 80, 81, 82, 84, 85, 86] (by decide)
    (by
      intro t ht
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h72
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h74
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h75
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h76
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h77
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h78
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h80
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h81
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h82
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h84
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h85
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h86
      exact (TargetSums.RangeCheck.memB_nil ht).elim)
    (by decide +kernel)
