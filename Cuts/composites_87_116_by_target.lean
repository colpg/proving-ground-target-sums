import TargetSums.Statements
import TargetSums.RangeCheck

/-- The range from 87 to 116 from its 12 targets. The kernel computes that every other number of the range has a proper
divisor of 48 or more or has no divisor from 2 to 47. -/
theorem TargetSums.composites_87_116_by_target
    (h87 : TargetSums.composite_87.Statement)
    (h88 : TargetSums.composite_88.Statement)
    (h90 : TargetSums.composite_90.Statement)
    (h91 : TargetSums.composite_91.Statement)
    (h92 : TargetSums.composite_92.Statement)
    (h93 : TargetSums.composite_93.Statement)
    (h94 : TargetSums.composite_94.Statement)
    (h95 : TargetSums.composite_95.Statement)
    (h99 : TargetSums.composite_99.Statement)
    (h105 : TargetSums.composite_105.Statement)
    (h111 : TargetSums.composite_111.Statement)
    (h115 : TargetSums.composite_115.Statement) :
    TargetSums.composites_87_116.Statement :=
  TargetSums.RangeCheck.range_sound (fun n => ¬TargetSums.Avoidable n 3) 87 116 [87, 88, 90, 91, 92, 93, 94, 95, 99, 105, 111, 115] (by decide)
    (by
      intro t ht
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h87
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h88
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h90
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h91
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h92
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h93
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h94
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h95
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h99
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h105
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h111
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h115
      exact (TargetSums.RangeCheck.memB_nil ht).elim)
    (by decide +kernel)
