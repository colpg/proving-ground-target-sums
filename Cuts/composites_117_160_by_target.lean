import TargetSums.Statements
import TargetSums.RangeCheck

/-- The range from 117 to 160 from its 12 targets. The kernel computes that every other number of the range has a proper
divisor of 48 or more or has no divisor from 2 to 47. -/
theorem TargetSums.composites_117_160_by_target
    (h117 : TargetSums.composite_117.Statement)
    (h119 : TargetSums.composite_119.Statement)
    (h121 : TargetSums.composite_121.Statement)
    (h123 : TargetSums.composite_123.Statement)
    (h125 : TargetSums.composite_125.Statement)
    (h129 : TargetSums.composite_129.Statement)
    (h133 : TargetSums.composite_133.Statement)
    (h135 : TargetSums.composite_135.Statement)
    (h141 : TargetSums.composite_141.Statement)
    (h143 : TargetSums.composite_143.Statement)
    (h145 : TargetSums.composite_145.Statement)
    (h155 : TargetSums.composite_155.Statement) :
    TargetSums.composites_117_160.Statement :=
  TargetSums.RangeCheck.range_sound (fun n => ¬TargetSums.Avoidable n 3) 117 160 [117, 119, 121, 123, 125, 129, 133, 135, 141, 143, 145, 155] (by decide)
    (by
      intro t ht
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h117
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h119
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h121
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h123
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h125
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h129
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h133
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h135
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h141
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h143
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h145
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h155
      exact (TargetSums.RangeCheck.memB_nil ht).elim)
    (by decide +kernel)
