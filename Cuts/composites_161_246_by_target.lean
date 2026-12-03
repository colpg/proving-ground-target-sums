import TargetSums.Statements
import TargetSums.RangeCheck

/-- The range from 161 to 246 from its 12 targets. The kernel computes that every other number of the range has a proper
divisor of 48 or more or has no divisor from 2 to 47. -/
theorem TargetSums.composites_161_246_by_target
    (h161 : TargetSums.composite_161.Statement)
    (h169 : TargetSums.composite_169.Statement)
    (h175 : TargetSums.composite_175.Statement)
    (h185 : TargetSums.composite_185.Statement)
    (h187 : TargetSums.composite_187.Statement)
    (h203 : TargetSums.composite_203.Statement)
    (h205 : TargetSums.composite_205.Statement)
    (h209 : TargetSums.composite_209.Statement)
    (h215 : TargetSums.composite_215.Statement)
    (h217 : TargetSums.composite_217.Statement)
    (h221 : TargetSums.composite_221.Statement)
    (h235 : TargetSums.composite_235.Statement) :
    TargetSums.composites_161_246.Statement :=
  TargetSums.RangeCheck.range_sound (fun n => ¬TargetSums.Avoidable n 3) 161 246 [161, 169, 175, 185, 187, 203, 205, 209, 215, 217, 221, 235] (by decide)
    (by
      intro t ht
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h161
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h169
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h175
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h185
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h187
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h203
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h205
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h209
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h215
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h217
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h221
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h235
      exact (TargetSums.RangeCheck.memB_nil ht).elim)
    (by decide +kernel)
