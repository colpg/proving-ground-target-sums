import TargetSums.Statements
import TargetSums.RangeCheck

/-- The range from 247 to 376 from its 12 targets. The kernel computes that every other number of the range has a proper
divisor of 48 or more or has no divisor from 2 to 47. -/
theorem TargetSums.composites_247_376_by_target
    (h247 : TargetSums.composite_247.Statement)
    (h253 : TargetSums.composite_253.Statement)
    (h259 : TargetSums.composite_259.Statement)
    (h287 : TargetSums.composite_287.Statement)
    (h289 : TargetSums.composite_289.Statement)
    (h299 : TargetSums.composite_299.Statement)
    (h301 : TargetSums.composite_301.Statement)
    (h319 : TargetSums.composite_319.Statement)
    (h323 : TargetSums.composite_323.Statement)
    (h329 : TargetSums.composite_329.Statement)
    (h341 : TargetSums.composite_341.Statement)
    (h361 : TargetSums.composite_361.Statement) :
    TargetSums.composites_247_376.Statement :=
  TargetSums.RangeCheck.range_sound (fun n => ¬TargetSums.Avoidable n 3) 247 376 [247, 253, 259, 287, 289, 299, 301, 319, 323, 329, 341, 361] (by decide)
    (by
      intro t ht
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h247
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h253
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h259
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h287
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h289
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h299
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h301
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h319
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h323
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h329
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h341
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h361
      exact (TargetSums.RangeCheck.memB_nil ht).elim)
    (by decide +kernel)
