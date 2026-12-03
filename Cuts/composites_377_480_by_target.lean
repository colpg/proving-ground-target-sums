import TargetSums.Statements
import TargetSums.RangeCheck

/-- The range from 377 to 480 from its 7 targets. The kernel computes that every other number of the range has a proper
divisor of 48 or more or has no divisor from 2 to 47. -/
theorem TargetSums.composites_377_480_by_target
    (h377 : TargetSums.composite_377.Statement)
    (h391 : TargetSums.composite_391.Statement)
    (h403 : TargetSums.composite_403.Statement)
    (h407 : TargetSums.composite_407.Statement)
    (h437 : TargetSums.composite_437.Statement)
    (h451 : TargetSums.composite_451.Statement)
    (h473 : TargetSums.composite_473.Statement) :
    TargetSums.composites_377_480.Statement :=
  TargetSums.RangeCheck.range_sound (fun n => ¬TargetSums.Avoidable n 3) 377 480 [377, 391, 403, 407, 437, 451, 473] (by decide)
    (by
      intro t ht
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h377
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h391
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h403
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h407
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h437
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h451
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h473
      exact (TargetSums.RangeCheck.memB_nil ht).elim)
    (by decide +kernel)
