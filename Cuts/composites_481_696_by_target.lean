import TargetSums.Statements
import TargetSums.RangeCheck

/-- The range from 481 to 696 from its 12 targets. The kernel computes that every other number of the range has a proper
divisor of 48 or more or has no divisor from 2 to 47. -/
theorem TargetSums.composites_481_696_by_target
    (h481 : TargetSums.composite_481.Statement)
    (h493 : TargetSums.composite_493.Statement)
    (h517 : TargetSums.composite_517.Statement)
    (h527 : TargetSums.composite_527.Statement)
    (h529 : TargetSums.composite_529.Statement)
    (h533 : TargetSums.composite_533.Statement)
    (h551 : TargetSums.composite_551.Statement)
    (h559 : TargetSums.composite_559.Statement)
    (h589 : TargetSums.composite_589.Statement)
    (h611 : TargetSums.composite_611.Statement)
    (h629 : TargetSums.composite_629.Statement)
    (h667 : TargetSums.composite_667.Statement) :
    TargetSums.composites_481_696.Statement :=
  TargetSums.RangeCheck.range_sound (fun n => ¬TargetSums.Avoidable n 3) 481 696 [481, 493, 517, 527, 529, 533, 551, 559, 589, 611, 629, 667] (by decide)
    (by
      intro t ht
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h481
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h493
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h517
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h527
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h529
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h533
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h551
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h559
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h589
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h611
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h629
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h667
      exact (TargetSums.RangeCheck.memB_nil ht).elim)
    (by decide +kernel)
