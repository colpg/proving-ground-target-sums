import TargetSums.Statements
import TargetSums.RangeCheck

/-- The range from 697 to 960 from its 12 targets. The kernel computes that every other number of the range has a proper
divisor of 48 or more or has no divisor from 2 to 47. -/
theorem TargetSums.composites_697_960_by_target
    (h697 : TargetSums.composite_697.Statement)
    (h703 : TargetSums.composite_703.Statement)
    (h713 : TargetSums.composite_713.Statement)
    (h731 : TargetSums.composite_731.Statement)
    (h779 : TargetSums.composite_779.Statement)
    (h799 : TargetSums.composite_799.Statement)
    (h817 : TargetSums.composite_817.Statement)
    (h841 : TargetSums.composite_841.Statement)
    (h851 : TargetSums.composite_851.Statement)
    (h893 : TargetSums.composite_893.Statement)
    (h899 : TargetSums.composite_899.Statement)
    (h943 : TargetSums.composite_943.Statement) :
    TargetSums.composites_697_960.Statement :=
  TargetSums.RangeCheck.range_sound (fun n => ¬TargetSums.Avoidable n 3) 697 960 [697, 703, 713, 731, 779, 799, 817, 841, 851, 893, 899, 943] (by decide)
    (by
      intro t ht
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h697
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h703
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h713
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h731
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h779
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h799
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h817
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h841
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h851
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h893
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h899
      rcases TargetSums.RangeCheck.memB_cons ht with e | ht
      · subst e; exact h943
      exact (TargetSums.RangeCheck.memB_nil ht).elim)
    (by decide +kernel)
