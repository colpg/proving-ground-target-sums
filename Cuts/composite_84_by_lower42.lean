import TargetSums.Statements

/-- 84 is twice 42: a target that cannot be avoided makes its multiples unavoidable. -/
theorem TargetSums.composite_84_by_lower42 (h : TargetSums.lower42.Statement) :
    TargetSums.composite_84.Statement :=
  TargetSums.forced_multiple 2 (by decide) h
