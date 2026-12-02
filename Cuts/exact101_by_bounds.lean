import TargetSums.Statements
theorem TargetSums.exact101_by_bounds (up : TargetSums.upper101.Statement)
    (lo : TargetSums.lower101.Statement) : TargetSums.exact101.Statement :=
  TargetSums.exact_of_adjacent up lo
