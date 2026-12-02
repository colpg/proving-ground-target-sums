import TargetSums.Statements
theorem TargetSums.exact42_by_bounds (up : TargetSums.upper42.Statement)
    (lo : TargetSums.lower42.Statement) : TargetSums.exact42.Statement :=
  TargetSums.exact_of_adjacent up lo
