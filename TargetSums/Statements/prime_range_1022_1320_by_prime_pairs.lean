import TargetSums.Statements

abbrev TargetSums.prime_cases_1031_1033.Statement : Prop := ∀ n ∈ ([1031,1033] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_1039_1049.Statement : Prop := ∀ n ∈ ([1039,1049] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_1051_1061.Statement : Prop := ∀ n ∈ ([1051,1061] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_1063_1069.Statement : Prop := ∀ n ∈ ([1063,1069] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_1087_1091.Statement : Prop := ∀ n ∈ ([1087,1091] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_1093_1097.Statement : Prop := ∀ n ∈ ([1093,1097] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_1103_1109.Statement : Prop := ∀ n ∈ ([1103,1109] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_1117_1123.Statement : Prop := ∀ n ∈ ([1117,1123] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_1129_1151.Statement : Prop := ∀ n ∈ ([1129,1151] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_1153_1163.Statement : Prop := ∀ n ∈ ([1153,1163] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_1171_1181.Statement : Prop := ∀ n ∈ ([1171,1181] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_range_1182_1320.Statement : Prop := ∀ p : Nat, 1182 ≤ p → p ≤ 1320 → TargetSums.PrimeCase p → ¬ TargetSums.Avoidable p 3
