import TargetSums.Statements

abbrev TargetSums.prime_cases_953_967.Statement : Prop := ∀ n ∈ ([953,967] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_971_977.Statement : Prop := ∀ n ∈ ([971,977] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_983_983.Statement : Prop := ∀ n ∈ ([983] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_991_991.Statement : Prop := ∀ n ∈ ([991] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_997_1009.Statement : Prop := ∀ n ∈ ([997,1009] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_1013_1013.Statement : Prop := ∀ n ∈ ([1013] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_1019_1019.Statement : Prop := ∀ n ∈ ([1019] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_1021_1021.Statement : Prop := ∀ n ∈ ([1021] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_range_1022_1320.Statement : Prop := ∀ p : Nat, 1022 ≤ p → p ≤ 1320 → TargetSums.PrimeCase p → ¬ TargetSums.Avoidable p 3
abbrev TargetSums.prime_range_1321_1600.Statement : Prop := ∀ p : Nat, 1321 ≤ p → p ≤ 1600 → TargetSums.PrimeCase p → ¬ TargetSums.Avoidable p 3
abbrev TargetSums.prime_range_1601_1850.Statement : Prop := ∀ p : Nat, 1601 ≤ p → p ≤ 1850 → TargetSums.PrimeCase p → ¬ TargetSums.Avoidable p 3
abbrev TargetSums.prime_range_1851_2052.Statement : Prop := ∀ p : Nat, 1851 ≤ p → p ≤ 2052 → TargetSums.PrimeCase p → ¬ TargetSums.Avoidable p 3
