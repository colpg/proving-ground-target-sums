import TargetSums.Statements

abbrev TargetSums.prime_range_3100_3299.Statement : Prop := ∀ p : Nat, 3100 ≤ p → p ≤ 3299 → TargetSums.PrimeCase p → ¬ TargetSums.Avoidable p 3
abbrev TargetSums.prime_range_3300_3499.Statement : Prop := ∀ p : Nat, 3300 ≤ p → p ≤ 3499 → TargetSums.PrimeCase p → ¬ TargetSums.Avoidable p 3
abbrev TargetSums.prime_range_3500_3599.Statement : Prop := ∀ p : Nat, 3500 ≤ p → p ≤ 3599 → TargetSums.PrimeCase p → ¬ TargetSums.Avoidable p 3
abbrev TargetSums.prime_range_3600_3699.Statement : Prop := ∀ p : Nat, 3600 ≤ p → p ≤ 3699 → TargetSums.PrimeCase p → ¬ TargetSums.Avoidable p 3
abbrev TargetSums.prime_range_3700_3939.Statement : Prop := ∀ p : Nat, 3700 ≤ p → p ≤ 3939 → TargetSums.PrimeCase p → ¬ TargetSums.Avoidable p 3
abbrev TargetSums.prime_range_3940_4159.Statement : Prop := ∀ p : Nat, 3940 ≤ p → p ≤ 4159 → TargetSums.PrimeCase p → ¬ TargetSums.Avoidable p 3
abbrev TargetSums.prime_cases_4177_4177.Statement : Prop := ∀ n ∈ ([4177] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_range_4198_4235.Statement : Prop := ∀ p : Nat, 4198 ≤ p → p ≤ 4235 → TargetSums.PrimeCase p → ¬ TargetSums.Avoidable p 3
abbrev TargetSums.prime_cases_4241_4243.Statement : Prop := ∀ n ∈ ([4241,4243] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_range_4248_4285.Statement : Prop := ∀ p : Nat, 4248 ≤ p → p ≤ 4285 → TargetSums.PrimeCase p → ¬ TargetSums.Avoidable p 3
abbrev TargetSums.prime_range_4286_4346.Statement : Prop := ∀ p : Nat, 4286 ≤ p → p ≤ 4346 → TargetSums.PrimeCase p → ¬ TargetSums.Avoidable p 3
abbrev TargetSums.prime_range_4347_4401.Statement : Prop := ∀ p : Nat, 4347 ≤ p → p ≤ 4401 → TargetSums.PrimeCase p → ¬ TargetSums.Avoidable p 3
