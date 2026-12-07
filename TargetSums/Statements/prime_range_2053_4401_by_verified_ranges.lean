import TargetSums.Statements

abbrev TargetSums.prime_range_2053_2699.Statement : Prop := ∀ p : Nat, 2053 ≤ p → p ≤ 2699 → TargetSums.PrimeCase p → ¬ TargetSums.Avoidable p 3
abbrev TargetSums.prime_range_2700_3099.Statement : Prop := ∀ p : Nat, 2700 ≤ p → p ≤ 3099 → TargetSums.PrimeCase p → ¬ TargetSums.Avoidable p 3
abbrev TargetSums.prime_range_3100_4401.Statement : Prop := ∀ p : Nat, 3100 ≤ p → p ≤ 4401 → TargetSums.PrimeCase p → ¬ TargetSums.Avoidable p 3
