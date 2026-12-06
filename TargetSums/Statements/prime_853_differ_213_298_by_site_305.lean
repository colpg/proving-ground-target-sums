import TargetSums.Statements

abbrev TargetSums.prime_853_differ_213_298_first_305.Statement : Prop := ∀ f : Nat → Fin 3, f 213 ≠ f 298 → f 305 = f 213 → TargetSums.Represented 853 f
abbrev TargetSums.prime_853_differ_213_298_second_305.Statement : Prop := ∀ f : Nat → Fin 3, f 213 ≠ f 298 → f 305 = f 298 → TargetSums.Represented 853 f
abbrev TargetSums.prime_853_differ_213_298_third_305.Statement : Prop := ∀ f : Nat → Fin 3, f 213 ≠ f 298 → f 305 ≠ f 213 → f 305 ≠ f 298 → TargetSums.Represented 853 f
