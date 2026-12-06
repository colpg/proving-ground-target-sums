import TargetSums.Statements

abbrev TargetSums.prime_937_agree_234_327.Statement : Prop := ∀ f : Nat → Fin 3, f 234 = f 327 → TargetSums.Represented 937 f
abbrev TargetSums.prime_937_differ_234_327_first_334.Statement : Prop := ∀ f : Nat → Fin 3, f 234 ≠ f 327 → f 334 = f 234 → TargetSums.Represented 937 f
abbrev TargetSums.prime_937_differ_234_327_second_334.Statement : Prop := ∀ f : Nat → Fin 3, f 234 ≠ f 327 → f 334 = f 327 → TargetSums.Represented 937 f
abbrev TargetSums.prime_937_differ_234_327_third_334.Statement : Prop := ∀ f : Nat → Fin 3, f 234 ≠ f 327 → f 334 ≠ f 234 → f 334 ≠ f 327 → TargetSums.Represented 937 f
