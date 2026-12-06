import TargetSums.Statements

abbrev TargetSums.prime_853_agree_213_298.Statement : Prop := ∀ f : Nat → Fin 3, f 213 = f 298 → TargetSums.Represented 853 f
abbrev TargetSums.prime_853_differ_213_298.Statement : Prop := ∀ f : Nat → Fin 3, f 213 ≠ f 298 → TargetSums.Represented 853 f
abbrev TargetSums.prime_857_agree_214_299.Statement : Prop := ∀ f : Nat → Fin 3, f 214 = f 299 → TargetSums.Represented 857 f
abbrev TargetSums.prime_857_differ_214_299.Statement : Prop := ∀ f : Nat → Fin 3, f 214 ≠ f 299 → TargetSums.Represented 857 f
