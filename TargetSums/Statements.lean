import TargetSums.Reference
import TargetSums.Witness
import TargetSums.Reduction

abbrev TargetSums.upper42.Statement : Prop := TargetSums.Avoidable 42 4
abbrev TargetSums.lower42.Statement : Prop := ¬ TargetSums.Avoidable 42 3
abbrev TargetSums.exact42.Statement : Prop := TargetSums.Exact 42 4
abbrev TargetSums.exact43.Statement : Prop := TargetSums.Exact 43 3
abbrev TargetSums.exact47.Statement : Prop := TargetSums.Exact 47 3
abbrev TargetSums.upper101.Statement : Prop := TargetSums.Avoidable 101 4
abbrev TargetSums.lower101.Statement : Prop := ¬ TargetSums.Avoidable 101 3
abbrev TargetSums.exact101.Statement : Prop := TargetSums.Exact 101 4
/-- The sole open-level statement. 47's attainability is a separate finite problem,
not a prerequisite: an avoiding example at any n ≥ 48 refutes this immediately. -/
abbrev TargetSums.after47.Statement : Prop := ∀ n : Nat, 48 ≤ n → ¬ TargetSums.Avoidable n 3

namespace TargetSums

theorem refutation_iff :
    (¬ after47.Statement) ↔ ∃ n : Nat, 48 ≤ n ∧ Avoidable n 3 := by
  unfold after47.Statement
  constructor
  · intro h
    apply Classical.byContradiction
    intro no; exact h fun n hn hcol => no ⟨n,hn,hcol⟩
  · rintro ⟨n,hn,a⟩ h
    exact h n hn a
end TargetSums

abbrev TargetSums.band_48_55.Statement : Prop :=
  ∀ n : Nat, 48 ≤ n → n ≤ 55 → ¬TargetSums.Avoidable n 3
abbrev TargetSums.frontier_primes_56.Statement : Prop :=
  ∀ p : Nat, 56 ≤ p → TargetSums.PrimeCase p → ¬TargetSums.Avoidable p 3
abbrev TargetSums.frontier_composites_56.Statement : Prop :=
  ∀ n : Nat, 56 ≤ n → n ≤ 2209 → TargetSums.Primitive n →
    ¬TargetSums.PrimeCase n → ¬TargetSums.Avoidable n 3

/-! ## The composite targets one by one: a cut of `frontier_composites_56` by the maintainer, 2026-12-03

`frontier_composites_56` ranges over 124 targets. Each is a problem of its own, `composite_<n>`. Between them and the
parent stand 11 ranges of at most twelve targets, `composites_<a>_<b>`: the ranges tile 56 to 2209, and the cut of a
range has the kernel check that its targets are all the primitive composites in it (`TargetSums/RangeCheck.lean`). -/

abbrev TargetSums.composites_56_71.Statement : Prop :=
  ∀ n : Nat, 56 ≤ n → n ≤ 71 → TargetSums.Primitive n →
    ¬TargetSums.PrimeCase n → ¬TargetSums.Avoidable n 3
abbrev TargetSums.composite_56.Statement : Prop := ¬TargetSums.Avoidable 56 3
abbrev TargetSums.composite_57.Statement : Prop := ¬TargetSums.Avoidable 57 3
abbrev TargetSums.composite_58.Statement : Prop := ¬TargetSums.Avoidable 58 3
abbrev TargetSums.composite_60.Statement : Prop := ¬TargetSums.Avoidable 60 3
abbrev TargetSums.composite_62.Statement : Prop := ¬TargetSums.Avoidable 62 3
abbrev TargetSums.composite_63.Statement : Prop := ¬TargetSums.Avoidable 63 3
abbrev TargetSums.composite_64.Statement : Prop := ¬TargetSums.Avoidable 64 3
abbrev TargetSums.composite_65.Statement : Prop := ¬TargetSums.Avoidable 65 3
abbrev TargetSums.composite_66.Statement : Prop := ¬TargetSums.Avoidable 66 3
abbrev TargetSums.composite_68.Statement : Prop := ¬TargetSums.Avoidable 68 3
abbrev TargetSums.composite_69.Statement : Prop := ¬TargetSums.Avoidable 69 3
abbrev TargetSums.composite_70.Statement : Prop := ¬TargetSums.Avoidable 70 3
abbrev TargetSums.composites_72_86.Statement : Prop :=
  ∀ n : Nat, 72 ≤ n → n ≤ 86 → TargetSums.Primitive n →
    ¬TargetSums.PrimeCase n → ¬TargetSums.Avoidable n 3
abbrev TargetSums.composite_72.Statement : Prop := ¬TargetSums.Avoidable 72 3
abbrev TargetSums.composite_74.Statement : Prop := ¬TargetSums.Avoidable 74 3
abbrev TargetSums.composite_75.Statement : Prop := ¬TargetSums.Avoidable 75 3
abbrev TargetSums.composite_76.Statement : Prop := ¬TargetSums.Avoidable 76 3
abbrev TargetSums.composite_77.Statement : Prop := ¬TargetSums.Avoidable 77 3
abbrev TargetSums.composite_78.Statement : Prop := ¬TargetSums.Avoidable 78 3
abbrev TargetSums.composite_80.Statement : Prop := ¬TargetSums.Avoidable 80 3
abbrev TargetSums.composite_81.Statement : Prop := ¬TargetSums.Avoidable 81 3
abbrev TargetSums.composite_82.Statement : Prop := ¬TargetSums.Avoidable 82 3
abbrev TargetSums.composite_84.Statement : Prop := ¬TargetSums.Avoidable 84 3
abbrev TargetSums.composite_85.Statement : Prop := ¬TargetSums.Avoidable 85 3
abbrev TargetSums.composite_86.Statement : Prop := ¬TargetSums.Avoidable 86 3
abbrev TargetSums.composites_87_116.Statement : Prop :=
  ∀ n : Nat, 87 ≤ n → n ≤ 116 → TargetSums.Primitive n →
    ¬TargetSums.PrimeCase n → ¬TargetSums.Avoidable n 3
abbrev TargetSums.composite_87.Statement : Prop := ¬TargetSums.Avoidable 87 3
abbrev TargetSums.composite_88.Statement : Prop := ¬TargetSums.Avoidable 88 3
abbrev TargetSums.composite_90.Statement : Prop := ¬TargetSums.Avoidable 90 3
abbrev TargetSums.composite_91.Statement : Prop := ¬TargetSums.Avoidable 91 3
abbrev TargetSums.composite_92.Statement : Prop := ¬TargetSums.Avoidable 92 3
abbrev TargetSums.composite_93.Statement : Prop := ¬TargetSums.Avoidable 93 3
abbrev TargetSums.composite_94.Statement : Prop := ¬TargetSums.Avoidable 94 3
abbrev TargetSums.composite_95.Statement : Prop := ¬TargetSums.Avoidable 95 3
abbrev TargetSums.composite_99.Statement : Prop := ¬TargetSums.Avoidable 99 3
abbrev TargetSums.composite_105.Statement : Prop := ¬TargetSums.Avoidable 105 3
abbrev TargetSums.composite_111.Statement : Prop := ¬TargetSums.Avoidable 111 3
abbrev TargetSums.composite_115.Statement : Prop := ¬TargetSums.Avoidable 115 3
abbrev TargetSums.composites_117_160.Statement : Prop :=
  ∀ n : Nat, 117 ≤ n → n ≤ 160 → TargetSums.Primitive n →
    ¬TargetSums.PrimeCase n → ¬TargetSums.Avoidable n 3
abbrev TargetSums.composite_117.Statement : Prop := ¬TargetSums.Avoidable 117 3
abbrev TargetSums.composite_119.Statement : Prop := ¬TargetSums.Avoidable 119 3
abbrev TargetSums.composite_121.Statement : Prop := ¬TargetSums.Avoidable 121 3
abbrev TargetSums.composite_123.Statement : Prop := ¬TargetSums.Avoidable 123 3
abbrev TargetSums.composite_125.Statement : Prop := ¬TargetSums.Avoidable 125 3
abbrev TargetSums.composite_129.Statement : Prop := ¬TargetSums.Avoidable 129 3
abbrev TargetSums.composite_133.Statement : Prop := ¬TargetSums.Avoidable 133 3
abbrev TargetSums.composite_135.Statement : Prop := ¬TargetSums.Avoidable 135 3
abbrev TargetSums.composite_141.Statement : Prop := ¬TargetSums.Avoidable 141 3
abbrev TargetSums.composite_143.Statement : Prop := ¬TargetSums.Avoidable 143 3
abbrev TargetSums.composite_145.Statement : Prop := ¬TargetSums.Avoidable 145 3
abbrev TargetSums.composite_155.Statement : Prop := ¬TargetSums.Avoidable 155 3
abbrev TargetSums.composites_161_246.Statement : Prop :=
  ∀ n : Nat, 161 ≤ n → n ≤ 246 → TargetSums.Primitive n →
    ¬TargetSums.PrimeCase n → ¬TargetSums.Avoidable n 3
abbrev TargetSums.composite_161.Statement : Prop := ¬TargetSums.Avoidable 161 3
abbrev TargetSums.composite_169.Statement : Prop := ¬TargetSums.Avoidable 169 3
abbrev TargetSums.composite_175.Statement : Prop := ¬TargetSums.Avoidable 175 3
abbrev TargetSums.composite_185.Statement : Prop := ¬TargetSums.Avoidable 185 3
abbrev TargetSums.composite_187.Statement : Prop := ¬TargetSums.Avoidable 187 3
abbrev TargetSums.composite_203.Statement : Prop := ¬TargetSums.Avoidable 203 3
abbrev TargetSums.composite_205.Statement : Prop := ¬TargetSums.Avoidable 205 3
abbrev TargetSums.composite_209.Statement : Prop := ¬TargetSums.Avoidable 209 3
abbrev TargetSums.composite_215.Statement : Prop := ¬TargetSums.Avoidable 215 3
abbrev TargetSums.composite_217.Statement : Prop := ¬TargetSums.Avoidable 217 3
abbrev TargetSums.composite_221.Statement : Prop := ¬TargetSums.Avoidable 221 3
abbrev TargetSums.composite_235.Statement : Prop := ¬TargetSums.Avoidable 235 3
abbrev TargetSums.composites_247_376.Statement : Prop :=
  ∀ n : Nat, 247 ≤ n → n ≤ 376 → TargetSums.Primitive n →
    ¬TargetSums.PrimeCase n → ¬TargetSums.Avoidable n 3
abbrev TargetSums.composite_247.Statement : Prop := ¬TargetSums.Avoidable 247 3
abbrev TargetSums.composite_253.Statement : Prop := ¬TargetSums.Avoidable 253 3
abbrev TargetSums.composite_259.Statement : Prop := ¬TargetSums.Avoidable 259 3
abbrev TargetSums.composite_287.Statement : Prop := ¬TargetSums.Avoidable 287 3
abbrev TargetSums.composite_289.Statement : Prop := ¬TargetSums.Avoidable 289 3
abbrev TargetSums.composite_299.Statement : Prop := ¬TargetSums.Avoidable 299 3
abbrev TargetSums.composite_301.Statement : Prop := ¬TargetSums.Avoidable 301 3
abbrev TargetSums.composite_319.Statement : Prop := ¬TargetSums.Avoidable 319 3
abbrev TargetSums.composite_323.Statement : Prop := ¬TargetSums.Avoidable 323 3
abbrev TargetSums.composite_329.Statement : Prop := ¬TargetSums.Avoidable 329 3
abbrev TargetSums.composite_341.Statement : Prop := ¬TargetSums.Avoidable 341 3
abbrev TargetSums.composite_361.Statement : Prop := ¬TargetSums.Avoidable 361 3
abbrev TargetSums.composites_377_480.Statement : Prop :=
  ∀ n : Nat, 377 ≤ n → n ≤ 480 → TargetSums.Primitive n →
    ¬TargetSums.PrimeCase n → ¬TargetSums.Avoidable n 3
abbrev TargetSums.composite_377.Statement : Prop := ¬TargetSums.Avoidable 377 3
abbrev TargetSums.composite_391.Statement : Prop := ¬TargetSums.Avoidable 391 3
abbrev TargetSums.composite_403.Statement : Prop := ¬TargetSums.Avoidable 403 3
abbrev TargetSums.composite_407.Statement : Prop := ¬TargetSums.Avoidable 407 3
abbrev TargetSums.composite_437.Statement : Prop := ¬TargetSums.Avoidable 437 3
abbrev TargetSums.composite_451.Statement : Prop := ¬TargetSums.Avoidable 451 3
abbrev TargetSums.composite_473.Statement : Prop := ¬TargetSums.Avoidable 473 3
abbrev TargetSums.composites_481_696.Statement : Prop :=
  ∀ n : Nat, 481 ≤ n → n ≤ 696 → TargetSums.Primitive n →
    ¬TargetSums.PrimeCase n → ¬TargetSums.Avoidable n 3
abbrev TargetSums.composite_481.Statement : Prop := ¬TargetSums.Avoidable 481 3
abbrev TargetSums.composite_493.Statement : Prop := ¬TargetSums.Avoidable 493 3
abbrev TargetSums.composite_517.Statement : Prop := ¬TargetSums.Avoidable 517 3
abbrev TargetSums.composite_527.Statement : Prop := ¬TargetSums.Avoidable 527 3
abbrev TargetSums.composite_529.Statement : Prop := ¬TargetSums.Avoidable 529 3
abbrev TargetSums.composite_533.Statement : Prop := ¬TargetSums.Avoidable 533 3
abbrev TargetSums.composite_551.Statement : Prop := ¬TargetSums.Avoidable 551 3
abbrev TargetSums.composite_559.Statement : Prop := ¬TargetSums.Avoidable 559 3
abbrev TargetSums.composite_589.Statement : Prop := ¬TargetSums.Avoidable 589 3
abbrev TargetSums.composite_611.Statement : Prop := ¬TargetSums.Avoidable 611 3
abbrev TargetSums.composite_629.Statement : Prop := ¬TargetSums.Avoidable 629 3
abbrev TargetSums.composite_667.Statement : Prop := ¬TargetSums.Avoidable 667 3
abbrev TargetSums.composites_697_960.Statement : Prop :=
  ∀ n : Nat, 697 ≤ n → n ≤ 960 → TargetSums.Primitive n →
    ¬TargetSums.PrimeCase n → ¬TargetSums.Avoidable n 3
abbrev TargetSums.composite_697.Statement : Prop := ¬TargetSums.Avoidable 697 3
abbrev TargetSums.composite_703.Statement : Prop := ¬TargetSums.Avoidable 703 3
abbrev TargetSums.composite_713.Statement : Prop := ¬TargetSums.Avoidable 713 3
abbrev TargetSums.composite_731.Statement : Prop := ¬TargetSums.Avoidable 731 3
abbrev TargetSums.composite_779.Statement : Prop := ¬TargetSums.Avoidable 779 3
abbrev TargetSums.composite_799.Statement : Prop := ¬TargetSums.Avoidable 799 3
abbrev TargetSums.composite_817.Statement : Prop := ¬TargetSums.Avoidable 817 3
abbrev TargetSums.composite_841.Statement : Prop := ¬TargetSums.Avoidable 841 3
abbrev TargetSums.composite_851.Statement : Prop := ¬TargetSums.Avoidable 851 3
abbrev TargetSums.composite_893.Statement : Prop := ¬TargetSums.Avoidable 893 3
abbrev TargetSums.composite_899.Statement : Prop := ¬TargetSums.Avoidable 899 3
abbrev TargetSums.composite_943.Statement : Prop := ¬TargetSums.Avoidable 943 3
abbrev TargetSums.composites_961_1516.Statement : Prop :=
  ∀ n : Nat, 961 ≤ n → n ≤ 1516 → TargetSums.Primitive n →
    ¬TargetSums.PrimeCase n → ¬TargetSums.Avoidable n 3
abbrev TargetSums.composite_961.Statement : Prop := ¬TargetSums.Avoidable 961 3
abbrev TargetSums.composite_989.Statement : Prop := ¬TargetSums.Avoidable 989 3
abbrev TargetSums.composite_1073.Statement : Prop := ¬TargetSums.Avoidable 1073 3
abbrev TargetSums.composite_1081.Statement : Prop := ¬TargetSums.Avoidable 1081 3
abbrev TargetSums.composite_1147.Statement : Prop := ¬TargetSums.Avoidable 1147 3
abbrev TargetSums.composite_1189.Statement : Prop := ¬TargetSums.Avoidable 1189 3
abbrev TargetSums.composite_1247.Statement : Prop := ¬TargetSums.Avoidable 1247 3
abbrev TargetSums.composite_1271.Statement : Prop := ¬TargetSums.Avoidable 1271 3
abbrev TargetSums.composite_1333.Statement : Prop := ¬TargetSums.Avoidable 1333 3
abbrev TargetSums.composite_1363.Statement : Prop := ¬TargetSums.Avoidable 1363 3
abbrev TargetSums.composite_1369.Statement : Prop := ¬TargetSums.Avoidable 1369 3
abbrev TargetSums.composite_1457.Statement : Prop := ¬TargetSums.Avoidable 1457 3
abbrev TargetSums.composites_1517_2209.Statement : Prop :=
  ∀ n : Nat, 1517 ≤ n → n ≤ 2209 → TargetSums.Primitive n →
    ¬TargetSums.PrimeCase n → ¬TargetSums.Avoidable n 3
abbrev TargetSums.composite_1517.Statement : Prop := ¬TargetSums.Avoidable 1517 3
abbrev TargetSums.composite_1591.Statement : Prop := ¬TargetSums.Avoidable 1591 3
abbrev TargetSums.composite_1681.Statement : Prop := ¬TargetSums.Avoidable 1681 3
abbrev TargetSums.composite_1739.Statement : Prop := ¬TargetSums.Avoidable 1739 3
abbrev TargetSums.composite_1763.Statement : Prop := ¬TargetSums.Avoidable 1763 3
abbrev TargetSums.composite_1849.Statement : Prop := ¬TargetSums.Avoidable 1849 3
abbrev TargetSums.composite_1927.Statement : Prop := ¬TargetSums.Avoidable 1927 3
abbrev TargetSums.composite_2021.Statement : Prop := ¬TargetSums.Avoidable 2021 3
abbrev TargetSums.composite_2209.Statement : Prop := ¬TargetSums.Avoidable 2209 3

/-! ## The prime targets up to 127 and from 128 on: a cut of `frontier_primes_56` proposed by kardashev on 2026-12-03 (proposal bf9a4c5f-d99b-4f84-b08b-f7d100649add)

The two statements as proposed. -/

abbrev TargetSums.prime_band_56_127.Statement : Prop :=
  ∀ p : Nat, 56 ≤ p → p ≤ 127 → TargetSums.PrimeCase p → ¬TargetSums.Avoidable p 3
abbrev TargetSums.frontier_primes_128.Statement : Prop :=
  ∀ p : Nat, 128 ≤ p → TargetSums.PrimeCase p → ¬TargetSums.Avoidable p 3

/-! ## The 15 primes from 56 to 127, in ten pieces: a cut of `prime_band_56_127`, proposed by kardashev on 2026-12-04 (proposal 9d906c2a-27b2-49be-87a1-46a69bb9e42a)

The statements as proposed. -/

abbrev TargetSums.prime_59_71.Statement : Prop := ∀ n ∈ ([59,61,67,71] : List Nat), ¬TargetSums.Avoidable n 3
abbrev TargetSums.prime_73_79.Statement : Prop := ∀ n ∈ ([73,79] : List Nat), ¬TargetSums.Avoidable n 3
abbrev TargetSums.prime_83_89.Statement : Prop := ∀ n ∈ ([83,89] : List Nat), ¬TargetSums.Avoidable n 3
abbrev TargetSums.prime_97.Statement : Prop := ¬TargetSums.Avoidable 97 3
abbrev TargetSums.prime_101.Statement : Prop := ¬TargetSums.Avoidable 101 3
abbrev TargetSums.prime_103.Statement : Prop := ¬TargetSums.Avoidable 103 3
abbrev TargetSums.prime_107.Statement : Prop := ¬TargetSums.Avoidable 107 3
abbrev TargetSums.prime_109.Statement : Prop := ¬TargetSums.Avoidable 109 3
abbrev TargetSums.prime_113.Statement : Prop := ¬TargetSums.Avoidable 113 3
abbrev TargetSums.prime_127.Statement : Prop := ¬TargetSums.Avoidable 127 3

/-! ## The primes from 128 to 7,579 and from 7,580 on: a cut of `frontier_primes_128`, proposed by kardashev on 2026-12-04 (proposal fbd90c27-3849-4a2d-b62c-e09aa6acf3c4)

The statements as proposed. -/

abbrev TargetSums.prime_band_128_7579.Statement : Prop :=
  ∀ p : Nat, 128 ≤ p → p ≤ 7579 → TargetSums.PrimeCase p → ¬TargetSums.Avoidable p 3

abbrev TargetSums.prime_tail_7580.Statement : Prop :=
  ∀ p : Nat, 7580 ≤ p → TargetSums.PrimeCase p → ¬TargetSums.Avoidable p 3

abbrev TargetSums.prime_band_128_6937.Statement : Prop :=
  ∀ p : Nat, 128 ≤ p → p ≤ 6937 → TargetSums.PrimeCase p → ¬TargetSums.Avoidable p 3

abbrev TargetSums.prime_band_6938_7020.Statement : Prop :=
  ∀ p : Nat, 6938 ≤ p → p ≤ 7020 → TargetSums.PrimeCase p → ¬TargetSums.Avoidable p 3

abbrev TargetSums.prime_band_7021_7579.Statement : Prop :=
  ∀ p : Nat, 7021 ≤ p → p ≤ 7579 → TargetSums.PrimeCase p → ¬TargetSums.Avoidable p 3

abbrev TargetSums.prime_cases_131_151.Statement : Prop := ∀ n ∈ ([131,137,139,149,151] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_157_173.Statement : Prop := ∀ n ∈ ([157,163,167,173] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_179_191.Statement : Prop := ∀ n ∈ ([179,181,191] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_193_199.Statement : Prop := ∀ n ∈ ([193,197,199] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_211_223.Statement : Prop := ∀ n ∈ ([211,223] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_227_229.Statement : Prop := ∀ n ∈ ([227,229] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_233_239.Statement : Prop := ∀ n ∈ ([233,239] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_241_251.Statement : Prop := ∀ n ∈ ([241,251] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_band_252_6732.Statement : Prop := ∀ p : Nat, 252 ≤ p → p ≤ 6732 → TargetSums.PrimeCase p → ¬ TargetSums.Avoidable p 3
abbrev TargetSums.prime_band_6733_6937.Statement : Prop := ∀ p : Nat, 6733 ≤ p → p ≤ 6937 → TargetSums.PrimeCase p → ¬ TargetSums.Avoidable p 3

abbrev TargetSums.prime_cases_257_269.Statement : Prop := ∀ n ∈ ([257,263,269] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_271_281.Statement : Prop := ∀ n ∈ ([271,277,281] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_283_293.Statement : Prop := ∀ n ∈ ([283,293] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_307_311.Statement : Prop := ∀ n ∈ ([307,311] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_313_317.Statement : Prop := ∀ n ∈ ([313,317] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_331_337.Statement : Prop := ∀ n ∈ ([331,337] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_347_349.Statement : Prop := ∀ n ∈ ([347,349] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_353_359.Statement : Prop := ∀ n ∈ ([353,359] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_band_360_6732.Statement : Prop := ∀ p : Nat, 360 ≤ p → p ≤ 6732 → TargetSums.PrimeCase p → ¬ TargetSums.Avoidable p 3

abbrev TargetSums.prime_cases_367_379.Statement : Prop := ∀ n ∈ ([367,373,379] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_383_397.Statement : Prop := ∀ n ∈ ([383,389,397] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_401_419.Statement : Prop := ∀ n ∈ ([401,409,419] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_421_433.Statement : Prop := ∀ n ∈ ([421,431,433] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_439_449.Statement : Prop := ∀ n ∈ ([439,443,449] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_457_463.Statement : Prop := ∀ n ∈ ([457,461,463] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_467_479.Statement : Prop := ∀ n ∈ ([467,479] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_487_491.Statement : Prop := ∀ n ∈ ([487,491] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_band_492_6732.Statement : Prop := ∀ p : Nat, 492 ≤ p → p ≤ 6732 → TargetSums.PrimeCase p → ¬ TargetSums.Avoidable p 3

abbrev TargetSums.prime_cases_499_503.Statement : Prop := ∀ n ∈ ([499,503] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_509_521.Statement : Prop := ∀ n ∈ ([509,521] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_523_541.Statement : Prop := ∀ n ∈ ([523,541] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_547_557.Statement : Prop := ∀ n ∈ ([547,557] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_563_563.Statement : Prop := ∀ n ∈ ([563] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_569_569.Statement : Prop := ∀ n ∈ ([569] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_571_571.Statement : Prop := ∀ n ∈ ([571] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_577_577.Statement : Prop := ∀ n ∈ ([577] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_band_578_6732.Statement : Prop := ∀ p : Nat, 578 ≤ p → p ≤ 6732 → TargetSums.PrimeCase p → ¬ TargetSums.Avoidable p 3

abbrev TargetSums.prime_cases_587_587.Statement : Prop := ∀ n ∈ ([587] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_593_593.Statement : Prop := ∀ n ∈ ([593] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_599_599.Statement : Prop := ∀ n ∈ ([599] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_601_601.Statement : Prop := ∀ n ∈ ([601] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_607_607.Statement : Prop := ∀ n ∈ ([607] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_613_613.Statement : Prop := ∀ n ∈ ([613] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_617_617.Statement : Prop := ∀ n ∈ ([617] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_619_619.Statement : Prop := ∀ n ∈ ([619] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_band_620_6732.Statement : Prop := ∀ p : Nat, 620 ≤ p → p ≤ 6732 → TargetSums.PrimeCase p → ¬ TargetSums.Avoidable p 3

abbrev TargetSums.prime_cases_631_631.Statement : Prop := ∀ n ∈ ([631] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_641_641.Statement : Prop := ∀ n ∈ ([641] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_643_643.Statement : Prop := ∀ n ∈ ([643] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_647_647.Statement : Prop := ∀ n ∈ ([647] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_653_653.Statement : Prop := ∀ n ∈ ([653] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_659_659.Statement : Prop := ∀ n ∈ ([659] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_661_661.Statement : Prop := ∀ n ∈ ([661] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_673_673.Statement : Prop := ∀ n ∈ ([673] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_band_674_6732.Statement : Prop := ∀ p : Nat, 674 ≤ p → p ≤ 6732 → TargetSums.PrimeCase p → ¬ TargetSums.Avoidable p 3

abbrev TargetSums.prime_cases_677_677.Statement : Prop := ∀ n ∈ ([677] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_683_683.Statement : Prop := ∀ n ∈ ([683] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_691_691.Statement : Prop := ∀ n ∈ ([691] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_701_701.Statement : Prop := ∀ n ∈ ([701] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_709_709.Statement : Prop := ∀ n ∈ ([709] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_719_719.Statement : Prop := ∀ n ∈ ([719] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_727_727.Statement : Prop := ∀ n ∈ ([727] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_733_733.Statement : Prop := ∀ n ∈ ([733] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_band_734_6732.Statement : Prop := ∀ p : Nat, 734 ≤ p → p ≤ 6732 → TargetSums.PrimeCase p → ¬ TargetSums.Avoidable p 3

abbrev TargetSums.prime_cases_739_739.Statement : Prop := ∀ n ∈ ([739] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_743_743.Statement : Prop := ∀ n ∈ ([743] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_751_751.Statement : Prop := ∀ n ∈ ([751] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_757_757.Statement : Prop := ∀ n ∈ ([757] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_761_761.Statement : Prop := ∀ n ∈ ([761] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_769_769.Statement : Prop := ∀ n ∈ ([769] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_773_773.Statement : Prop := ∀ n ∈ ([773] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_787_787.Statement : Prop := ∀ n ∈ ([787] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_band_788_6732.Statement : Prop := ∀ p : Nat, 788 ≤ p → p ≤ 6732 → TargetSums.PrimeCase p → ¬ TargetSums.Avoidable p 3

abbrev TargetSums.prime_cases_797_797.Statement : Prop := ∀ n ∈ ([797] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_809_809.Statement : Prop := ∀ n ∈ ([809] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_811_811.Statement : Prop := ∀ n ∈ ([811] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_821_821.Statement : Prop := ∀ n ∈ ([821] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_823_823.Statement : Prop := ∀ n ∈ ([823] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_827_827.Statement : Prop := ∀ n ∈ ([827] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_829_829.Statement : Prop := ∀ n ∈ ([829] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_839_839.Statement : Prop := ∀ n ∈ ([839] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_band_840_6732.Statement : Prop := ∀ p : Nat, 840 ≤ p → p ≤ 6732 → TargetSums.PrimeCase p → ¬ TargetSums.Avoidable p 3

abbrev TargetSums.prime_cases_853_857.Statement : Prop := ∀ n ∈ ([853,857] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_859_863.Statement : Prop := ∀ n ∈ ([859,863] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_877_881.Statement : Prop := ∀ n ∈ ([877,881] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_883_887.Statement : Prop := ∀ n ∈ ([883,887] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_907_911.Statement : Prop := ∀ n ∈ ([907,911] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_919_929.Statement : Prop := ∀ n ∈ ([919,929] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_937_937.Statement : Prop := ∀ n ∈ ([937] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_cases_941_947.Statement : Prop := ∀ n ∈ ([941,947] : List Nat), ¬ TargetSums.Avoidable n 3
abbrev TargetSums.prime_range_948_2052.Statement : Prop := ∀ p : Nat, 948 ≤ p → p ≤ 2052 → TargetSums.PrimeCase p → ¬ TargetSums.Avoidable p 3
abbrev TargetSums.prime_range_2053_4401.Statement : Prop := ∀ p : Nat, 2053 ≤ p → p ≤ 4401 → TargetSums.PrimeCase p → ¬ TargetSums.Avoidable p 3
abbrev TargetSums.prime_range_4402_4738.Statement : Prop := ∀ p : Nat, 4402 ≤ p → p ≤ 4738 → TargetSums.PrimeCase p → ¬ TargetSums.Avoidable p 3
abbrev TargetSums.prime_range_4739_6732.Statement : Prop := ∀ p : Nat, 4739 ≤ p → p ≤ 6732 → TargetSums.PrimeCase p → ¬ TargetSums.Avoidable p 3
