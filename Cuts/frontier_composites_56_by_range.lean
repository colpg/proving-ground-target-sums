import TargetSums.Statements

/-- `frontier_composites_56` from its eleven ranges, which tile 56 to 2209: by cases on where n lies. -/
theorem TargetSums.frontier_composites_56_by_range
    (r1 : TargetSums.composites_56_71.Statement)
    (r2 : TargetSums.composites_72_86.Statement)
    (r3 : TargetSums.composites_87_116.Statement)
    (r4 : TargetSums.composites_117_160.Statement)
    (r5 : TargetSums.composites_161_246.Statement)
    (r6 : TargetSums.composites_247_376.Statement)
    (r7 : TargetSums.composites_377_480.Statement)
    (r8 : TargetSums.composites_481_696.Statement)
    (r9 : TargetSums.composites_697_960.Statement)
    (r10 : TargetSums.composites_961_1516.Statement)
    (r11 : TargetSums.composites_1517_2209.Statement) :
    TargetSums.frontier_composites_56.Statement := by
  intro n lo hi prim comp
  by_cases c1 : n ≤ 71
  · exact r1 n lo c1 prim comp
  by_cases c2 : n ≤ 86
  · exact r2 n (by omega) c2 prim comp
  by_cases c3 : n ≤ 116
  · exact r3 n (by omega) c3 prim comp
  by_cases c4 : n ≤ 160
  · exact r4 n (by omega) c4 prim comp
  by_cases c5 : n ≤ 246
  · exact r5 n (by omega) c5 prim comp
  by_cases c6 : n ≤ 376
  · exact r6 n (by omega) c6 prim comp
  by_cases c7 : n ≤ 480
  · exact r7 n (by omega) c7 prim comp
  by_cases c8 : n ≤ 696
  · exact r8 n (by omega) c8 prim comp
  by_cases c9 : n ≤ 960
  · exact r9 n (by omega) c9 prim comp
  by_cases c10 : n ≤ 1516
  · exact r10 n (by omega) c10 prim comp
  exact r11 n (by omega) hi prim comp
