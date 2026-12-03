import TargetSums.Statements

namespace KS78
abbrev Mask := Nat

def clear (left p : Nat) := left ^^^ (left &&& 2^p)

private theorem clear_at (left p i : Nat) :
    (clear left p).testBit i = (left.testBit i && decide (i ≠ p)) := by
  simp only [clear, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
  by_cases same : i = p <;> simp_all <;> cases left.testBit i <;> simp_all <;> omega

def Supply (n : Nat) (f : Nat → Fin 3) (k : Fin 3) (left mask : Nat) : Prop :=
  ∀ s, mask.testBit s = true → ∃ xs : List Nat,
    xs.Nodup ∧ xs.sum+s=n ∧ ∀ v ∈ xs, 0<v ∧ v<n ∧ f v=k ∧ left.testBit v=false

def Fits (n left a b c : Nat) : Prop :=
  (∀ x, left.testBit x=true → 0<x ∧ x<n) ∧
  ∃ (f : Nat → Fin 3) (i j k : Fin 3), (∀ z, z=i ∨ z=j ∨ z=k) ∧
    ¬TargetSums.Represented n f ∧ Supply n f i left a ∧ Supply n f j left b ∧ Supply n f k left c

private theorem sortedWitness {n : Nat} {f : Nat → Fin 3} {k : Fin 3} {xs : List Nat}
    (unique : xs.Nodup) (total : xs.sum=n) (ok : ∀ v ∈ xs, 0<v ∧ v<n ∧ f v=k) :
    TargetSums.Represented n f := by
  let cmp : Nat → Nat → Bool := fun u v => decide (u ≤ v)
  have perm := List.mergeSort_perm xs cmp
  have weak := List.pairwise_mergeSort (le:=cmp)
    (by intro a b c h t; exact decide_eq_true (Nat.le_trans (of_decide_eq_true h) (of_decide_eq_true t)))
    (by intro a b; simp [cmp, Nat.le_total]) xs
  have nd := perm.symm.nodup unique
  refine ⟨k,_,List.Pairwise.imp₂ (fun a b ab neq => Nat.lt_of_le_of_ne (of_decide_eq_true ab) neq) weak nd,?_,?_⟩
  · exact fun v h => ok v (perm.mem_iff.mp h)
  · have sum_perm {l q : List Nat} (h : l.Perm q) : l.sum=q.sum := by
      induction h with
      | nil => rfl
      | cons _ _ ih => simp [ih]
      | swap => simp [Nat.add_left_comm]
      | trans _ _ ih jh => exact ih.trans jh
    exact (sum_perm perm).trans total

private theorem idle {n f k left a} (h : Supply n f k left a) (p : Nat) :
    Supply n f k (clear left p) a := by
  intro s hs
  obtain ⟨xs,nd,sm,ok⟩ := h s hs
  refine ⟨xs,nd,sm,?_⟩
  intro v hv
  obtain ⟨pos,lt,col,un⟩ := ok v hv
  exact ⟨pos,lt,col,by simp [clear_at,un]⟩

private theorem update {n f k left a p} (h : Supply n f k left a)
    (hp : left.testBit p=true) (pos : 0<p) (lt : p<n) (color : f p=k) :
    Supply n f k (clear left p) (a ||| (a >>> p)) := by
  intro s hs
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight] at hs
  rcases hs with old | add
  · exact idle h p s old
  · obtain ⟨xs,nd,sm,ok⟩ := h (p+s) add
    have unused : p ∉ xs := by intro hit; have := (ok p hit).2.2.2; simp_all
    refine ⟨p::xs,List.nodup_cons.mpr ⟨unused,nd⟩,by simp only [List.sum_cons]; omega,?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨pos,lt,color,by simp [clear_at]⟩
    · obtain ⟨pos',lt',col,un⟩ := ok v hv
      exact ⟨pos',lt',col,by simp [clear_at,un]⟩

private theorem deny {n f k left a p} (h : Supply n f k left a)
    (hp : left.testBit p=true) (pos : 0<p) (lt : p<n) (color : f p=k)
    (blocked : a.testBit p=true) : TargetSums.Represented n f := by
  obtain ⟨xs,nd,sm,ok⟩ := h p blocked
  have unused : p ∉ xs := by intro hit; have := (ok p hit).2.2.2; simp_all
  apply sortedWitness (xs:=p::xs) (List.nodup_cons.mpr ⟨unused,nd⟩) (by simp only [List.sum_cons]; omega)
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨pos,lt,color⟩
  · obtain ⟨hp',hl,hc,_⟩:=ok v hv
    exact ⟨hp',hl,hc⟩

theorem conflict {n left a b c : Nat} (dead : left &&& a &&& b &&& c ≠ 0) : ¬Fits n left a b c := by
  rintro ⟨bounds,f,i,j,k,all,no,ha,hb,hc⟩
  obtain ⟨p,hp⟩ := Nat.exists_testBit_of_ne_zero dead
  simp only [Nat.testBit_and,Bool.and_eq_true] at hp
  obtain ⟨⟨⟨hl,aa⟩,bb⟩,cc⟩ := hp
  obtain ⟨pos,lt⟩:=bounds p hl
  rcases all (f p) with first | second | third
  · exact no (deny ha hl pos lt first aa)
  · exact no (deny hb hl pos lt second bb)
  · exact no (deny hc hl pos lt third cc)

theorem branch {n left a b c p} (mem : left.testBit p=true)
    (h₁ : a.testBit p=false → ¬Fits n (clear left p) (a ||| (a >>> p)) b c)
    (h₂ : b.testBit p=false → ¬Fits n (clear left p) a (b ||| (b >>> p)) c)
    (h₃ : c.testBit p=false → ¬Fits n (clear left p) a b (c ||| (c >>> p))) :
    ¬Fits n left a b c := by
  rintro ⟨bounds,f,i,j,k,all,no,ha,hb,hc⟩
  obtain ⟨pos,lt⟩:=bounds p mem
  have smaller : ∀ x, (clear left p).testBit x=true → 0<x ∧ x<n := by
    intro x hx; rw [clear_at,Bool.and_eq_true] at hx; exact bounds x hx.1
  rcases all (f p) with first | second | third
  · cases e : a.testBit p with
    | true => exact no (deny ha mem pos lt first e)
    | false => exact h₁ e ⟨smaller,f,i,j,k,all,no,update ha mem pos lt first,idle hb p,idle hc p⟩
  · cases e : b.testBit p with
    | true => exact no (deny hb mem pos lt second e)
    | false => exact h₂ e ⟨smaller,f,i,j,k,all,no,idle ha p,update hb mem pos lt second,idle hc p⟩
  · cases e : c.testBit p with
    | true => exact no (deny hc mem pos lt third e)
    | false => exact h₃ e ⟨smaller,f,i,j,k,all,no,idle ha p,idle hb p,update hc mem pos lt third⟩

def domain (n : Nat) := (2^n-1) >>> 1 <<< 1
theorem initial {n} (closed : ¬Fits n (domain n) (2^n) (2^n) (2^n)) : ¬TargetSums.Avoidable n 3 := by
  rintro ⟨f,no⟩
  have supply (color : Fin 3) : Supply n f color (domain n) (2^n) := by
    intro x hx
    simp only [Nat.testBit_two_pow,decide_eq_true_eq] at hx
    exact ⟨[],by simp,by simp_all,by simp⟩
  apply closed
  refine ⟨?_,f,0,1,2,by decide,no,supply 0,supply 1,supply 2⟩
  intro x h
  simp only [domain,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one] at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  omega
end KS78

namespace KS78

private theorem swapAB {n l a b c} : Fits n l a b c → Fits n l b a c := by
  rintro ⟨bounds,f,i,j,k,all,no,sa,sb,sc⟩
  exact ⟨bounds,f,j,i,k,fun z => by rcases all z with h|h|h <;> simp_all,no,sb,sa,sc⟩
private theorem swapAC {n l a b c} : Fits n l a b c → Fits n l c b a := by
  rintro ⟨bounds,f,i,j,k,all,no,sa,sb,sc⟩
  exact ⟨bounds,f,k,j,i,fun z => by rcases all z with h|h|h <;> simp_all,no,sc,sb,sa⟩
private theorem swapBC {n l a b c} : Fits n l a b c → Fits n l a c b := by
  rintro ⟨bounds,f,i,j,k,all,no,sa,sb,sc⟩
  exact ⟨bounds,f,i,k,j,fun z => by rcases all z with h|h|h <;> simp_all,no,sa,sc,sb⟩

abbrev next (m p : Nat) := m ||| (m >>> p)
def pick (left a b c : Nat) : Nat :=
  let pair := left &&& ((a &&& b) ||| (b &&& c) ||| (a &&& c))
  let one := left &&& (a ||| b ||| c)
  let mask := if pair != 0 then pair else if one != 0 then one else left
  (mask ^^^ (mask-1)).log2

theorem split {n left a b c p} (mem : left.testBit p=true)
    (one : a.testBit p=false → ¬Fits n (clear left p) (next a p) b c)
    (two : b≠a → b.testBit p=false → ¬Fits n (clear left p) a (next b p) c)
    (three : c≠a → c≠b → c.testBit p=false → ¬Fits n (clear left p) a b (next c p)) :
    ¬Fits n left a b c := by
  have second : b.testBit p=false → ¬Fits n (clear left p) a (next b p) c := by
    by_cases eq : b=a
    · subst b; exact fun e h => one e (swapAB h)
    · exact two eq
  apply branch mem one second
  intro e h
  by_cases ea : c=a
  · subst c; exact one e (swapAC h)
  by_cases eb : c=b
  · subst c; exact second e (swapBC h)
  exact three ea eb e h

end KS78

namespace KS78

def forced (l a b c : Nat) := l &&& ((a &&& b) ||| (a &&& c) ||| (b &&& c))
def readPoint (mask tape : Nat) :=
  if mask=0 then (tape % 128, tape >>> 7) else ((mask ^^^ (mask-1)).log2, tape)

def walk : Nat → Nat → Nat → Nat → Nat → Nat → Option Nat
  | 0,_,_,_,_,_ => none
  | depth+1,left,a,b,c,tape =>
    if left &&& a &&& b &&& c != 0 then some tape else
    let slot := readPoint (forced left a b c) tape
    let p := slot.1
    let l := clear left p
    if left.testBit p then
      (if a.testBit p then some slot.2 else walk depth l (next a p) b c slot.2).bind fun u =>
        (if b==a || b.testBit p then some u else walk depth l a (next b p) c u).bind fun v =>
          if c==a || c==b || c.testBit p then some v else walk depth l a b (next c p) v
    else none

private theorem bind_ok {w : Option Nat} {f : Nat → Option Nat} {z}
    (h : w.bind f = some z) : ∃ v, w=some v ∧ f v=some z := by
  cases w with
  | none => contradiction
  | some v => exact ⟨v,rfl,h⟩

theorem walk_sound (depth l a b c tape out : Nat)
    (ok : walk depth l a b c tape=some out) (n : Nat) : ¬Fits n l a b c := by
  induction depth generalizing l a b c tape out with
  | zero => contradiction
  | succ d ih =>
    simp only [walk] at ok
    split at ok
    · apply conflict; intro e; simp [e] at *
    split at ok
    · obtain ⟨u,au,rest⟩ := bind_ok ok
      obtain ⟨v,bv,cv⟩ := bind_ok rest
      apply split ‹Nat.testBit _ _ = true›
      · intro e
        apply ih
        simpa only [e,Bool.false_eq_true,ite_false] using au
      · intro neq e
        apply ih
        simpa [neq,e] using bv
      · intro neq other e
        apply ih
        simpa [neq,other,e] using cv
    · contradiction
end KS78

namespace KG78At78
open KS78
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 78 0x3fffffffffffffffefb0 0x7fffffc0000000000000 0x40000000000000000000 0x40000000000000000000 := by
  exact walk_sound 73 _ _ _ _ 0x26162918e3428a9a424820b1c3c924269440a348049a1434e0b4458d0f26505052224d0b224d2041a590123a3d3871025295387c5230e644051a3cb25405c516166928414507051a3420a12342a64688f18 0 (by decide +kernel) 78
private theorem h1 : ¬Fits 78 0x3ffbffffffffffffe7b0 0x7fffff80000000000000 0x40040000000000000000 0x40000000000000001000 := by
  exact walk_sound 71 _ _ _ _ 0xc2622549902a789891c8081c28789071e9110f3298fa32c48d1128443904a2468f3c4038d4a2529828848184070a8a 0 (by decide +kernel) 78
private theorem h2 : ¬Fits 78 0x3ffbffffffffffffe7b0 0x7ffc0000000000000000 0x400c0080000000000000 0x40000000000000001000 := by
  exact walk_sound 71 _ _ _ _ 0x24509141a48e841268915325449434210a01e3470f284d20e2a885043884b17 0 (by decide +kernel) 78
private theorem h3 : ¬Fits 78 0x3ffbffffffffffffe7b0 0x7ffc0000000000000000 0x40040000000000000000 0x40080000000000001002 := by
  exact walk_sound 71 _ _ _ _ 0x99e4e5c9923a507954e386992094f1948753151240a1b2a60ba21c34a972c7889a343829c2a48f8f0a48f13081ca252a44e141240f912044e93404840a 0 (by decide +kernel) 78
private theorem h4 : ¬Fits 78 0x3ffbffffffffffffefb0 0x7ffc0000000000000000 0x40040000000000000000 0x40000000000000001000 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h1
  · intro e0 bit; exact h2
  · intro e0 e1 bit; exact h3
private theorem h5 : ¬Fits 78 0x3fffffffffffffffefb0 0x7ffc0000000000000000 0x40040000000000000000 0x40000000000000000000 := by
  apply split (p:=66) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h4
private theorem h6 : ¬Fits 78 0x3fffffffffffffffffb0 0x7ffc0000000000000000 0x40000000000000000000 0x40000000000000000000 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h5
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h7 : ¬Fits 78 0x3effffffffffffffff80 0x7fff8000000000000000 0x41000000000000000000 0x40000000000000000040 := by
  exact walk_sound 71 _ _ _ _ 0x3c890a34e5888b1e60b8f203928a165899d142c6952c3499c222c3953680ea52c34c8c2428a16443c7162828ba0201c9940e648202628a982e6c6882220d1b3054d9f1a449143620a1a268c70f0e4479b2a812103c5859d142ce932e7088c3488f082098c19147d1193e98b9d4638ea34c94909 0 (by decide +kernel) 78
private theorem h8 : ¬Fits 78 0x3effffffffffffffff80 0x7ff80000000000000000 0x45100000000000000000 0x40000000000000000040 := by
  exact walk_sound 71 _ _ _ _ 0xe951c690911048b0c30806883c4849e2048b944c247074a4c492103c924101c7884c950a43238a0e305080b4c3c716125520e105881b44443992a5ca8f184091a405858a 0 (by decide +kernel) 78
private theorem h9 : ¬Fits 78 0x3effffffffffffffff80 0x7ff80000000000000000 0x41000000000000000000 0x44000000000000000044 := by
  exact walk_sound 71 _ _ _ _ 0x4c48895105082026350941a21013263051f2a34a2620304922a24a0e1e20998124d209186cd1c282858c4884a0e169cb0f308c78b146c991185c5161a3120a16210991858b0d1450a8c247878a104c78d4c5881c2c34d92182d21a204488b2c74a0d12687122098a082c9880a303890e284051a40987081e54a934c5c607 0 (by decide +kernel) 78
private theorem h10 : ¬Fits 78 0x3effffffffffffffff90 0x7ff80000000000000000 0x41000000000000000000 0x40000000000000000040 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h7
  · intro e0 bit; exact h8
  · intro e0 e1 bit; exact h9
private theorem h11 : ¬Fits 78 0x3effffffffffffffff90 0x7f000000000000000000 0x43080000000000000000 0x40000000000000000040 := by
  exact walk_sound 72 _ _ _ _ 0x12a14c4470a2c3891518251991a604961e9088c1420c961e585112c487882a4481844350a610284874e4c717183cc231c34b991e4c69d10889201a84d9c22651274244c264e588111e8cd90284051440384092a505184c3041a306cc093084f8d0e90690386039c1845119104930a2a985072480893402840f345498d283530c0e986942c1cda51c24b252e9090834553151e5891d46384a13858ca1282820b 0 (by decide +kernel) 78
private theorem h12 : ¬Fits 78 0x3cffffffffffffffff80 0x7ff00000000000000000 0x41000000000000000020 0x42000000000000000042 := by
  exact walk_sound 70 _ _ _ _ 0x162e847934e4c41322585880e589231a207222a38a1528344152e3919544906080e4cf1d2680e8f128cb8e243490f1050a8f2c8120b308c60e108c6912a8c80b101c413224c70d228d226324c58f34486912c309114c405894c8898c26693081a74c14288c789346cc17327070a 0 (by decide +kernel) 78
private theorem h13 : ¬Fits 78 0x3cffffffffffffffff80 0x7f000000000000000000 0x45100000000000000022 0x42000000000000000042 := by
  exact walk_sound 70 _ _ _ _ 0x99d4c9d196161c8151a60b0b0e212102464c8c105c62510384884e6c6184a20694244c61d4e54a0b1e60a14166ca26162471f2a4090c22384132c2079f203039c1838c10183c916205cb10444458a 0 (by decide +kernel) 78
private theorem h14 : ¬Fits 78 0x3cffffffffffffffff80 0x7f000000000000000000 0x41000000000000000020 0x46200000000000000046 := by
  exact walk_sound 70 _ _ _ _ 0xfa5206879f2e1d299142c91a1c60c0e101c6a12240b9914208111654f92101c6232834d141a2ca961a5910b1420b18185128f14692924a90f92223040736587971a6cb91324c6883a910181694b9046386082a5c591482c607289899826586a04c40509 0 (by decide +kernel) 78
private theorem h15 : ¬Fits 78 0x3cffffffffffffffff90 0x7f000000000000000000 0x41000000000000000020 0x42000000000000000042 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h12
  · intro e0 bit; exact h13
  · intro e0 e1 bit; exact h14
private theorem h16 : ¬Fits 78 0x3effffffffffffffff90 0x7f000000000000000000 0x41000000000000000000 0x42000000000000000042 := by
  apply split (p:=73) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h15
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h17 : ¬Fits 78 0x3effffffffffffffffb0 0x7f000000000000000000 0x41000000000000000000 0x40000000000000000040 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h10
  · intro e0 bit; exact h11
  · intro e0 e1 bit; exact h16
private theorem h18 : ¬Fits 78 0x3fffffffffffffffffb0 0x7f000000000000000000 0x41000000000000000000 0x40000000000000000000 := by
  apply split (p:=72) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h17
private theorem h19 : ¬Fits 78 0x3ffffffffffffffffff0 0x7f000000000000000000 0x40000000000000000000 0x40000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h6
  · intro e0 bit; exact h18
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h20 : ¬Fits 78 0x37ffffffffffffffff60 0x7fff0000000000000000 0x48000000000000000000 0x40000000000000000008 := by
  exact walk_sound 72 _ _ _ _ 0x8a428349131a290182660f9320147122e3071944443192c60a8d1448f8d40993213874da70a30c91203d18c3e50488402479b2434a094c91099225c9941248aa01460d0a309468e4e502954c94c891a151912494605444c41a4c70d251c74ca01a202a5147cb0b 0 (by decide +kernel) 78
private theorem h21 : ¬Fits 78 0x377fffffffffffffff20 0x7ffe0000000000000000 0x48900000000000000000 0x40000000000000000088 := by
  exact walk_sound 70 _ _ _ _ 0x41a205d01144506a02e4c7920a2c9a21c6ca220a249961e4cf9e2c24f9c446460a 0 (by decide +kernel) 78
private theorem h22 : ¬Fits 78 0x377fffffffffffffff20 0x7f800000000000000000 0x49b24000000000000000 0x40000000000000000088 := by
  exact walk_sound 70 _ _ _ _ 0x40d0f248c80b2c50594422c5081e58718423869d2e94c1414444052c544122848405383c597442c28a464cf1930349932430a242e34b984234809 0 (by decide +kernel) 78
private theorem h23 : ¬Fits 78 0x377fffffffffffffff20 0x7f800000000000000000 0x48900000000000000000 0x4100000000000000008a := by
  exact walk_sound 70 _ _ _ _ 0x8931f46587a1324450d26545123e406191c8480c1244890347490d2e486954a2c48a1280d0e3e3c48b2c4108f125111f162842522246a3242890f142938d4a2c7232438c251e34b26228871720809912a3c7091480a8f2e6068a2c60592383c6091080a8c4a508254688c0c2254898283859f2a5c4974e985883858c961a54c9b3030505 0 (by decide +kernel) 78
private theorem h24 : ¬Fits 78 0x377fffffffffffffff60 0x7f800000000000000000 0x48900000000000000000 0x40000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h21
  · intro e0 bit; exact h22
  · intro e0 e1 bit; exact h23
private theorem h25 : ¬Fits 78 0x37ffffffffffffffff60 0x7f800000000000000000 0x48900000000000000000 0x40000000000000000008 := by
  apply split (p:=71) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h24
private theorem h26 : ¬Fits 78 0x377fffffffffffffff20 0x7ffe0000000000000000 0x48000000000000000090 0x40800000000000000008 := by
  exact walk_sound 70 _ _ _ _ 0x78e203238b121a30a95206cca02c304a13e9881a122cc92144529012350181c6518a184cb8b2a8c7092e6129a1a20f911248b8c2c4928f105c9113228d0c1a512901c68f194658585 0 (by decide +kernel) 78
private theorem h27 : ¬Fits 78 0x377fffffffffffffff20 0x7f800000000000000000 0x49200000000000000092 0x40800000000000000008 := by
  exact walk_sound 70 _ _ _ _ 0x4460a0b285c50f445c696164860a1048c0d2c50508289c698423050b44507992a2051640652901824e973e5898b4a28a921a5d18d143128e1624995184930e1a593124450a8a1a7498e2494610129490e289850f2e705164a2c709105069014892912a205923428ba316206203438b231434a97145ca8b1058ba13030485 0 (by decide +kernel) 78
private theorem h28 : ¬Fits 78 0x377fffffffffffffff20 0x7f800000000000000000 0x48000000000000000090 0x41820000000000000008 := by
  exact walk_sound 70 _ _ _ _ 0x100b16449904a605961e447182444c1b22386a22c30b94224058f2a587122a3910c16209a5485c81838945943e4468a 0 (by decide +kernel) 78
private theorem h29 : ¬Fits 78 0x377fffffffffffffff60 0x7f800000000000000000 0x48000000000000000090 0x40800000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h26
  · intro e0 bit; exact h27
  · intro e0 e1 bit; exact h28
private theorem h30 : ¬Fits 78 0x37ffffffffffffffff60 0x7f800000000000000000 0x48000000000000000000 0x40800000000000000008 := by
  apply split (p:=71) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h29
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h31 : ¬Fits 78 0x37ffffffffffffffffe0 0x7f800000000000000000 0x48000000000000000000 0x40000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h20
  · intro e0 bit; exact h25
  · intro e0 e1 bit; exact h30
private theorem h32 : ¬Fits 78 0x377fffffffffffffff40 0x7bf78000000000000000 0x4c800000000000000000 0x40000000000000000088 := by
  exact walk_sound 70 _ _ _ _ 0x14425c6114c405153430ba2182c42528646163420899202869234288951620913263531542890271e248252e3c9131a28826224cda214344913438ba02220a14228d01a44204971e50f9626406a2284099c3c60606 0 (by decide +kernel) 78
private theorem h33 : ¬Fits 78 0x377fffffffffffffff40 0x78f00000000000000000 0x4ee40000000000000000 0x40000000000000000088 := by
  exact walk_sound 70 _ _ _ _ 0x5518e36948981e788902058a921040a8b4a98a0822807982c74c9e4e20609 0 (by decide +kernel) 78
private theorem h34 : ¬Fits 78 0x377fffffffffffffff40 0x78f00000000000000000 0x4c800000000000000000 0x4200000000000000008c := by
  exact walk_sound 70 _ _ _ _ 0x109f4c8088d2c251161e2d1971a585931c25116165520d1821198165ca0e1248b8d307c60b1018f91205c4174a345981a8488c4685317242c70b265470d2c54c11103049c2239398183cc8c2e9848b0c7880e4a64314247c78b1038a9a4c4c68a 0 (by decide +kernel) 78
private theorem h35 : ¬Fits 78 0x377fffffffffffffff60 0x78f00000000000000000 0x4c800000000000000000 0x40000000000000000088 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h32
  · intro e0 bit; exact h33
  · intro e0 e1 bit; exact h34
private theorem h36 : ¬Fits 78 0x37ffffffffffffffff60 0x78f00000000000000000 0x4c800000000000000000 0x40000000000000000008 := by
  apply split (p:=71) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h35
private theorem h37 : ¬Fits 78 0x37ffffffffffffffff60 0x78000000000000000000 0x4c990000000000000000 0x40000000000000000008 := by
  exact walk_sound 72 _ _ _ _ 0x94a8e3c709082240e922a749081260c8f20949882e949224a2048a2644a13248c89d14683201a5d1183e34e192c54d1124944883e606a02a64c0a40504a61014d8f206c99a4c3070b 0 (by decide +kernel) 78
private theorem h38 : ¬Fits 78 0x37ffffffffffffffff60 0x78000000000000000000 0x4c800000000000000000 0x40800000000000000008 := by
  exact walk_sound 72 _ _ _ _ 0x12a22a9ca233029188282479a1844c8d304880946647242a404a4223cb26142440b2a84a8a245878b2e4d28b1050f0d4a24517483460630909951a74b8f404c80a1884992308c60b106071430286964a305982c9450b2c988104438ea4142060932487171a5928f106929130592991a6530d1c2c305 0 (by decide +kernel) 78
private theorem h39 : ¬Fits 78 0x37ffffffffffffffffe0 0x78000000000000000000 0x4c800000000000000000 0x40000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h36
  · intro e0 bit; exact h37
  · intro e0 e1 bit; exact h38
private theorem h40 : ¬Fits 78 0x37fffffffffffffffec0 0x7bfbc000000000000000 0x48000000000000000000 0x44000000000000000008 := by
  exact walk_sound 71 _ _ _ _ 0xe942054c8718451923880707163d216165869c1e2460d2c5cb0c346918d1218c9748589912898a8a 0 (by decide +kernel) 78
private theorem h41 : ¬Fits 78 0x37fffffffffffffffec0 0x7bc00000000000000000 0x48480000000000000000 0x44000000000000000008 := by
  exact walk_sound 71 _ _ _ _ 0x262c2c593263048f2838a22182c50f2a40b151230a121c38a2216245064a503174a2c6183c8530d125c9221e2c9914a54a091a7ca8e2a506093044d921c18521263c4a32e4900d122cb1046304a2402c51b283cb121824d98206488d1454a093a8078a1c588992a2c307 0 (by decide +kernel) 78
private theorem h42 : ¬Fits 78 0x37fffffffffffffffec0 0x7bc00000000000000000 0x48000000000000000000 0x44440000000000000008 := by
  exact walk_sound 71 _ _ _ _ 0xa1c4648f8f2e412141a5488b1454a8b2e3519212283182854513464048c40892941c291931c5d08f16247971c4ca8a185cb0b289c58a2e9068942607232e4110e1628a933a4120a18243164a60714282ca921c283182a34d213e30487 0 (by decide +kernel) 78
private theorem h43 : ¬Fits 78 0x37ffffffffffffffffc0 0x7bc00000000000000000 0x48000000000000000000 0x44000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h40
  · intro e0 bit; exact h41
  · intro e0 e1 bit; exact h42
private theorem h44 : ¬Fits 78 0x37fffffffffffffffec0 0x78780000000000000000 0x4a400000000000000000 0x44000000000000000008 := by
  exact walk_sound 71 _ _ _ _ 0x234254c0f149088f308468a163c9141850a0d164898c245c5a61e28399488098e1468692264850c0e54b151c5098c386870a0e2d119185ca890e60b231e305102e44d19442838c2c5c61d1c24d194244586 0 (by decide +kernel) 78
private theorem h45 : ¬Fits 78 0x37fffffffffffffffec0 0x78000000000000000000 0x4a4a4000000000000000 0x44000000000000000008 := by
  exact walk_sound 71 _ _ _ _ 0x8490f3238d183a2858c365c81c2868c20342ca940e29310244910e0c54925181c48d 0 (by decide +kernel) 78
private theorem h46 : ¬Fits 78 0x37fffffffffffffffec0 0x78000000000000000000 0x4a400000000000000000 0x44440000000000000008 := by
  exact walk_sound 71 _ _ _ _ 0x4a6c7962880a8c2648809445c6934a4460a4c947912030b9c1c6900d1228314466c71d2840d971228316189479a4a24ca41418587 0 (by decide +kernel) 78
private theorem h47 : ¬Fits 78 0x37ffffffffffffffffc0 0x78000000000000000000 0x4a400000000000000000 0x44000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h44
  · intro e0 bit; exact h45
  · intro e0 e1 bit; exact h46
private theorem h48 : ¬Fits 78 0x37ffffffffffffffff80 0x79e00000000000000000 0x48000000000000000000 0x46200000000000000008 := by
  exact walk_sound 71 _ _ _ _ 0x164a9d2212430a120e20a18143519418593951028693263099a1a5110f14203a2224099e1c3c59718488a21c34619247c80d10812991a545a01e304191a5459c4c3530c144c814164890a2a846882a789244e38389 0 (by decide +kernel) 78
private theorem h49 : ¬Fits 78 0x37ffffffffffffffff80 0x78000000000000000000 0x49200000000000000000 0x46200000000000000008 := by
  exact walk_sound 71 _ _ _ _ 0x129a46787131e5c59c302c509384479530246943030b251c245084a54716243c516226880c1650a8c287078b2c946172a24407 0 (by decide +kernel) 78
private theorem h50 : ¬Fits 78 0x37ffffffffffffffff80 0x78000000000000000000 0x48000000000000000000 0x47388000000000000008 := by
  exact walk_sound 71 _ _ _ _ 0x129a345cf171c50b8f166488f2c293151e44f900e246194a94a8c16686912c2c50e263c9211e28c1b343460712951a42e3858d2a40e0e1e28b0d24605932034da61630388 0 (by decide +kernel) 78
private theorem h51 : ¬Fits 78 0x37ffffffffffffffffc0 0x78000000000000000000 0x48000000000000000000 0x46200000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h48
  · intro e0 bit; exact h49
  · intro e0 e1 bit; exact h50
private theorem h52 : ¬Fits 78 0x37ffffffffffffffffe0 0x78000000000000000000 0x48000000000000000000 0x44000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h43
  · intro e0 bit; exact h47
  · intro e0 e1 bit; exact h51
private theorem h53 : ¬Fits 78 0x37fffffffffffffffff0 0x78000000000000000000 0x48000000000000000000 0x40000000000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h31
  · intro e0 bit; exact h39
  · intro e0 e1 bit; exact h52
private theorem h54 : ¬Fits 78 0x3ffffffffffffffffff0 0x78000000000000000000 0x48000000000000000000 0x40000000000000000000 := by
  apply split (p:=75) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h53
private theorem h55 : ¬Fits 78 0x3ffffffffffffffffff8 0x78000000000000000000 0x40000000000000000000 0x40000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h19
  · intro e0 bit; exact h54
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h56 : ¬Fits 78 0x3fffffffffffffffffc0 0x6ff60000000000000000 0x50000000000000000000 0x40000000000000000000 := by
  exact walk_sound 73 _ _ _ _ 0x3858f0e161c490303861a3048c1e2440314225039b464c494381cd0f2a6c78946511a64a1c69e283060e32585884c1ce9540344882888424304081a406071630208201a2cc901640d92125ca2024191112454d131268d2022244992e550130e30e1a1c611184840d8e2a54f134e9491c3c60417486112018312984498b12188111218811231e3869f1c8471c1a743a54690a0a 0 (by decide +kernel) 78
private theorem h57 : ¬Fits 78 0x3fffffffffffffffffc0 0x6ec00000000000000000 0x52800000000000000000 0x40000000000000000000 := by
  exact walk_sound 73 _ _ _ _ 0x13121a51310145490f1e9c82216284a52e38c971a2cb151e6120c1c243162434b25142cba4269099218383174a3cca42e40c8d2254b0d1c24f951a40b8c169898e2e8070c1220f151a5ca8a184cc0f2a8470c122c9952c84590284c494282861b2884d0d0c8498f309488c2e64a1c1a3c524242462122389181280da34c2c312485099c304ce173434407 0 (by decide +kernel) 78
private theorem h58 : ¬Fits 78 0x3dfffffffffffffffec0 0x6eeec000000000000000 0x50000000000000000028 0x42000000000000000000 := by
  exact walk_sound 71 _ _ _ _ 0xf2090c8a2a30907324cf901c2499e28308953418518229861a248ca861a54d191c4cf981294b0b 0 (by decide +kernel) 78
private theorem h59 : ¬Fits 78 0x3dfffffffffffffffec0 0x6ec00000000000000000 0x50500000000000000028 0x42000000000000000000 := by
  exact walk_sound 71 _ _ _ _ 0x986a3422c8931c785902c305272a3cc0c223c50b302871e2630327223cda21e28a930c8d20b165c9a11c186181c3d1254e304a23044d151c7518e185930d2c891a71a4488e186c88d2c2499f223051f3a390981e24d9c283c6112624c22123cb161e6d1153030507 0 (by decide +kernel) 78
private theorem h60 : ¬Fits 78 0x3dfffffffffffffffec0 0x6ec00000000000000000 0x50000000000000000028 0x42420000000000000000 := by
  exact walk_sound 71 _ _ _ _ 0x174a4098d32451981890a9014348941450d93181c693242899f223059148587142644491444c99f3c34586 0 (by decide +kernel) 78
private theorem h61 : ¬Fits 78 0x3dffffffffffffffffc0 0x6ec00000000000000000 0x50000000000000000028 0x42000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h58
  · intro e0 bit; exact h59
  · intro e0 e1 bit; exact h60
private theorem h62 : ¬Fits 78 0x3fffffffffffffffffc0 0x6ec00000000000000000 0x50000000000000000000 0x42000000000000000000 := by
  apply split (p:=73) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h61
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h63 : ¬Fits 78 0x3fffffffffffffffffe0 0x6ec00000000000000000 0x50000000000000000000 0x40000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h56
  · intro e0 bit; exact h57
  · intro e0 e1 bit; exact h62
private theorem h64 : ¬Fits 78 0x3affffffffffffffff20 0x6dfb6000000000000000 0x55000000000000000000 0x40000000000000000050 := by
  exact walk_sound 70 _ _ _ _ 0x98a102a645082e4d10c1c250151450e922068819444c48530290a32e34c15443489c38310222070e16149090b 0 (by decide +kernel) 78
private theorem h65 : ¬Fits 78 0x3affffffffffffffff20 0x6db00000000000000000 0x55aa0000000000000000 0x40000000000000000050 := by
  exact walk_sound 70 _ _ _ _ 0x164c7913e3c61b1648a8c4a586a41e302882c886144a6482024448a41e2c5151e947933e48d8b1060b974828689 0 (by decide +kernel) 78
private theorem h66 : ¬Fits 78 0x3affffffffffffffff20 0x6db00000000000000000 0x55000000000000000000 0x40800000000000000050 := by
  exact walk_sound 70 _ _ _ _ 0x85227445478c245858a44647242c4110e16286123428ba21c2c4922a3cb24162500a3c4c7964a34598463d1a24c305083e506961e5ca0a2c906891698c0c3048e0a1838b152c546252c506a646812234e40405 0 (by decide +kernel) 78
private theorem h67 : ¬Fits 78 0x3affffffffffffffffa0 0x6db00000000000000000 0x55000000000000000000 0x40000000000000000050 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h64
  · intro e0 bit; exact h65
  · intro e0 e1 bit; exact h66
private theorem h68 : ¬Fits 78 0x3bffffffffffffffffa0 0x6db00000000000000000 0x55000000000000000000 0x40000000000000000010 := by
  apply split (p:=72) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h67
private theorem h69 : ¬Fits 78 0x3bffffffffffffffffa0 0x6c000000000000000000 0x55540000000000000000 0x40000000000000000010 := by
  exact walk_sound 72 _ _ _ _ 0x1312164cc8b1888a0a2a8058e126c890302898f129928a181ce151c4c80e125128e185cb8c4058f26265049322245900e146932c2ca9b1a24c191e4508d1860a9b245050e44789974898a974e38c2628409941614d222c2cd122838e141424798227c70a28150264a283992e5478d1640c162e951a41424608 0 (by decide +kernel) 78
private theorem h70 : ¬Fits 78 0x3affffffffffffffff80 0x6c00000000000000006c 0x57a80000000000000000 0x41000000000000000010 := by
  exact walk_sound 70 _ _ _ _ 0x4449226466869532405202e38b151c284272a39298145d28d189088a446081e222892218886881624c0e1e5c69a4098708364c7a5362c89732206991e40c981a24b931234d1210286213030b892c984232e3ca15104100e1828b171a98c102a506083230e911094c221a24587 0 (by decide +kernel) 78
private theorem h71 : ¬Fits 78 0x3affffffffffffffff80 0x6c00000000000000006c 0x55000000000000000000 0x43080000000000000010 := by
  exact walk_sound 70 _ _ _ _ 0x4c52146412274c387971688a0e424c9081894a0f2a6c7082258812223c40a445469522405a32c3cb1220284094c5c693223c6132a4089b24305152c30b251a24b161a9858a108522728606a22c344162c34c11203040b4448691423c7162c98522222c487 0 (by decide +kernel) 78
private theorem h72 : ¬Fits 78 0x3affffffffffffffffa0 0x6c00000000000000006c 0x55000000000000000000 0x41000000000000000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h70
  · intro e0 e1 bit; exact h71
private theorem h73 : ¬Fits 78 0x3bffffffffffffffffa0 0x6c000000000000000000 0x55000000000000000000 0x41000000000000000010 := by
  apply split (p:=72) (by decide)
  · intro bit; exact h72
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h74 : ¬Fits 78 0x3bffffffffffffffffe0 0x6c000000000000000000 0x55000000000000000000 0x40000000000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h68
  · intro e0 bit; exact h69
  · intro e0 e1 bit; exact h73
private theorem h75 : ¬Fits 78 0x3fffffffffffffffffe0 0x6c000000000000000000 0x55000000000000000000 0x40000000000000000000 := by
  apply split (p:=74) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h74
private theorem h76 : ¬Fits 78 0x3bffffffffffffffff80 0x6ffd8000000000000000 0x50000000000000000014 0x44000000000000000000 := by
  exact walk_sound 71 _ _ _ _ 0x1e98c0e285080c4060a163c386082488908388090e2c98714388040c2068b12244880c3c98a0a 0 (by decide +kernel) 78
private theorem h77 : ¬Fits 78 0x3bffffffffffffffff80 0x6f600000000000000000 0x51400000000000000014 0x44000000000000000000 := by
  exact walk_sound 71 _ _ _ _ 0x4a8d094164880c269868b1294a14442c49a28810162830e14246110e20287951a50a0a1c48712186930d161cc8e226130e1868c133a4468738609202030a1414512224c38488 0 (by decide +kernel) 78
private theorem h78 : ¬Fits 78 0x3bffffffffffffffff80 0x6f600000000000000000 0x50000000000000000014 0x45100000000000000000 := by
  exact walk_sound 71 _ _ _ _ 0x91b4280a0c2050788184890e166c80d1c64593304cd1116203a64030887464478f302ca961e6cc0d248070b0e38e9016290951e593111a64a251631125402839f1c44a0d245c71f24305113e3871d248850b0e21016185900c20507162430b1c4028409 0 (by decide +kernel) 78
private theorem h79 : ¬Fits 78 0x3bffffffffffffffffc0 0x6f600000000000000000 0x50000000000000000014 0x44000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h76
  · intro e0 bit; exact h77
  · intro e0 e1 bit; exact h78
private theorem h80 : ¬Fits 78 0x3bffffffffffffffff40 0x6cd80000000000000000 0x52800000000000000014 0x44000000000000000000 := by
  exact walk_sound 71 _ _ _ _ 0x10a53c7c9131850b0b125498c2c8528b12292161a6c6181e2c4934840b12128878a108d2142a385232a3091f1e2859c1c4cb98183d00e124d10e227468a16209a22e2ca8a2a2c6133028d211a2c41d2838b931a2c8181648f101828b141e54b8e4448486 0 (by decide +kernel) 78
private theorem h81 : ¬Fits 78 0x3bffffffffffffffff40 0x6c000000000000000000 0x52a50000000000000014 0x44000000000000000000 := by
  exact walk_sound 71 _ _ _ _ 0x386c7181a50a0b385058a0c58b0a2854696443058940607112e2831648306912e94d172890b0c2e3c9123c4030d125d2942e2ca971630a141a449a01c30488 0 (by decide +kernel) 78
private theorem h82 : ¬Fits 78 0x3bffffffffffffffff40 0x6c000000000000000000 0x52800000000000000014 0x44880000000000000000 := by
  exact walk_sound 71 _ _ _ _ 0x5cea32a546222230a0b2064890285460b28548184a30409465459532247162430a21222440a44492a62c5068b2a4c7174a3848a424879828344984c392a41628406 0 (by decide +kernel) 78
private theorem h83 : ¬Fits 78 0x3bffffffffffffffffc0 0x6c000000000000000000 0x52800000000000000014 0x44000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h80
  · intro e0 bit; exact h81
  · intro e0 e1 bit; exact h82
private theorem h84 : ¬Fits 78 0x3bffffffffffffffffc0 0x6c000000000000000000 0x50000000000000000014 0x46200000000000000000 := by
  exact walk_sound 72 _ _ _ _ 0x404cd193668c8f3434a962e3ce8a182d0911e492a020307224a5880b265c98f1464792205870d2c4c60a4c383884a3c81a28386982e30d9016283923044e10166529b3051210164890d1c284062498a8d285858842548953c3860a466879b329850b46687151c3459b4c2cba042185164c34697308060a42691a61e20389 0 (by decide +kernel) 78
private theorem h85 : ¬Fits 78 0x3bffffffffffffffffe0 0x6c000000000000000000 0x50000000000000000014 0x44000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h79
  · intro e0 bit; exact h83
  · intro e0 e1 bit; exact h84
private theorem h86 : ¬Fits 78 0x3fffffffffffffffffe0 0x6c000000000000000000 0x50000000000000000000 0x44000000000000000000 := by
  apply split (p:=74) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h85
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h87 : ¬Fits 78 0x3ffffffffffffffffff0 0x6c000000000000000000 0x50000000000000000000 0x40000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h63
  · intro e0 bit; exact h75
  · intro e0 e1 bit; exact h86
private theorem h88 : ¬Fits 78 0x3dffffffffffffffff90 0x638c0000000000000000 0x5a000000000000000000 0x40000000000000000020 := by
  exact walk_sound 72 _ _ _ _ 0x8c98c287068a48606954634509363081146387961e350a34c2c4883e5c6151c4440f2c64e8e1a2cf951e487101040b0f20812a71631016243c50b2654896442c418268cd0d1210a20208d1901a2c41c468921616607941c68a8a125c80f1048b8d308c98b2294698287922314246142250990464471b4448a1c46644884034992268068e2e48a154630490464c88c12111154638587 0 (by decide +kernel) 78
private theorem h89 : ¬Fits 78 0x3dffffffffffffffff90 0x63000000000000000000 0x5b680000000000000000 0x40000000000000000020 := by
  exact walk_sound 72 _ _ _ _ 0x24242cf191c10d943234f16189898b2e302094050916263821548384903a3458a1648c112a6520d1230b9e4830894486c80e3644e8f182c50740507121c4c5872c8878f288438c24605a4183d01c305c8a34238a201c4c69d088850d486459746507142a3c8190e9888c2e1c51c203ce161a5929f1a1cc231e2c488 0 (by decide +kernel) 78
private theorem h90 : ¬Fits 78 0x3cffffffffffffffff80 0x67300000000000000000 0x5a00000000000000005a 0x41000000000000000020 := by
  exact walk_sound 70 _ _ _ _ 0x9111f1844a09285860d3e5879f204459f2e4cf8c1624819165d20b1828b961c28a23169061f1424e971e50909145930c308c68a1620d9b4a351a2263c6213230c96163448b285869624344143054425182451c1c447171448b09368c788186489034349a51e6d11010289a32c5d28e4a48587 0 (by decide +kernel) 78
private theorem h91 : ¬Fits 78 0x3cffffffffffffffff80 0x63000000000000000000 0x5a00000000000000005a 0x45100000000000000022 := by
  exact walk_sound 70 _ _ _ _ 0x253a4479d203c6a534209254c2048d185090b34487891c8cd0c4a647252240d201c303962c604183681392206d18f10384a62638a961230997185918f12212941c5078d1258ca3282038a 0 (by decide +kernel) 78
private theorem h92 : ¬Fits 78 0x3cffffffffffffffff90 0x63000000000000000000 0x5a00000000000000005a 0x41000000000000000020 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h90
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h91
private theorem h93 : ¬Fits 78 0x3dffffffffffffffff90 0x63000000000000000000 0x5a000000000000000000 0x41000000000000000020 := by
  apply split (p:=72) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h92
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h94 : ¬Fits 78 0x3dffffffffffffffffd0 0x63000000000000000000 0x5a000000000000000000 0x40000000000000000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h88
  · intro e0 bit; exact h89
  · intro e0 e1 bit; exact h93
private theorem h95 : ¬Fits 78 0x3fffffffffffffffffd0 0x63000000000000000000 0x5a000000000000000000 0x40000000000000000000 := by
  apply split (p:=73) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h94
private theorem h96 : ¬Fits 78 0x3fffffffffffffffff50 0x60c00000000000000000 0x5ad00000000000000000 0x40000000000000000000 := by
  exact walk_sound 73 _ _ _ _ 0x426c712243c3144c4860e1e60d9d4a4880f222490b464d0a51a311963c64e9c288109516687a03e2c90a485068b284c704205120d14549951630ba21a28a8c345059b26912a1141031a446cc1b2678e91204891e1e44d8c463cca22228488 0 (by decide +kernel) 78
private theorem h97 : ¬Fits 78 0x3fffffffffffffffff50 0x60000000000000000000 0x5af5a000000000000000 0x40000000000000000000 := by
  exact walk_sound 73 _ _ _ _ 0x103680c8a4e70d0b2a78d041848a943a8c7864844c25148431424108901a2cd244c2ca1e3e60b90446cd18485891a26104881690a1d385cf9046944232c2c3162a7c8194e6929f2e25008126059c2284f1d404078e 0 (by decide +kernel) 78
private theorem h98 : ¬Fits 78 0x3fffffffffffffffff50 0x60000000000000000000 0x5ad00000000000000000 0x40800000000000000000 := by
  exact walk_sound 73 _ _ _ _ 0x2a94c1f2a40f17103cf952044e101e252182261092348468c266049a423461d2c88b084c2060b40547171a4c60b4c34f16405849848345880828f96205c7982c7080f108cc982290c1f4a84e8b2e4c58d1848995442c61238987982239097185900e1a8c7912e6c70d0828486 0 (by decide +kernel) 78
private theorem h99 : ¬Fits 78 0x3fffffffffffffffffd0 0x60000000000000000000 0x5ad00000000000000000 0x40000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h96
  · intro e0 bit; exact h97
  · intro e0 e1 bit; exact h98
private theorem h100 : ¬Fits 78 0x3dffffffffffffffff80 0x61800000000000000030 0x5fa00000000000000000 0x42000000000000000000 := by
  exact walk_sound 71 _ _ _ _ 0x1c342c9961630a15145518e1034a12463869f4c64a96163d1992050c0d226080c16251171a58b0b1c8d3172c28715322c79c24284142830a231a2131718588881668f8e30584211a28487 0 (by decide +kernel) 78
private theorem h101 : ¬Fits 78 0x3dffffffffffffffff80 0x60000000000000000030 0x5ffe8000000000000000 0x42000000000000000000 := by
  exact walk_sound 71 _ _ _ _ 0x13444c6172e344123a349a01e38491246098b388d28b1a44814325039240304114a791162475393305840d38588160e5841f1a3058a 0 (by decide +kernel) 78
private theorem h102 : ¬Fits 78 0x3dffffffffffffffff80 0x60000000000000000030 0x5fa00000000000000000 0x43080000000000000000 := by
  exact walk_sound 71 _ _ _ _ 0x12142a94a16188cd0e46547871a84b8c2e6130a1a20f191a68d141c4128f3088c23269938b147cca03e309a33228a111c2cc8d4044620144898c2c5908f142c4154a3ca221688b0d2a846113e486132c34914187519f1620389 0 (by decide +kernel) 78
private theorem h103 : ¬Fits 78 0x3dffffffffffffffffc0 0x60000000000000000030 0x5fa00000000000000000 0x42000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h100
  · intro e0 bit; exact h101
  · intro e0 e1 bit; exact h102
private theorem h104 : ¬Fits 78 0x3dffffffffffffffffc0 0x60000000000000000030 0x5a000000000000000000 0x46200000000000000000 := by
  exact walk_sound 72 _ _ _ _ 0x788191060d213a3c91f2231095168d0151858b0b3640b8f161c40d36686a436385182a6480c164cb103085096185501b1c609862258587143442328793242a3c41c2238b91102c3981a44a8e303479a3c343881490a8e3030c961a4928e142d2971c9c78a2e4859a483041a48591911a1c309 0 (by decide +kernel) 78
private theorem h105 : ¬Fits 78 0x3dffffffffffffffffd0 0x60000000000000000030 0x5a000000000000000000 0x42000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h103
  · intro e0 e1 bit; exact h104
private theorem h106 : ¬Fits 78 0x3fffffffffffffffffd0 0x60000000000000000000 0x5a000000000000000000 0x42000000000000000000 := by
  apply split (p:=73) (by decide)
  · intro bit; exact h105
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h107 : ¬Fits 78 0x3ffffffffffffffffff0 0x60000000000000000000 0x5a000000000000000000 0x40000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h95
  · intro e0 bit; exact h99
  · intro e0 e1 bit; exact h106
private theorem h108 : ¬Fits 78 0x3fffffffffffffffff80 0x67bcc000000000000000 0x50000000000000000000 0x48000000000000000000 := by
  exact walk_sound 72 _ _ _ _ 0xc8f2058695206c88e104ca0f38905882a5528c141d3141a58c0d185891920383992e58e111428a933e50588284c90e4844c921438f0f1a4d191387c7a24e94809 0 (by decide +kernel) 78
private theorem h109 : ¬Fits 78 0x3fffffffffffffffff80 0x67300000000000000000 0x51400000000000000000 0x48000000000000000000 := by
  exact walk_sound 72 _ _ _ _ 0x1f449d00c245c4942e2458b246069a483448a1a588144a305974a34c0e443449e3e8130c142099f28391252068b92205c617203040a303481516591a5143049e1e24c0a265879c202c6913024aa01c2ca1a2a30c224034407 0 (by decide +kernel) 78
private theorem h110 : ¬Fits 78 0x3fffffffffffffffff80 0x67300000000000000000 0x50000000000000000000 0x49200000000000000000 := by
  exact walk_sound 72 _ _ _ _ 0xca3425460a3c3881e302c4a4303c99548385883250716163ca1a364068a28908962c3ca8d1828ca24a40487 0 (by decide +kernel) 78
private theorem h111 : ¬Fits 78 0x3fffffffffffffffffc0 0x67300000000000000000 0x50000000000000000000 0x48000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h108
  · intro e0 bit; exact h109
  · intro e0 e1 bit; exact h110
private theorem h112 : ¬Fits 78 0x3dffffffffffffffff40 0x66cc0000000000000000 0x52800000000000000000 0x48000000000000000024 := by
  exact walk_sound 71 _ _ _ _ 0x425459b284c5272c44c121a30a141c5d20c14486911889221161849e4654b061698a0b344071816249971c5ce8f1431216123d2911654a112e847090c6c7102650611287c71a4a4c688 0 (by decide +kernel) 78
private theorem h113 : ¬Fits 78 0x3dffffffffffffffff40 0x66000000000000000000 0x52a50000000000000000 0x48000000000000000024 := by
  exact walk_sound 71 _ _ _ _ 0x29116106c9101a5ca8a28807862a84608164ca0d288068a24513182c4921a1a5cd0d2e88786102ce941c60c171028a9c1030d9114687231818589 0 (by decide +kernel) 78
private theorem h114 : ¬Fits 78 0x3dffffffffffffffff40 0x66000000000000000000 0x52800000000000000000 0x48900000000000000024 := by
  exact walk_sound 71 _ _ _ _ 0x90b992c3cc0c28987084a5c713264440b4e5479528345162630ba41e2c4232e38a111e30b182251090102c4a42234c98123099516452101820a161c5930e105921a2c504942e30c231634506 0 (by decide +kernel) 78
private theorem h115 : ¬Fits 78 0x3dffffffffffffffffc0 0x66000000000000000000 0x52800000000000000000 0x48000000000000000024 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h112
  · intro e0 bit; exact h113
  · intro e0 e1 bit; exact h114
private theorem h116 : ¬Fits 78 0x3fffffffffffffffffc0 0x66000000000000000000 0x52800000000000000000 0x48000000000000000000 := by
  apply split (p:=73) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h115
private theorem h117 : ¬Fits 78 0x3fffffffffffffffffc0 0x66000000000000000000 0x50000000000000000000 0x4a400000000000000000 := by
  exact walk_sound 73 _ _ _ _ 0x101e751a0284c894365919330305132c444a12a44c26123030d2e387961828c9638407091650f234c98b8d0c98b0e224858612249961a6060e24884861628e121c686242e30d1116248921c8920e286060f4c64c06165128e18283954a58693124c80a423c897463451a2a907090e88d0f249080b164c98d34948072e34d90165518c0e24d122c4c3a32828308 0 (by decide +kernel) 78
private theorem h118 : ¬Fits 78 0x3fffffffffffffffffe0 0x66000000000000000000 0x50000000000000000000 0x48000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h111
  · intro e0 bit; exact h116
  · intro e0 e1 bit; exact h117
private theorem h119 : ¬Fits 78 0x3effffffffffffffff20 0x61c30000000000000000 0x55000000000000000000 0x48000000000000000048 := by
  exact walk_sound 71 _ _ _ _ 0x4c88a191230918125110f0a291181c507172434ba618911a70a245a34c98c0a2460791384048b3c40795424050e2440c1a1c2c4852a546114438492302ce0f1828a2214591113640688 0 (by decide +kernel) 78
private theorem h120 : ¬Fits 78 0x3effffffffffffffff20 0x61800000000000000000 0x55aa0000000000000000 0x48000000000000000048 := by
  exact walk_sound 71 _ _ _ _ 0x2a24a54592283c613284d28c1a5510c22710270a2c5171e40c0c348868a3278b9648545933a4060e466459426286122a30ca2422c488 0 (by decide +kernel) 78
private theorem h121 : ¬Fits 78 0x3effffffffffffffff20 0x61800000000000000000 0x55000000000000000000 0x48900000000000000048 := by
  exact walk_sound 71 _ _ _ _ 0x4640c192494d0c166cb0e405c61928385894a686952a384972248ca21e385a03230c941628b15185520d16244242828b171e3119a18451101a25121165460c245859a18485894a548172a887221e28405 0 (by decide +kernel) 78
private theorem h122 : ¬Fits 78 0x3effffffffffffffffa0 0x61800000000000000000 0x55000000000000000000 0x48000000000000000048 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h119
  · intro e0 bit; exact h120
  · intro e0 e1 bit; exact h121
private theorem h123 : ¬Fits 78 0x3fffffffffffffffffa0 0x61800000000000000000 0x55000000000000000000 0x48000000000000000000 := by
  apply split (p:=72) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h122
private theorem h124 : ¬Fits 78 0x3fffffffffffffffffa0 0x60000000000000000000 0x55540000000000000000 0x48000000000000000000 := by
  exact walk_sound 73 _ _ _ _ 0x74b0a2a5478c2660711383c60b4054714424061f30312242a34a9a101478a1248c902c3d30b1c68d902658c223434b122624b8d262499f202050c2254594423c61c3a5cd262228a8b1a8d3151a6091a1c286084c64694285470a2a545972c5918a1824287 0 (by decide +kernel) 78
private theorem h125 : ¬Fits 78 0x3fffffffffffffffffa0 0x60000000000000000000 0x55000000000000000000 0x49200000000000000000 := by
  exact walk_sound 73 _ _ _ _ 0x1e326cd1f244089d24311912c30b141658b0a0e2468c46646942a384982a5c6182a9068a0e9529b1644b9046547941a386094448511464059924287a23a2c4871051294163499318250981e48e101a28b8d205c516443859032612a1363cb0b2224405 0 (by decide +kernel) 78
private theorem h126 : ¬Fits 78 0x3fffffffffffffffffe0 0x60000000000000000000 0x55000000000000000000 0x48000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h123
  · intro e0 bit; exact h124
  · intro e0 e1 bit; exact h125
private theorem h127 : ¬Fits 78 0x3fffffffffffffffff60 0x60c00000000000000000 0x50000000000000000000 0x4c800000000000000000 := by
  exact walk_sound 73 _ _ _ _ 0xb9d44951101c5c80a1254a8d1e312161c34c913c3848b0c7cb102844b901634f942634f0f165cb0d2258ba318243083c50f9a24306923038a9c3a3459f4888b121430a98185d28b1a25296144100f166c712208c90c2888514443d28c1a206113040c8e38406894068795463c5114640ba11424419209089b2c2c305 0 (by decide +kernel) 78
private theorem h128 : ¬Fits 78 0x3fffffffffffffffff60 0x60000000000000000000 0x50a00000000000000000 0x4c800000000000000000 := by
  exact walk_sound 73 _ _ _ _ 0x164a5cfa01e50511245c799444050940547142c38511243cc124a305091068b254454795289078e285081a3a7c6102888a8b264c50c1c451144a8cb9618391971c6078e16253151a5c98b1248b8c2e7c60b1414406 0 (by decide +kernel) 78
private theorem h129 : ¬Fits 78 0x3fffffffffffffffff60 0x60000000000000000000 0x50000000000000000000 0x4c990000000000000000 := by
  exact walk_sound 73 _ _ _ _ 0xb15188108916310a0441869546149154a4d2952a4c914348cb951858b0c16590a22c50a221878b1d2e84686162469b2c7d214244449c244c99e22245a32640994242cca22060e8f36512a7162440a 0 (by decide +kernel) 78
private theorem h130 : ¬Fits 78 0x3fffffffffffffffffe0 0x60000000000000000000 0x50000000000000000000 0x4c800000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h127
  · intro e0 bit; exact h128
  · intro e0 e1 bit; exact h129
private theorem h131 : ¬Fits 78 0x3ffffffffffffffffff0 0x60000000000000000000 0x50000000000000000000 0x48000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h118
  · intro e0 bit; exact h126
  · intro e0 e1 bit; exact h130
private theorem h132 : ¬Fits 78 0x3ffffffffffffffffff8 0x60000000000000000000 0x50000000000000000000 0x40000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h87
  · intro e0 bit; exact h107
  · intro e0 e1 bit; exact h131
private theorem h133 : ¬Fits 78 0x3ffffffffffffffffffc 0x60000000000000000000 0x40000000000000000000 0x40000000000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h55
  · intro e0 bit; exact h132
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h134 : ¬Fits 78 0x3ffffffffffffffffffe 0x40000000000000000000 0x40000000000000000000 0x40000000000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h133
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬TargetSums.Avoidable 78 3 := initial h134
end KG78At78

namespace KB78
theorem forced_78 : ¬TargetSums.Avoidable 78 3 := KG78At78.result
end KB78


theorem TargetSums.composite_78 : TargetSums.composite_78.Statement := KB78.forced_78
