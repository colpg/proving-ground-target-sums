import TargetSums.Statements

namespace KS60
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
end KS60

namespace KS60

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

end KS60

namespace KS60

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
end KS60

namespace KG60At60
open KS60
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 60 0xfffffffffffffb0 0x1fff000000000000 0x1000000000000000 0x1000000000000000 := by
  exact walk_sound 56 _ _ _ _ 0x1a549922c7899e3848a1512348913640a84384c99d2c3c78f361038e2240a092864e91264088d247840a244079e20144952050789343870f323ce042a28d97323c9112064a9d1240c9c205080e247839b246c81a3874b111e34a1c204c49d2a14a1c362858824149081444e09386c7112a74413146ce8f2058815347878a16248840a20413083c2890e2428810107911268e9936706931a3cc1d3634b8c 0 (by decide +kernel) 60
private theorem h1 : ¬Fits 60 0xfbfffffffffff80 0x1fffe00000000000 0x1040000000000000 0x1000000000000040 := by
  exact walk_sound 53 _ _ _ _ 0xd1c2a44797225088d2644e8b0e2cc1a3850a131c407132c70512326c688141ce982468a8e3078e073248397342039b263059520483983c3c70e104c90f106458f2470d081c509972670889 0 (by decide +kernel) 60
private theorem h2 : ¬Fits 60 0xfbfffffffffff80 0x1ffe000000000000 0x1144000000000000 0x1000000000000040 := by
  exact walk_sound 53 _ _ _ _ 0x3491412589091c1c6921c50e943440593223840d2c5c38e2a7078d2660715327458a 0 (by decide +kernel) 60
private theorem h3 : ¬Fits 60 0xfbfffffffffff80 0x1ffe000000000000 0x1040000000000000 0x1100000000000044 := by
  exact walk_sound 53 _ _ _ _ 0xc973a7078e143c909325491b185ce8a166870b2a3458a2840510322858836505133428410364058f3a3448e205080a2c48a121020b103450b1d3078607 0 (by decide +kernel) 60
private theorem h4 : ¬Fits 60 0xfbfffffffffff90 0x1ffe000000000000 0x1040000000000000 0x1000000000000040 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h1
  · intro e0 bit; exact h2
  · intro e0 e1 bit; exact h3
private theorem h5 : ¬Fits 60 0xfbfffffffffff90 0x1fc0000000000000 0x10c2000000000000 0x1000000000000040 := by
  exact walk_sound 54 _ _ _ _ 0x78e19263c48f1e2490a105868a1e2081c1424393143070f1a484160e34d1522408901a684092074414363438926343913c48a1d1e44915181c78e124871c1030695343c9143a2820b 0 (by decide +kernel) 60
private theorem h6 : ¬Fits 60 0xfbfffffffffff90 0x1fc0000000000000 0x1040000000000000 0x1080000000000042 := by
  exact walk_sound 54 _ _ _ _ 0x284cc1a3c3c90d1c3c4103a2038c3c4c58b36284101e287153078407282c68b343440b1c384121630399247480a126888716348071040d8e124060f1a3c6991868f0b1e247102420699181c41c3040793285c58a165840b242c3921c5488e2020e101c44c0c101c608206091e1a70789263c7881638c8c2a685880e3498e3250f101e40e16202c49724206991e504983438504 0 (by decide +kernel) 60
private theorem h7 : ¬Fits 60 0xfbfffffffffffb0 0x1fc0000000000000 0x1040000000000000 0x1000000000000040 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h4
  · intro e0 bit; exact h5
  · intro e0 e1 bit; exact h6
private theorem h8 : ¬Fits 60 0xfffffffffffffb0 0x1fc0000000000000 0x1040000000000000 0x1000000000000000 := by
  apply split (p:=54) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h7
private theorem h9 : ¬Fits 60 0xffffffffffffff0 0x1fc0000000000000 0x1000000000000000 0x1000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h8
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h10 : ¬Fits 60 0xdffffffffffff60 0x1fffc00000000000 0x1200000000000000 0x1000000000000008 := by
  exact walk_sound 54 _ _ _ _ 0xd171a2860a3c4499920147110c3ca9a186891d122028f3054c8f2224c1b2c30b8a2640b8d1c3c60c1a64417205098f18506903244b0b 0 (by decide +kernel) 60
private theorem h11 : ¬Fits 60 0xdffffffffffff60 0x1fe0000000000000 0x1224000000000000 0x1000000000000008 := by
  exact walk_sound 54 _ _ _ _ 0x50c9024309891648693342450e1e2c99916284183840c8d263c7123034c1c3c6c7111228d0f1444c0c122090c2a64b9d282ca0f1040e0c1414610164460a103c50c3a68405206450d1620b8b344c6161a7091d20248913c74d941a4891d124cd8f3230506 0 (by decide +kernel) 60
private theorem h12 : ¬Fits 60 0xdffffffffffff60 0x1fe0000000000000 0x1200000000000000 0x1020000000000008 := by
  exact walk_sound 54 _ _ _ _ 0x6ce1e1c605911c6c88d3034610166c81a382c40b3260a102860b1a106cf0d1444d111e284122820895142c50f2220e9c1824d0f1444d8a1e5078b1228f0d306ce961840499223c81d1c24413105cc9e1e48613203491838304852e70f1b243089c1824a181648d091a50f0c246868820486151e20911383840c26549182c2c286 0 (by decide +kernel) 60
private theorem h13 : ¬Fits 60 0xdffffffffffffe0 0x1fe0000000000000 0x1200000000000000 0x1000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h10
  · intro e0 bit; exact h11
  · intro e0 e1 bit; exact h12
private theorem h14 : ¬Fits 60 0xdffffffffffff60 0x1e3c000000000000 0x1320000000000000 0x1000000000000008 := by
  exact walk_sound 54 _ _ _ _ 0x54d153c4849b203040b1e4848d182c406223458b38789192674609324080e161878c1078d8d1454b1820449082240c081824d941450e8b107070c2640692266878938405113434492206440938688142668d943a30305 0 (by decide +kernel) 60
private theorem h15 : ¬Fits 60 0xdffffffffffff60 0x1e00000000000000 0x1326400000000000 0x1000000000000008 := by
  exact walk_sound 54 _ _ _ _ 0x81b3c588921040908123888c2c20d89142490f2854a052e6c29c1c28c961e4429b2e30796246470b 0 (by decide +kernel) 60
private theorem h16 : ¬Fits 60 0xdffffffffffff60 0x1e00000000000000 0x1320000000000000 0x1020000000000008 := by
  exact walk_sound 54 _ _ _ _ 0x90f2c7480f12649092074488164cd131450e0a3a3030e2a40e1e20405881e70590322c81d103049228404192870e0f1c2c305 0 (by decide +kernel) 60
private theorem h17 : ¬Fits 60 0xdffffffffffffe0 0x1e00000000000000 0x1320000000000000 0x1000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h14
  · intro e0 bit; exact h15
  · intro e0 e1 bit; exact h16
private theorem h18 : ¬Fits 60 0xdffffffffffffc0 0x1ef0000000000000 0x1200000000000000 0x1100000000000008 := by
  exact walk_sound 54 _ _ _ _ 0x89c3474e97144468a0c3c989185c88a1a3c589204061032285971a24c8b1c48510363048626287120c60e8c121cc0f124cd0c16287921838d89141870e0c486861250a9c3a487991c1850e222c9991628c101238b0d143c99e32745860e5c70c247438b204c613186c6890c34b143a54508 0 (by decide +kernel) 60
private theorem h19 : ¬Fits 60 0xdffffffffffffc0 0x1e00000000000000 0x1290000000000000 0x1100000000000008 := by
  exact walk_sound 54 _ _ _ _ 0x1c3244f0d18289901844506222870f2428310127030b0e4078c186890b1470c9e3a3070a18403891a5878a207450b1a305913a585072628e12221c8951c2838b22383962c3050e2630a10382c308 0 (by decide +kernel) 60
private theorem h20 : ¬Fits 60 0xdffffffffffffc0 0x1e00000000000000 0x1200000000000000 0x1188000000000008 := by
  exact walk_sound 54 _ _ _ _ 0x68c9c3a64d0e163c689182c59a2028a14143ca8c0e24b11162c58f1448d9e181c413304cd8b1628495223cc091420d0e143480b2c4459236244072e44b0c1c28911101c88e1e2c78e1a2c80d1044788226c5122a284171c1c486 0 (by decide +kernel) 60
private theorem h21 : ¬Fits 60 0xdffffffffffffe0 0x1e00000000000000 0x1200000000000000 0x1100000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h18
  · intro e0 bit; exact h19
  · intro e0 e1 bit; exact h20
private theorem h22 : ¬Fits 60 0xdfffffffffffff0 0x1e00000000000000 0x1200000000000000 0x1000000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h13
  · intro e0 bit; exact h17
  · intro e0 e1 bit; exact h21
private theorem h23 : ¬Fits 60 0xffffffffffffff0 0x1e00000000000000 0x1200000000000000 0x1000000000000000 := by
  apply split (p:=57) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h22
private theorem h24 : ¬Fits 60 0xffffffffffffff8 0x1e00000000000000 0x1000000000000000 0x1000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h9
  · intro e0 bit; exact h23
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h25 : ¬Fits 60 0xfffffffffffffc0 0x1bfd800000000000 0x1400000000000000 0x1000000000000000 := by
  exact walk_sound 55 _ _ _ _ 0x54c12165cd1a2018a933a547953434d1424705881a58a9a302ce190c5c6921e78a172238d17287038c1c4080e1260b1210183102e584181054a0a 0 (by decide +kernel) 60
private theorem h26 : ¬Fits 60 0xfffffffffffffc0 0x1bb0000000000000 0x14a0000000000000 0x1000000000000000 := by
  exact walk_sound 55 _ _ _ _ 0x364050d1c2848d343858f36384861c3c70b3844d062260a9a3a4488e124080b225c609106488c2460609284c91b186c686324460d283c50f2e3889a1618a113034407 0 (by decide +kernel) 60
private theorem h27 : ¬Fits 60 0xfffffffffffffc0 0x1bb0000000000000 0x1400000000000000 0x1080000000000000 := by
  exact walk_sound 55 _ _ _ _ 0x1e6ce0f2c78c12143490c0e4470c161c7131248d8d161891b1e3c50e3664606363c519347859330304892234c0e184cc1d2c687152230513262478c286478e3030507203038c32384982a2861a0c34a112058588 0 (by decide +kernel) 60
private theorem h28 : ¬Fits 60 0xfffffffffffffe0 0x1bb0000000000000 0x1400000000000000 0x1000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h25
  · intro e0 bit; exact h26
  · intro e0 e1 bit; exact h27
private theorem h29 : ¬Fits 60 0xeffffffffffffa0 0x1b6c000000000000 0x1540000000000000 0x1000000000000010 := by
  exact walk_sound 54 _ _ _ _ 0x70c953c44d0b143480b123cd89144078b226860a104c80f1e6448b282860a283071524688080a4870c1e482882a74e10242c5131e6899c1a2488a1040d0e1274a0f284cc9d121461d3878d1118688143448587 0 (by decide +kernel) 60
private theorem h30 : ¬Fits 60 0xeffffffffffffa0 0x1b00000000000000 0x1555000000000000 0x1000000000000010 := by
  exact walk_sound 54 _ _ _ _ 0x343c60d28384932024e8c0e60709147070c1e709900e145971a2c4913a3c6051e54e982624b092a508100a6078b24247161448a0a0e3c90a3624608 0 (by decide +kernel) 60
private theorem h31 : ¬Fits 60 0xeffffffffffffa0 0x1b00000000000000 0x1540000000000000 0x1040000000000010 := by
  exact walk_sound 54 _ _ _ _ 0x1e68799222061d202099d1028e92164080a1024c8e184851236745081e64b9d1a4840b226c71932745890e38a9a3c4878a104851c186051138205892e44b92102c9982c68f162058d081430c0e287090a383cc12323cb1d122c385 0 (by decide +kernel) 60
private theorem h32 : ¬Fits 60 0xeffffffffffffe0 0x1b00000000000000 0x1540000000000000 0x1000000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h29
  · intro e0 bit; exact h30
  · intro e0 e1 bit; exact h31
private theorem h33 : ¬Fits 60 0xfffffffffffffe0 0x1b00000000000000 0x1540000000000000 0x1000000000000000 := by
  apply split (p:=56) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h32
private theorem h34 : ¬Fits 60 0xeffffffffffffc0 0x1bd8000000000000 0x1400000000000014 0x1100000000000000 := by
  exact walk_sound 54 _ _ _ _ 0x68a192c2858b2220396383870720288911a34f0c3428397203880a3a6858710387102038e0a102459030685892c406172a6491d20288141c30e8b0e4468c1e7068734409141c2441a203081a1820b161c38c8818209102050506 0 (by decide +kernel) 60
private theorem h35 : ¬Fits 60 0xeffffffffffffc0 0x1b00000000000000 0x14a0000000000014 0x1100000000000000 := by
  exact walk_sound 54 _ _ _ _ 0x814365c60b266840938307141e2440a304c59126245121e7058a1018a0f1a2c90a0c5861c16248191a6cd1c3274c911a2478b324060d2240e9536304883070a90122888e123cc0a105c88a222c8132c30d0d2c78588362c611382c413222ca8c14508102424307 0 (by decide +kernel) 60
private theorem h36 : ¬Fits 60 0xeffffffffffffc0 0x1b00000000000000 0x1400000000000014 0x1188000000000000 := by
  exact walk_sound 54 _ _ _ _ 0x1664c1b1a3ce9c1e60b8c164880f1a3071d363890a243868f28383882e4469022283922864d901c28406344c415323050c1e2c60d163081b0c28a0d2e20389 0 (by decide +kernel) 60
private theorem h37 : ¬Fits 60 0xeffffffffffffe0 0x1b00000000000000 0x1400000000000014 0x1100000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h34
  · intro e0 bit; exact h35
  · intro e0 e1 bit; exact h36
private theorem h38 : ¬Fits 60 0xfffffffffffffe0 0x1b00000000000000 0x1400000000000000 0x1100000000000000 := by
  apply split (p:=56) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h37
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h39 : ¬Fits 60 0xffffffffffffff0 0x1b00000000000000 0x1400000000000000 0x1000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h28
  · intro e0 bit; exact h33
  · intro e0 e1 bit; exact h38
private theorem h40 : ¬Fits 60 0xf7fffffffffff90 0x18e3000000000000 0x1680000000000000 0x1000000000000020 := by
  exact walk_sound 54 _ _ _ _ 0xd0d143c98a124090f28685891064a08245068b343840f382c6121e6c41a1a242182e70416166c789222091b302848c26407123024413186c71726648122e28c9b3878587 0 (by decide +kernel) 60
private theorem h41 : ¬Fits 60 0xf7fffffffffff90 0x18c0000000000000 0x16da000000000000 0x1000000000000020 := by
  exact walk_sound 54 _ _ _ _ 0x3638c951e60f09282c5112230899226c690263c58a0e4490b0e1cd1d184c9122660f0f2a68e1c203cb172634993386ca0e24383921464892342c488 0 (by decide +kernel) 60
private theorem h42 : ¬Fits 60 0xf7fffffffffff90 0x18c0000000000000 0x1680000000000000 0x1040000000000020 := by
  exact walk_sound 54 _ _ _ _ 0x3a48e1a1e4069318247181a38893181c916284040e125c78c262c488207449b34744071468f1d2878809247060a206470a1a705093048a9a142c4173a7078d1250708267048a22446151c34b1a1028d91382c384 0 (by decide +kernel) 60
private theorem h43 : ¬Fits 60 0xf7fffffffffffd0 0x18c0000000000000 0x1680000000000000 0x1000000000000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h40
  · intro e0 bit; exact h41
  · intro e0 e1 bit; exact h42
private theorem h44 : ¬Fits 60 0xfffffffffffffd0 0x18c0000000000000 0x1680000000000000 0x1000000000000000 := by
  apply split (p:=55) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h43
private theorem h45 : ¬Fits 60 0xfffffffffffff50 0x1830000000000000 0x16b4000000000000 0x1000000000000000 := by
  exact walk_sound 55 _ _ _ _ 0x1e48b9d242c60f304cd09083069b222ca941674a1924287902010b9e1444d8c167050f3a282062264911204478c3228488 0 (by decide +kernel) 60
private theorem h46 : ¬Fits 60 0xfffffffffffff50 0x1800000000000000 0x16bd680000000000 0x1000000000000000 := by
  exact walk_sound 55 _ _ _ _ 0x285899224242113258909084480c0844b1d3c348881664917085cd8d3828b861018b961e18f1d1458b8d1018e903c5059238748162440d84205c812084cd0d327878e 0 (by decide +kernel) 60
private theorem h47 : ¬Fits 60 0xfffffffffffff50 0x1800000000000000 0x16b4000000000000 0x1020000000000000 := by
  exact walk_sound 55 _ _ _ _ 0x3648e16223c492245068c2268610343058f1a345951840d0b10105151c3ca9b1e20898162c6121c58e183274e0e1a44c0d0828486 0 (by decide +kernel) 60
private theorem h48 : ¬Fits 60 0xfffffffffffffd0 0x1800000000000000 0x16b4000000000000 0x1000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h45
  · intro e0 bit; exact h46
  · intro e0 e1 bit; exact h47
private theorem h49 : ¬Fits 60 0xfffffffffffffd0 0x1800000000000000 0x1680000000000000 0x1080000000000000 := by
  exact walk_sound 56 _ _ _ _ 0x1870d0c1c54c9e3a48891186850c24487071034b0e1440b8c1644a19385c78e2c3850d1070e8f161cd911c38687102870d184468a16589921074c8d0e18496205c6131a208141c54b8b1440d121c3480b1040c8b303460e146490d24605880e2438f24206981c249132a2c81420784181c3489c363058a2a4460f342069434407961e40815182c48d2438e161c3c68a1038c1e103470b2e58d8a121c304 0 (by decide +kernel) 60
private theorem h50 : ¬Fits 60 0xffffffffffffff0 0x1800000000000000 0x1680000000000000 0x1000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h44
  · intro e0 bit; exact h48
  · intro e0 e1 bit; exact h49
private theorem h51 : ¬Fits 60 0xfffffffffffffc0 0x19cc000000000000 0x1400000000000000 0x1200000000000000 := by
  exact walk_sound 55 _ _ _ _ 0x171a28a9212445111c2c413203c513223451720243913834909144878b2064508285871034307081448d9e1824b90164068c142c91a1a203941c348882654a0c141ce911858c0e0e388991620992227478d2840486 0 (by decide +kernel) 60
private theorem h52 : ¬Fits 60 0xfffffffffffffc0 0x1980000000000000 0x14a0000000000000 0x1200000000000000 := by
  exact walk_sound 55 _ _ _ _ 0x6091b262058b1e28a1b1620e11183c6881624e0f1848a0c103ce883a6ce09246468a0c2880d2030d88165070a3a68e90102c70e145089518185893270a0c1e4450f362c3091c2cc0d1244d8a184880b2c64486186c89d3834407 0 (by decide +kernel) 60
private theorem h53 : ¬Fits 60 0xfffffffffffffc0 0x1980000000000000 0x1400000000000000 0x1290000000000000 := by
  exact walk_sound 55 _ _ _ _ 0x9912450b1d2e308891440e8c0c38b0a18587091618e90122489d162888c222c491366088f3a4459b22305072624690144c90f30384871c4858d241c81a0e24a173428308 0 (by decide +kernel) 60
private theorem h54 : ¬Fits 60 0xfffffffffffffe0 0x1980000000000000 0x1400000000000000 0x1200000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h51
  · intro e0 bit; exact h52
  · intro e0 e1 bit; exact h53
private theorem h55 : ¬Fits 60 0xfffffffffffffa0 0x1860000000000000 0x1540000000000000 0x1200000000000000 := by
  exact walk_sound 55 _ _ _ _ 0x79a3868b0e34345891840494183859d2828a9a16244152430a9b1a24e8a24484903660f0a1014d90163c612382c5111a4451d2438e0f1830619162440e383070a38488983424598202880b1c4050e2a2c48520307091e7051c3234407 0 (by decide +kernel) 60
private theorem h56 : ¬Fits 60 0xfffffffffffffa0 0x1800000000000000 0x1555000000000000 0x1200000000000000 := by
  exact walk_sound 55 _ _ _ _ 0x5498c1848591363099d142480f3a3868b2c60d1d344c48d262050c164061a2234690243c6083a2c60e144c79a1824287 0 (by decide +kernel) 60
private theorem h57 : ¬Fits 60 0xfffffffffffffa0 0x1800000000000000 0x1540000000000000 0x1248000000000000 := by
  exact walk_sound 55 _ _ _ _ 0x50c9d3a30c8b184048d2228694124871d141cd0d2a7880f1824e8f1650c8a121c40e36404953434511242cb143424405 0 (by decide +kernel) 60
private theorem h58 : ¬Fits 60 0xfffffffffffffe0 0x1800000000000000 0x1540000000000000 0x1200000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h55
  · intro e0 bit; exact h56
  · intro e0 e1 bit; exact h57
private theorem h59 : ¬Fits 60 0xfffffffffffffe0 0x1800000000000000 0x1400000000000000 0x1320000000000000 := by
  exact walk_sound 56 _ _ _ _ 0x2a14e88326cd882c4c792285cb0c2e3460b1c548162674f1c1624c911244b0b2050590247458910288171c40b1d3c4090a123870a242cd0a1220b911e68b8f1c4081d322860e2e746901624d14124068b14144062e38889203cb8c1c4888b0c3c7101e345933648a1c3c74486106898d2630c0d166ca0a2a68689184059234344101c24e911448c891050b92323ce1e1618287 0 (by decide +kernel) 60
private theorem h60 : ¬Fits 60 0xffffffffffffff0 0x1800000000000000 0x1400000000000000 0x1200000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h54
  · intro e0 bit; exact h58
  · intro e0 e1 bit; exact h59
private theorem h61 : ¬Fits 60 0xffffffffffffff8 0x1800000000000000 0x1400000000000000 0x1000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h39
  · intro e0 bit; exact h50
  · intro e0 e1 bit; exact h60
private theorem h62 : ¬Fits 60 0xffffffffffffffc 0x1800000000000000 0x1000000000000000 0x1000000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h24
  · intro e0 bit; exact h61
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h63 : ¬Fits 60 0xffffffffffffffe 0x1000000000000000 0x1000000000000000 0x1000000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h62
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬TargetSums.Avoidable 60 3 := initial h63
end KG60At60

namespace KB60
theorem forced_60 : ¬TargetSums.Avoidable 60 3 := KG60At60.result
end KB60


theorem TargetSums.composite_60 : TargetSums.composite_60.Statement := KB60.forced_60
