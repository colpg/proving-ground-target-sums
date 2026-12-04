import TargetSums.Statements

namespace KS125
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
end KS125

namespace KS125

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

end KS125

namespace KS125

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
end KS125

namespace KG125At125
open KS125
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 125 0x1ffffffffffffffffffffffffeffefb0 0x3fffffffffffe0000000000000000000 0x20000000000000000000000000000000 0x20000000000000000000000000000000 := by
  exact walk_sound 119 _ _ _ _ 0x2770692133ac199458d0f8d1eb50ac20f58325ec44b82e98d1320653b80850c9d46f0ea26a5cda27ca8d9a44f1e912a984a452982b808456a91010d976ecd79e 0 (by decide +kernel) 125
private theorem h1 : ¬Fits 125 0x1ffffffffffffffffffffffffeffefb0 0x3fffffe0000000000000000000000000 0x20000020000000000000000000000000 0x20000000000000000000000000000000 := by
  exact walk_sound 119 _ _ _ _ 0x50f5536769df1456e963950b4a8e4a48f0e243cf0e0ea550a0815da728f54aa50f022124156a828994a242a171126a543e2455f142aa0ebe265931a66c99b53a40fa65e65a2926892ad4480dad709d39a743c42f24bc72e7c80b37428d39c52710251ea4f2146890a01aad1a11ae5bb85c650a04a714bc40656245a3c8a978e0b17 0 (by decide +kernel) 125
private theorem h2 : ¬Fits 125 0x1fffffffffffffffffffffffffffefb0 0x3fffffe0000000000000000000000000 0x20000000000000000000000000000000 0x20000000000000000000000000000000 := by
  apply split (p:=24) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h1
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h3 : ¬Fits 125 0x1ffdffffffffffffffffffffffffe3b0 0x3ffffffff00000000000000000000000 0x20020000000000000000000000000000 0x20000000000000000000000000001000 := by
  exact walk_sound 117 _ _ _ _ 0x748165ee43b808cdf284cbd38f32411a44ec4f1238a52b23a2132b4af4b3e40a4f964c658a22825a3d26bd68e32b5dbd5e79f301051abc42d899c42a11a74615b141a4572562a56393ea5015 0 (by decide +kernel) 125
private theorem h4 : ¬Fits 125 0x1ffdffffffffffffffffffffffffe3b0 0x3fffffc0000000000000000000000000 0x200a0080000000000000000000000000 0x20000000000000000000000000001000 := by
  exact walk_sound 117 _ _ _ _ 0x2012712881e88da01e1c69b20d1ca03a98b955ee5db64445e0f50f47175071b230e94e9b54d0ab5547c896 0 (by decide +kernel) 125
private theorem h5 : ¬Fits 125 0x1ffdffffffffffffffffffffffffe3b0 0x3fffffc0000000000000000000000000 0x20020000000000000000000000000000 0x20080000000000000000000000001004 := by
  exact walk_sound 117 _ _ _ _ 0x119738ed38d326de161e8d33c42f0e117480b9f4a3c6a14820caa384880f40986a676548296c452bb20359bd1c4c4a14cb521472849a2425960e0874c1a72708256cf51b21c7909a6c708194a996a05a78a0852acfa35884907 0 (by decide +kernel) 125
private theorem h6 : ¬Fits 125 0x1ffdffffffffffffffffffffffffe7b0 0x3fffffc0000000000000000000000000 0x20020000000000000000000000000000 0x20000000000000000000000000001000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h3
  · intro e0 bit; exact h4
  · intro e0 e1 bit; exact h5
private theorem h7 : ¬Fits 125 0x1ffdffffffffffffffffffffffffe7b0 0x3ffe0000000000000000000000000000 0x20060040000000000000000000000000 0x20000000000000000000000000001000 := by
  exact walk_sound 118 _ _ _ _ 0x1c123245219303d7212a851161c8ce242255113724478d46c562a34ddd2e1e8448a4434aaa447d4114a74e363c8872c6ee11233258c1132f870f40f082652213357c4869d501131a78ecfa430e90ab76b5ea850cc7055aa9e871010f353e98a297a4c517 0 (by decide +kernel) 125
private theorem h8 : ¬Fits 125 0x1ff9ffffffffffffffffffffffffe3b0 0x3fffff80000000000000000000000000 0x20020000000000000000000000000800 0x20040000000000000000000000001002 := by
  exact walk_sound 116 _ _ _ _ 0x2a70548ae4478ea1207dd941a2511d2a75a1a1e382b11e4c7252084b961ca133c764c7853c847244c48aa250849840eedba1288c8ab3a48ab24048f202a4513e2691e8d4ce881412943a1441c21c444029c6e748a74a39da71e8999a1c112a628992ac3c4c3b33ef90226484908 0 (by decide +kernel) 125
private theorem h9 : ¬Fits 125 0x1ff9ffffffffffffffffffffffffe3b0 0x3ffe0000000000000000000000000000 0x200a0080000000000000000000000802 0x20040000000000000000000000001002 := by
  exact walk_sound 116 _ _ _ _ 0xcce9f2888a202af8a1f6299db16af4e2c7c5501a126d28e44e4c0d306821572bd1a136f872e5a60b96 0 (by decide +kernel) 125
private theorem h10 : ¬Fits 125 0x1ff9ffffffffffffffffffffffffe3b0 0x3ffe0000000000000000000000000000 0x20020000000000000000000000000800 0x200c0100000000000000000000001006 := by
  exact walk_sound 116 _ _ _ _ 0x356cecea64c6cea52a882a24620207265cd96484d7191e10297306911d2014d2762f49880e49b222450f932284eac2c5c7a1425d0b62e8dc121e386b774cd012367c41308b901c3ef8f130e94e9752647045e6523a241d6be62f1a0e08dd93e0e40a89 0 (by decide +kernel) 125
private theorem h11 : ¬Fits 125 0x1ff9ffffffffffffffffffffffffe7b0 0x3ffe0000000000000000000000000000 0x20020000000000000000000000000800 0x20040000000000000000000000001002 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h8
  · intro e0 bit; exact h9
  · intro e0 e1 bit; exact h10
private theorem h12 : ¬Fits 125 0x1ffdffffffffffffffffffffffffe7b0 0x3ffe0000000000000000000000000000 0x20020000000000000000000000000000 0x20040000000000000000000000001002 := by
  apply split (p:=114) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h11
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h13 : ¬Fits 125 0x1ffdffffffffffffffffffffffffefb0 0x3ffe0000000000000000000000000000 0x20020000000000000000000000000000 0x20000000000000000000000000001000 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h6
  · intro e0 bit; exact h7
  · intro e0 e1 bit; exact h12
private theorem h14 : ¬Fits 125 0x1fffffffffffffffffffffffffffefb0 0x3ffe0000000000000000000000000000 0x20020000000000000000000000000000 0x20000000000000000000000000000000 := by
  apply split (p:=113) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h13
private theorem h15 : ¬Fits 125 0x1fffffffffffffffffffffffffffffb0 0x3ffe0000000000000000000000000000 0x20000000000000000000000000000000 0x20000000000000000000000000000000 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h2
  · intro e0 bit; exact h14
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h16 : ¬Fits 125 0x1f7ffffffffffffffffffffffffbfd80 0x3ffffffffff800000000000000000000 0x20800000000000000000000000000000 0x20000000000000000000000000000040 := by
  exact walk_sound 116 _ _ _ _ 0x21423979f16bda142a90cb9346cdab2aa5bb562d5a26306ca8e6a459a0 0 (by decide +kernel) 125
private theorem h17 : ¬Fits 125 0x1f7ffffffffffffffffffffffffbfd80 0x3fffffe0000000000000000000000000 0x20800820000000000000000000000000 0x20000000000000000000000000000040 := by
  exact walk_sound 116 _ _ _ _ 0x20d165ce911b3e4d83b54a4c916ae1baf28395a35ec0f2242883a950f889f1c292af1a8d20b46f0b98 0 (by decide +kernel) 125
private theorem h18 : ¬Fits 125 0x1f7ffffffffffffffffffffffffbfd80 0x3fffffe0000000000000000000000000 0x20800000000000000000000000000000 0x20000800000000000000000000000040 := by
  exact walk_sound 116 _ _ _ _ 0x2c39c372c5d19e304501114891381c2050d4c450251c80fa67c6068758d15a2268ceb578ece134690f1626757a44a78c0b42b8b0828a599d16f911c5c2ce205684b972c7129440ccb10588888c 0 (by decide +kernel) 125
private theorem h19 : ¬Fits 125 0x1f7ffffffffffffffffffffffffffd80 0x3fffffe0000000000000000000000000 0x20800000000000000000000000000000 0x20000000000000000000000000000040 := by
  apply split (p:=18) (by decide)
  · intro bit; exact h16
  · intro e0 bit; exact h17
  · intro e0 e1 bit; exact h18
private theorem h20 : ¬Fits 125 0x1f7ffffffffffffffffffffffffffd80 0x3fffc000000000000000000000000000 0x20904000000000000000000000000000 0x20000000000000000000000000000040 := by
  exact walk_sound 117 _ _ _ _ 0x121d48292311829038182068e2e5d9183a64816284178e7044435407148a70ec3aa3668e2c5435db56e90c9d5a855983c54fa71491d941875d9276406a548a1d8d207129c2e88f34465842634f5c233a99a1d288d0230e689b72c34d256889b286e7070f 0 (by decide +kernel) 125
private theorem h21 : ¬Fits 125 0x1f6ffffffffffffffffffffffffffc80 0x3fffffc0000000000000000000000000 0x20800000000000000000000000000208 0x20100000000000000000000000000040 := by
  exact walk_sound 115 _ _ _ _ 0x7c8cbb64248fb830385a742888a5725c70a3ce53143274b8a3e99e96201de9f2a9128f4478a8b1c9499e24ac7a174f4a0e0e80e944080b902890f3d424c51a38a453878ec8a420591a15678a972658a2c6cf9cbb7484b905891e923088d2a5ad8b326af8d8d 0 (by decide +kernel) 125
private theorem h22 : ¬Fits 125 0x1f6ffffffffffffffffffffffffffc80 0x3fffc000000000000000000000000000 0x20a0800000000000000000000000020a 0x20100000000000000000000000000040 := by
  exact walk_sound 115 _ _ _ _ 0x1b242258f17148cf3638547a4445cb0f38d50a03a94623462c5134e40e271e692272028e2736a8e131635aa22494f8b1a8118c4a5139a1a2c39f4430b3732492a21abdf120e29ca82099191168cba33a5061f788532c707878e 0 (by decide +kernel) 125
private theorem h23 : ¬Fits 125 0x1f6ffffffffffffffffffffffffffc80 0x3fffc000000000000000000000000000 0x20800000000000000000000000000208 0x20301000000000000000000000000040 := by
  exact walk_sound 115 _ _ _ _ 0x44e1c1e1a8d1146494938403851c4a4928a208120e449c50b22b8d9e428518d1c8120c3eacc12163db9e146929c228100a465861d626050e1e8108f6081d8f1c95d933cd07331e3052372485b536712ab1c292241491c161c3d2a02099a9518849273631b3c222858d62a8aa15248b2154412382c386903c64b1b6a4ca24506482c4244587 0 (by decide +kernel) 125
private theorem h24 : ¬Fits 125 0x1f6ffffffffffffffffffffffffffd80 0x3fffc000000000000000000000000000 0x20800000000000000000000000000208 0x20100000000000000000000000000040 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h21
  · intro e0 bit; exact h22
  · intro e0 e1 bit; exact h23
private theorem h25 : ¬Fits 125 0x1f7ffffffffffffffffffffffffffd80 0x3fffc000000000000000000000000000 0x20800000000000000000000000000000 0x20100000000000000000000000000040 := by
  apply split (p:=116) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h24
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h26 : ¬Fits 125 0x1f7fffffffffffffffffffffffffff80 0x3fffc000000000000000000000000000 0x20800000000000000000000000000000 0x20000000000000000000000000000040 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h19
  · intro e0 bit; exact h20
  · intro e0 e1 bit; exact h25
private theorem h27 : ¬Fits 125 0x1d77fffffffffffffffffffffffffb80 0x3fffff00000000000000000000000000 0x22880000000000000000000000000000 0x20000000000000000000000000000450 := by
  exact walk_sound 115 _ _ _ _ 0xdd215409081e745468e627ca225034821343523a2c407095050ea24a404a53cec98c1e9ca2b3434b3c26ec90c1c21d9a3884a231238ea566f0c0d5a4cd271ea1c982ac4d8c208cda678888873aed313488089540908a03ce48951ea5f355688c254290d9844404252878e9844307ac4aec812461deb9329101954e101a265cea75a84b0b 0 (by decide +kernel) 125
private theorem h28 : ¬Fits 125 0x1d77fffffffffffffffffffffffff380 0x3fffff80000000000000000000000000 0x2288a200000000000000000000000000 0x20000000000000000000000000000450 := by
  exact walk_sound 114 _ _ _ _ 0x16a41ee5aa15680b2746894966c78a0e628d21d34887253cc8e2b6a38a10 0 (by decide +kernel) 125
private theorem h29 : ¬Fits 125 0x1d77fffffffffffffffffffffffff380 0x3ffc0000000000000000000000000000 0x228cf314400000000000000000000000 0x20000000000000000000000000000450 := by
  exact walk_sound 114 _ _ _ _ 0x1c1f249500c1a8129048f098c128530f4c6c88c2c95d131221121187df101e5d2bb2625291784d23430e4689101cea34a1d4b9243c8102825e383a6511862a0ca73e64a0e 0 (by decide +kernel) 125
private theorem h30 : ¬Fits 125 0x1d77fffffffffffffffffffffffff380 0x3ffc0000000000000000000000000000 0x2288a200000000000000000000000000 0x20040000000000000000000000000450 := by
  exact walk_sound 114 _ _ _ _ 0x1d20444492142350221a3c734485d1a51c3510e76548887250da3424491d46512b6203862148391113c3079f3241d111af84357a506896af5c9e5424826209138852699971a2492218811252ca130d5074908427510d1e79e102824707 0 (by decide +kernel) 125
private theorem h31 : ¬Fits 125 0x1d77fffffffffffffffffffffffffb80 0x3ffc0000000000000000000000000000 0x2288a200000000000000000000000000 0x20000000000000000000000000000450 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h28
  · intro e0 bit; exact h29
  · intro e0 e1 bit; exact h30
private theorem h32 : ¬Fits 125 0x1d77ffffffffffffffffffffffffff80 0x3ffc0000000000000000000000000000 0x22880000000000000000000000000000 0x20000000000000000000000000000450 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h27
  · intro e0 bit; exact h31
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h33 : ¬Fits 125 0x1f77ffffffffffffffffffffffffff80 0x3ffc0000000000000000000000000000 0x22880000000000000000000000000000 0x20000000000000000000000000000440 := by
  apply split (p:=121) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h32
private theorem h34 : ¬Fits 125 0x1f7fffffffffffffffffffffffffff80 0x3ffc0000000000000000000000000000 0x22880000000000000000000000000000 0x20000000000000000000000000000040 := by
  apply split (p:=115) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h33
private theorem h35 : ¬Fits 125 0x1d7fffffffffffffffffffffffffef00 0x3fffffff800000000000000000000000 0x20800000000000000000000000000010 0x22000000000000000000000000000044 := by
  exact walk_sound 115 _ _ _ _ 0x293cd589f2070d193471b922cb4f9e6a6ce1a2c656166268a1732b0fa9469d098 0 (by decide +kernel) 125
private theorem h36 : ¬Fits 125 0x1d7fffffffffffffffffffffffffef00 0x3ffff800000000000000000000000000 0x20820800000000000000000000000010 0x22000000000000000000000000000044 := by
  exact walk_sound 115 _ _ _ _ 0x2778f5ba940ddda22084da43ee501a24b5e3d4acd01c1a9d32744ecb10149c6b74288c393e8901a4e5d23334606af3070b10149d1a25e710142684fad4648708 0 (by decide +kernel) 125
private theorem h37 : ¬Fits 125 0x1d7fffffffffffffffffffffffffef00 0x3ffff800000000000000000000000000 0x20800000000000000000000000000010 0x22022000000000000000000000000044 := by
  exact walk_sound 115 _ _ _ _ 0x558be7295e3b608882136904a238494be724d99c346cc2a626129a205042d74f519840592a348b5e961c9d2282ad888b6c6c80a 0 (by decide +kernel) 125
private theorem h38 : ¬Fits 125 0x1d7fffffffffffffffffffffffffff00 0x3ffff800000000000000000000000000 0x20800000000000000000000000000010 0x22000000000000000000000000000044 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h35
  · intro e0 bit; exact h36
  · intro e0 e1 bit; exact h37
private theorem h39 : ¬Fits 125 0x1d3ffffffffffffffffffffffffffd00 0x3ffffe00000000000000000000000000 0x20c10000000000000000000000000010 0x220000000000000000000000000000cc := by
  exact walk_sound 114 _ _ _ _ 0xc8d933c909143c88729168dd161e40f9f209c529428c8883c8c8a56e4490b4a8558c38dcb1032b50255a88a0d 0 (by decide +kernel) 125
private theorem h40 : ¬Fits 125 0x1d3ffffffffffffffffffffffffffd00 0x3ffc0000000000000000000000000000 0x20d16080000000000000000000000010 0x220000000000000000000000000000cc := by
  exact walk_sound 114 _ _ _ _ 0x1a172a9500e24ed19142dca10183d02518950121c7101238d8b111a29a9d268120d289519246d8b0d188918d44f890e46e46b81c3c50878887213c484234038eb82420515488918a1071a911e3521b68686bb44849975054d9e52386a14a28d312e386105c74a973064b2c3a791a21c444343c4cf1b2e392bc2c4860b 0 (by decide +kernel) 125
private theorem h41 : ¬Fits 125 0x1d3ffffffffffffffffffffffffffd00 0x3ffc0000000000000000000000000000 0x20c10000000000000000000000000010 0x221100000000000000000000000000cc := by
  exact walk_sound 114 _ _ _ _ 0xe9b9f3035a213090f111e31a182a9118c1e8d00c40e4a101c2dd25289528c42dc90e1eb4f1954909a848e498f1629da4268cf944ae8b0d22dd094428490e5690c342e5860a3c8479c72508204c3cdb62a446264a392b42c3d1b82ad9d0d1828588 0 (by decide +kernel) 125
private theorem h42 : ¬Fits 125 0x1d3fffffffffffffffffffffffffff00 0x3ffc0000000000000000000000000000 0x20c10000000000000000000000000010 0x220000000000000000000000000000cc := by
  apply split (p:=9) (by decide)
  · intro bit; exact h39
  · intro e0 bit; exact h40
  · intro e0 e1 bit; exact h41
private theorem h43 : ¬Fits 125 0x1d7fffffffffffffffffffffffffff00 0x3ffc0000000000000000000000000000 0x20c10000000000000000000000000010 0x22000000000000000000000000000044 := by
  apply split (p:=118) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h42
private theorem h44 : ¬Fits 125 0x1d3bfffffffffffffffffffffffff700 0x3fffff80000000000000000000000000 0x208000000000000000000000000008b2 0x22440000000000000000000000000044 := by
  exact walk_sound 113 _ _ _ _ 0x2c345529c325989c3e91c97202520c3c989254e61b941a2533c2a3c43a4859c1d3884f111c21b213c948201e352291c7db9822204a14c510bc2834f9c229db951c212956e6479f3e892101230f992c7dc922a9c69b444132732e490d108910d46dcb0f129cd217288a0a 0 (by decide +kernel) 125
private theorem h45 : ¬Fits 125 0x1d3bfffffffffffffffffffffffff700 0x3ffc0000000000000000000000000000 0x208000000000000000000000000008b2 0x22444880000000000000000000000044 := by
  exact walk_sound 113 _ _ _ _ 0xdc9bc4c48f25225de0e4451f2326891921a29a21269488f4295a932a2842d2e6d2a510311a02281c9518288367cede201839b212a8d00c2235a9b2c88b9624d8f942ad4b931a21b232e9900d223cfa31a811111c20f242290eb5283471f4240f342a4440c14f5d265050fa6289d022222869f4c4d11c22292b92c40609 0 (by decide +kernel) 125
private theorem h46 : ¬Fits 125 0x1d3bffffffffffffffffffffffffff00 0x3ffc0000000000000000000000000000 0x208000000000000000000000000008b2 0x22440000000000000000000000000044 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h44
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h45
private theorem h47 : ¬Fits 125 0x1d7bffffffffffffffffffffffffff00 0x3ffc0000000000000000000000000000 0x20800000000000000000000000000830 0x22440000000000000000000000000044 := by
  apply split (p:=118) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h46
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h48 : ¬Fits 125 0x1d7fffffffffffffffffffffffffff00 0x3ffc0000000000000000000000000000 0x20800000000000000000000000000010 0x22440000000000000000000000000044 := by
  apply split (p:=114) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h47
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h49 : ¬Fits 125 0x1d7fffffffffffffffffffffffffff80 0x3ffc0000000000000000000000000000 0x20800000000000000000000000000010 0x22000000000000000000000000000044 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h38
  · intro e0 bit; exact h43
  · intro e0 e1 bit; exact h48
private theorem h50 : ¬Fits 125 0x1f7fffffffffffffffffffffffffff80 0x3ffc0000000000000000000000000000 0x20800000000000000000000000000000 0x22000000000000000000000000000044 := by
  apply split (p:=121) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h49
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h51 : ¬Fits 125 0x1f7fffffffffffffffffffffffffff90 0x3ffc0000000000000000000000000000 0x20800000000000000000000000000000 0x20000000000000000000000000000040 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h26
  · intro e0 bit; exact h34
  · intro e0 e1 bit; exact h50
private theorem h52 : ¬Fits 125 0x1e7bfffffffffffffffffffffffff380 0x3fffffffc00000000000000000000000 0x21840000000000000000000000000000 0x20000000000000000000000000000860 := by
  exact walk_sound 114 _ _ _ _ 0x71f3a5912c4c607123cac9257c20799567993a1e384ac4ce969f48bcf995c5db1c4cc5094 0 (by decide +kernel) 125
private theorem h53 : ¬Fits 125 0x1e7bfffffffffffffffffffffffff380 0x3fffff00000000000000000000000000 0x218c6100000000000000000000000000 0x20000000000000000000000000000860 := by
  exact walk_sound 114 _ _ _ _ 0x6c830365149a3e40a9f346cf9f7240a8f 0 (by decide +kernel) 125
private theorem h54 : ¬Fits 125 0x1e7bfffffffffffffffffffffffff380 0x3fffff00000000000000000000000000 0x21840000000000000000000000000000 0x20080000000000000000000000000862 := by
  exact walk_sound 114 _ _ _ _ 0x1ea12a7d30e4070989187d2143e7c60946e4a0e1aa8b9c409c790368c8206c4c7893a98ab63244dbd22ec90d181dd1e2a89e1928a491c4c64c104ea0b2a3848607187921044adf0f2498f0f6af898e128ca1d2c8c72430d898d187519046d8b110e9899d4c3ceaa4690e931cad3286a88908 0 (by decide +kernel) 125
private theorem h55 : ¬Fits 125 0x1e7bfffffffffffffffffffffffff780 0x3fffff00000000000000000000000000 0x21840000000000000000000000000000 0x20000000000000000000000000000860 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h52
  · intro e0 bit; exact h53
  · intro e0 e1 bit; exact h54
private theorem h56 : ¬Fits 125 0x1e7bfffffffffffffffffffffffff780 0x3f87f000000000000000000000000000 0x239c4000000000000000000000000000 0x20000000000000000000000000000860 := by
  exact walk_sound 115 _ _ _ _ 0x6ec0c982278e174a8070920e9da430a12271485e921a303a87ac8c141c75097447490c22c0f193c9c90d5a54d255039314467898a122101e2c95e181280e9c4ae8b0e14912261875e991a85e98587192412283a44080aa13cd4b9158a0ea8325109b7260934309d923122840f 0 (by decide +kernel) 125
private theorem h57 : ¬Fits 125 0x1e7bfffffffffffffffffffffffff780 0x3f87f000000000000000000000000000 0x21840000000000000000000000000000 0x220000000000000000000000000008e6 := by
  exact walk_sound 115 _ _ _ _ 0x3b5c58a8e687cb22443040f3c70b9d3c4c41e685c8905e6cd1d3a6c82244411332c4451d386d314525c88a4074abb24384096490c232ee0a0f20dcd9348393b92840523248138f32eca17726050e3498e362629125649088c10a1d26307d01138d0b90148138c488080a4ceca0e12c8a9926c0c984a84b3b7c68687 0 (by decide +kernel) 125
private theorem h58 : ¬Fits 125 0x1e7bfffffffffffffffffffffffff790 0x3f87f000000000000000000000000000 0x21840000000000000000000000000000 0x20000000000000000000000000000860 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h55
  · intro e0 bit; exact h56
  · intro e0 e1 bit; exact h57
private theorem h59 : ¬Fits 125 0x1e7ffffffffffffffffffffffffff790 0x3f87f000000000000000000000000000 0x21840000000000000000000000000000 0x20000000000000000000000000000060 := by
  apply split (p:=114) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h58
private theorem h60 : ¬Fits 125 0x1e7ffffffffffffffffffffffffff790 0x3f800000000000000000000000000000 0x21843080000000000000000000000000 0x20000000000000000000000000000060 := by
  exact walk_sound 117 _ _ _ _ 0x72949974650523486071f4a55420726478a187d1954e81c981e293303879d166e3078e1a98c1a2258c963454b306ce5c3758bdebc78f109b3e30e2474ed3214c390a64e44bb8384ceb618916343844b10 0 (by decide +kernel) 125
private theorem h61 : ¬Fits 125 0x1e7ffffffffffffffffffffffffff790 0x3f800000000000000000000000000000 0x21840000000000000000000000000000 0x20040000000000000000000000000060 := by
  exact walk_sound 117 _ _ _ _ 0x7ae1d9f2aece0e2c9c7984ce46a42684f91488068c1c29e22209501124a8b99484cea02891d961c3460926e51a51c49ca52280f8f1c34d21248d00e1a88f8f46ecc0d1824ea02c7120f3aec78d22911be1c34aa27c4088c1421eba6e9888e74888a33a3860f66989a1484872544550b9243c68a4c64927307500e3e8c610149d18c4eec9921e2099a4450f9f283d1a31e85d1222411a71c99d91187d00e7c486a7745d4221028487 0 (by decide +kernel) 125
private theorem h62 : ¬Fits 125 0x1e7fffffffffffffffffffffffffff90 0x3f800000000000000000000000000000 0x21840000000000000000000000000000 0x20000000000000000000000000000060 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h59
  · intro e0 bit; exact h60
  · intro e0 e1 bit; exact h61
private theorem h63 : ¬Fits 125 0x1f7fffffffffffffffffffffffffff90 0x3f800000000000000000000000000000 0x21840000000000000000000000000000 0x20000000000000000000000000000040 := by
  apply split (p:=120) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h62
private theorem h64 : ¬Fits 125 0x1e7ffffffffffffffffffffffffffb80 0x3ffffe00000000000000000000000000 0x20800000000000000000000000000020 0x21000000000000000000000000000042 := by
  exact walk_sound 116 _ _ _ _ 0x1f1f247cf8b2681210409c7884e5141a2a1c6261884a2616a89ad2e404a24c491382a403a530809185065f38184c40d34edc3d428890f7498c9d3048a2d2a74d231654a98208d19574f8a0f12818ae2c6d42244c0e973a79a1a527ce0e 0 (by decide +kernel) 125
private theorem h65 : ¬Fits 125 0x1e77fffffffffffffffffffffffff980 0x3ffffc00000000000000000000000000 0x20882000000000000000000000000020 0x21000000000000000000000000000462 := by
  exact walk_sound 114 _ _ _ _ 0x8de19464d38f409c421446038d247509742b8d961871d26247dd95229893030394236c7880b 0 (by decide +kernel) 125
private theorem h66 : ¬Fits 125 0x1e77fffffffffffffffffffffffff980 0x3ff80000000000000000000000000000 0x20986410000000000000000000000020 0x21000000000000000000000000000462 := by
  exact walk_sound 114 _ _ _ _ 0x6ef11943e8c61d42484203e40eb42c2038b409091b6a6083b104c71e4820fa60e79d8774209b746d941e7274d2d468c70b207de262e68f9634d0b0e18892124441439283858f 0 (by decide +kernel) 125
private theorem h67 : ¬Fits 125 0x1e77fffffffffffffffffffffffff980 0x3ff80000000000000000000000000000 0x20882000000000000000000000000020 0x21108000000000000000000000000462 := by
  exact walk_sound 114 _ _ _ _ 0x7ce11121ed8e96307ca0f1af0f154a74b8f1ce4922269511444f4a8c1a8911840e0a121e21e1d1c74f9e2c7501744e4a101edd294409090d44886a26c5c88c44887a2725061e6a5dc0d1c2da1530659982898f144eccb9218384267a591221a85a9618391b92438f362cf9d8e202c407 0 (by decide +kernel) 125
private theorem h68 : ¬Fits 125 0x1e77fffffffffffffffffffffffffb80 0x3ff80000000000000000000000000000 0x20882000000000000000000000000020 0x21000000000000000000000000000462 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h65
  · intro e0 bit; exact h66
  · intro e0 e1 bit; exact h67
private theorem h69 : ¬Fits 125 0x1e7ffffffffffffffffffffffffffb80 0x3ff80000000000000000000000000000 0x20882000000000000000000000000020 0x21000000000000000000000000000042 := by
  apply split (p:=115) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h68
private theorem h70 : ¬Fits 125 0x1e77fffffffffffffffffffffffff980 0x3ffffc00000000000000000000000000 0x20800000000000000000000000000430 0x21084000000000000000000000000042 := by
  exact walk_sound 114 _ _ _ _ 0xa5da14638933385d22520385a44a30db53038bb94a413a24c3441c4e7159826383bc344caac3650ea02895616202d19e167db9520710b54834ebb328158c4ce088b746838f 0 (by decide +kernel) 125
private theorem h71 : ¬Fits 125 0x1e77fffffffffffffffffffffffff980 0x3ff80000000000000000000000000000 0x20904000000000000000000000000432 0x21084000000000000000000000000042 := by
  exact walk_sound 114 _ _ _ _ 0x76d8c1b1ed4c9a4c4463778949a54031138262c80e76492937670b20463880c468c9236e5070d10e12954c90622443059078889a31a7480b46e898c1cdd0134a8880b488c5a26a5470d408c5a574486a06c55c0d1c30407 0 (by decide +kernel) 125
private theorem h72 : ¬Fits 125 0x1e77fffffffffffffffffffffffff980 0x3ff80000000000000000000000000000 0x20800000000000000000000000000430 0x2118c420000000000000000000000042 := by
  exact walk_sound 114 _ _ _ _ 0x2f3a690353660d9c209038f7874a2a4034897785d21376989a2404068c6c84aa13c348934a79b8d242c4353a61390488061d725480b2e889a330486a24434cb52e405880ea1d2b3080f9c4e4549a201c5b2387d0a14a403a44031c3e243440e 0 (by decide +kernel) 125
private theorem h73 : ¬Fits 125 0x1e77fffffffffffffffffffffffffb80 0x3ff80000000000000000000000000000 0x20800000000000000000000000000430 0x21084000000000000000000000000042 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h70
  · intro e0 bit; exact h71
  · intro e0 e1 bit; exact h72
private theorem h74 : ¬Fits 125 0x1e7ffffffffffffffffffffffffffb80 0x3ff80000000000000000000000000000 0x20800000000000000000000000000020 0x21084000000000000000000000000042 := by
  apply split (p:=115) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h73
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h75 : ¬Fits 125 0x1e7fffffffffffffffffffffffffff80 0x3ff80000000000000000000000000000 0x20800000000000000000000000000020 0x21000000000000000000000000000042 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h64
  · intro e0 bit; exact h69
  · intro e0 e1 bit; exact h74
private theorem h76 : ¬Fits 125 0x1c7ffffffffffffffffffffffffffb80 0x3f8fe000000000000000000000000000 0x22880000000000000000000000000022 0x21000000000000000000000000000052 := by
  exact walk_sound 115 _ _ _ _ 0x1ca31c706b848587a03c5d2185a5888920f511848947913684a25764c88e10e91966c80b1d7c5468970789a1523c4a47c4c68840986a4783c8a24ee5190181dca522746bd768c8091a790923c90a0c1c20fa12899e161aade1634f8a90183d31c309c91e403d6ba2e343a24420f341a48829346d39254799980e8189618410be3a75017727088b 0 (by decide +kernel) 125
private theorem h77 : ¬Fits 125 0x1c7ffffffffffffffffffffffffffb80 0x3f800000000000000000000000000000 0x2288a200000000000000000000000022 0x21000000000000000000000000000052 := by
  exact walk_sound 115 _ _ _ _ 0x3b4a4da1b2425b26268d290102dd2416987a13c4101d221c48c42809124679317203d2231891c9124206a0445cc232841d12267501e74f9f2238f5495606cba71234c1e2c9cbb4262468b1ee50134288614187d0953c84d0740948975860908169479d4a510be2c30e3d30a1b941e2c48e 0 (by decide +kernel) 125
private theorem h78 : ¬Fits 125 0x1c7ffffffffffffffffffffffffffb80 0x3f800000000000000000000000000000 0x22880000000000000000000000000022 0x21084000000000000000000000000052 := by
  exact walk_sound 115 _ _ _ _ 0x1caa3289da32094937383910c449c80d2aed8182e3dd211e947107670ba3745098b0ee4f903e8c8113a948222ca8b8b243559f30a529044888a57a4868c6284d9f484868d46ec90c161c43a4444e9c2e4961f2c7d18d248501238e4b101821ba03889c942698e2d304d03c2af5d8d1820709 0 (by decide +kernel) 125
private theorem h79 : ¬Fits 125 0x1c7fffffffffffffffffffffffffff80 0x3f800000000000000000000000000000 0x22880000000000000000000000000022 0x21000000000000000000000000000052 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h76
  · intro e0 bit; exact h77
  · intro e0 e1 bit; exact h78
private theorem h80 : ¬Fits 125 0x1e7fffffffffffffffffffffffffff80 0x3f800000000000000000000000000000 0x22880000000000000000000000000022 0x21000000000000000000000000000042 := by
  apply split (p:=121) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h79
private theorem h81 : ¬Fits 125 0x1c6ffffffffffffffffffffffffff980 0x3f9fe7f0000000000000000000000000 0x20800000000000000000000000000238 0x23100000000000000000000000000046 := by
  exact walk_sound 113 _ _ _ _ 0x1e26328d10850e878e267dc1f2694ab8284879e42450a31c20aa632e09880e691ba24306997468d3c3ae9010 0 (by decide +kernel) 125
private theorem h82 : ¬Fits 125 0x1c6ffffffffffffffffffffffffff980 0x3f9fc000000000000000000000000000 0x20882000000000000000000000000238 0x23100000000000000000000000000046 := by
  exact walk_sound 113 _ _ _ _ 0x3a4835eaf32587a420711931c98c1a4e492195a58a0c16f51164498599626078e448d1252695d121c304384a59619388538d1c21315405130d4af498e16c0a96483d40878486a72ae0b8d4e6d5a4202c607 0 (by decide +kernel) 125
private theorem h83 : ¬Fits 125 0x1c6ffffffffffffffffffffffffff980 0x3f9fc000000000000000000000000000 0x20800000000000000000000000000238 0x2318c400000000000000000000000046 := by
  exact walk_sound 113 _ _ _ _ 0x1e2b266c73436592a5501c58f4e48e11666ca244a1caab364058d7888b9b38688343479317625480b0e8931128ccb3a1c4c688 0 (by decide +kernel) 125
private theorem h84 : ¬Fits 125 0x1c6ffffffffffffffffffffffffffd80 0x3f9fc000000000000000000000000000 0x20800000000000000000000000000238 0x23100000000000000000000000000046 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h81
  · intro e0 bit; exact h82
  · intro e0 e1 bit; exact h83
private theorem h85 : ¬Fits 125 0x1c7ffffffffffffffffffffffffffd80 0x3f9fc000000000000000000000000000 0x20800000000000000000000000000030 0x23100000000000000000000000000046 := by
  apply split (p:=116) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h84
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h86 : ¬Fits 125 0x1c6ffffffffffffffffffffffffffd00 0x3f8000000000000000000000000003f8 0x20d16080000000000000000000000030 0x23100000000000000000000000000046 := by
  exact walk_sound 113 _ _ _ _ 0x1ea12af1113286ce0b1cbcc1748452a1565480b1834f222a5c72232acd0d168d08b167dc8e223c51944510221e2d21e1a79e141c492a024edc9d209489872a4d1516291231641d1d2c58d171495e131644608 0 (by decide +kernel) 125
private theorem h87 : ¬Fits 125 0x1c6ffffffffffffffffffffffffffd00 0x3f8000000000000000000000000003f8 0x20904000000000000000000000000030 0x23562000000000000000000000000046 := by
  exact walk_sound 113 _ _ _ _ 0x385264c0e4e64d2420313153684625423088d5274ca42061017468890c148cf9042b8c161a2dca42a9d1a320311222495d141635a192874e141c90d26324462532a8c0f32b8abe1e3859c664c508 0 (by decide +kernel) 125
private theorem h88 : ¬Fits 125 0x1c6ffffffffffffffffffffffffffd80 0x3f8000000000000000000000000003f8 0x20904000000000000000000000000030 0x23100000000000000000000000000046 := by
  apply split (p:=7) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h86
  · intro e0 e1 bit; exact h87
private theorem h89 : ¬Fits 125 0x1c7ffffffffffffffffffffffffffd80 0x3f800000000000000000000000000000 0x20904000000000000000000000000030 0x23100000000000000000000000000046 := by
  apply split (p:=116) (by decide)
  · intro bit; exact h88
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h90 : ¬Fits 125 0x1c7fffffffffffffffffffffffffed80 0x3f83f800000000000000000000000000 0x20800000000000000000000000000030 0x23118800000000000000000000000046 := by
  exact walk_sound 114 _ _ _ _ 0x7ccd29924ece973ee8b8a20b8d193af8b13489099d6a6478a109ce1836d8b194080825705078b74649a17c5481b7051d3d1a48407 0 (by decide +kernel) 125
private theorem h91 : ¬Fits 125 0x1c7fffffffffffffffffffffffffed80 0x3f800000000000000000000000000000 0x20820800000000000000000000000030 0x23118800000000000000000000000046 := by
  exact walk_sound 114 _ _ _ _ 0x70888bc46508143c808ac3ee45901e39e23228100e1e8900b46e4c1310512241485a141ea871e2279d911e2038d 0 (by decide +kernel) 125
private theorem h92 : ¬Fits 125 0x1c7fffffffffffffffffffffffffed80 0x3f800000000000000000000000000000 0x20800000000000000000000000000030 0x2313b918800000000000000000000046 := by
  exact walk_sound 114 _ _ _ _ 0x3c7c8cf9a5e749a4483891872a4d191a98b1a444071040a869e5e6c98f787c81e48608ad3e60fa328403b74a4911e2c3d123247dd131e1c50b 0 (by decide +kernel) 125
private theorem h93 : ¬Fits 125 0x1c7ffffffffffffffffffffffffffd80 0x3f800000000000000000000000000000 0x20800000000000000000000000000030 0x23118800000000000000000000000046 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h90
  · intro e0 bit; exact h91
  · intro e0 e1 bit; exact h92
private theorem h94 : ¬Fits 125 0x1c7fffffffffffffffffffffffffff80 0x3f800000000000000000000000000000 0x20800000000000000000000000000030 0x23100000000000000000000000000046 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h85
  · intro e0 bit; exact h89
  · intro e0 e1 bit; exact h93
private theorem h95 : ¬Fits 125 0x1e7fffffffffffffffffffffffffff80 0x3f800000000000000000000000000000 0x20800000000000000000000000000020 0x23100000000000000000000000000046 := by
  apply split (p:=121) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h94
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h96 : ¬Fits 125 0x1e7fffffffffffffffffffffffffff90 0x3f800000000000000000000000000000 0x20800000000000000000000000000020 0x21000000000000000000000000000042 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h75
  · intro e0 bit; exact h80
  · intro e0 e1 bit; exact h95
private theorem h97 : ¬Fits 125 0x1f7fffffffffffffffffffffffffff90 0x3f800000000000000000000000000000 0x20800000000000000000000000000000 0x21000000000000000000000000000042 := by
  apply split (p:=120) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h96
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h98 : ¬Fits 125 0x1f7fffffffffffffffffffffffffffb0 0x3f800000000000000000000000000000 0x20800000000000000000000000000000 0x20000000000000000000000000000040 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h51
  · intro e0 bit; exact h63
  · intro e0 e1 bit; exact h97
private theorem h99 : ¬Fits 125 0x1fffffffffffffffffffffffffffffb0 0x3f800000000000000000000000000000 0x20800000000000000000000000000000 0x20000000000000000000000000000000 := by
  apply split (p:=119) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h98
private theorem h100 : ¬Fits 125 0x1ffffffffffffffffffffffffffffff0 0x3f800000000000000000000000000000 0x20000000000000000000000000000000 0x20000000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h15
  · intro e0 bit; exact h99
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h101 : ¬Fits 125 0x1bfffffffffffffffffffffffffff760 0x3ffffff0000000000000000000000000 0x24000000000000000000000000000000 0x20000000000000000000000000000008 := by
  exact walk_sound 118 _ _ _ _ 0x6853752790a34c34f29428d7262051528406d68550f8c391cac4104cf0a93248592f38f95287c54d9a6660cb140956296465bab6670a175095c226c70a322ebcf96 0 (by decide +kernel) 125
private theorem h102 : ¬Fits 125 0x1bfffffffffffffffffffffffffff760 0x3fff8000000000000000000000000000 0x24048000000000000000000000000000 0x20000000000000000000000000000008 := by
  exact walk_sound 118 _ _ _ _ 0x84ca57cdc48c1a20db60ad83081888ba37860cb978a91146249bb436b4fa46c64e114a3d18c4c799142018a284ef89883aa1d941824fbd1ef08215040fbb225199d6c4dd0f1299d1340859230a1853c426d42b2678f393640ba33c9862328d8b8f4094ea024c11ae766868e 0 (by decide +kernel) 125
private theorem h103 : ¬Fits 125 0x1bfbfffffffffffffffffffffffff660 0x3fffff80000000000000000000000000 0x24000000000000000000000000000900 0x20040000000000000000000000000008 := by
  exact walk_sound 116 _ _ _ _ 0x3436511a01c558152c947a56c5c70c286911c2ef0c8e4ad8e3666ade142219e364858fa60c75b141c3cf9f1ca129d2a4470544f8c0d148118e408870630a4a34343c5242290e8f5ef880d46396172499e8f6c388a23068e1c32d1f1b0a3101f6888c9632c8e113ce0f1332e8a8f40ad3b6765c6263c39a995484a09 0 (by decide +kernel) 125
private theorem h104 : ¬Fits 125 0x1bfbfffffffffffffffffffffffff660 0x3fff8000000000000000000000000000 0x24000000000000000000000000000900 0x20240400000000000000000000000008 := by
  exact walk_sound 116 _ _ _ _ 0x153c6e684961c74e942ed131b468d11418350364460ea02e3cf9f2e956182a3451d3a29d204c546a04a28eb82a3499d4078c273a5c7ad444c805 0 (by decide +kernel) 125
private theorem h105 : ¬Fits 125 0x1bfbfffffffffffffffffffffffff760 0x3fff8000000000000000000000000000 0x24000000000000000000000000000900 0x20040000000000000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h103
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h104
private theorem h106 : ¬Fits 125 0x1bfffffffffffffffffffffffffff760 0x3fff8000000000000000000000000000 0x24000000000000000000000000000000 0x20040000000000000000000000000008 := by
  apply split (p:=114) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h105
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h107 : ¬Fits 125 0x1bffffffffffffffffffffffffffff60 0x3fff8000000000000000000000000000 0x24000000000000000000000000000000 0x20000000000000000000000000000008 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h101
  · intro e0 bit; exact h102
  · intro e0 e1 bit; exact h106
private theorem h108 : ¬Fits 125 0x1bb7fffffffffffffffffffffffffb20 0x3fffffc0000000000000000000000000 0x24480000000000000000000000000000 0x20000000000000000000000000000488 := by
  exact walk_sound 115 _ _ _ _ 0xd5096447c91e7c4c40d5c4ce221e9c8a33a488056c689984e210382e497a73e6088830cca391c4828b4c4d0271a5d391507080b407c7b764f888e3e7981e2c78a202eb152646642896e94b262c78992329499f644cb0f20944ac26357247048b1f548ce2320ccd2b5c84c8c 0 (by decide +kernel) 125
private theorem h109 : ¬Fits 125 0x1bb7fffffffffffffffffffffffffb20 0x3fff0000000000000000000000000000 0x24491200000000000000000000000000 0x20000000000000000000000000000488 := by
  exact walk_sound 115 _ _ _ _ 0x1d9e463c8224c2d1a11e308a8725c63d4e68f977898c0b48ecf272884c1a42b8d11202172134910a82e88d9e5aa8d2b7c44a0d 0 (by decide +kernel) 125
private theorem h110 : ¬Fits 125 0x1bb7ffffffffffffffffffffffffff20 0x3fff0000000000000000000000000000 0x24480000000000000000000000000000 0x20000000000000000000000000000488 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h108
  · intro e0 bit; exact h109
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h111 : ¬Fits 125 0x1bbfffffffffffffffffffffffffff20 0x3fff0000000000000000000000000000 0x24480000000000000000000000000000 0x20000000000000000000000000000088 := by
  apply split (p:=115) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h110
private theorem h112 : ¬Fits 125 0x1b3ffffffffffffffffffffffffffd20 0x3fdfe000000000000000000000000000 0x24d92000000000000000000000000000 0x200000000000000000000000000000c8 := by
  exact walk_sound 115 _ _ _ _ 0x688090e76c0f191691eaa322971336513914080e8a1acce9734ace964c7541a263d81c6a31e0828b0d9c586d5bc1628690 0 (by decide +kernel) 125
private theorem h113 : ¬Fits 125 0x1b3ffffffffffffffffffffffffffd20 0x3fc00000000000000000000000000000 0x24db6c90000000000000000000000000 0x200000000000000000000000000000c8 := by
  exact walk_sound 115 _ _ _ _ 0x7280ba030548ae2470dbc26405be34590231a390a51a695191c2c41b46610904a7488f484d20d48e4a10101591b2a9d212485531b282111c24210391e405a54a212b92844aa4744d039528c40b0a292aa1a9db1626f4d1c5c9d0ba3678c3238410a41a4d29c4a34e33323c90c 0 (by decide +kernel) 125
private theorem h114 : ¬Fits 125 0x1b3ffffffffffffffffffffffffffd20 0x3fc00000000000000000000000000000 0x24d92000000000000000000000000000 0x201000000000000000000000000000c8 := by
  exact walk_sound 115 _ _ _ _ 0x708c91a1c44fa21c4169a28888a41ca0d12143dd99268518a2c6089c34e0a0c48f8a0a202dd9e263121d6a486916064c284a40623764868b6a78b25444c6a572f490c408c61a506479a5661c0e1a2c50872888a24a2c79f3e4908f4a7480b1cbcd99367c80a3c98595586450c4a4500c72f483c1cf06ad3a6d121143d2221481c191e315bb4e89da03084d1916c8d1824a0e961444405 0 (by decide +kernel) 125
private theorem h115 : ¬Fits 125 0x1b3fffffffffffffffffffffffffff20 0x3fc00000000000000000000000000000 0x24d92000000000000000000000000000 0x200000000000000000000000000000c8 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h112
  · intro e0 bit; exact h113
  · intro e0 e1 bit; exact h114
private theorem h116 : ¬Fits 125 0x1bbfffffffffffffffffffffffffff20 0x3fc00000000000000000000000000000 0x24d92000000000000000000000000000 0x20000000000000000000000000000088 := by
  apply split (p:=119) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h115
private theorem h117 : ¬Fits 125 0x1b37fffffffffffffffffffffffffb00 0x3fffff80000000000000000000000000 0x24480000000000000000000000000048 0x2080000000000000000000000000049a := by
  exact walk_sound 113 _ _ _ _ 0x7a88b1c462cd362c406aa32790b82c40fa31a85c17202c4ad4074f9d20351231c6dc1a2024d2632d8a0e3ad8c3d782478b1089d222a7d10b2eb8d111c9919346453372c406ae5668a36365cf9b266d8992458ea47284c0c 0 (by decide +kernel) 125
private theorem h118 : ¬Fits 125 0x1b37fffffffffffffffffffffffffb00 0x3ffe0000000000000000000000000000 0x24491200000000000000000000000048 0x2080000000000000000000000000049a := by
  exact walk_sound 113 _ _ _ _ 0x19a2269909024990231c75c181a7d11044d0c0f1230e9f1e79f13208d00e44e088d1070f1048f468848e879d666440940e5c3e6a807a41c5171e30952a71240fa42091c961e2062c365d1a3124049f4240db7323c4224a55139225070b 0 (by decide +kernel) 125
private theorem h119 : ¬Fits 125 0x1b37ffffffffffffffffffffffffff00 0x3ffe0000000000000000000000000000 0x24480000000000000000000000000048 0x2080000000000000000000000000049a := by
  apply split (p:=10) (by decide)
  · intro bit; exact h117
  · intro e0 bit; exact h118
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h120 : ¬Fits 125 0x1b3fffffffffffffffffffffffffff00 0x3ffe0000000000000000000000000000 0x24480000000000000000000000000048 0x2080000000000000000000000000008a := by
  apply split (p:=115) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h119
private theorem h121 : ¬Fits 125 0x1a3ffffffffffffffffffffffffffe00 0x3fffc000000000000000000000000000 0x256a400000000000000000000000004a 0x208000000000000000000000000000aa := by
  exact walk_sound 113 _ _ _ _ 0x7a9481c1abcf1d1cc8b9e42f8b8b1e9ce1836c4d1944948a05a6090d14a10173e68b1848291a81c8de921a2d0231a7df151c85f1054795a4143c609 0 (by decide +kernel) 125
private theorem h122 : ¬Fits 125 0x1a3ffffffffffffffffffffffffffe00 0x3fc00000000000000000000000000000 0x256f6a4000000000000000000000004a 0x208000000000000000000000000000aa := by
  exact walk_sound 113 _ _ _ _ 0x1c9f2c7d10c266cb1c4288609485539a182c724443919a28310b82e6539a702c60f1ae1195489860944e4a9162e4b3b3ac4a9b7a88bb03461289188111848849891641e353c5c82d24649aa345c8ac2e68ab53849122168d697223848a 0 (by decide +kernel) 125
private theorem h123 : ¬Fits 125 0x1a3ffffffffffffffffffffffffffe00 0x3fc00000000000000000000000000000 0x256a400000000000000000000000004a 0x20a080000000000000000000000000aa := by
  exact walk_sound 113 _ _ _ _ 0x1cb938605ba405dc1f202452d3654f202248f8c7488b26428c58a44e5e951eec6bc4a48e9e2c40d182e851101275c9818291a11275c192095c1772f450c1a2931a6a548266a49cba143078e 0 (by decide +kernel) 125
private theorem h124 : ¬Fits 125 0x1a3fffffffffffffffffffffffffff00 0x3fc00000000000000000000000000000 0x256a400000000000000000000000004a 0x208000000000000000000000000000aa := by
  apply split (p:=8) (by decide)
  · intro bit; exact h121
  · intro e0 bit; exact h122
  · intro e0 e1 bit; exact h123
private theorem h125 : ¬Fits 125 0x1b3fffffffffffffffffffffffffff00 0x3fc00000000000000000000000000000 0x256a400000000000000000000000004a 0x2080000000000000000000000000008a := by
  apply split (p:=120) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h124
private theorem h126 : ¬Fits 125 0x1a3ffffffffffffffffffffffffffe00 0x3fffc000000000000000000000000000 0x2448000000000000000000000000006c 0x2184000000000000000000000000008e := by
  exact walk_sound 113 _ _ _ _ 0xd5c096cf12954c59618243ce211c69b172075b1530d8a0c1e245bc4a550222681c921834ea51874f931a99c931e24f16425ce1d34b52b6446458a 0 (by decide +kernel) 125
private theorem h127 : ¬Fits 125 0x1a3ffffffffffffffffffffffffffe00 0x3fc00000000000000000000000000000 0x246c480000000000000000000000006c 0x2184000000000000000000000000008e := by
  exact walk_sound 113 _ _ _ _ 0xe8f2518454963a4961a2a41e22342d23828486a53261113486d81520312a5166dc92263519e286de141e89c951aa5c29442c48a 0 (by decide +kernel) 125
private theorem h128 : ¬Fits 125 0x1a3ffffffffffffffffffffffffffe00 0x3fc00000000000000000000000000000 0x2448000000000000000000000000006c 0x21a5840000000000000000000000008e := by
  exact walk_sound 113 _ _ _ _ 0x70994237064c244630a363464d933431221342c93844511a5164d12844410392a307b85654b0e408c90f5a48c251881b15204453b4248e9f2460c961645c182e64d1b1e8121230e4b101628ea01689f0f288120f26f091018e521a48f8b104c94d36283d3362640609 0 (by decide +kernel) 125
private theorem h129 : ¬Fits 125 0x1a3fffffffffffffffffffffffffff00 0x3fc00000000000000000000000000000 0x2448000000000000000000000000006c 0x2184000000000000000000000000008e := by
  apply split (p:=8) (by decide)
  · intro bit; exact h126
  · intro e0 bit; exact h127
  · intro e0 e1 bit; exact h128
private theorem h130 : ¬Fits 125 0x1b3fffffffffffffffffffffffffff00 0x3fc00000000000000000000000000000 0x24480000000000000000000000000048 0x2184000000000000000000000000008e := by
  apply split (p:=120) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h129
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h131 : ¬Fits 125 0x1b3fffffffffffffffffffffffffff20 0x3fc00000000000000000000000000000 0x24480000000000000000000000000048 0x2080000000000000000000000000008a := by
  apply split (p:=5) (by decide)
  · intro bit; exact h120
  · intro e0 bit; exact h125
  · intro e0 e1 bit; exact h130
private theorem h132 : ¬Fits 125 0x1bbfffffffffffffffffffffffffff20 0x3fc00000000000000000000000000000 0x24480000000000000000000000000000 0x2080000000000000000000000000008a := by
  apply split (p:=119) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h131
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h133 : ¬Fits 125 0x1bbfffffffffffffffffffffffffff60 0x3fc00000000000000000000000000000 0x24480000000000000000000000000000 0x20000000000000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h111
  · intro e0 bit; exact h116
  · intro e0 e1 bit; exact h132
private theorem h134 : ¬Fits 125 0x1bffffffffffffffffffffffffffff60 0x3fc00000000000000000000000000000 0x24480000000000000000000000000000 0x20000000000000000000000000000008 := by
  apply split (p:=118) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h133
private theorem h135 : ¬Fits 125 0x1bbfffffffffffffffffffffffffff00 0x3ffff800000000000000000000000000 0x24000000000000000000000000000090 0x20400000000000000000000000000008 := by
  exact walk_sound 116 _ _ _ _ 0xf8f9138987126074b2b38408895a5cca84e546a6785c80c5a7cd1f46504a24a84b8c3af8d32307d823243c42872bcf971a85194226cf9848bdf122a29a1336a451e423c6205031e141ac101a388ca89427469e6a5c48c46992b2444072720d8e973adcd1378e918a2aa07283c217a7323c9294a81c9d7284b0b 0 (by decide +kernel) 125
private theorem h136 : ¬Fits 125 0x1a9ffffffffffffffffffffffffffe00 0x3fffff00000000000000000000000000 0x25200000000000000000000000000094 0x2040000000000000000000000000012a := by
  exact walk_sound 113 _ _ _ _ 0x766caa342289383844a26165541862585891ce50193e9090b485d39b242521e3a384a36c3c88a18ace944480515423902128315165a5c78a16dd117468ca0c4ee1f151c25da14a84cac2464c382658d997080d0d 0 (by decide +kernel) 125
private theorem h137 : ¬Fits 125 0x1a9ffffffffffffffffffffffffffe00 0x3fff0000000000000000000000000000 0x25252000000000000000000000000094 0x2040000000000000000000000000012a := by
  exact walk_sound 113 _ _ _ _ 0x12211c8de0f14690987894e2b3a651a5124463d40608114a9d30a1e9452150313387c44709169cc192cb4e1a467899c5c6490a482d1a51495e911891b142e75724164048d 0 (by decide +kernel) 125
private theorem h138 : ¬Fits 125 0x1a9fffffffffffffffffffffffffff00 0x3fff0000000000000000000000000000 0x25200000000000000000000000000094 0x2040000000000000000000000000012a := by
  apply split (p:=8) (by decide)
  · intro bit; exact h136
  · intro e0 bit; exact h137
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h139 : ¬Fits 125 0x1b9fffffffffffffffffffffffffff00 0x3fff0000000000000000000000000000 0x25200000000000000000000000000094 0x2040000000000000000000000000010a := by
  apply split (p:=120) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h138
private theorem h140 : ¬Fits 125 0x1bbfffffffffffffffffffffffffff00 0x3fff0000000000000000000000000000 0x25200000000000000000000000000094 0x20400000000000000000000000000008 := by
  apply split (p:=117) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h139
private theorem h141 : ¬Fits 125 0x1bbfffffffffffffffffffffffffff00 0x3fff0000000000000000000000000000 0x24000000000000000000000000000090 0x21420000000000000000000000000008 := by
  exact walk_sound 116 _ _ _ _ 0xb4f173298fab445d31214e509448e490f4ced21654949ae324858d3465ca730c4c1728bcd13149110f46e0a921a30eba3e551a828355a63c7090b46eca8e20c4c1730c0d1340a08231a8c8885e9933628485263070aae4258609 0 (by decide +kernel) 125
private theorem h142 : ¬Fits 125 0x1bbfffffffffffffffffffffffffff20 0x3fff0000000000000000000000000000 0x24000000000000000000000000000090 0x20400000000000000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h135
  · intro e0 bit; exact h140
  · intro e0 e1 bit; exact h141
private theorem h143 : ¬Fits 125 0x1b2ffffffffffffffffffffffffffd00 0x3fffff00000000000000000000000000 0x24900000000000000000000000000092 0x2040000000000000000000000000024c := by
  exact walk_sound 113 _ _ _ _ 0x179c2a9120a24e1090269c5964a59817162871d483919f1c20aa536a8d0e169518e40f4990143569f2878c9a2ad921d486959620345364674d963469b131a28c133880e0d1491b951c2c42b2e68d372c6561332adf142ea502b7488c0c 0 (by decide +kernel) 125
private theorem h144 : ¬Fits 125 0x1b2ffffffffffffffffffffffffffd00 0x3ffe0000000000000000000000000000 0x24924800000000000000000000000092 0x2040000000000000000000000000024c := by
  exact walk_sound 113 _ _ _ _ 0x33246528e4a8070d40907206e6080a3c8c720423841e3638db3342051c6a4561e2ee528e467850d28d91171c512a74c28825227d28d4a59517223840b5478c203854b9e4e690be26345234080b1b4054d302c345221e907114e69b8f242c40c 0 (by decide +kernel) 125
private theorem h145 : ¬Fits 125 0x1b2fffffffffffffffffffffffffff00 0x3ffe0000000000000000000000000000 0x24900000000000000000000000000092 0x2040000000000000000000000000024c := by
  apply split (p:=9) (by decide)
  · intro bit; exact h143
  · intro e0 bit; exact h144
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h146 : ¬Fits 125 0x1b3fffffffffffffffffffffffffff00 0x3ffe0000000000000000000000000000 0x24900000000000000000000000000092 0x20400000000000000000000000000048 := by
  apply split (p:=116) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h145
private theorem h147 : ¬Fits 125 0x1a3ffffffffffffffffffffffffffe00 0x3fffc000000000000000000000000000 0x25b48000000000000000000000000096 0x20400000000000000000000000000068 := by
  exact walk_sound 113 _ _ _ _ 0x7ab8c1b18c101d468c68a1c9c81e2ab8d173264d245c5c80a1ea0f182274d174c2d126188df151a29122147161924a90be462c709 0 (by decide +kernel) 125
private theorem h148 : ¬Fits 125 0x1a3ffffffffffffffffffffffffffe00 0x3fc00000000000000000000000000000 0x25b5b480000000000000000000000096 0x20400000000000000000000000000068 := by
  exact walk_sound 113 _ _ _ _ 0x7280aa340447bb3e4d0bd22486204449199586078a48e4b1e5a51d0f16386ad346d0a3183d0992051d912488b1f7478aa12669699268520b28e8e9434c8c151435e3c3a546b6385529f1e30723148072a3660c9b2c756961e30809 0 (by decide +kernel) 125
private theorem h149 : ¬Fits 125 0x1a3ffffffffffffffffffffffffffe00 0x3fc00000000000000000000000000000 0x25b48000000000000000000000000096 0x20604000000000000000000000000068 := by
  exact walk_sound 113 _ _ _ _ 0x3e7080b352e58639385cda01e39d222c35d242a6ce983ef4a0d18e0f9644eca8d1631da3228129040d0b0d1ca91a5243128c7c4868b3e9491c645468a7488aa5463882b4894820384d138303860d6078d2042405a24638d38322c6203a40b293430e2832e060e1a28e256c4853e44888226a585266459f0a1838589 0 (by decide +kernel) 125
private theorem h150 : ¬Fits 125 0x1a3fffffffffffffffffffffffffff00 0x3fc00000000000000000000000000000 0x25b48000000000000000000000000096 0x20400000000000000000000000000068 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h147
  · intro e0 bit; exact h148
  · intro e0 e1 bit; exact h149
private theorem h151 : ¬Fits 125 0x1b3fffffffffffffffffffffffffff00 0x3fc00000000000000000000000000000 0x25b48000000000000000000000000096 0x20400000000000000000000000000048 := by
  apply split (p:=120) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h150
private theorem h152 : ¬Fits 125 0x1a3ffffffffffffffffffffffffffd00 0x3fdfe000000000000000000000000000 0x249000000000000000000000000000b6 0x2142000000000000000000000000004a := by
  exact walk_sound 113 _ _ _ _ 0x1c9c4880813788880d58e5292448480b14bd20b3e8881f44405254020cb72a4868f7270d1c3e507213c38d3b323c5272c6931146eca124a69b22748080c 0 (by decide +kernel) 125
private theorem h153 : ¬Fits 125 0x1a3ffffffffffffffffffffffffffd00 0x3fc00000000000000000000000000000 0x249248000000000000000000000000b6 0x2142000000000000000000000000004a := by
  exact walk_sound 113 _ _ _ _ 0x1ca54039d96265528a226919440d4c111ae4e184a40f9a287da931c3501f224928e4ae8b0f1421e1d208841d1c4d2a42495c131c34f9f2089c151e91d1340e13a3103050b 0 (by decide +kernel) 125
private theorem h154 : ¬Fits 125 0x1a3ffffffffffffffffffffffffffd00 0x3fc00000000000000000000000000000 0x249000000000000000000000000000b6 0x2152a10000000000000000000000004a := by
  exact walk_sound 113 _ _ _ _ 0x74f1c1d28947383e310a51434ab848591a21a390222089d131a2dd222c793971680f17465139a242c50f72ece0c20b8d1346407aa306528c4459397243c696485d0a01a511a12485c941e30508 0 (by decide +kernel) 125
private theorem h155 : ¬Fits 125 0x1a3fffffffffffffffffffffffffff00 0x3fc00000000000000000000000000000 0x249000000000000000000000000000b6 0x2142000000000000000000000000004a := by
  apply split (p:=9) (by decide)
  · intro bit; exact h152
  · intro e0 bit; exact h153
  · intro e0 e1 bit; exact h154
private theorem h156 : ¬Fits 125 0x1b3fffffffffffffffffffffffffff00 0x3fc00000000000000000000000000000 0x24900000000000000000000000000092 0x2142000000000000000000000000004a := by
  apply split (p:=120) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h155
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h157 : ¬Fits 125 0x1b3fffffffffffffffffffffffffff20 0x3fc00000000000000000000000000000 0x24900000000000000000000000000092 0x20400000000000000000000000000048 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h146
  · intro e0 bit; exact h151
  · intro e0 e1 bit; exact h156
private theorem h158 : ¬Fits 125 0x1bbfffffffffffffffffffffffffff20 0x3fc00000000000000000000000000000 0x24900000000000000000000000000092 0x20400000000000000000000000000008 := by
  apply split (p:=119) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h157
private theorem h159 : ¬Fits 125 0x1b3ffffffffffffffffffffffffffb20 0x3fcff000000000000000000000000000 0x240000000000000000000000000000d8 0x20c10000000000000000000000000008 := by
  exact walk_sound 115 _ _ _ _ 0x3c167c7393e487b22e54ba718b50953284991108509a44d8897206111e58b1e8e28852123a9082438487853a7c81b44e071416b532724c4c0f667088d 0 (by decide +kernel) 125
private theorem h160 : ¬Fits 125 0x1b3ffffffffffffffffffffffffffb20 0x3fc00000000000000000000000000000 0x240900000000000000000000000000d8 0x20c10000000000000000000000000008 := by
  exact walk_sound 115 _ _ _ _ 0x3b7874ab83e502894668ca22a35d9e3084e912090cae2c4870c7484ba330d498c28851164885c8c26405b94050e9c2a4519d20891051881c161e39c1b28948aa745471f4040eb8323d1ba2ae1f091a30588 0 (by decide +kernel) 125
private theorem h161 : ¬Fits 125 0x1b3ffffffffffffffffffffffffffb20 0x3fc00000000000000000000000000000 0x240000000000000000000000000000d8 0x20c93040000000000000000000000008 := by
  exact walk_sound 115 _ _ _ _ 0x7cf59302eecda43ae1d1a405c71c442cea330388b450514211c5c8385864c0c247d1911ee91143e88a1116c4c173e78b9444e8a1e3cd078b2238fb94450d982e81e921644f253090bb6284470d 0 (by decide +kernel) 125
private theorem h162 : ¬Fits 125 0x1b3fffffffffffffffffffffffffff20 0x3fc00000000000000000000000000000 0x240000000000000000000000000000d8 0x20c10000000000000000000000000008 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h159
  · intro e0 bit; exact h160
  · intro e0 e1 bit; exact h161
private theorem h163 : ¬Fits 125 0x1bbfffffffffffffffffffffffffff20 0x3fc00000000000000000000000000000 0x24000000000000000000000000000090 0x20c10000000000000000000000000008 := by
  apply split (p:=119) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h162
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h164 : ¬Fits 125 0x1bbfffffffffffffffffffffffffff60 0x3fc00000000000000000000000000000 0x24000000000000000000000000000090 0x20400000000000000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h142
  · intro e0 bit; exact h158
  · intro e0 e1 bit; exact h163
private theorem h165 : ¬Fits 125 0x1bffffffffffffffffffffffffffff60 0x3fc00000000000000000000000000000 0x24000000000000000000000000000000 0x20400000000000000000000000000008 := by
  apply split (p:=118) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h164
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h166 : ¬Fits 125 0x1bffffffffffffffffffffffffffffe0 0x3fc00000000000000000000000000000 0x24000000000000000000000000000000 0x20000000000000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h107
  · intro e0 bit; exact h134
  · intro e0 e1 bit; exact h165
private theorem h167 : ¬Fits 125 0x1bbfffffffffffffffffffffffffff00 0x3dffef00000000000000000000000000 0x26400000000000000000000000000000 0x20000000000000000000000000000088 := by
  exact walk_sound 116 _ _ _ _ 0x787c925468c51042a87a2784868e6a9cc2646345253c38d3a1c488884a4cf2f4e2d1a21c293201af1f102288e222e790a742559b964f8d081279d1f26893a31e51296463ccbd2ca5d8f26417a51a98a257050a9f3e811ad3e70a1760792a85a84c0c 0 (by decide +kernel) 125
private theorem h168 : ¬Fits 125 0x1bbfffffffffffffffffffffffffff00 0x3dfbc000000000000000000000000000 0x26d90000000000000000000000000000 0x20000000000000000000000000000088 := by
  exact walk_sound 116 _ _ _ _ 0x12bd4840e0d6c88c0e6870ba0345090f5a6cca54044a2344494312c4c68a4ef53984c5159a2c44ea22691a972290eb338985bb4028689 0 (by decide +kernel) 125
private theorem h169 : ¬Fits 125 0x1b3ffffffffffffffffffffffffffd00 0x3dfffde0000000000000000000000000 0x2640000000000000000000000000004c 0x2080000000000000000000000000008a := by
  exact walk_sound 114 _ _ _ _ 0x1e1f309138c22a499c4a411954e6880b147d2104e455991a393a31491c92222c4196280c1f5420e3034288a058211a31c2943d2c4069f7c80dbe30e4f0f 0 (by decide +kernel) 125
private theorem h170 : ¬Fits 125 0x1b3ffffffffffffffffffffffffffd00 0x3dfbc000000000000000000000000000 0x2653200000000000000000000000004c 0x2080000000000000000000000000008a := by
  exact walk_sound 114 _ _ _ _ 0x13375040e8e5a48ca34a2870f5a50da3482882d22851bd2a21398505c70a163179d3875e9920911164aeca0b10850883cf488e30b4e3b184050d 0 (by decide +kernel) 125
private theorem h171 : ¬Fits 125 0x1b3ffffffffffffffffffffffffffd00 0x3dfbc000000000000000000000000000 0x2640000000000000000000000000004c 0x2090400000000000000000000000008a := by
  exact walk_sound 114 _ _ _ _ 0xe54133239ca52e3d31336513103c78a18626868b18e0f9954450264e305a54a90621725069014e91164c8c69044847223838523785868c5c84e2246405257250725229cd8e3a9d6a41e30588 0 (by decide +kernel) 125
private theorem h172 : ¬Fits 125 0x1b3fffffffffffffffffffffffffff00 0x3dfbc000000000000000000000000000 0x2640000000000000000000000000004c 0x2080000000000000000000000000008a := by
  apply split (p:=9) (by decide)
  · intro bit; exact h169
  · intro e0 bit; exact h170
  · intro e0 e1 bit; exact h171
private theorem h173 : ¬Fits 125 0x1bbfffffffffffffffffffffffffff00 0x3dfbc000000000000000000000000000 0x26400000000000000000000000000000 0x2080000000000000000000000000008a := by
  apply split (p:=119) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h172
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h174 : ¬Fits 125 0x1bbfffffffffffffffffffffffffff40 0x3dfbc000000000000000000000000000 0x26400000000000000000000000000000 0x20000000000000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h167
  · intro e0 bit; exact h168
  · intro e0 e1 bit; exact h173
private theorem h175 : ¬Fits 125 0x1bbfffffffffffffffffffffffffff40 0x3c780000000000000000000000000000 0x27720000000000000000000000000000 0x20000000000000000000000000000088 := by
  exact walk_sound 117 _ _ _ _ 0x1a94368518d3678806147d18c4a8c60a38d4d8a0c2cfa31681c191489d8a783068e4a35e1550c0cba7ae919a2e85ea332a88233a5090f48f142322a4ba14844823427511f7644a9210c52123a9cb1372a8ba8229ce0f1a2d39836909a62aec99410ccd1838f8b12468c5a776507a14228f191a2d2a36c3c8a7406da343295a222820609 0 (by decide +kernel) 125
private theorem h176 : ¬Fits 125 0x1bbffffffffffffffffffffffffffb40 0x3c7f1e00000000000000000000000000 0x26400000000000000000000000000000 0x2100000000000000000000000000008c := by
  exact walk_sound 116 _ _ _ _ 0x7894a3430710a4202472a22688a5206d01740f080b108109144e4a8f123159b34951091e7d3913ed4b0e189510c54e4c0f5041618184929c72387891619ea528a891c20a4e951ca8c1a509ca9f4448f2f2e4c5867a78a9e3a646353858d352c4c3263e5cfbe283c5886070d274c2031a36415bc20204a670eca8c6e78ca13e304a752f0a8e348d523728498d 0 (by decide +kernel) 125
private theorem h177 : ¬Fits 125 0x1bb7fffffffffffffffffffffffff940 0x3c7e3c00000000000000000000000000 0x26499000000000000000000000000000 0x210000000000000000000000000004ac := by
  exact walk_sound 114 _ _ _ _ 0x192526c0d9a3c88a081af92144068a064499f141639da432852bb284142728c4b0f40cc9381a4440c 0 (by decide +kernel) 125
private theorem h178 : ¬Fits 125 0x1bb7fffffffffffffffffffffffff940 0x3c780000000000000000000000000000 0x265bb4c8000000000000000000000000 0x210000000000000000000000000004ac := by
  exact walk_sound 114 _ _ _ _ 0x3842612a142405bc465530b507480d10851154878436204461d4631336304d13926f13163441614328920b205571f308910c249918f5074a945089615222058e 0 (by decide +kernel) 125
private theorem h179 : ¬Fits 125 0x1bb7fffffffffffffffffffffffff940 0x3c780000000000000000000000000000 0x26499000000000000000000000000000 0x211080000000000000000000000004ae := by
  exact walk_sound 114 _ _ _ _ 0xe9c192645c182a80e981e41b9e307d10c207d01348e490c1a21392368899f444123c222061d3c4d1b92620eb5244468b 0 (by decide +kernel) 125
private theorem h180 : ¬Fits 125 0x1bb7fffffffffffffffffffffffffb40 0x3c780000000000000000000000000000 0x26499000000000000000000000000000 0x210000000000000000000000000004ac := by
  apply split (p:=9) (by decide)
  · intro bit; exact h177
  · intro e0 bit; exact h178
  · intro e0 e1 bit; exact h179
private theorem h181 : ¬Fits 125 0x1bbffffffffffffffffffffffffffb40 0x3c780000000000000000000000000000 0x26499000000000000000000000000000 0x2100000000000000000000000000008c := by
  apply split (p:=115) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h180
private theorem h182 : ¬Fits 125 0x1bb7fffffffffffffffffffffffffb00 0x3cf9e000000000000000000000000000 0x264000000000000000000000000004c8 0x2108400000000000000000000000008c := by
  exact walk_sound 114 _ _ _ _ 0x70a089a1e81314209c99b4a51318625480c16f52943e70a20404058c4c8c623725080e12f10184c9c4913c9091d725862352f89891ae101440a070944e4a0d4cd1f10409da241e30588 0 (by decide +kernel) 125
private theorem h183 : ¬Fits 125 0x1bb7fffffffffffffffffffffffffb00 0x3c780000000000000000000000000000 0x264000000000000000000000000004c8 0x218c610000000000000000000000008e := by
  exact walk_sound 114 _ _ _ _ 0xe54254e81ea22aed0113e8c60e12d91133480c1d3c5048c1ee5e1d2645b9c26a53121ad4b1a306cb114a55b1a28304bb34551a41840f1b3a91f11183c5be6e7ca0e6e7091f3e4470c6c68b962e747a14c38cb92e4460d6c58b9b38647b33e58db5344462646a118c4ce0a131c25c9c227d18e24dd01744250931c2dd1f308d0a2282511e229dc921c34608 0 (by decide +kernel) 125
private theorem h184 : ¬Fits 125 0x1bb7fffffffffffffffffffffffffb40 0x3c780000000000000000000000000000 0x264000000000000000000000000004c8 0x2108400000000000000000000000008c := by
  apply split (p:=6) (by decide)
  · intro bit; exact h182
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h183
private theorem h185 : ¬Fits 125 0x1bbffffffffffffffffffffffffffb40 0x3c780000000000000000000000000000 0x26400000000000000000000000000000 0x2108400000000000000000000000008c := by
  apply split (p:=115) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h184
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h186 : ¬Fits 125 0x1bbfffffffffffffffffffffffffff40 0x3c780000000000000000000000000000 0x26400000000000000000000000000000 0x2100000000000000000000000000008c := by
  apply split (p:=10) (by decide)
  · intro bit; exact h176
  · intro e0 bit; exact h181
  · intro e0 e1 bit; exact h185
private theorem h187 : ¬Fits 125 0x1bbfffffffffffffffffffffffffff60 0x3c780000000000000000000000000000 0x26400000000000000000000000000000 0x20000000000000000000000000000088 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h174
  · intro e0 bit; exact h175
  · intro e0 e1 bit; exact h186
private theorem h188 : ¬Fits 125 0x1bffffffffffffffffffffffffffff60 0x3c780000000000000000000000000000 0x26400000000000000000000000000000 0x20000000000000000000000000000008 := by
  apply split (p:=118) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h187
private theorem h189 : ¬Fits 125 0x1bfffffffffffffffffffffffffff760 0x3c078000000000000000000000000000 0x264c8000000000000000000000000000 0x20000000000000000000000000000008 := by
  exact walk_sound 118 _ _ _ _ 0xe9e8c1aed80c1aedba92031e2922f8e950c3448854eca0c4419eac4a5d299787131b1a71c1f2ac5234326051a6459d8d4480820764de111481e184ee492138c920914202af3470d9c343d49a6a5899048187be0a91a1264f848614a14103cb0d91465dc104aa0f31343460e 0 (by decide +kernel) 125
private theorem h190 : ¬Fits 125 0x1bfffffffffffffffffffffffffff760 0x3c000000000000000000000000000000 0x264cc990000000000000000000000000 0x20000000000000000000000000000008 := by
  exact walk_sound 118 _ _ _ _ 0x7906284a20463d2942220da64698a1b5a9de9426494b858f5d944049ab66ee0dbe7ae5b9b32c4e193059c973eaca096274d171e9128e1a8d71b5241db76c64b15 0 (by decide +kernel) 125
private theorem h191 : ¬Fits 125 0x1bfffffffffffffffffffffffffff760 0x3c000000000000000000000000000000 0x264c8000000000000000000000000000 0x20040000000000000000000000000008 := by
  exact walk_sound 118 _ _ _ _ 0x789cc151891ba0243569b34a4e8f2039ea3209889c5850f2a364090832e120e44b08904e7539c284989c2298a272af099210253262e98e932a7d01752f07101e68f1b4e491241ca1e112620f251c8dd91209508d52e88125070dbd405d0963c2048a 0 (by decide +kernel) 125
private theorem h192 : ¬Fits 125 0x1bffffffffffffffffffffffffffff60 0x3c000000000000000000000000000000 0x264c8000000000000000000000000000 0x20000000000000000000000000000008 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h189
  · intro e0 bit; exact h190
  · intro e0 e1 bit; exact h191
private theorem h193 : ¬Fits 125 0x1bbfffffffffffffffffffffffffff00 0x3c0000000000000000000000000000f0 0x27ffc800000000000000000000000000 0x20400000000000000000000000000008 := by
  exact walk_sound 116 _ _ _ _ 0x9386268b906294da3482450e6488d1f7c547204a4113c2e3848d40e1198448071f1a7c7091890b312a390bc22407886a98c2078689a878f0d1d42f1e905044a2b36acc8e24594ae388d8a4265939018b9113406889442908985c708081ab8e1540886135e44e935a689082e7ca1d607041c3c21f121e3470b 0 (by decide +kernel) 125
private theorem h194 : ¬Fits 125 0x1bbffffffffffffffffffffffffffd00 0x3c1e00000000000000000000000000f0 0x27720000000000000000000000000000 0x20c10000000000000000000000000008 := by
  exact walk_sound 115 _ _ _ _ 0xccb963e847146c90ba0725880a3c8c92378506a24038db42c3c4273accc9042d8f241aa1f161491c1216dd2983e74a244a2c50f463519c2c91c921441b213275c961e91d941c8930b48d4b8f4a95aa21a2840c 0 (by decide +kernel) 125
private theorem h195 : ¬Fits 125 0x1bbffffffffffffffffffffffffffd00 0x3c0000000000000000000000000000f0 0x2773b900000000000000000000000000 0x20c10000000000000000000000000008 := by
  exact walk_sound 115 _ _ _ _ 0xf9193487d9931c5199b328d20e208cf903aacb0e1e29b222c891141ca52182e445293eacc123cf0abd143460b 0 (by decide +kernel) 125
private theorem h196 : ¬Fits 125 0x1bbffffffffffffffffffffffffffd00 0x3c0000000000000000000000000000f0 0x27720000000000000000000000000000 0x20d16080000000000000000000000008 := by
  exact walk_sound 115 _ _ _ _ 0x3b3ef1f3c425052c38590a71a445a92e594134480ba5725058d70e0e141cd0a973874b131ed0e19366c98f4885d13244050c7888a203c4d0b826309313a652211c44fa2268de141c30588 0 (by decide +kernel) 125
private theorem h197 : ¬Fits 125 0x1bbfffffffffffffffffffffffffff00 0x3c0000000000000000000000000000f0 0x27720000000000000000000000000000 0x20c10000000000000000000000000008 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h194
  · intro e0 bit; exact h195
  · intro e0 e1 bit; exact h196
private theorem h198 : ¬Fits 125 0x1bbfffffffffffffffffffffffffff40 0x3c0000000000000000000000000000f0 0x27720000000000000000000000000000 0x20400000000000000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h193
  · intro e0 e1 bit; exact h197
private theorem h199 : ¬Fits 125 0x1bbfffffffffffffffffffffffffff00 0x3c0000000000000000000000000000f0 0x26d90000000000000000000000000000 0x21420000000000000000000000000008 := by
  exact walk_sound 116 _ _ _ _ 0x150976f51151ac4f144a8849010a5ca5249128d38d4a0e1e8d18f1491b21269112120352a528a1e96203d2332a2d41e3091309287cf1c4a4529b20245aa287128d48618941c250a31a75695262c4224445122263923d283519d1e816961ca1e184a8858914d4d193cd4c90468871b6c5478b2664d3e24993b5442868c 0 (by decide +kernel) 125
private theorem h200 : ¬Fits 125 0x1bbffffffffffffffffffffffffff700 0x3c0780000000000000000000000000f0 0x26400000000000000000000000000000 0x21c70800000000000000000000000008 := by
  exact walk_sound 115 _ _ _ _ 0x74b0d131869da52235c9c2a89f122639ca22e811911e7d18f4af0b912025d1c2c9110c208519146e498e1eb0a98265ce0f46f8a0e3a7071560606256845c8e1e28488 0 (by decide +kernel) 125
private theorem h201 : ¬Fits 125 0x1bbffffffffffffffffffffffffff700 0x3c0000000000000000000000000000f0 0x2644c800000000000000000000000000 0x21c70800000000000000000000000008 := by
  exact walk_sound 115 _ _ _ _ 0x1ea74441d9f269518a184589c2c7d9192690e9238acc13103579e2c68c112685111447c98e10950bc1e290bc1e48809 0 (by decide +kernel) 125
private theorem h202 : ¬Fits 125 0x1bbffffffffffffffffffffffffff700 0x3c0000000000000000000000000000f0 0x26400000000000000000000000000000 0x21c738e1000000000000000000000008 := by
  exact walk_sound 115 _ _ _ _ 0x2a78e5f3d246cd2522e108e46805102881b292c90dbd2c51cbb188d28824e4f144e98a8a729499646796951c5048f 0 (by decide +kernel) 125
private theorem h203 : ¬Fits 125 0x1bbfffffffffffffffffffffffffff00 0x3c0000000000000000000000000000f0 0x26400000000000000000000000000000 0x21c70800000000000000000000000008 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h200
  · intro e0 bit; exact h201
  · intro e0 e1 bit; exact h202
private theorem h204 : ¬Fits 125 0x1bbfffffffffffffffffffffffffff40 0x3c0000000000000000000000000000f0 0x26400000000000000000000000000000 0x21420000000000000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h199
  · intro e0 e1 bit; exact h203
private theorem h205 : ¬Fits 125 0x1bbfffffffffffffffffffffffffff60 0x3c0000000000000000000000000000f0 0x26400000000000000000000000000000 0x20400000000000000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h198
  · intro e0 e1 bit; exact h204
private theorem h206 : ¬Fits 125 0x1bffffffffffffffffffffffffffff60 0x3c000000000000000000000000000000 0x26400000000000000000000000000000 0x20400000000000000000000000000008 := by
  apply split (p:=118) (by decide)
  · intro bit; exact h205
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h207 : ¬Fits 125 0x1bffffffffffffffffffffffffffffe0 0x3c000000000000000000000000000000 0x26400000000000000000000000000000 0x20000000000000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h188
  · intro e0 bit; exact h192
  · intro e0 e1 bit; exact h206
private theorem h208 : ¬Fits 125 0x1bfffffffffffffffffffffffffffac0 0x3dffff78000000000000000000000000 0x24000000000000000000000000000000 0x22000000000000000000000000000008 := by
  exact walk_sound 117 _ _ _ _ 0x4ea8a3750b0ba77848b2726e941756a53be2251f1e7484dbc3ef1015 0 (by decide +kernel) 125
private theorem h209 : ¬Fits 125 0x1bfffffffffffffffffffffffffffac0 0x3dfde000000000000000000000000000 0x24090000000000000000000000000000 0x22000000000000000000000000000008 := by
  exact walk_sound 117 _ _ _ _ 0x6ea091b1ef8f143258e0720f5e232e987a8364470b4a40e23307509536c4c0e168d18d40f088b668df131e2463d46591230e89c941644f2022752941691d121e31517367cd1524990302c4c619668143a3e34486 0 (by decide +kernel) 125
private theorem h210 : ¬Fits 125 0x1bfffffffffffffffffffffffffffac0 0x3dfde000000000000000000000000000 0x24000000000000000000000000000000 0x22088000000000000000000000000008 := by
  exact walk_sound 117 _ _ _ _ 0x29727d08d1ea079c4a352a50c7dc94121c8364a512b92c4ceab26a1c96241c630385cd27263d33e2a49f132cac62438647a22add02d423838b 0 (by decide +kernel) 125
private theorem h211 : ¬Fits 125 0x1bfffffffffffffffffffffffffffec0 0x3dfde000000000000000000000000000 0x24000000000000000000000000000000 0x22000000000000000000000000000008 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h208
  · intro e0 bit; exact h209
  · intro e0 e1 bit; exact h210
private theorem h212 : ¬Fits 125 0x1bdffffffffffffffffffffffffffe00 0x3dffef00000000000000000000000000 0x24240000000000000000000000000000 0x22000000000000000000000000000118 := by
  exact walk_sound 115 _ _ _ _ 0x5c80aa252408ae44792a028444bd4e355b832390be2259f121e2871f404101b2434fa41e8d8161c28fa02689e9128611a66088a8b 0 (by decide +kernel) 125
private theorem h213 : ¬Fits 125 0x1bdffffffffffffffffffffffffffe00 0x3dfbc000000000000000000000000000 0x24b49000000000000000000000000000 0x22000000000000000000000000000118 := by
  exact walk_sound 115 _ _ _ _ 0x1ebc6868c8e18791133ef4b8b1ea8f184a64d14407899c365c88c1298d192458e94387889c6a5078c40811152ab8c3e1c4468a 0 (by decide +kernel) 125
private theorem h214 : ¬Fits 125 0x1bdffffffffffffffffffffffffffe00 0x3dfbc000000000000000000000000000 0x24240000000000000000000000000000 0x2288000000000000000000000000011c := by
  exact walk_sound 115 _ _ _ _ 0x7ca499d1cd49994a487896a58d124c51120224d59a2431c1b3084d92188dd927c4468916ede232aa5317546c90d3c88922765469d7c45f1218251944060f202ea5335446458a 0 (by decide +kernel) 125
private theorem h215 : ¬Fits 125 0x1bdffffffffffffffffffffffffffe40 0x3dfbc000000000000000000000000000 0x24240000000000000000000000000000 0x22000000000000000000000000000118 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h212
  · intro e0 bit; exact h213
  · intro e0 e1 bit; exact h214
private theorem h216 : ¬Fits 125 0x1b9ffffffffffffffffffffffffffa40 0x3def7800000000000000000000000000 0x246c4800000000000000000000000000 0x22000000000000000000000000000198 := by
  exact walk_sound 114 _ _ _ _ 0x1ebc3a94a924a2d0105274b8e4e4cd9a6664b9d3c4d2aa30506097a55293489492938506a22c70c1128f8ab81e48706 0 (by decide +kernel) 125
private theorem h217 : ¬Fits 125 0x1b9ffffffffffffffffffffffffffa40 0x3de00000000000000000000000000000 0x246d5b12000000000000000000000000 0x22000000000000000000000000000198 := by
  exact walk_sound 114 _ _ _ _ 0x1c1f269510e20791933eec90e0c810104e5d8151c191be2831037201878b20908a3168dc151c713a942bcc9842946102849da32a8862044585b5486909b2c30fa51c70e18201848d 0 (by decide +kernel) 125
private theorem h218 : ¬Fits 125 0x1b9ffffffffffffffffffffffffffa40 0x3de00000000000000000000000000000 0x246c4800000000000000000000000000 0x22088000000000000000000000000198 := by
  exact walk_sound 114 _ _ _ _ 0xdd1117048b1148348393e511a3163529b525890c1cdd1174688911666cba24848623765880b6a4833b4655197546090e4a8c921704c78b6a849183c485a47a3c82436a0c913edcc38163069b3868e342e34309 0 (by decide +kernel) 125
private theorem h219 : ¬Fits 125 0x1b9ffffffffffffffffffffffffffe40 0x3de00000000000000000000000000000 0x246c4800000000000000000000000000 0x22000000000000000000000000000198 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h216
  · intro e0 bit; exact h217
  · intro e0 e1 bit; exact h218
private theorem h220 : ¬Fits 125 0x1bdffffffffffffffffffffffffffe40 0x3de00000000000000000000000000000 0x246c4800000000000000000000000000 0x22000000000000000000000000000118 := by
  apply split (p:=118) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h219
private theorem h221 : ¬Fits 125 0x1bdffffffffffffffffffffffffffe40 0x3de00000000000000000000000000000 0x24240000000000000000000000000000 0x2244000000000000000000000000011a := by
  exact walk_sound 116 _ _ _ _ 0x747d2153a9879a7a94aa04430fba223c68b6e749a346349244080821705890c12e0e14488c6113488a216e5488e5050ca52291d3b283929f725471f705debb123460b14dc71f1ee11141af510f44ec69420e1013269480b4c4529c24352a44248fba264048c6c88a21403c8a5463123826487224a3931a22352b928314383a84a9e1624506 0 (by decide +kernel) 125
private theorem h222 : ¬Fits 125 0x1bdffffffffffffffffffffffffffec0 0x3de00000000000000000000000000000 0x24240000000000000000000000000000 0x22000000000000000000000000000118 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h215
  · intro e0 bit; exact h220
  · intro e0 e1 bit; exact h221
private theorem h223 : ¬Fits 125 0x1bfffffffffffffffffffffffffffec0 0x3de00000000000000000000000000000 0x24240000000000000000000000000000 0x22000000000000000000000000000008 := by
  apply split (p:=117) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h222
private theorem h224 : ¬Fits 125 0x1bdffffffffffffffffffffffffffe40 0x3dfbc000000000000000000000000000 0x24000000000000000000000000000120 0x22220000000000000000000000000008 := by
  exact walk_sound 116 _ _ _ _ 0xa5e2926706aa26652911e8c69d46491bc28407313655026204591e3889e14202d20c369482426c4a0f168ce0f78f890e1418f3a4661da21e89d921c292224c3933c2a4469f46613a41e903274e9430a50f090b4658ea0445c609 0 (by decide +kernel) 125
private theorem h225 : ¬Fits 125 0x1b9ffffffffffffffffffffffffffe00 0x3df78000000000000000000000000000 0x24480000000000000000000000000122 0x22220000000000000000000000000088 := by
  exact walk_sound 114 _ _ _ _ 0x1e36385c6bb46545bc46591be284073a78949a52ad8b121cecd9334e0a104a9dd121c2c53b3e451a21a2d1ba2a38e1f1e9100f1691b1420a13364028609 0 (by decide +kernel) 125
private theorem h226 : ¬Fits 125 0x1b9ffffffffffffffffffffffffffe00 0x3de00000000000000000000000000000 0x24d92000000000000000000000000126 0x22220000000000000000000000000088 := by
  exact walk_sound 114 _ _ _ _ 0x1c372c5c7b74a5c5b73059193424141a2628737345ce9d20450231e51b98202ce19308cd901685c931c2862d3e606252294db8284072c2e712904ae4a0f168d01248e4b112a9083c2685ba9483058a6af0f994c71b15242caa82cd8a8b40d8b3a1440689 0 (by decide +kernel) 125
private theorem h227 : ¬Fits 125 0x1b9ffffffffffffffffffffffffffe00 0x3de00000000000000000000000000000 0x24480000000000000000000000000122 0x22aa880000000000000000000000008a := by
  exact walk_sound 114 _ _ _ _ 0xdd62844e5092489060d6c68cba3a545992c68e32342c69176949a342407bd3c3d20c3edca101c29c2024f4f8f483081f465123d203c72730592934a4d696203101e2081c10223c589 0 (by decide +kernel) 125
private theorem h228 : ¬Fits 125 0x1b9ffffffffffffffffffffffffffe40 0x3de00000000000000000000000000000 0x24480000000000000000000000000122 0x22220000000000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h225
  · intro e0 bit; exact h226
  · intro e0 e1 bit; exact h227
private theorem h229 : ¬Fits 125 0x1bdffffffffffffffffffffffffffe40 0x3de00000000000000000000000000000 0x24480000000000000000000000000122 0x22220000000000000000000000000008 := by
  apply split (p:=118) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h228
private theorem h230 : ¬Fits 125 0x1bdffffffffffffffffffffffffffe40 0x3de00000000000000000000000000000 0x24000000000000000000000000000120 0x22664400000000000000000000000008 := by
  exact walk_sound 116 _ _ _ _ 0x55aa32e61ba74049e22482c99e445cea42c8cf8e0c2c7ab3e611292e392134e70a8d20e969a322dd202639699305128e488498b1af5212408090e467c8a5785890b14e1013468880e6e54b252098ca92e4068b6e9089c34645a52a9cd121c8d11042e0892122833b4451226324128f3484a232298e121c28fbb4a4901f2234bb938707be264048c 0 (by decide +kernel) 125
private theorem h231 : ¬Fits 125 0x1bdffffffffffffffffffffffffffec0 0x3de00000000000000000000000000000 0x24000000000000000000000000000120 0x22220000000000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h224
  · intro e0 bit; exact h229
  · intro e0 e1 bit; exact h230
private theorem h232 : ¬Fits 125 0x1bfffffffffffffffffffffffffffec0 0x3de00000000000000000000000000000 0x24000000000000000000000000000000 0x22220000000000000000000000000008 := by
  apply split (p:=117) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h231
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h233 : ¬Fits 125 0x1bffffffffffffffffffffffffffffc0 0x3de00000000000000000000000000000 0x24000000000000000000000000000000 0x22000000000000000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h211
  · intro e0 bit; exact h223
  · intro e0 e1 bit; exact h232
private theorem h234 : ¬Fits 125 0x1bdffffffffffffffffffffffffff680 0x3cffff9e000000000000000000000000 0x25200000000000000000000000000000 0x22000000000000000000000000000118 := by
  exact walk_sound 115 _ _ _ _ 0x394651321403c38c48a47a1724070a5294ebb1e40da47c487097498ba246404a14e4132e2a4869c7081ebe3cf8f91 0 (by decide +kernel) 125
private theorem h235 : ¬Fits 125 0x1bdffffffffffffffffffffffffff680 0x3cfcf000000000000000000000000000 0x2524a400000000000000000000000000 0x22000000000000000000000000000118 := by
  exact walk_sound 115 _ _ _ _ 0x1ea71c7128a20c8b154a3529b5e5868a2281da72e95c962278d1f445131922252a21c99f131e2838c 0 (by decide +kernel) 125
private theorem h236 : ¬Fits 125 0x1bdffffffffffffffffffffffffff680 0x3cfcf000000000000000000000000000 0x25200000000000000000000000000000 0x22044000000000000000000000000118 := by
  exact walk_sound 115 _ _ _ _ 0x747c8203e508a628610964084699765080918bcf984a491232489e921a3148f368d2942a99f1218243bb3c58f2124451231c6d2120e8df141a24f212261c992499d9346a16240e3c60a 0 (by decide +kernel) 125
private theorem h237 : ¬Fits 125 0x1bdffffffffffffffffffffffffffe80 0x3cfcf000000000000000000000000000 0x25200000000000000000000000000000 0x22000000000000000000000000000118 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h234
  · intro e0 bit; exact h235
  · intro e0 e1 bit; exact h236
private theorem h238 : ¬Fits 125 0x1bdffffffffffffffffffffffffffe80 0x3c3c0000000000000000000000000000 0x25b48000000000000000000000000000 0x22000000000000000000000000000118 := by
  exact walk_sound 116 _ _ _ _ 0x65230488df202878f9a1a2559c2a792141e89f1c1c29da64644f9f2a49511325161c2e5cd9948b8a9214303be465919f3a3d1a32095f1522396182c3d61d2e8910936bca11188508c40d0a8d3cd899a40b52091c2838b 0 (by decide +kernel) 125
private theorem h239 : ¬Fits 125 0x1bd7fffffffffffffffffffffffffe00 0x3c7c7800000000000000000000000000 0x252000000000000000000000000004a4 0x2288000000000000000000000000011c := by
  exact walk_sound 114 _ _ _ _ 0x1d22229108d24ed016388c91f6e4848d18e51174c4551824312156258622744478d169889c4278a163a8c823705890c546cb241c68e1644f0b091a8930e4ee480d4c9df10122d39f764472832c8b927c5878a 0 (by decide +kernel) 125
private theorem h240 : ¬Fits 125 0x1bd7fffffffffffffffffffffffffe00 0x3c3c0000000000000000000000000000 0x252000000000000000000000000004a4 0x22cd100000000000000000000000011e := by
  exact walk_sound 114 _ _ _ _ 0x1d1b4441da52c69d164a51a1934710961e25c2030790132235aa526891101c8ce944aec98c1e29c1c2c88f8e20811184cec90c1eb0a19529872136a8a92184929f5c5071d7059c8e183450b 0 (by decide +kernel) 125
private theorem h241 : ¬Fits 125 0x1bd7fffffffffffffffffffffffffe80 0x3c3c0000000000000000000000000000 0x252000000000000000000000000004a4 0x2288000000000000000000000000011c := by
  apply split (p:=7) (by decide)
  · intro bit; exact h239
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h240
private theorem h242 : ¬Fits 125 0x1bdffffffffffffffffffffffffffe80 0x3c3c0000000000000000000000000000 0x25200000000000000000000000000000 0x2288000000000000000000000000011c := by
  apply split (p:=115) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h241
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h243 : ¬Fits 125 0x1bdffffffffffffffffffffffffffec0 0x3c3c0000000000000000000000000000 0x25200000000000000000000000000000 0x22000000000000000000000000000118 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h237
  · intro e0 bit; exact h238
  · intro e0 e1 bit; exact h242
private theorem h244 : ¬Fits 125 0x1bfffffffffffffffffffffffffffec0 0x3c3c0000000000000000000000000000 0x25200000000000000000000000000000 0x22000000000000000000000000000008 := by
  apply split (p:=117) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h243
private theorem h245 : ¬Fits 125 0x1bffffffffffffffffffffffffffdec0 0x3c01e000000000000000000000000000 0x25252000000000000000000000000000 0x22000000000000000000000000000008 := by
  exact walk_sound 117 _ _ _ _ 0xf9392303ce2526412153680d9128b4c1c30b8e110e2d516348d11126b4b1b32c8b950c7939342e0a920e292bb4a4d21750648925448d264a513be263833c48490192a4d4185e5079c545dc0b2030389 0 (by decide +kernel) 125
private theorem h246 : ¬Fits 125 0x1bffffffffffffffffffffffffffdec0 0x3c000000000000000000000000000000 0x25252929000000000000000000000000 0x22000000000000000000000000000008 := by
  exact walk_sound 117 _ _ _ _ 0x2e32c8b1a3464b976865d3976f991b2c69e3e78a8b2a7c44a18 0 (by decide +kernel) 125
private theorem h247 : ¬Fits 125 0x1bffffffffffffffffffffffffffdec0 0x3c000000000000000000000000000000 0x25252000000000000000000000000000 0x22011000000000000000000000000008 := by
  exact walk_sound 117 _ _ _ _ 0x8b7246c8905064b1f129928a163d39c2a90d244a252b32e2c50e4e54daa2685cbc2a412a15654b2b383debc202858c 0 (by decide +kernel) 125
private theorem h248 : ¬Fits 125 0x1bfffffffffffffffffffffffffffec0 0x3c000000000000000000000000000000 0x25252000000000000000000000000000 0x22000000000000000000000000000008 := by
  apply split (p:=13) (by decide)
  · intro bit; exact h245
  · intro e0 bit; exact h246
  · intro e0 e1 bit; exact h247
private theorem h249 : ¬Fits 125 0x1bdffffffffffffffffffffffffffe40 0x3c0000000000000000000000000001e0 0x256a4000000000000000000000000000 0x22220000000000000000000000000008 := by
  exact walk_sound 116 _ _ _ _ 0x1e3c3a547a42a6d1931ad4f1944ecb121c4dc23288d20c4268a0920dd2984a30f121c8d09046f0b0e122832d3864db634584a62ec8a8d1485e91203dba32e8de14209110d46f8a90127d29048b4a124af0b3b3ef1f0c122830b 0 (by decide +kernel) 125
private theorem h250 : ¬Fits 125 0x1bdffffffffffffffffffffffffffe40 0x3c0000000000000000000000000001e0 0x25200000000000000000000000000000 0x22664400000000000000000000000008 := by
  exact walk_sound 116 _ _ _ _ 0x3c50692a26a949262c6898c76713904a805a0686848f28f109046905915258ba52079e971630d252874d9a1695e162025db8423c4bb48405b94248d9f2a446b836492211240aa638e0b14223052016e5e212a39da2288919512353942c8c9a340351bc282480c5688ba14a3089b365ceaf2c487383c5d1382c3902420f9e921a24506 0 (by decide +kernel) 125
private theorem h251 : ¬Fits 125 0x1bdffffffffffffffffffffffffffec0 0x3c0000000000000000000000000001e0 0x25200000000000000000000000000000 0x22220000000000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h249
  · intro e0 e1 bit; exact h250
private theorem h252 : ¬Fits 125 0x1bfffffffffffffffffffffffffffec0 0x3c000000000000000000000000000000 0x25200000000000000000000000000000 0x22220000000000000000000000000008 := by
  apply split (p:=117) (by decide)
  · intro bit; exact h251
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h253 : ¬Fits 125 0x1bffffffffffffffffffffffffffffc0 0x3c000000000000000000000000000000 0x25200000000000000000000000000000 0x22000000000000000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h244
  · intro e0 bit; exact h248
  · intro e0 e1 bit; exact h252
private theorem h254 : ¬Fits 125 0x1beffffffffffffffffffffffffffd00 0x3cfffcf0000000000000000000000000 0x24000000000000000000000000000240 0x23100000000000000000000000000008 := by
  exact walk_sound 115 _ _ _ _ 0x98d192498a18465521f223443132610362c353bc28405bb7a88a2126b4b9418e4e1246f880d4cd1f1018290a01879c1524851922ce0c0a3ce4b39143068834f4c932e20f937c6928a70f4e0e 0 (by decide +kernel) 125
private theorem h255 : ¬Fits 125 0x1beffffffffffffffffffffffffffd00 0x3cfe7800000000000000000000000000 0x24480000000000000000000000000244 0x23100000000000000000000000000008 := by
  exact walk_sound 115 _ _ _ _ 0x1c1f229d2251849291328c9a2784c80d7488aa144406a44840eb92e385a428b4d104a91d101e304394a593136c6468e3e8c7a13c3c4226c4870b7478a954e59c12163919054648a86e4858d5a98f3824392a7387890f7c6060a 0 (by decide +kernel) 125
private theorem h256 : ¬Fits 125 0x1beffffffffffffffffffffffffffd00 0x3cfe7800000000000000000000000000 0x24000000000000000000000000000240 0x23562000000000000000000000000008 := by
  exact walk_sound 115 _ _ _ _ 0x48e93a322a1216645c8126690d193a70523785470d5058d0c48512104874a8e4e94ab02c44bb032905ba1840688 0 (by decide +kernel) 125
private theorem h257 : ¬Fits 125 0x1beffffffffffffffffffffffffffd80 0x3cfe7800000000000000000000000000 0x24000000000000000000000000000240 0x23100000000000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h254
  · intro e0 bit; exact h255
  · intro e0 e1 bit; exact h256
private theorem h258 : ¬Fits 125 0x1beffffffffffffffffffffffffff580 0x3cf79e00000000000000000000000000 0x24000000000000000000000000000240 0x23118800000000000000000000000008 := by
  exact walk_sound 115 _ _ _ _ 0x78ed19f1c4519d6c44a903e908a172508217250b8a7a4870f 0 (by decide +kernel) 125
private theorem h259 : ¬Fits 125 0x1beffffffffffffffffffffffffff580 0x3cf00000000000000000000000000000 0x24048000000000000000000000000240 0x23118800000000000000000000000008 := by
  exact walk_sound 115 _ _ _ _ 0x396c7ca887488a0d6c6cca3484c6bc4a551222c3440c7a94a2524a8c931ef5291449088f4a79c19263040a7078a253e7c70a26ed08d3e888113a80820744c78a18e0c98328ca113678b146e6c80d449469f7244617764de911e28407 0 (by decide +kernel) 125
private theorem h260 : ¬Fits 125 0x1beffffffffffffffffffffffffff580 0x3cf00000000000000000000000000000 0x24000000000000000000000000000240 0x2315ea31000000000000000000000008 := by
  exact walk_sound 115 _ _ _ _ 0x76f9a2524a48bc425ccba4a40e8e6e60aa23e3838f6c50d1c2e4c7363e610a2243838c7294a22444c6281e6d113485141a2238388667cb2646308a03c690261c5151a222050d 0 (by decide +kernel) 125
private theorem h261 : ¬Fits 125 0x1beffffffffffffffffffffffffffd80 0x3cf00000000000000000000000000000 0x24000000000000000000000000000240 0x23118800000000000000000000000008 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h258
  · intro e0 bit; exact h259
  · intro e0 e1 bit; exact h260
private theorem h262 : ¬Fits 125 0x1befffffffffffffffffffffffffff80 0x3cf00000000000000000000000000000 0x24000000000000000000000000000240 0x23100000000000000000000000000008 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h257
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h261
private theorem h263 : ¬Fits 125 0x1bffffffffffffffffffffffffffff80 0x3cf00000000000000000000000000000 0x24000000000000000000000000000000 0x23100000000000000000000000000008 := by
  apply split (p:=116) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h262
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h264 : ¬Fits 125 0x1befffffffffffffffffffffffffff00 0x3c0000000000000000000000000003c0 0x24d92000000000000000000000000000 0x23100000000000000000000000000008 := by
  exact walk_sound 116 _ _ _ _ 0x1ae9a9d283dc222675018183941a3290aa24230f2c2c4878a5660ca2482899f3c7129b565870a126cc1c488070a36c4aba1e4060b5a60ba13e48a21345ceb32a4463d345d11c2230e3b2635e911e2d0a41e95d132495e994889c21228d20b1eed0902cbcc911854488 0 (by decide +kernel) 125
private theorem h265 : ¬Fits 125 0x1befffffffffffffffffffffffffff00 0x3c0000000000000000000000000003c0 0x24900000000000000000000000000000 0x23562000000000000000000000000008 := by
  exact walk_sound 116 _ _ _ _ 0xf13194a89ea52a91d9424dd08f468c50d463520b46f490a1c4de1f208d18d228c89b4840f9f2a345b54050f3b2a44f1d388de171c2c509786900c20dcd134068a101e712943a68b0c4488a23625c7091ab4e174474b144480ba1605c78c48848a150f468f442d21d1ae9e0f1c24508 0 (by decide +kernel) 125
private theorem h266 : ¬Fits 125 0x1befffffffffffffffffffffffffff80 0x3c0000000000000000000000000003c0 0x24900000000000000000000000000000 0x23100000000000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h264
  · intro e0 e1 bit; exact h265
private theorem h267 : ¬Fits 125 0x1bffffffffffffffffffffffffffff80 0x3c000000000000000000000000000000 0x24900000000000000000000000000000 0x23100000000000000000000000000008 := by
  apply split (p:=116) (by decide)
  · intro bit; exact h266
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h268 : ¬Fits 125 0x1bfffffffffffffffffffffffffffe80 0x3c3c0000000000000000000000000000 0x24000000000000000000000000000000 0x239c4000000000000000000000000008 := by
  exact walk_sound 117 _ _ _ _ 0x172d30892a0729ca1d484c7095c98b19345881b3c44aaf304870b7694aab2a70c1c2e4469c3e54eb03835116744c70f14f86a3226cd964e986924a50c202e8d43e28385a726610973474b9f5a5c70d4c4539b248d7964e25f0a1e2c607 0 (by decide +kernel) 125
private theorem h269 : ¬Fits 125 0x1bfffffffffffffffffffffffffffe80 0x3c000000000000000000000000000000 0x24240000000000000000000000000000 0x239c4000000000000000000000000008 := by
  exact walk_sound 117 _ _ _ _ 0x7a78c9d647492522717252a74c9424f51953ef090d182dd20283d214605c8117074a1e405c89d4438c292e4460b14a1e263e4091d444103928347ae3269220264101e20e9e141e2971b329108b1a94da8305071d4640ba6365529c203dd8e1a30389 0 (by decide +kernel) 125
private theorem h270 : ¬Fits 125 0x1bfffffffffffffffffffffffffffe80 0x3c000000000000000000000000000000 0x24000000000000000000000000000000 0x23bfdc40000000000000000000000008 := by
  exact walk_sound 117 _ _ _ _ 0xa0e1f3c8d0306058b153869db02cc191b2a61e283e6053c4e5c6b94e414a31235219625480a1cacd19289c6a1384d024201c52448290af205478b78c4b171ca4a98269090f5c6cca640409b03668d31324c38a5678c144c4929b585c98f1478f1946a5d14201c48c 0 (by decide +kernel) 125
private theorem h271 : ¬Fits 125 0x1bffffffffffffffffffffffffffff80 0x3c000000000000000000000000000000 0x24000000000000000000000000000000 0x239c4000000000000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h268
  · intro e0 bit; exact h269
  · intro e0 e1 bit; exact h270
private theorem h272 : ¬Fits 125 0x1bffffffffffffffffffffffffffffc0 0x3c000000000000000000000000000000 0x24000000000000000000000000000000 0x23100000000000000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h263
  · intro e0 bit; exact h267
  · intro e0 e1 bit; exact h271
private theorem h273 : ¬Fits 125 0x1bffffffffffffffffffffffffffffe0 0x3c000000000000000000000000000000 0x24000000000000000000000000000000 0x22000000000000000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h233
  · intro e0 bit; exact h253
  · intro e0 e1 bit; exact h272
private theorem h274 : ¬Fits 125 0x1bfffffffffffffffffffffffffffff0 0x3c000000000000000000000000000000 0x24000000000000000000000000000000 0x20000000000000000000000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h166
  · intro e0 bit; exact h207
  · intro e0 e1 bit; exact h273
private theorem h275 : ¬Fits 125 0x1ffffffffffffffffffffffffffffff0 0x3c000000000000000000000000000000 0x24000000000000000000000000000000 0x20000000000000000000000000000000 := by
  apply split (p:=122) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h274
private theorem h276 : ¬Fits 125 0x1ffffffffffffffffffffffffffffff8 0x3c000000000000000000000000000000 0x20000000000000000000000000000000 0x20000000000000000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h100
  · intro e0 bit; exact h275
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h277 : ¬Fits 125 0x1ffffffffffffffffffffffffffffbc0 0x37fffec0000000000000000000000000 0x28000000000000000000000000000000 0x20000000000000000000000000000000 := by
  exact walk_sound 119 _ _ _ _ 0x294c1c4b9769cba218acca0443929144d5210526510e4065d9b0e794b9407579c466902f1c9500c6e784925c84c215835aa11e9518d4e85abb42c0d131e9d61816452b84ee8e2346b908d587cf391a8d9a1165892f5099ba8363933a3ac848b1addc9246f5db64288ab572e0f94 0 (by decide +kernel) 125
private theorem h278 : ¬Fits 125 0x1ff5ffffffffffffffffffffffffeb40 0x37ffffff600000000000000000000000 0x280a0000000000000000000000000000 0x20000000000000000000000000001400 := by
  exact walk_sound 115 _ _ _ _ 0x1a7508e368c7863485c3e204831a44907aa7450dad32ec6911274f9756a4f952a7561f46cd093 0 (by decide +kernel) 125
private theorem h279 : ¬Fits 125 0x1ff5ffffffffffffffffffffffffeb40 0x37fb7fb0000000000000000000000000 0x285a1400000000000000000000000000 0x20000000000000000000000000001400 := by
  exact walk_sound 115 _ _ _ _ 0x584cb242884d26385493a307cfa622a52257444989 0 (by decide +kernel) 125
private theorem h280 : ¬Fits 125 0x1ff5ffffffffffffffffffffffffeb40 0x37fb7fb0000000000000000000000000 0x280a0000000000000000000000000000 0x20400000000000000000000000001428 := by
  exact walk_sound 115 _ _ _ _ 0x6868ca72ee51943ae4b901284f934adcb8e427872176587891071292448c9084ccdf12129d2ba42345aa346502024591a31a8de141c2db1d2c948221634eb82cf859212a8b1c6e9c4a04c4041e443d2372e406b84a44d24302d42942f0a8b1a953a77888906 0 (by decide +kernel) 125
private theorem h281 : ¬Fits 125 0x1ff5ffffffffffffffffffffffffebc0 0x37fb7fb0000000000000000000000000 0x280a0000000000000000000000000000 0x20000000000000000000000000001400 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h278
  · intro e0 bit; exact h279
  · intro e0 e1 bit; exact h280
private theorem h282 : ¬Fits 125 0x1ff5ffffffffffffffffffffffffebc0 0x37fb0000000000000000000000000000 0x280a80a0000000000000000000000000 0x20000000000000000000000000001400 := by
  exact walk_sound 116 _ _ _ _ 0xdce11461d0b82435c9f2a8cf0f1a7110f48193332889a13781838d1221097743439a48f86864c6c3b91a24415345949e22cdca558810896ef53963494b26384142338559b54e98d0f569088b7458c0e 0 (by decide +kernel) 125
private theorem h283 : ¬Fits 125 0x1ff5fffffffffffffffffffffffffbc0 0x37fb0000000000000000000000000000 0x280a0000000000000000000000000000 0x20000000000000000000000000001400 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h281
  · intro e0 bit; exact h282
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h284 : ¬Fits 125 0x1ffdfffffffffffffffffffffffffbc0 0x37fb0000000000000000000000000000 0x280a0000000000000000000000000000 0x20000000000000000000000000001000 := by
  apply split (p:=115) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h283
private theorem h285 : ¬Fits 125 0x1ffffffffffffffffffffffffffffbc0 0x37fb0000000000000000000000000000 0x280a0000000000000000000000000000 0x20000000000000000000000000000000 := by
  apply split (p:=113) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h284
private theorem h286 : ¬Fits 125 0x1ff7fffffffffffffffffffffffffac0 0x37fffb00000000000000000000000000 0x28000000000000000000000000000500 0x20080000000000000000000000000000 := by
  exact walk_sound 117 _ _ _ _ 0x6dba52a952231e4da23328c9a538449073678e1b4c45528745498976993925a70ca34e48707428c623504432644f87101e6539a6e547166c55b111ee8f114e9888c4cf49144695b981c79313786c38d4e8cd373a68e124699a9e289dd393a50e12426931d40cce061884f22348c81a566060e523d9194e84b0b 0 (by decide +kernel) 125
private theorem h287 : ¬Fits 125 0x1ff7fffffffffffffffffffffffffac0 0x37fb0000000000000000000000000000 0x28000000000000000000000000000500 0x20280800000000000000000000000000 := by
  exact walk_sound 117 _ _ _ _ 0x52788b36ed4aa34aa113a3e1d13b263549e668d61c3ab1d9c2049ab2226c73440484b94c5039c4850eb32e3c69452bd2a2307d6343458ea416d4d1462715982c386172abdb9f6aed39438313be7aa50161c5cea41ec4e0c42c4a202c389276eed1295088c24785caa736e45a12a74fa30e48806 0 (by decide +kernel) 125
private theorem h288 : ¬Fits 125 0x1ff7fffffffffffffffffffffffffbc0 0x37fb0000000000000000000000000000 0x28000000000000000000000000000500 0x20080000000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h286
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h287
private theorem h289 : ¬Fits 125 0x1ffffffffffffffffffffffffffffbc0 0x37fb0000000000000000000000000000 0x28000000000000000000000000000000 0x20080000000000000000000000000000 := by
  apply split (p:=115) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h288
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h290 : ¬Fits 125 0x1fffffffffffffffffffffffffffffc0 0x37fb0000000000000000000000000000 0x28000000000000000000000000000000 0x20000000000000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h277
  · intro e0 bit; exact h285
  · intro e0 e1 bit; exact h289
private theorem h291 : ¬Fits 125 0x1ebffffffffffffffffffffffffffe40 0x377feec0000000000000000000000000 0x29400000000000000000000000000000 0x200000000000000000000000000000a0 := by
  exact walk_sound 116 _ _ _ _ 0x141a2e5d4145854d224a40524167c88c1278e8c46f460f3aeca3e1844724266d38c56f49913eb07a6744cb094c5119644910156aecd8b0cb4d925aa0b1b7464f1d743c914223d4954444b286854c1c768591b44794a75880d0d 0 (by decide +kernel) 125
private theorem h292 : ¬Fits 125 0x1ebffffffffffffffffffffffffffe40 0x376ec000000000000000000000000000 0x29694000000000000000000000000000 0x200000000000000000000000000000a0 := by
  exact walk_sound 116 _ _ _ _ 0x7563c76d90931c75e2420a4c931c3d616348d1131a94da9325088c548cb193858923228cf191add4154c70a1a785172c423478a 0 (by decide +kernel) 125
private theorem h293 : ¬Fits 125 0x1ebffffffffffffffffffffffffffe40 0x376ec000000000000000000000000000 0x29400000000000000000000000000000 0x202000000000000000000000000000a0 := by
  exact walk_sound 116 _ _ _ _ 0x1ca72074739305d28a1e9099a4a496a52abcc10143571732949222eb4b14168929240ec90b4ef880d143161b2c7d11024849a3167dd98203d227229df121aa543a46386094ae8d252a8889c4c3102022384a1483903e2230ca8744c5907680aa3482893c525949e2c2c4bc36713b77a584a8503893e28286123665130364d69f3665e9228a14a64468686 0 (by decide +kernel) 125
private theorem h294 : ¬Fits 125 0x1ebfffffffffffffffffffffffffff40 0x376ec000000000000000000000000000 0x29400000000000000000000000000000 0x200000000000000000000000000000a0 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h291
  · intro e0 bit; exact h292
  · intro e0 e1 bit; exact h293
private theorem h295 : ¬Fits 125 0x1ebffffffffffffffffffffffffffe40 0x37776000000000000000000000000000 0x29528000000000000000000000000000 0x200000000000000000000000000000a0 := by
  exact walk_sound 116 _ _ _ _ 0xfbc4030f0f3e907904650d2324a4a322a3860d6470c2a3c4882240391b22e4860b3ee0f1238a08903aa4a9c5e6888e449491e6c5c81d668122f4438609 0 (by decide +kernel) 125
private theorem h296 : ¬Fits 125 0x1ebffffffffffffffffffffffffffe40 0x37600000000000000000000000000000 0x297bd280000000000000000000000000 0x200000000000000000000000000000a0 := by
  exact walk_sound 116 _ _ _ _ 0xdce954690513767cb233e3071e464d1372e3050d6c74a223c507134a89b982430f202065b98187db977a3070a16b4d9a3ea478c42e8b134ef50bd3a8c99c68a0b1c3c5d4a81434e9d284d8221491d9616307065e90ba6542c52736dcd0c1c593206e6061b6e59c8b1a3cc176c7c53c529d01b789cba63e5ca9056e181a304112618a1e9414458973079e162294a3b2c34709 0 (by decide +kernel) 125
private theorem h297 : ¬Fits 125 0x1ebffffffffffffffffffffffffffe40 0x37600000000000000000000000000000 0x29528000000000000000000000000000 0x202000000000000000000000000000a0 := by
  exact walk_sound 116 _ _ _ _ 0xf9c1f2839b9d305929116a8f954845122165db9620306b7485179d3684e14182d2211a85b9324405394a59713389860d549110c40e0b911eb0a194a3c6a422f4790408481d6e6061b6e61c0e1a2c50950ed1206e90b0d5248e172a7c6244c5561a222873746592965a7051146907237a5c78d16ed497489920a3ef8a0d1ea47a2446c80b4af890d5091ea21838486 0 (by decide +kernel) 125
private theorem h298 : ¬Fits 125 0x1ebfffffffffffffffffffffffffff40 0x37600000000000000000000000000000 0x29528000000000000000000000000000 0x200000000000000000000000000000a0 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h295
  · intro e0 bit; exact h296
  · intro e0 e1 bit; exact h297
private theorem h299 : ¬Fits 125 0x1ebfffffffffffffffffffffffffffc0 0x37600000000000000000000000000000 0x29400000000000000000000000000000 0x200000000000000000000000000000a0 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h294
  · intro e0 bit; exact h298
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h300 : ¬Fits 125 0x1fbfffffffffffffffffffffffffffc0 0x37600000000000000000000000000000 0x29400000000000000000000000000000 0x20000000000000000000000000000080 := by
  apply split (p:=120) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h299
private theorem h301 : ¬Fits 125 0x1fffffffffffffffffffffffffffffc0 0x37600000000000000000000000000000 0x29400000000000000000000000000000 0x20000000000000000000000000000000 := by
  apply split (p:=118) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h300
private theorem h302 : ¬Fits 125 0x1efffffffffffffffffffffffffff6c0 0x3777eeec000000000000000000000000 0x28000000000000000000000000000028 0x21000000000000000000000000000000 := by
  exact walk_sound 117 _ _ _ _ 0xa5e2824b4dbe325131174455955c89f1130f1b9d3450cbd38f4f96 0 (by decide +kernel) 125
private theorem h303 : ¬Fits 125 0x1efffffffffffffffffffffffffff6c0 0x37776000000000000000000000000000 0x28050000000000000000000000000028 0x21000000000000000000000000000000 := by
  exact walk_sound 117 _ _ _ _ 0xe57133240b9678613110cccf163e987093878a2546888060e30b1a748caa84ef46101c84fa42081c132a1852d306921e1c41ca02c7db981e1cf1e203d39a703898c448d114503de93147910f36ec8123891638425430d 0 (by decide +kernel) 125
private theorem h304 : ¬Fits 125 0x1efffffffffffffffffffffffffff6c0 0x37776000000000000000000000000000 0x28000000000000000000000000000028 0x21042000000000000000000000000000 := by
  exact walk_sound 117 _ _ _ _ 0x7c9091f1ec4c9518a0690668cba520b0c8c26299282a9148c285d2a64a2913d2e3090744e8f944e8940f146950f32b0e11187919b52789ab3ad49324440709 0 (by decide +kernel) 125
private theorem h305 : ¬Fits 125 0x1efffffffffffffffffffffffffffec0 0x37776000000000000000000000000000 0x28000000000000000000000000000028 0x21000000000000000000000000000000 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h302
  · intro e0 bit; exact h303
  · intro e0 e1 bit; exact h304
private theorem h306 : ¬Fits 125 0x1edffffffffffffffffffffffffffe40 0x376ec000000000000000000000000000 0x28280000000000000000000000000028 0x21000000000000000000000000000108 := by
  exact walk_sound 116 _ _ _ _ 0xed7992a19922282dd232891121201871e30f13924a9ccbd264478930849273844b20504481f6c34a0f18e0e1540906937448b2516b1d931a252251a95c12167cd13764448f5480c207a60b254a253bd2c447a07a6d01b20818152670e38426060a 0 (by decide +kernel) 125
private theorem h307 : ¬Fits 125 0x1edffffffffffffffffffffffffffe40 0x37600000000000000000000000000000 0x28785000000000000000000000000028 0x21000000000000000000000000000108 := by
  exact walk_sound 116 _ _ _ _ 0xe9c9d282509d2c456153479a17267d19344e880b123991f3088e912c78f0b46dcc1144e09925869b8f162470c788ca2276f4b0f488049a70607207a3de112034f1e20810940c85e0f68409167a5dda24c7943a4c4d69132a939012396a1289109126c4b144a9882a7a5868e1845c2032409373a54d9c322c6bb7aa4aa4462cd2c30407091278f953cf0a8e40ec9a15a55e891e4460a 0 (by decide +kernel) 125
private theorem h308 : ¬Fits 125 0x1e9ffffffffffffffffffffffffffc40 0x377bb000000000000000000000000000 0x282800000000000000000000000000a8 0x2142000000000000000000000000010a := by
  exact walk_sound 114 _ _ _ _ 0x7678ba64a485a224e0a8e44ccb0b1e6d21c765473944550146cf8c0c 0 (by decide +kernel) 125
private theorem h309 : ¬Fits 125 0x1e9ffffffffffffffffffffffffffc40 0x37600000000000000000000000000000 0x283c14000000000000000000000000a8 0x2142000000000000000000000000010a := by
  exact walk_sound 114 _ _ _ _ 0xdd212789080d74909135c64a0f66886a42c9473d283c52924651903274a9e745468e3674b23724c7213c38db72c3c5064a888ba7c886a320645bd3a54f372c491a31a95a94242d0a12481e921aa1339263830c 0 (by decide +kernel) 125
private theorem h310 : ¬Fits 125 0x1e9ffffffffffffffffffffffffffc40 0x37600000000000000000000000000000 0x282800000000000000000000000000a8 0x2152a10000000000000000000000010a := by
  exact walk_sound 114 _ _ _ _ 0x6e95523727c99f38348a31e706241c8d18e1651b2226e0c16468860f16f0e933c7c88b4891f121a39ca2249d122244118d3884aa67c4c70c14dd2913435c1d2290690707cb222ce0b8d203dca82a8500e48ec90d167d09248dca111e29db22a686a41639ca4308d31244f878d1629b182e9140d32c0bbc1a4c606 0 (by decide +kernel) 125
private theorem h311 : ¬Fits 125 0x1e9ffffffffffffffffffffffffffe40 0x37600000000000000000000000000000 0x282800000000000000000000000000a8 0x2142000000000000000000000000010a := by
  apply split (p:=9) (by decide)
  · intro bit; exact h308
  · intro e0 bit; exact h309
  · intro e0 e1 bit; exact h310
private theorem h312 : ¬Fits 125 0x1edffffffffffffffffffffffffffe40 0x37600000000000000000000000000000 0x28280000000000000000000000000028 0x2142000000000000000000000000010a := by
  apply split (p:=118) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h311
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h313 : ¬Fits 125 0x1edffffffffffffffffffffffffffec0 0x37600000000000000000000000000000 0x28280000000000000000000000000028 0x21000000000000000000000000000108 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h306
  · intro e0 bit; exact h307
  · intro e0 e1 bit; exact h312
private theorem h314 : ¬Fits 125 0x1efffffffffffffffffffffffffffec0 0x37600000000000000000000000000000 0x28280000000000000000000000000028 0x21000000000000000000000000000000 := by
  apply split (p:=117) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h313
private theorem h315 : ¬Fits 125 0x1edffffffffffffffffffffffffffe80 0x37fd8000000000000000000000000000 0x28000000000000000000000000000168 0x21210000000000000000000000000000 := by
  exact walk_sound 116 _ _ _ _ 0x13bd4e58d0c3ce53151ac0d19468c50c3a70a9966609071c75d9f2a9138d1e9908e46c0b1022254202e595922294f27304899a485d121209d0110e6dc1618e94b17c6468b 0 (by decide +kernel) 125
private theorem h316 : ¬Fits 125 0x1edffffffffffffffffffffffffffe80 0x37600000000000000000000000000000 0x28000000000000000000000000000168 0x21a58400000000000000000000000000 := by
  exact walk_sound 116 _ _ _ _ 0x1e31504cc2820e4f952ee129336911991c2492044410a11c1d21564586223a483891af941744614162e3c8bc6e7ca89789488d6e8cb1c7a5888c6e94b214648722444510c784449014dcf13508d4a31c3d3913294723785480a5a74da43e247a74ae8913181df20266d2174e248b7485d31452607901479015569078d4e7c4bd264460b 0 (by decide +kernel) 125
private theorem h317 : ¬Fits 125 0x1edffffffffffffffffffffffffffec0 0x37600000000000000000000000000000 0x28000000000000000000000000000168 0x21210000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h315
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h316
private theorem h318 : ¬Fits 125 0x1efffffffffffffffffffffffffffec0 0x37600000000000000000000000000000 0x28000000000000000000000000000028 0x21210000000000000000000000000000 := by
  apply split (p:=117) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h317
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h319 : ¬Fits 125 0x1effffffffffffffffffffffffffffc0 0x37600000000000000000000000000000 0x28000000000000000000000000000028 0x21000000000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h305
  · intro e0 bit; exact h314
  · intro e0 e1 bit; exact h318
private theorem h320 : ¬Fits 125 0x1fffffffffffffffffffffffffffffc0 0x37600000000000000000000000000000 0x28000000000000000000000000000000 0x21000000000000000000000000000000 := by
  apply split (p:=120) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h319
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h321 : ¬Fits 125 0x1fffffffffffffffffffffffffffffe0 0x37600000000000000000000000000000 0x28000000000000000000000000000000 0x20000000000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h290
  · intro e0 bit; exact h301
  · intro e0 e1 bit; exact h320
private theorem h322 : ¬Fits 125 0x1d7ffffffffffffffffffffffffff720 0x36ffffb6000000000000000000000000 0x2a800000000000000000000000000000 0x20000000000000000000000000000050 := by
  exact walk_sound 116 _ _ _ _ 0x2eb5ca5287119840590a446a84292878f9e143861d52a16a6467850c566151c6ee860e20c501366dd2ae388511e3ae4c164e8c49c22f0f2556a9ba62ae9012 0 (by decide +kernel) 125
private theorem h323 : ¬Fits 125 0x1d7ffffffffffffffffffffffffff720 0x36fdb000000000000000000000000000 0x2a855000000000000000000000000000 0x20000000000000000000000000000050 := by
  exact walk_sound 116 _ _ _ _ 0x4220612767d0906e90b8e684cd9e6654b8d4e88c273c71a8f74dc788507ca1756550391e38691 0 (by decide +kernel) 125
private theorem h324 : ¬Fits 125 0x1d7ffffffffffffffffffffffffff720 0x36fdb000000000000000000000000000 0x2a800000000000000000000000000000 0x20040000000000000000000000000050 := by
  exact walk_sound 116 _ _ _ _ 0x3a3c452a0463079f464912124288207290a1e484913c24306b83c4d0be26351bc2a305087c84c2c2c750281a28425442921c2234617286ce362c2923d262113c2c5129a784050c1c25d232cbce9a388490a1894a1a4c49123444450844846a34030526744880e68b4d272ca0e0f22e0e9c4af49103e391942e9ccb21838508566543b444c485 0 (by decide +kernel) 125
private theorem h325 : ¬Fits 125 0x1d7fffffffffffffffffffffffffff20 0x36fdb000000000000000000000000000 0x2a800000000000000000000000000000 0x20000000000000000000000000000050 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h322
  · intro e0 bit; exact h323
  · intro e0 e1 bit; exact h324
private theorem h326 : ¬Fits 125 0x1d2ffffffffffffffffffffffffffd20 0x36db6c00000000000000000000000000 0x2ad50000000000000000000000000000 0x200000000000000000000000000002d0 := by
  exact walk_sound 114 _ _ _ _ 0x3b4ef1494302dd292c3d01c287971a1e4d1b92af48244060fbe30314237a885885648ba528a8bba26414945e58c2f30511ae422c50d 0 (by decide +kernel) 125
private theorem h327 : ¬Fits 125 0x1d2ffffffffffffffffffffffffffd20 0x36d80000000000000000000000000000 0x2ad56a80000000000000000000000000 0x200000000000000000000000000002d0 := by
  exact walk_sound 114 _ _ _ _ 0xdd015448c5934680822705468f4480b2426a0c101685c14764478c6e851913c80a127280c22785888c7890a274a4d718223d510407da971c99e961e302885a450211c95a962494f383034c3538ec68f1874ab53e21e2940a8e9a4068a192041db44e51225267481a1a459172c8cf1520a91b92c3c58a 0 (by decide +kernel) 125
private theorem h328 : ¬Fits 125 0x1d2fffffffffffffffffffffffffff20 0x36d80000000000000000000000000000 0x2ad50000000000000000000000000000 0x200000000000000000000000000002d0 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h326
  · intro e0 bit; exact h327
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h329 : ¬Fits 125 0x1d6fffffffffffffffffffffffffff20 0x36d80000000000000000000000000000 0x2ad50000000000000000000000000000 0x20000000000000000000000000000250 := by
  apply split (p:=118) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h328
private theorem h330 : ¬Fits 125 0x1d7fffffffffffffffffffffffffff20 0x36d80000000000000000000000000000 0x2ad50000000000000000000000000000 0x20000000000000000000000000000050 := by
  apply split (p:=116) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h329
private theorem h331 : ¬Fits 125 0x1d3ffffffffffffffffffffffffffe00 0x37fffec0000000000000000000000000 0x2a8000000000000000000000000000aa 0x20400000000000000000000000000050 := by
  exact walk_sound 114 _ _ _ _ 0x206e88a234c2d2211a287a1503cfbd2a4c639465d38f3c394894a69798123052822853893adcc0a46844915861e891e2c69e4269d3c3af5010 0 (by decide +kernel) 125
private theorem h332 : ¬Fits 125 0x1d3ffffffffffffffffffffffffffe00 0x37fec000000000000000000000000000 0x2aaa80000000000000000000000000aa 0x20400000000000000000000000000050 := by
  exact walk_sound 114 _ _ _ _ 0x75c3e748488f5a74ca426a048f1494a9b4c94c20427119d565478b123189b3468f1c1a952894af098d1658aa538c4d0940f088d509d0bc442860e 0 (by decide +kernel) 125
private theorem h333 : ¬Fits 125 0x1d3ffffffffffffffffffffffffffe00 0x37fec000000000000000000000000000 0x2a8000000000000000000000000000aa 0x20604000000000000000000000000050 := by
  exact walk_sound 114 _ _ _ _ 0x1cb87ce101612c90194a847091a8871b46451a41a24f261c8171820307be4260ea418658971c35020247de921c95e94182979c34985237a487247c49bbe1e3448b 0 (by decide +kernel) 125
private theorem h334 : ¬Fits 125 0x1d3fffffffffffffffffffffffffff00 0x37fec000000000000000000000000000 0x2a8000000000000000000000000000aa 0x20400000000000000000000000000050 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h331
  · intro e0 bit; exact h332
  · intro e0 e1 bit; exact h333
private theorem h335 : ¬Fits 125 0x1d3ffffffffffffffffffffffffffe00 0x36fed800000000000000000000000000 0x2a8000000000000000000000000000aa 0x21420000000000000000000000000052 := by
  exact walk_sound 114 _ _ _ _ 0xe8f9244907103c94a2534f098d123d311369480c2084cb42a384a044511bd284068b3878b9b444919a242459550a1696243ce1a2a79e9c7a6c60a 0 (by decide +kernel) 125
private theorem h336 : ¬Fits 125 0x1d3ffffffffffffffffffffffffffe00 0x36d80000000000000000000000000000 0x2aaa80000000000000000000000000aa 0x21420000000000000000000000000052 := by
  exact walk_sound 114 _ _ _ _ 0xd50973664d0d7280d22764868b4e9530b48dca111ed8f98489460e48e898f3c8879c6a5c8226a8920c1625e9f4a3ca0a 0 (by decide +kernel) 125
private theorem h337 : ¬Fits 125 0x1d3ffffffffffffffffffffffffffe00 0x36d80000000000000000000000000000 0x2a8000000000000000000000000000aa 0x21634200000000000000000000000052 := by
  exact walk_sound 114 _ _ _ _ 0xe94a44639c9f229118d18f1110489468f28e5ca21641a9b2c8890d747ca1d386490f7488a32345d30c1ef0f973cd0c921629db83e487b7425101f262c6373458d1c283ce9a265d698202c7353250d1b2848e221a69b15223979d3681c122251238263858a748099f46588b6445d292506471114f1195484161724290222289e902438589 0 (by decide +kernel) 125
private theorem h338 : ¬Fits 125 0x1d3fffffffffffffffffffffffffff00 0x36d80000000000000000000000000000 0x2a8000000000000000000000000000aa 0x21420000000000000000000000000052 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h335
  · intro e0 bit; exact h336
  · intro e0 e1 bit; exact h337
private theorem h339 : ¬Fits 125 0x1d3fffffffffffffffffffffffffff20 0x36d80000000000000000000000000000 0x2a8000000000000000000000000000aa 0x20400000000000000000000000000050 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h334
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h338
private theorem h340 : ¬Fits 125 0x1d7fffffffffffffffffffffffffff20 0x36d80000000000000000000000000000 0x2a800000000000000000000000000000 0x20400000000000000000000000000050 := by
  apply split (p:=118) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h339
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h341 : ¬Fits 125 0x1d7fffffffffffffffffffffffffffa0 0x36d80000000000000000000000000000 0x2a800000000000000000000000000000 0x20000000000000000000000000000050 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h325
  · intro e0 bit; exact h330
  · intro e0 e1 bit; exact h340
private theorem h342 : ¬Fits 125 0x1dffffffffffffffffffffffffffffa0 0x36d80000000000000000000000000000 0x2a800000000000000000000000000000 0x20000000000000000000000000000010 := by
  apply split (p:=119) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h341
private theorem h343 : ¬Fits 125 0x1dddffffffffffffffffffffffffeea0 0x36376360000000000000000000000000 0x2aaa0000000000000000000000000000 0x20000000000000000000000000001110 := by
  exact walk_sound 115 _ _ _ _ 0xed290467c78d3e906a0726090b42945a0705079c7051d901c2999132b89a140ecc0b3cf4c1f5e5858d0a8d10b3ce0b0d4895b221c71325768428a0e81da32e986a9344c7b82660b2c32558a456e0a8d1685ba53cad51256a083a2858e2840e0a934ec11911ec93b37c5c509 0 (by decide +kernel) 125
private theorem h344 : ¬Fits 125 0x1dddffffffffffffffffffffffffeea0 0x36360000000000000000000000000000 0x2aaaaaa0000000000000000000000000 0x20000000000000000000000000001110 := by
  exact walk_sound 115 _ _ _ _ 0x1cad4060e3b3454e2534993be1e345850ea15b32e512ae74ecda042610bc4a5d1135260b0f169580f1ad5db94a8d31242a13b86c78914467d39c76a55163ec103a3050509 0 (by decide +kernel) 125
private theorem h345 : ¬Fits 125 0x1dddfffffffffffffffffffffffffea0 0x36360000000000000000000000000000 0x2aaa0000000000000000000000000000 0x20000000000000000000000000001110 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h343
  · intro e0 bit; exact h344
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h346 : ¬Fits 125 0x1dfdfffffffffffffffffffffffffea0 0x36360000000000000000000000000000 0x2aaa0000000000000000000000000000 0x20000000000000000000000000001010 := by
  apply split (p:=117) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h345
private theorem h347 : ¬Fits 125 0x1dfffffffffffffffffffffffffffea0 0x36360000000000000000000000000000 0x2aaa0000000000000000000000000000 0x20000000000000000000000000000010 := by
  apply split (p:=113) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h346
private theorem h348 : ¬Fits 125 0x1dfffffffffffffffffffffffffffea0 0x36000000000000000000000000000000 0x2aaaaa00000000000000000000000000 0x20000000000000000000000000000010 := by
  exact walk_sound 118 _ _ _ _ 0x99d2626c921246f4794166ce94508930a1684cbb30344b83864d9d383cca930a8e0e5cad526443c68c2248cb42c9ceae366918f3ebd2b756d0d110a7c8b4709de3d4aed7ac16dddaf4e8d48d6c1d3bc4ae911e72b8c1514f0b9616d9f211c68b994298685161d5bb48acb9332c59956868ba54c4d9a814304bb1e144a46a9499b6a990b32444a10 0 (by decide +kernel) 125
private theorem h349 : ¬Fits 125 0x1ddffffffffffffffffffffffffffe80 0x360000000000000000000000000001b0 0x2bff5000000000000000000000000000 0x20200000000000000000000000000010 := by
  exact walk_sound 116 _ _ _ _ 0x1aed9203241293388c6a0484858e5468ca4402889b3648f3130407096694d2648344a33c4123c262c5273ca0c9140f0a3c1e2c70c6e88ba6483c99e503d1bc2e506217671dbc386d03b3e312a51851e1d2a88f0e2425e292c91f151c90e123ea8c13122c807 0 (by decide +kernel) 125
private theorem h350 : ¬Fits 125 0x1ddffffffffffffffffffffffffffe80 0x360000000000000000000000000001b0 0x2aaa0000000000000000000000000000 0x21210000000000000000000000000010 := by
  exact walk_sound 116 _ _ _ _ 0x1da22e951bb4651525229450e16f91114678d0d6870d1b5e6490b18c0c943870b927088c223e4858a4690b231e90d91148121044bc991163848d78b8e9c1ce8f953880a8b2098b984649023424c5a530eca8e48e0b0b1228c9c3494d2f28405a248888a37658589483d39b2485d951689e1674edf0d1228607 0 (by decide +kernel) 125
private theorem h351 : ¬Fits 125 0x1ddffffffffffffffffffffffffffea0 0x360000000000000000000000000001b0 0x2aaa0000000000000000000000000000 0x20200000000000000000000000000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h349
  · intro e0 e1 bit; exact h350
private theorem h352 : ¬Fits 125 0x1dfffffffffffffffffffffffffffea0 0x36000000000000000000000000000000 0x2aaa0000000000000000000000000000 0x20200000000000000000000000000010 := by
  apply split (p:=117) (by decide)
  · intro bit; exact h351
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h353 : ¬Fits 125 0x1dffffffffffffffffffffffffffffa0 0x36000000000000000000000000000000 0x2aaa0000000000000000000000000000 0x20000000000000000000000000000010 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h347
  · intro e0 bit; exact h348
  · intro e0 e1 bit; exact h352
private theorem h354 : ¬Fits 125 0x1d3bfffffffffffffffffffffffff700 0x366ecd8000000000000000000000006c 0x2bd40000000000000000000000000000 0x208000000000000000000000000008b2 := by
  exact walk_sound 113 _ _ _ _ 0x394a50ea1208d2101431b1d3489d14189108c7c4850d5c7cb3c36686a62294e1620a89181a9489f1a90d961498b322e290be283c6086a74aa240307214a40eb632305204628fbc1c30ab62cdc71110f4f193e80d08488051f566080c524d91922950946e68689 0 (by decide +kernel) 125
private theorem h355 : ¬Fits 125 0x1d3bfffffffffffffffffffffffff700 0x366c000000000000000000000000006c 0x2bd57a80000000000000000000000000 0x208000000000000000000000000008b2 := by
  exact walk_sound 113 _ _ _ _ 0x1a992c68c1626dce1842e8a0d18ccf953a80a0c4c95a171e444ac2e61310484531c26312261a95a142220c3046f129e5a64d2a4c9440d6450e9e68607091ef10953664b922e9448f6060b9e6860a087274c1f4060412386d3bd223860a 0 (by decide +kernel) 125
private theorem h356 : ¬Fits 125 0x1d3bffffffffffffffffffffffffff00 0x366c000000000000000000000000006c 0x2bd40000000000000000000000000000 0x208000000000000000000000000008b2 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h354
  · intro e0 bit; exact h355
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h357 : ¬Fits 125 0x1d7bffffffffffffffffffffffffff00 0x366c000000000000000000000000006c 0x2bd40000000000000000000000000000 0x20800000000000000000000000000830 := by
  apply split (p:=118) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h356
private theorem h358 : ¬Fits 125 0x1d7fffffffffffffffffffffffffff00 0x366c000000000000000000000000006c 0x2bd40000000000000000000000000000 0x20800000000000000000000000000010 := by
  apply split (p:=114) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h357
private theorem h359 : ¬Fits 125 0x1d7fffffffffffffffffffffffffef00 0x3603600000000000000000000000006c 0x2bd7a800000000000000000000000000 0x20800000000000000000000000000010 := by
  exact walk_sound 115 _ _ _ _ 0x3c7ad0f141af10963c7090b20a0d1950a49a24a448a938486897888a2174608a146848a340eca8e12b0a9c30dc99132f89ba204840a 0 (by decide +kernel) 125
private theorem h360 : ¬Fits 125 0x1d7fffffffffffffffffffffffffef00 0x3600000000000000000000000000006c 0x2bd7bd7a800000000000000000000000 0x20800000000000000000000000000010 := by
  exact walk_sound 115 _ _ _ _ 0x5058da52890dbd164452146290b42a2c9a46e4848f34f4f3b7a9101738c9eb7404c5bc48611a1122c8ba7a949a84a4129e243c40d 0 (by decide +kernel) 125
private theorem h361 : ¬Fits 125 0x1d7fffffffffffffffffffffffffef00 0x3600000000000000000000000000006c 0x2bd7a800000000000000000000000000 0x20820800000000000000000000000010 := by
  exact walk_sound 115 _ _ _ _ 0x49e1f3e2c8b5425d1a7202879a3e5511f20291a61275519202c6ab34648a62a8918b4a74790147d58d4280a0932d0a3b1e44708 0 (by decide +kernel) 125
private theorem h362 : ¬Fits 125 0x1d7fffffffffffffffffffffffffff00 0x3600000000000000000000000000006c 0x2bd7a800000000000000000000000000 0x20800000000000000000000000000010 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h359
  · intro e0 bit; exact h360
  · intro e0 e1 bit; exact h361
private theorem h363 : ¬Fits 125 0x1d3ffffffffffffffffffffffffffd00 0x361b00000000000000000000000000fc 0x2bd40000000000000000000000000000 0x20c10000000000000000000000000010 := by
  exact walk_sound 114 _ _ _ _ 0x3518907a432e0f12467860f1a8519014d4c964a44f9c2475c1418411251c9510c1a8db93222871d46450a01e29227147db181e31193403121f6e3c53a2e3440b 0 (by decide +kernel) 125
private theorem h364 : ¬Fits 125 0x1d3ffffffffffffffffffffffffffd00 0x360000000000000000000000000000fc 0x2bd5ea00000000000000000000000000 0x20c10000000000000000000000000010 := by
  exact walk_sound 114 _ _ _ _ 0xa3b3684c912a80a20445078e4438da528913241e211914a20eaf2a4058a709092278487a93aa8c901488f8b52acb0f4aed527462868c 0 (by decide +kernel) 125
private theorem h365 : ¬Fits 125 0x1d3ffffffffffffffffffffffffffd00 0x360000000000000000000000000000fc 0x2bd40000000000000000000000000000 0x20d16080000000000000000000000010 := by
  exact walk_sound 114 _ _ _ _ 0x1da9388501f2c39d222090d90407490c1655d9a288d18b2488f1a4074a0c1ad8d19464cd9c2e84d13184053b40411a216494153c4d28c4a4d698182c7343c68ea32271d93182d09f167d6922a38508 0 (by decide +kernel) 125
private theorem h366 : ¬Fits 125 0x1d3fffffffffffffffffffffffffff00 0x360000000000000000000000000000fc 0x2bd40000000000000000000000000000 0x20c10000000000000000000000000010 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h363
  · intro e0 bit; exact h364
  · intro e0 e1 bit; exact h365
private theorem h367 : ¬Fits 125 0x1d7fffffffffffffffffffffffffff00 0x3600000000000000000000000000006c 0x2bd40000000000000000000000000000 0x20c10000000000000000000000000010 := by
  apply split (p:=118) (by decide)
  · intro bit; exact h366
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h368 : ¬Fits 125 0x1d7fffffffffffffffffffffffffff80 0x3600000000000000000000000000006c 0x2bd40000000000000000000000000000 0x20800000000000000000000000000010 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h358
  · intro e0 bit; exact h362
  · intro e0 e1 bit; exact h367
private theorem h369 : ¬Fits 125 0x1d7fffffffffffffffffffffffffff00 0x366c000000000000000000000000006c 0x2a800000000000000000000000000000 0x21840000000000000000000000000010 := by
  exact walk_sound 116 _ _ _ _ 0x76f8e135490dbc7870a906864b23443090a7288b0c4a3928a1e35b1c2a8520c1ec901a36d4b921ae8f9148905133e8c9a31c90d92183442a325909e18511222095f10183551230a52913c708216a4c68a469051d784090c102dd2b4c4961c36984253a4850d3aa462078486a6765078e5a54ca71c9cd2a303c6b73664fb92c4929d6c48827744840a526d33c4444589 0 (by decide +kernel) 125
private theorem h370 : ¬Fits 125 0x1d7fffffffffffffffffffffffffff00 0x3600000000000000000000000000006c 0x2ad50000000000000000000000000000 0x21840000000000000000000000000010 := by
  exact walk_sound 116 _ _ _ _ 0x1ebc748c98b7874b9d367070d4e64b1b3444a203e48e2e2c4478c4af0c1434491a31681b961240fa020911101269a14704090c14ed114488469078909223c4888c7688a23408888c4a946245848a0d129881a42447a53cf078e128d10f38b0a921a7d01970790973a2c508 0 (by decide +kernel) 125
private theorem h371 : ¬Fits 125 0x1d7ffffffffffffffffffffffffffd00 0x361b000000000000000000000000006c 0x2a800000000000000000000000000000 0x21c70800000000000000000000000010 := by
  exact walk_sound 115 _ _ _ _ 0x3b5068c8c789478a7c8c91e3a5078d747491f3e4c79d3058faa344480b5470aa4403899f40552b826387a7226540f448098c467473d2440508 0 (by decide +kernel) 125
private theorem h372 : ¬Fits 125 0x1d7ffffffffffffffffffffffffffd00 0x3600000000000000000000000000006c 0x2a954000000000000000000000000000 0x21c70800000000000000000000000010 := by
  exact walk_sound 115 _ _ _ _ 0x3d78711911cbcd104638f2428307bb3858d193840f22266159928384293a60f1d2848e9d1e8d6962241493348872340485a54439d3e223c40a 0 (by decide +kernel) 125
private theorem h373 : ¬Fits 125 0x1d7ffffffffffffffffffffffffffd00 0x3600000000000000000000000000006c 0x2a800000000000000000000000000000 0x21d7eb84000000000000000000000010 := by
  exact walk_sound 115 _ _ _ _ 0x1e9b38edf3c2c5c8ac3c55e25269500d2461e1f3e3489b46511a01c207ba465911f28291a01a81d1322205b878c49164a288313654ea1265073b4e54f1f1a69813224840c 0 (by decide +kernel) 125
private theorem h374 : ¬Fits 125 0x1d7fffffffffffffffffffffffffff00 0x3600000000000000000000000000006c 0x2a800000000000000000000000000000 0x21c70800000000000000000000000010 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h371
  · intro e0 bit; exact h372
  · intro e0 e1 bit; exact h373
private theorem h375 : ¬Fits 125 0x1d7fffffffffffffffffffffffffff80 0x3600000000000000000000000000006c 0x2a800000000000000000000000000000 0x21840000000000000000000000000010 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h369
  · intro e0 bit; exact h370
  · intro e0 e1 bit; exact h374
private theorem h376 : ¬Fits 125 0x1d7fffffffffffffffffffffffffffa0 0x3600000000000000000000000000006c 0x2a800000000000000000000000000000 0x20800000000000000000000000000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h368
  · intro e0 e1 bit; exact h375
private theorem h377 : ¬Fits 125 0x1dffffffffffffffffffffffffffffa0 0x36000000000000000000000000000000 0x2a800000000000000000000000000000 0x20800000000000000000000000000010 := by
  apply split (p:=119) (by decide)
  · intro bit; exact h376
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h378 : ¬Fits 125 0x1dffffffffffffffffffffffffffffe0 0x36000000000000000000000000000000 0x2a800000000000000000000000000000 0x20000000000000000000000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h342
  · intro e0 bit; exact h353
  · intro e0 e1 bit; exact h377
private theorem h379 : ¬Fits 125 0x1fffffffffffffffffffffffffffffe0 0x36000000000000000000000000000000 0x2a800000000000000000000000000000 0x20000000000000000000000000000000 := by
  apply split (p:=121) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h378
private theorem h380 : ¬Fits 125 0x1dfffffffffffffffffffffffffffb80 0x37ffffb0000000000000000000000000 0x28000000000000000000000000000014 0x22000000000000000000000000000000 := by
  exact walk_sound 117 _ _ _ _ 0x128d6ee4ea4305cc282c4cba650a4c3c2c497be12edca3406129838ace201858f9c3ca4f221cb532d2c488112a999a216a4c3d38d5014 0 (by decide +kernel) 125
private theorem h381 : ¬Fits 125 0x1dfffffffffffffffffffffffffffb80 0x37fec000000000000000000000000000 0x280a0000000000000000000000000014 0x22000000000000000000000000000000 := by
  exact walk_sound 117 _ _ _ _ 0x3b5163d2a41235bb93e994a628608955ee4fa62c753272080a12109df256071d993480c1d3499196765090e56f1eab3c60cb07670d1d50ac922207d61e6240a0e56d9da54c4189e7250c2732892b01c6949864709172a8d3a7425840c 0 (by decide +kernel) 125
private theorem h382 : ¬Fits 125 0x1dfffffffffffffffffffffffffffb80 0x37fec000000000000000000000000000 0x28000000000000000000000000000014 0x22088000000000000000000000000000 := by
  exact walk_sound 117 _ _ _ _ 0x36d5f3d76c479b1a954a8348530b76dd5ac3885616384072b7cf53b4347d024308cd284671596284061956dd0ac2c754136e7071246790244aecc144e6513140594a268588193c818a72c58f2d4438608 0 (by decide +kernel) 125
private theorem h383 : ¬Fits 125 0x1dffffffffffffffffffffffffffff80 0x37fec000000000000000000000000000 0x28000000000000000000000000000014 0x22000000000000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h380
  · intro e0 bit; exact h381
  · intro e0 e1 bit; exact h382
private theorem h384 : ¬Fits 125 0x1d5ffffffffffffffffffffffffffc80 0x37bffbd8000000000000000000000000 0x28a00000000000000000000000000014 0x22000000000000000000000000000154 := by
  exact walk_sound 114 _ _ _ _ 0x297cdcdb0308d6334440a133a910a83885a926060a0a3e6d23140591a07a6052b30e8d3524406155ee4db0348551e385099d488501c3ec199a1894920665880a367d01d3478ca14484f180ee8e0e 0 (by decide +kernel) 125
private theorem h385 : ¬Fits 125 0x1d5ffffffffffffffffffffffffffc80 0x37b7b000000000000000000000000000 0x28b45000000000000000000000000014 0x22000000000000000000000000000154 := by
  exact walk_sound 114 _ _ _ _ 0x7cc4a97208509232e4c0a22dcf96427498a2c98b2c305070c7490c231694f122a811163acca391e44687 0 (by decide +kernel) 125
private theorem h386 : ¬Fits 125 0x1d5ffffffffffffffffffffffffffc80 0x37b7b000000000000000000000000000 0x28a00000000000000000000000000014 0x22110000000000000000000000000154 := by
  exact walk_sound 114 _ _ _ _ 0x1caa304c7b63a608bd3e4d03d263c6b842552bd1e491a81881e12282873d4a5929b6658512407491c4c4452a785880c6a64a26188de141c953bc4634587 0 (by decide +kernel) 125
private theorem h387 : ¬Fits 125 0x1d5ffffffffffffffffffffffffffe80 0x37b7b000000000000000000000000000 0x28a00000000000000000000000000014 0x22000000000000000000000000000154 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h384
  · intro e0 bit; exact h385
  · intro e0 e1 bit; exact h386
private theorem h388 : ¬Fits 125 0x1d5ffffffffffffffffffffffffffa80 0x37bdec00000000000000000000000000 0x28a8a000000000000000000000000014 0x22000000000000000000000000000154 := by
  exact walk_sound 114 _ _ _ _ 0x958bc7aa4f374e98d0e46852253c6891d36898a42ca4d163848eae6861c9b5465db81230710 0 (by decide +kernel) 125
private theorem h389 : ¬Fits 125 0x1d5ffffffffffffffffffffffffffa80 0x37b00000000000000000000000000000 0x28aaaa28000000000000000000000014 0x22000000000000000000000000000154 := by
  exact walk_sound 114 _ _ _ _ 0xdce973870b0d4280b25704870b4494a246c5872520a0d0d26a0d391a3c58938647253840b1c3e75ea3548909e6e8ce2030757bc7a7d32344609234a990217468a0c 0 (by decide +kernel) 125
private theorem h390 : ¬Fits 125 0x1d5ffffffffffffffffffffffffffa80 0x37b00000000000000000000000000000 0x28a8a000000000000000000000000014 0x22088000000000000000000000000154 := by
  exact walk_sound 114 _ _ _ _ 0x39728090f70748a51e41ea4248c63c24505b63250e1a284968f3690a074074924705880c747cb2370487a42e98d140e79a1822f479d6e59c8e0e34589 0 (by decide +kernel) 125
private theorem h391 : ¬Fits 125 0x1d5ffffffffffffffffffffffffffe80 0x37b00000000000000000000000000000 0x28a8a000000000000000000000000014 0x22000000000000000000000000000154 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h388
  · intro e0 bit; exact h389
  · intro e0 e1 bit; exact h390
private theorem h392 : ¬Fits 125 0x1d5fffffffffffffffffffffffffff80 0x37b00000000000000000000000000000 0x28a00000000000000000000000000014 0x22000000000000000000000000000154 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h387
  · intro e0 bit; exact h391
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h393 : ¬Fits 125 0x1ddfffffffffffffffffffffffffff80 0x37b00000000000000000000000000000 0x28a00000000000000000000000000014 0x22000000000000000000000000000110 := by
  apply split (p:=119) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h392
private theorem h394 : ¬Fits 125 0x1dffffffffffffffffffffffffffff80 0x37b00000000000000000000000000000 0x28a00000000000000000000000000014 0x22000000000000000000000000000000 := by
  apply split (p:=117) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h393
private theorem h395 : ¬Fits 125 0x1d7ffffffffffffffffffffffffffd80 0x37bbd800000000000000000000000000 0x28000000000000000000000000000054 0x22880000000000000000000000000000 := by
  exact walk_sound 116 _ _ _ _ 0x8d60d1ecdda57cf472b46893a814490be7ae51b83c8da3040706216a894986878e2750aca221475025663890c205d5b952b0d2154709182e75321486958e40d4a12187d1a25ea911856f9ca54c4938e3060a164e4cea34268508 0 (by decide +kernel) 125
private theorem h396 : ¬Fits 125 0x1d6ffffffffffffffffffffffffffc80 0x37b7b000000000000000000000000000 0x28140000000000000000000000000054 0x22880000000000000000000000000228 := by
  exact walk_sound 114 _ _ _ _ 0x3a522cd10705c9924e2c8ba3e510a71c3d21b5458a0b1ad9ea5266cd1126b8c0d1e90bbc223c9ad30f071218295953a7500f2279f0f64f480e606cd21303c69040e0a124ea133b3e28587 0 (by decide +kernel) 125
private theorem h397 : ¬Fits 125 0x1d6ffffffffffffffffffffffffffc80 0x37b00000000000000000000000000000 0x283c1400000000000000000000000054 0x22880000000000000000000000000228 := by
  exact walk_sound 114 _ _ _ _ 0xe4aa220f919816f10924c8050c4838f15163dc223479e931e8dc9342e480b2235ba3288910f168d00e4ce888b1a8511040e890d4088939262c6204234fa0203123a282d0b922e1d992269ca72ae8d9838eca0e163c507 0 (by decide +kernel) 125
private theorem h398 : ¬Fits 125 0x1d6ffffffffffffffffffffffffffc80 0x37b00000000000000000000000000000 0x28140000000000000000000000000054 0x22aa880000000000000000000000022a := by
  exact walk_sound 114 _ _ _ _ 0x70f0f933a8481b6e9091f4c5088776888214440f9f181c6a53e411a0181d21e744468f6a54da32c74f9a32e0d0f1a2dc22289912222350202881f14203db9f2874f0f1c70f8e3edcb101a8918c486088d36808392238587467c79f7a3c6977045cb81c4880a 0 (by decide +kernel) 125
private theorem h399 : ¬Fits 125 0x1d6ffffffffffffffffffffffffffd80 0x37b00000000000000000000000000000 0x28140000000000000000000000000054 0x22880000000000000000000000000228 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h396
  · intro e0 bit; exact h397
  · intro e0 e1 bit; exact h398
private theorem h400 : ¬Fits 125 0x1d7ffffffffffffffffffffffffffd80 0x37b00000000000000000000000000000 0x28140000000000000000000000000054 0x22880000000000000000000000000000 := by
  apply split (p:=116) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h399
private theorem h401 : ¬Fits 125 0x1d7ffffffffffffffffffffffffffd80 0x37b00000000000000000000000000000 0x28000000000000000000000000000054 0x22994400000000000000000000000000 := by
  exact walk_sound 116 _ _ _ _ 0x7cdd1935e5d1197079393584cb241c85111103579b32a0f192049f363a5c6b63058f9d1c44538484cf9f2c406374248e1c3051c9d2894621725070f10f8f144a886927488ba1646090e1640e0c76ccd9d1eb4a9a46986101a7dd2330a12ba32405a73c612261859d212675a1624290252469e991491b93222c407 0 (by decide +kernel) 125
private theorem h402 : ¬Fits 125 0x1d7fffffffffffffffffffffffffff80 0x37b00000000000000000000000000000 0x28000000000000000000000000000054 0x22880000000000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h395
  · intro e0 bit; exact h400
  · intro e0 e1 bit; exact h401
private theorem h403 : ¬Fits 125 0x1dffffffffffffffffffffffffffff80 0x37b00000000000000000000000000000 0x28000000000000000000000000000014 0x22880000000000000000000000000000 := by
  apply split (p:=119) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h402
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h404 : ¬Fits 125 0x1dffffffffffffffffffffffffffffc0 0x37b00000000000000000000000000000 0x28000000000000000000000000000014 0x22000000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h383
  · intro e0 bit; exact h394
  · intro e0 e1 bit; exact h403
private theorem h405 : ¬Fits 125 0x1dbffffffffffffffffffffffffffd00 0x36fffed8000000000000000000000000 0x29400000000000000000000000000014 0x22000000000000000000000000000088 := by
  exact walk_sound 115 _ _ _ _ 0x6c7cd204a28ea11a304244c351b722407b24654a23462879a4e3cdaa324c71b7480db43af1092 0 (by decide +kernel) 125
private theorem h406 : ¬Fits 125 0x1dbffffffffffffffffffffffffffd00 0x36fdb000000000000000000000000000 0x2954a000000000000000000000000014 0x22000000000000000000000000000088 := by
  exact walk_sound 115 _ _ _ _ 0x50edc192445c9d2670f981839191388cba24a20da7345068b5670b1e3658aa84c50c1a106da161a2d4262cb0d1126bcc3b1c4060a 0 (by decide +kernel) 125
private theorem h407 : ¬Fits 125 0x1dbffffffffffffffffffffffffffd00 0x36fdb000000000000000000000000000 0x29400000000000000000000000000014 0x22110000000000000000000000000088 := by
  exact walk_sound 115 _ _ _ _ 0x3b424528f349090e5254d1430707a1463ccbc263850b6e94c231a98d121c94e903ef08131631ebb4a5122534c0b12189d1a71895d162629899306dd942095f14149543b4234588 0 (by decide +kernel) 125
private theorem h408 : ¬Fits 125 0x1dbfffffffffffffffffffffffffff00 0x36fdb000000000000000000000000000 0x29400000000000000000000000000014 0x22000000000000000000000000000088 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h405
  · intro e0 bit; exact h406
  · intro e0 e1 bit; exact h407
private theorem h409 : ¬Fits 125 0x1dbfffffffffffffffffffffffffff00 0x366c0000000000000000000000000000 0x29e50000000000000000000000000014 0x22000000000000000000000000000088 := by
  exact walk_sound 116 _ _ _ _ 0x14ab686493d3878a185e70a9a34509214684825188ce1212385325058f9f2044e9f2c69a16223101c2c79b96203143c2a3c50b74949262cd0a8e2634fa1225d293625450e5080727765078918d49194c41ea66c4de8c1a25813325591c228908c5cf898e3ef8ba174584a37658e1740b52091a28588 0 (by decide +kernel) 125
private theorem h410 : ¬Fits 125 0x1db7fffffffffffffffffffffffffe00 0x367e6c00000000000000000000000000 0x2940000000000000000000000000053c 0x2288000000000000000000000000008a := by
  exact walk_sound 114 _ _ _ _ 0x1c9f268d30c22a089a44491974e6090c1aa099b3c8060e3484c1f7a4860d42310924cf490f162589d2c7d0111a75e1442ecb8c20ed2974c494992039016307cf121691d101c24c3a3e59e1d787878a 0 (by decide +kernel) 125
private theorem h411 : ¬Fits 125 0x1db7fffffffffffffffffffffffffe00 0x366c0000000000000000000000000000 0x2940000000000000000000000000053c 0x22aa880000000000000000000000008a := by
  exact walk_sound 114 _ _ _ _ 0xe54a44435d984a49a9a2a99212169cd164a3d2a64a2c611686cd22226109646d8a8d26e92924080a0e4a44c9f2c98dab2e3c68b12f10153674c284e2c7ba3a60fbd2c4062d3260c1d383ce1d1a6d696203129b7a446975e59f0d202c48a 0 (by decide +kernel) 125
private theorem h412 : ¬Fits 125 0x1db7ffffffffffffffffffffffffff00 0x366c0000000000000000000000000000 0x2940000000000000000000000000053c 0x2288000000000000000000000000008a := by
  apply split (p:=8) (by decide)
  · intro bit; exact h410
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h411
private theorem h413 : ¬Fits 125 0x1dbfffffffffffffffffffffffffff00 0x366c0000000000000000000000000000 0x29400000000000000000000000000014 0x2288000000000000000000000000008a := by
  apply split (p:=115) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h412
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h414 : ¬Fits 125 0x1dbfffffffffffffffffffffffffff40 0x366c0000000000000000000000000000 0x29400000000000000000000000000014 0x22000000000000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h408
  · intro e0 bit; exact h409
  · intro e0 e1 bit; exact h413
private theorem h415 : ¬Fits 125 0x1dffffffffffffffffffffffffffff40 0x366c0000000000000000000000000000 0x29400000000000000000000000000014 0x22000000000000000000000000000000 := by
  apply split (p:=118) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h414
private theorem h416 : ¬Fits 125 0x1dfffffffffffffffffffffffffffe40 0x36360000000000000000000000000000 0x29528000000000000000000000000014 0x22000000000000000000000000000000 := by
  exact walk_sound 117 _ _ _ _ 0x5089a1820edebc3c848954aed2104245696283c5b9465d0272495e9114350212495d97222c63a3e552a34e4071f3c4cb924478e9216194387a5050d6654b29206958d4ed0b91467c919764859444857231438609 0 (by decide +kernel) 125
private theorem h417 : ¬Fits 125 0x1dfffffffffffffffffffffffffffe40 0x36000000000000000000000000000000 0x297bd280000000000000000000000014 0x22000000000000000000000000000000 := by
  exact walk_sound 117 _ _ _ _ 0x31e213c3c9a34249020203071b48650a1282d1251c7de172028320464d03a2838da02471a16148de1616185a448e8a247649da86aedf0614306a778a0b1744f9dba224cf3b48e9da94a85d95526119f184d8171e40a1e76999be74949865094b9d485078a4e68ca52284f12468918e0c2c623748caa4765c9281c6d2141899f122018689 0 (by decide +kernel) 125
private theorem h418 : ¬Fits 125 0x1dfffffffffffffffffffffffffffe40 0x36000000000000000000000000000000 0x29528000000000000000000000000014 0x22220000000000000000000000000000 := by
  exact walk_sound 117 _ _ _ _ 0x1e293a605bb404853c4058f23203c7303e551a1224d2a5167da1420286bc444109f224cda32a91e14202ce212a8462024390a21e99d94242c5061cf09251e95092465c80d22dd1143e8480d3ef48bd784870a3c807a53c3c522785c6a676790913a30589 0 (by decide +kernel) 125
private theorem h419 : ¬Fits 125 0x1dffffffffffffffffffffffffffff40 0x36000000000000000000000000000000 0x29528000000000000000000000000014 0x22000000000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h416
  · intro e0 bit; exact h417
  · intro e0 e1 bit; exact h418
private theorem h420 : ¬Fits 125 0x1dbfffffffffffffffffffffffffff00 0x360000000000000000000000000000d8 0x29e50000000000000000000000000014 0x22440000000000000000000000000000 := by
  exact walk_sound 116 _ _ _ _ 0x1d3c768cb36484c6bc4858d1f2c393891a8941018ed1173e8098c40888a32af080c1a2d61b2c80f142270d972ebcc921ced1114a9108d207d2903eec8121c2453a787cf92287909632ccb121e9071d4c4912224310222475d94203449e42512241a30f1d20916152238f3d30f1da2225540e322c508 0 (by decide +kernel) 125
private theorem h421 : ¬Fits 125 0x1dbffffffffffffffffffffffffffb00 0x360d80000000000000000000000000d8 0x29400000000000000000000000000014 0x22cd1000000000000000000000000000 := by
  exact walk_sound 115 _ _ _ _ 0x72e8e121ae919118e8e183874b9116e4f1640d4c934a9091f765c8091ce501446987104c891114af890e18f9095468878e4af87935261e0f1844488 0 (by decide +kernel) 125
private theorem h422 : ¬Fits 125 0x1dbffffffffffffffffffffffffffb00 0x360000000000000000000000000000d8 0x294a5000000000000000000000000014 0x22cd1000000000000000000000000000 := by
  exact walk_sound 115 _ _ _ _ 0x76f0e9222f51963c7c98c20a8c193e8c714489441b546490c16a4d193c7c6923a847975258a104070ba17054725488478f4a69d8e2030409 0 (by decide +kernel) 125
private theorem h423 : ¬Fits 125 0x1dbffffffffffffffffffffffffffb00 0x360000000000000000000000000000d8 0x29400000000000000000000000000014 0x22cdb344000000000000000000000000 := by
  exact walk_sound 115 _ _ _ _ 0xf5e233874d9a40f52964298a114490b224ee898d18dc92828e0f973c749274c2440c767cb1550659181030d9c247d6162624590 0 (by decide +kernel) 125
private theorem h424 : ¬Fits 125 0x1dbfffffffffffffffffffffffffff00 0x360000000000000000000000000000d8 0x29400000000000000000000000000014 0x22cd1000000000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h421
  · intro e0 bit; exact h422
  · intro e0 e1 bit; exact h423
private theorem h425 : ¬Fits 125 0x1dbfffffffffffffffffffffffffff40 0x360000000000000000000000000000d8 0x29400000000000000000000000000014 0x22440000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h420
  · intro e0 e1 bit; exact h424
private theorem h426 : ¬Fits 125 0x1dffffffffffffffffffffffffffff40 0x36000000000000000000000000000000 0x29400000000000000000000000000014 0x22440000000000000000000000000000 := by
  apply split (p:=118) (by decide)
  · intro bit; exact h425
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h427 : ¬Fits 125 0x1dffffffffffffffffffffffffffffc0 0x36000000000000000000000000000000 0x29400000000000000000000000000014 0x22000000000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h415
  · intro e0 bit; exact h419
  · intro e0 e1 bit; exact h426
private theorem h428 : ¬Fits 125 0x1deffffffffffffffffffffffffffc40 0x367f7f36000000000000000000000000 0x28000000000000000000000000000294 0x23100000000000000000000000000000 := by
  exact walk_sound 115 _ _ _ _ 0x1618388528b206cf954ab0b121ae0e163e8860e44850940ca539772587235af89061684f904c889064ae8b0b3ee8a9b3ce088b1828fbe388902034ecf0f 0 (by decide +kernel) 125
private theorem h429 : ¬Fits 125 0x1deffffffffffffffffffffffffffc40 0x367f3600000000000000000000000000 0x28280000000000000000000000000296 0x23100000000000000000000000000000 := by
  exact walk_sound 115 _ _ _ _ 0x7084a1c4a447a14230fbb223c70c3e848a6187c88e468c71044e070f1a2d51336a13912a9ceab2c4862526e0b8f3ae0abb18405a2443923e2430f1e2095e8f1a9d638445030a 0 (by decide +kernel) 125
private theorem h430 : ¬Fits 125 0x1deffffffffffffffffffffffffffc40 0x367f3600000000000000000000000000 0x28000000000000000000000000000294 0x23331000000000000000000000000000 := by
  exact walk_sound 115 _ _ _ _ 0x17a5288cf11268108e3ecca921ee4f194679e95208531048e4a862ecc9bb223c50b 0 (by decide +kernel) 125
private theorem h431 : ¬Fits 125 0x1deffffffffffffffffffffffffffd40 0x367f3600000000000000000000000000 0x28000000000000000000000000000294 0x23100000000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h428
  · intro e0 bit; exact h429
  · intro e0 e1 bit; exact h430
private theorem h432 : ¬Fits 125 0x1deffffffffffffffffffffffffffd40 0x361b0000000000000000000000000000 0x28000000000000000000000000000294 0x23562000000000000000000000000000 := by
  exact walk_sound 116 _ _ _ _ 0x1daa3464617789090b7c90a2142887911af92153678b1e6e6068f6050d1436688254ef4a0d162143c2c98a2732551312c3c8a24840fb13044f33345c5bd203860a 0 (by decide +kernel) 125
private theorem h433 : ¬Fits 125 0x1deffffffffffffffffffffffffffdc0 0x361b0000000000000000000000000000 0x28000000000000000000000000000294 0x23100000000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h431
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h432
private theorem h434 : ¬Fits 125 0x1dfffffffffffffffffffffffffffdc0 0x361b0000000000000000000000000000 0x28000000000000000000000000000014 0x23100000000000000000000000000000 := by
  apply split (p:=116) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h433
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h435 : ¬Fits 125 0x1deffffffffffffffffffffffffffd80 0x36000000000000000000000000000360 0x28b45000000000000000000000000014 0x23100000000000000000000000000000 := by
  exact walk_sound 116 _ _ _ _ 0xede2318456932a90625442c510368892042606234828c2a2e4870d7894aa3424c7203e6919b4c6080b18c4a961a946223eec90e486d9121c7dd91202c5075a5ca242c79118243cd216848687189109242f090d4ae4910167d30e3ef0b914cf0ca044e518e488c38f4290723423838c28e5c1c2a1dca42435ca21e9108c202dc2426913102480d133eeca921a38508 0 (by decide +kernel) 125
private theorem h436 : ¬Fits 125 0x1deffffffffffffffffffffffffffd80 0x36000000000000000000000000000360 0x28140000000000000000000000000014 0x239c4000000000000000000000000000 := by
  exact walk_sound 116 _ _ _ _ 0x7690e2646ec6211e3512318443bb525521c225571a1e405bb4a548241694691428ca2174505a448e0b0d1e29e34325081c3e5ccb52a3893b4248f232431221146981524386a93a5d19a2e511a5207dd9622312211498c921891e144229d0c1e38388 0 (by decide +kernel) 125
private theorem h437 : ¬Fits 125 0x1deffffffffffffffffffffffffffdc0 0x36000000000000000000000000000360 0x28140000000000000000000000000014 0x23100000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h435
  · intro e0 e1 bit; exact h436
private theorem h438 : ¬Fits 125 0x1dfffffffffffffffffffffffffffdc0 0x36000000000000000000000000000000 0x28140000000000000000000000000014 0x23100000000000000000000000000000 := by
  apply split (p:=116) (by decide)
  · intro bit; exact h437
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h439 : ¬Fits 125 0x1dfffffffffffffffffffffffffffdc0 0x36000000000000000000000000000000 0x28000000000000000000000000000014 0x23118800000000000000000000000000 := by
  exact walk_sound 118 _ _ _ _ 0x15322e65da24068e32345cb303461da03ead99744b17ae3268da468a4d1b20c0e993c8c60a1ed91984e7880a489cb24385850c1ab109a5090a8f448ca1c5e5c90a4c84a222e586a1344d0af243450c16f91922688a211a41e1f2474e15764c88f5048f1f229c99e243551d546c6954081e92164060e 0 (by decide +kernel) 125
private theorem h440 : ¬Fits 125 0x1dffffffffffffffffffffffffffffc0 0x36000000000000000000000000000000 0x28000000000000000000000000000014 0x23100000000000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h434
  · intro e0 bit; exact h438
  · intro e0 e1 bit; exact h439
private theorem h441 : ¬Fits 125 0x1dffffffffffffffffffffffffffffe0 0x36000000000000000000000000000000 0x28000000000000000000000000000014 0x22000000000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h404
  · intro e0 bit; exact h427
  · intro e0 e1 bit; exact h440
private theorem h442 : ¬Fits 125 0x1fffffffffffffffffffffffffffffe0 0x36000000000000000000000000000000 0x28000000000000000000000000000000 0x22000000000000000000000000000000 := by
  apply split (p:=121) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h441
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h443 : ¬Fits 125 0x1ffffffffffffffffffffffffffffff0 0x36000000000000000000000000000000 0x28000000000000000000000000000000 0x20000000000000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h321
  · intro e0 bit; exact h379
  · intro e0 e1 bit; exact h442
private theorem h444 : ¬Fits 125 0x1effffffffffffffffffffffffffff10 0x31e78c00000000000000000000000000 0x2d000000000000000000000000000000 0x20000000000000000000000000000020 := by
  exact walk_sound 118 _ _ _ _ 0x393a41294366108918f1328187849026853893a846106299e9322398272c7ce8f229d28440ec7942490b21287cf0a44d889350691a232244303449ca030352ab2499a9b1a4d0241e855bb1e49a9d08b1d901269f1852e4b0d1cacb9b3e553b62a512271a94b141079d9714a593824ed00c1258b184ce0c1046f08a46c4481360ccba74af0d1f3e8528c767070b 0 (by decide +kernel) 125
private theorem h445 : ¬Fits 125 0x1effffffffffffffffffffffffffff10 0x31c60000000000000000000000000000 0x2d5a0000000000000000000000000000 0x20000000000000000000000000000020 := by
  exact walk_sound 118 _ _ _ _ 0x23403520d403851b6669e0a207921048d8a8e42d90231aa5ea44211ea22e712971c6d19522bd00a1a2c4214a2122f2a3d63148c1eb83a88b325a5911f305c59f6aa4a9e3e54a28226918e48ecc151425b107a78c20404071a2a60faa305078808c91984c4dda12861a951c35128208c915784098b6258c1a72589a528e4b0d52ad0b42a4dd9d42ad73a302848c 0 (by decide +kernel) 125
private theorem h446 : ¬Fits 125 0x1ebffffffffffffffffffffffffffd00 0x33dfef30000000000000000000000000 0x2d0000000000000000000000000000b4 0x20400000000000000000000000000020 := by
  exact walk_sound 115 _ _ _ _ 0x17222c8920c208100c40f098f148508e48f090c4680799784888a16a4f193a90610447c6175668711788caa278508a3443903c20485884678f99303cfbc2659db874f8d0d 0 (by decide +kernel) 125
private theorem h447 : ¬Fits 125 0x1ebffffffffffffffffffffffffffd00 0x33de6000000000000000000000000000 0x2d1680000000000000000000000000b4 0x20400000000000000000000000000020 := by
  exact walk_sound 115 _ _ _ _ 0xe94923041e25262dea4228d0121a3d51e307d40b229d1124cf098a20218a22895188208d48d36b4c901e890a11e91f13149cf3c463858c 0 (by decide +kernel) 125
private theorem h448 : ¬Fits 125 0x1ebffffffffffffffffffffffffffd00 0x33de6000000000000000000000000000 0x2d0000000000000000000000000000b4 0x20502000000000000000000000000020 := by
  exact walk_sound 115 _ _ _ _ 0x1e2314748221e6d1111ccd119489118d1c316982c94a9f523cf2f303888840e4f194c6dd9324393a536a4c9334c8b38203868b 0 (by decide +kernel) 125
private theorem h449 : ¬Fits 125 0x1ebfffffffffffffffffffffffffff00 0x33de6000000000000000000000000000 0x2d0000000000000000000000000000b4 0x20400000000000000000000000000020 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h446
  · intro e0 bit; exact h447
  · intro e0 e1 bit; exact h448
private theorem h450 : ¬Fits 125 0x1ebfffffffffffffffffffffffffff00 0x31c60000000000000000000000000000 0x2d0000000000000000000000000000b4 0x22440000000000000000000000000022 := by
  exact walk_sound 116 _ _ _ _ 0x2e50811bb40505bb48552a21c3c62b3858e1a364d09f3495d921c3453c44451a01848ea3227ce94203518e38906257c389204238f3b224068a1295ca5442889f3e4931f1438827468c5a4404451f3c49d911c3dda3266cf133cf898a188d10a46b0a131a7df17427cc39382c488 0 (by decide +kernel) 125
private theorem h451 : ¬Fits 125 0x1ebfffffffffffffffffffffffffff10 0x31c60000000000000000000000000000 0x2d0000000000000000000000000000b4 0x20400000000000000000000000000020 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h449
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h450
private theorem h452 : ¬Fits 125 0x1effffffffffffffffffffffffffff10 0x31c60000000000000000000000000000 0x2d000000000000000000000000000000 0x20400000000000000000000000000020 := by
  apply split (p:=118) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h451
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h453 : ¬Fits 125 0x1effffffffffffffffffffffffffff90 0x31c60000000000000000000000000000 0x2d000000000000000000000000000000 0x20000000000000000000000000000020 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h444
  · intro e0 bit; exact h445
  · intro e0 e1 bit; exact h452
private theorem h454 : ¬Fits 125 0x1e7ffffffffffffffffffffffffffe90 0x31b18000000000000000000000000000 0x2db40000000000000000000000000000 0x20000000000000000000000000000060 := by
  exact walk_sound 117 _ _ _ _ 0x52f0a0442d50235458da91e3453566658a64290d1b4a4c69d76b4a243e4c88b665cd9c3e587a37c5cc2a38adf0f2839a9a267d28d2884f0d427c6844af080c1ed499a40f481238f8a236a5860d0ef11173a7490f44749a0705470c4230f21268de16241c52070b0b25488c88f3e988a96c5898d3c948221c8868a44eca0c428852646442206a646297059d8c1a1dd2930a4fbc28457136e792b5403c589 0 (by decide +kernel) 125
private theorem h455 : ¬Fits 125 0x1e7ffffffffffffffffffffffffffe90 0x31800000000000000000000000000000 0x2dbdb400000000000000000000000000 0x20000000000000000000000000000060 := by
  exact walk_sound 117 _ _ _ _ 0x3d5058a89548d40924d8f984eecd0f1cbd2964251da442e4b11147d31258ecc13161d10e3c905224c8c5104a81c901289d931c3cfa43e5952e5089d9a20a05a63c505170e31c9b24944b94e61387148883b2e2d31c36285a0726dc8b203181636cce1674ecf233a65dad2cb491d7258b9178d501272b080a42f100e4a84c1660650352879a90143898d 0 (by decide +kernel) 125
private theorem h456 : ¬Fits 125 0x1e5ffffffffffffffffffffffffffe10 0x3180000000000000000000000000018c 0x2dff6800000000000000000000000000 0x20200000000000000000000000000060 := by
  exact walk_sound 115 _ _ _ _ 0x7a7c92a247109016d0c934825019526068f22e4f1a4a6d814202d495389c82536a0d101a117a736ecb10448c5bd223448c5e68c9b4c48fbd2e3cda87aedf1e40ed31242a848c56f0b1128f5eaf3c5063b3c44a25183d6142e8c924745c6905a90916484d1904c6ca0d42849945a6c7187645a921e3058a 0 (by decide +kernel) 125
private theorem h457 : ¬Fits 125 0x1e5ffffffffffffffffffffffffffa10 0x318c600000000000000000000000018c 0x2db40000000000000000000000000000 0x20604000000000000000000000000060 := by
  exact walk_sound 114 _ _ _ _ 0xf0e262065a9a268db167a3068b 0 (by decide +kernel) 125
private theorem h458 : ¬Fits 125 0x1e5ffffffffffffffffffffffffffa10 0x3180000000000000000000000000018c 0x2dbf6d00000000000000000000000000 0x20604000000000000000000000000060 := by
  exact walk_sound 114 _ _ _ _ 0x5bb3e94714468c61b725c7127a88c20404901d26305a346493392e307044a3cea9225d2944c7080d485539d24794997acce91163c709 0 (by decide +kernel) 125
private theorem h459 : ¬Fits 125 0x1e5ffffffffffffffffffffffffffa10 0x3180000000000000000000000000018c 0x2db40000000000000000000000000000 0x20685810000000000000000000000060 := by
  exact walk_sound 114 _ _ _ _ 0x1ca86aed11f7490a9e4c6060b7ae5f25207520b1eece9c2c94cb02e3068e0845cad4c4d9a0309130e182d9a12a9928e20650133ce4a0e1835d3848447b53a5d1221a4c6353e4cda51c45ca12c84e8e202df212e911101c811933ad8a0d1630209 0 (by decide +kernel) 125
private theorem h460 : ¬Fits 125 0x1e5ffffffffffffffffffffffffffe10 0x3180000000000000000000000000018c 0x2db40000000000000000000000000000 0x20604000000000000000000000000060 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h457
  · intro e0 bit; exact h458
  · intro e0 e1 bit; exact h459
private theorem h461 : ¬Fits 125 0x1e5ffffffffffffffffffffffffffe90 0x3180000000000000000000000000018c 0x2db40000000000000000000000000000 0x20200000000000000000000000000060 := by
  apply split (p:=7) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h456
  · intro e0 e1 bit; exact h460
private theorem h462 : ¬Fits 125 0x1e7ffffffffffffffffffffffffffe90 0x31800000000000000000000000000000 0x2db40000000000000000000000000000 0x20200000000000000000000000000060 := by
  apply split (p:=117) (by decide)
  · intro bit; exact h461
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h463 : ¬Fits 125 0x1e7fffffffffffffffffffffffffff90 0x31800000000000000000000000000000 0x2db40000000000000000000000000000 0x20000000000000000000000000000060 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h454
  · intro e0 bit; exact h455
  · intro e0 e1 bit; exact h462
private theorem h464 : ¬Fits 125 0x1effffffffffffffffffffffffffff90 0x31800000000000000000000000000000 0x2db40000000000000000000000000000 0x20000000000000000000000000000020 := by
  apply split (p:=119) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h463
private theorem h465 : ¬Fits 125 0x1e7fffffffffffffffffffffffffff00 0x33ff3000000000000000000000000000 0x2d00000000000000000000000000005a 0x20800000000000000000000000000020 := by
  exact walk_sound 116 _ _ _ _ 0xecca31c40b9b248928e1a457a3308d00d208110f42e0a0d1229b272c4d31b645450f467c823785c7893a8c7263a3881e6669d8e1e2063a6674b0c78907272241394348c9944c5d31a223c6a82c6d1192c4d1a8187d498243cf272c911a01e3113728e5f0d202051c70a4ba57654b3848592a5188d10d1028f232079e9a108df171838d3c4671e99767c90b 0 (by decide +kernel) 125
private theorem h466 : ¬Fits 125 0x1e7fffffffffffffffffffffffffff00 0x33980000000000000000000000000000 0x2d5a000000000000000000000000005a 0x20800000000000000000000000000020 := by
  exact walk_sound 116 _ _ _ _ 0x2f44512103898cb82c385a33e40bb52cdc7111a847243a4de3e4258c3b4c5901c2241599283c63c766d0112621e23268d0131631d9f288199b1e9120e4eb0b1016344af444cfa124510262a91f171834d9c2a7cf95227d11742f4a8f1a21ba6226cf16209071d4ea08a81cacd101678e982291d921620f212089b181e9128832cc98e34898a3283048a 0 (by decide +kernel) 125
private theorem h467 : ¬Fits 125 0x1e7ffffffffffffffffffffffffffe00 0x33bb9800000000000000000000000000 0x2d00000000000000000000000000005a 0x20c10000000000000000000000000020 := by
  exact walk_sound 115 _ _ _ _ 0x767880c389080e5c64d1b606498f3eed1953670999605c70c549138e42dcb0f1228ca12c8cd941c74f9234e49894af0a8e18992123ef0c0f485513c463450b 0 (by decide +kernel) 125
private theorem h468 : ¬Fits 125 0x1e7ffffffffffffffffffffffffffe00 0x33980000000000000000000000000000 0x2d2d000000000000000000000000005a 0x20c10000000000000000000000000020 := by
  exact walk_sound 115 _ _ _ _ 0x374659a1b3489f131630d98388cd11169918b7a4460e1c7d11114e8f974c7878e40907216a6080b447c59d6a648216a8920d18e8d222450509 0 (by decide +kernel) 125
private theorem h469 : ¬Fits 125 0x1e7ffffffffffffffffffffffffffe00 0x33980000000000000000000000000000 0x2d00000000000000000000000000005a 0x20e1c100000000000000000000000020 := by
  exact walk_sound 115 _ _ _ _ 0xecb1b4c89a9e26d4e1712d4f933a7c80916a90163c8c6111ee52123a8ca916a58d1b36488a6487db9628304bb3e51f1f342d1241c8cf9416306be728490e72749a03a5070f748ca223294d13222df252e8c6a536587a14244db52e40f2228f488c1625f1b288d18922b8c972c60c8e5090fbe224048b1a75218484d49b20252a2128de13242c60a 0 (by decide +kernel) 125
private theorem h470 : ¬Fits 125 0x1e7fffffffffffffffffffffffffff00 0x33980000000000000000000000000000 0x2d00000000000000000000000000005a 0x20c10000000000000000000000000020 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h467
  · intro e0 bit; exact h468
  · intro e0 e1 bit; exact h469
private theorem h471 : ¬Fits 125 0x1e7fffffffffffffffffffffffffff80 0x33980000000000000000000000000000 0x2d00000000000000000000000000005a 0x20800000000000000000000000000020 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h465
  · intro e0 bit; exact h466
  · intro e0 e1 bit; exact h470
private theorem h472 : ¬Fits 125 0x1e7ffffffffffffffffffffffffffb80 0x318c6000000000000000000000000000 0x2d00000000000000000000000000005a 0x22880000000000000000000000000022 := by
  exact walk_sound 116 _ _ _ _ 0x768083b42546ba365501e2a447394650f9c2a38f1e3085d97202463b44559192e9d30e1680f1c3ef0b8e18f509438d4b9042f0b20764470f122169928810102668d1c46f8a101cf119644f8a10464d815162cfbb1e406894a2cfa92090f151ebca9b4c8048c408c69a763471052a13bb4450407 0 (by decide +kernel) 125
private theorem h473 : ¬Fits 125 0x1e7ffffffffffffffffffffffffffb80 0x31800000000000000000000000000000 0x2d0b400000000000000000000000005a 0x22880000000000000000000000000022 := by
  exact walk_sound 116 _ _ _ _ 0x3a7480a8f7480924442080c7280a2170589214a5123a2a3040e7cf0f241c490a2165599822416912e8c8227a584203651d131c303b93e60ea62044ea52e7101046d488d161d025209120b188d28c3ea8b911a21f272055f1824b1ca844ed511429078d2edd194788888b747491e442c62624acd0d0e41d23229d10d167918b3ee0c121e20709 0 (by decide +kernel) 125
private theorem h474 : ¬Fits 125 0x1e7ffffffffffffffffffffffffffb80 0x31800000000000000000000000000000 0x2d00000000000000000000000000005a 0x2288a200000000000000000000000022 := by
  exact walk_sound 116 _ _ _ _ 0x78590183c7cd1c767500c227d0882a9849e7a5c58f7cf062042248224261120262478d72849a34030ca12c2491a48554145c5861210812954a9090846944175a60887447c9237c443a24c2dd9310246bc4c51d9f248ce881840da62a89d92222df3c442d11f16312231a85012101d0a3168de11243c48e 0 (by decide +kernel) 125
private theorem h475 : ¬Fits 125 0x1e7fffffffffffffffffffffffffff80 0x31800000000000000000000000000000 0x2d00000000000000000000000000005a 0x22880000000000000000000000000022 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h472
  · intro e0 bit; exact h473
  · intro e0 e1 bit; exact h474
private theorem h476 : ¬Fits 125 0x1e7fffffffffffffffffffffffffff90 0x31800000000000000000000000000000 0x2d00000000000000000000000000005a 0x20800000000000000000000000000020 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h471
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h475
private theorem h477 : ¬Fits 125 0x1effffffffffffffffffffffffffff90 0x31800000000000000000000000000000 0x2d000000000000000000000000000000 0x20800000000000000000000000000020 := by
  apply split (p:=119) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h476
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h478 : ¬Fits 125 0x1effffffffffffffffffffffffffffd0 0x31800000000000000000000000000000 0x2d000000000000000000000000000000 0x20000000000000000000000000000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h453
  · intro e0 bit; exact h464
  · intro e0 e1 bit; exact h477
private theorem h479 : ¬Fits 125 0x1fffffffffffffffffffffffffffffd0 0x31800000000000000000000000000000 0x2d000000000000000000000000000000 0x20000000000000000000000000000000 := by
  apply split (p:=120) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h478
private theorem h480 : ¬Fits 125 0x1f9ffffffffffffffffffffffffffc50 0x30787830000000000000000000000000 0x2d680000000000000000000000000000 0x20000000000000000000000000000180 := by
  exact walk_sound 116 _ _ _ _ 0xd501946889924284da13ce890f22b8e164c9430c4c58c0d4ce8d1b6e69d0c1c3cc98287131936b5b144add193766488a 0 (by decide +kernel) 125
private theorem h481 : ¬Fits 125 0x1f9ffffffffffffffffffffffffffc50 0x30706000000000000000000000000000 0x2d7eb400000000000000000000000000 0x20000000000000000000000000000180 := by
  exact walk_sound 116 _ _ _ _ 0x4503d14f05b9384910a1eedea76e9091b16d8f981e6d21c4078a93188d3a03498f99527c6a26468fb42630890 0 (by decide +kernel) 125
private theorem h482 : ¬Fits 125 0x1f9ffffffffffffffffffffffffffc50 0x30706000000000000000000000000000 0x2d680000000000000000000000000000 0x20100000000000000000000000000180 := by
  exact walk_sound 116 _ _ _ _ 0x1bbc7080a8b6c68c9e3e3c88c768492148385964c6dd9624306b84845c9d2e8538b1835f213088f8c1a7de144ad8b8c163823c3c5d0a71c3109e1c85b95182cfa42085b161685b14703c60d14d8f13388c7123c7cba1765070b6c7cb9874589164ae5e141631b17366d210187dc951e711914ad8b0e3e85b24163453c4458f3c2c452231c99f12282cf212a91e131c8140c408080d52a9b232c28206 0 (by decide +kernel) 125
private theorem h483 : ¬Fits 125 0x1f9ffffffffffffffffffffffffffe50 0x30706000000000000000000000000000 0x2d680000000000000000000000000000 0x20000000000000000000000000000180 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h480
  · intro e0 bit; exact h481
  · intro e0 e1 bit; exact h482
private theorem h484 : ¬Fits 125 0x1f9ffffffffffffffffffffffffffe50 0x30600000000000000000000000000000 0x2d6d6800000000000000000000000000 0x20000000000000000000000000000180 := by
  exact walk_sound 117 _ _ _ _ 0xe8f11409090e6e74a9f3e3c9045288921289cf941e2d3953a98f0b28909a53a3533a262c90c667cd254c506243ae8d102689d1f7878f1b3ae909940a110c1c9d19f183540b3e4c30f2225523327958f7098cba304c59e3080c924cf098d18b0e97745953a646891f4c799b02ab12372a70a3c3845c984444f9f1e3971c3a7d79d2a2d6a4268ce9a7c1123e34a5ebb262c90a 0 (by decide +kernel) 125
private theorem h485 : ¬Fits 125 0x1f9fffffffffffffffffffffffffff50 0x30600000000000000000000000000000 0x2d680000000000000000000000000000 0x20000000000000000000000000000180 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h483
  · intro e0 bit; exact h484
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h486 : ¬Fits 125 0x1fdfffffffffffffffffffffffffff50 0x30600000000000000000000000000000 0x2d680000000000000000000000000000 0x20000000000000000000000000000100 := by
  apply split (p:=118) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h485
private theorem h487 : ¬Fits 125 0x1fffffffffffffffffffffffffffff50 0x30600000000000000000000000000000 0x2d680000000000000000000000000000 0x20000000000000000000000000000000 := by
  apply split (p:=117) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h486
private theorem h488 : ¬Fits 125 0x1fffffffffffffffffffffffffffbf50 0x3000c000000000000000000000000000 0x2d7ad000000000000000000000000000 0x20000000000000000000000000000000 := by
  exact walk_sound 119 _ _ _ _ 0xe9c1a8ceb1262c52d422db11209089a1af092c44c0d234c68c96524050872a4abc3444f8a18d8f964a9d304182c31d444d1043e8043a2e291945a30532789911a5e9139930c17174c9cc3a44610a93c5050972bdc110c2820940817be5eb939b60c591f3c8181f56b532e7c4480f 0 (by decide +kernel) 125
private theorem h489 : ¬Fits 125 0x1fffffffffffffffffffffffffffbf50 0x30000000000000000000000000000000 0x2d7af5eb400000000000000000000000 0x20000000000000000000000000000000 := by
  exact walk_sound 119 _ _ _ _ 0x8bb082d9245ab9e8832b090958d831a2898e964eb9f203e78db55cc993178a09182e5902c529d60c308d23b3c74b3b7c2c30868c0c172ab12164ae99a154b99144c494394a78e9c 0 (by decide +kernel) 125
private theorem h490 : ¬Fits 125 0x1fffffffffffffffffffffffffffbf50 0x30000000000000000000000000000000 0x2d7ad000000000000000000000000000 0x20008000000000000000000000000000 := by
  exact walk_sound 119 _ _ _ _ 0x13b85680b09426d29714c8d1948c8c98164d68836bcda24c65027646cd041890f333670ea954ece8f344cfad42b893c1249e22424d02c6a58d9d58591a07090d255a206096c8c9a14c18a25442048a084480d 0 (by decide +kernel) 125
private theorem h491 : ¬Fits 125 0x1fffffffffffffffffffffffffffff50 0x30000000000000000000000000000000 0x2d7ad000000000000000000000000000 0x20000000000000000000000000000000 := by
  apply split (p:=14) (by decide)
  · intro bit; exact h488
  · intro e0 bit; exact h489
  · intro e0 e1 bit; exact h490
private theorem h492 : ¬Fits 125 0x1fbffffffffffffffffffffffffffd10 0x301800000000000000000000000000c0 0x2dfda000000000000000000000000000 0x20400000000000000000000000000000 := by
  exact walk_sound 117 _ _ _ _ 0x1ca42c850913670a081ad891b46454a63ce490d1611128209469f2020ca8705058c3e8ccb57860fa62c71926307cf922088d943e7db13164470b788120e288100f4e7c71018f11904878791509933a28386ad3c609a72068d9034b8b8f227929038d4c0c48d8a2340f080b1c3420a 0 (by decide +kernel) 125
private theorem h493 : ¬Fits 125 0x1fbffffffffffffffffffffffffffd10 0x300000000000000000000000000000c0 0x2dfffed0000000000000000000000000 0x20400000000000000000000000000000 := by
  exact walk_sound 117 _ _ _ _ 0x2d4e591292e414ab5a64c113af0f137281e214064fb6789930d26a8e96308cb973c78829443440416a8e98465d2be2634612 0 (by decide +kernel) 125
private theorem h494 : ¬Fits 125 0x1fbffffffffffffffffffffffffffd10 0x300000000000000000000000000000c0 0x2dfda000000000000000000000000000 0x20502000000000000000000000000000 := by
  exact walk_sound 117 _ _ _ _ 0x34a9d11367cab23c5068c4a50e272a4179e36a0c141a9923b2e387a42ae5217768cea73c547202ebcf9636b8d392caddbc6e8888c1640788 0 (by decide +kernel) 125
private theorem h495 : ¬Fits 125 0x1fbfffffffffffffffffffffffffff10 0x300000000000000000000000000000c0 0x2dfda000000000000000000000000000 0x20400000000000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h492
  · intro e0 bit; exact h493
  · intro e0 e1 bit; exact h494
private theorem h496 : ¬Fits 125 0x1fbffffffffffffffffffffffffffb10 0x300c00000000000000000000000000c0 0x2d680000000000000000000000000000 0x20c10000000000000000000000000000 := by
  exact walk_sound 117 _ _ _ _ 0x3b52610241c6da172221021227dd1120a50b430444094a9492244444267a484aa689918d18f128f7694990728882140407a2745c68850892a568f07337a34409182dcb6285c7b73c5120f1add11146d4b151cd8e17428098d7484920724480940847a13a404a0704098c16e9a8b7439d23223db9c287910e20e4b1c3cd8b8e18d8d1940e0b0f4af8a8e12e8f92446890e28a0fb630404a7509db1d1a2c404 0 (by decide +kernel) 125
private theorem h497 : ¬Fits 125 0x1fbffffffffffffffffffffffffffb10 0x300000000000000000000000000000c0 0x2d6b5a00000000000000000000000000 0x20c10000000000000000000000000000 := by
  exact walk_sound 117 _ _ _ _ 0x1136425cc0d38a8b103e84aa7484119d78605912278f973ed0c9238f49aa68547285ec4d9d4495aa6442468c 0 (by decide +kernel) 125
private theorem h498 : ¬Fits 125 0x1fbffffffffffffffffffffffffffb10 0x300000000000000000000000000000c0 0x2d680000000000000000000000000000 0x20c93040000000000000000000000000 := by
  exact walk_sound 117 _ _ _ _ 0x916b73e74c384c5501242207175478c144c4cf992af8c0e7ce0d9a1c80f1720e9111444179b224840f50d8e972a451a028411202a94fbc2c40789 0 (by decide +kernel) 125
private theorem h499 : ¬Fits 125 0x1fbfffffffffffffffffffffffffff10 0x300000000000000000000000000000c0 0x2d680000000000000000000000000000 0x20c10000000000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h496
  · intro e0 bit; exact h497
  · intro e0 e1 bit; exact h498
private theorem h500 : ¬Fits 125 0x1fbfffffffffffffffffffffffffff50 0x300000000000000000000000000000c0 0x2d680000000000000000000000000000 0x20400000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h495
  · intro e0 e1 bit; exact h499
private theorem h501 : ¬Fits 125 0x1fffffffffffffffffffffffffffff50 0x30000000000000000000000000000000 0x2d680000000000000000000000000000 0x20400000000000000000000000000000 := by
  apply split (p:=118) (by decide)
  · intro bit; exact h500
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h502 : ¬Fits 125 0x1fffffffffffffffffffffffffffffd0 0x30000000000000000000000000000000 0x2d680000000000000000000000000000 0x20000000000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h487
  · intro e0 bit; exact h491
  · intro e0 e1 bit; exact h501
private theorem h503 : ¬Fits 125 0x1e3ffffffffffffffffffffffffffd00 0x30f9f0c0000000000000000000000030 0x2fd00000000000000000000000000000 0x210000000000000000000000000000c6 := by
  exact walk_sound 114 _ _ _ _ 0x78949b3385d13e1c405ba3860d3a2c4521e20f888b18ed014409470b368881e745870c4a81c131c79b98702c78d10b11173874a123884c1e3cf0b0818ccc972aa0d9842889247a4498816f0b14443d00c487088b465100c7c407214a511353630fa41871596262159d2855ea17c6868a 0 (by decide +kernel) 125
private theorem h504 : ¬Fits 125 0x1e3ffffffffffffffffffffffffffd00 0x30e18000000000000000000000000030 0x2fd7e800000000000000000000000000 0x210000000000000000000000000000c6 := by
  exact walk_sound 114 _ _ _ _ 0xa12a446c4e163e905901aed1114c88590327c91d5a5c98a1ce55964e8c6117870b1a666488b3e8c9a1423459a6c547bc2048508 0 (by decide +kernel) 125
private theorem h505 : ¬Fits 125 0x1e3ffffffffffffffffffffffffffd00 0x30e18000000000000000000000000030 0x2fd00000000000000000000000000000 0x211080000000000000000000000000c6 := by
  exact walk_sound 114 _ _ _ _ 0x74dcc9616f129018f519144906101ae0c174c74910486db9524290904430db82c4c58e 0 (by decide +kernel) 125
private theorem h506 : ¬Fits 125 0x1e3fffffffffffffffffffffffffff00 0x30e18000000000000000000000000030 0x2fd00000000000000000000000000000 0x210000000000000000000000000000c6 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h503
  · intro e0 bit; exact h504
  · intro e0 e1 bit; exact h505
private theorem h507 : ¬Fits 125 0x1e3ffffffffffffffffffffffffffd00 0x30d86000000000000000000000000030 0x2fdfa000000000000000000000000000 0x210000000000000000000000000000c6 := by
  exact walk_sound 114 _ _ _ _ 0x72b9315149c99a48447b22c50d1e1c492934a6c88c20c0e161e9c9272ca4d121a6d2992cc4c0d2ab0d391a4060b 0 (by decide +kernel) 125
private theorem h508 : ¬Fits 125 0x1e3ffffffffffffffffffffffffffd00 0x30c00000000000000000000000000030 0x2fdfefd0000000000000000000000000 0x210000000000000000000000000000c6 := by
  exact walk_sound 114 _ _ _ _ 0x9ce98309c89b3c38e382a446214e2103e2430c26764c70d36f4e3b4064d1e5c98b22423489f444531f1c3051a3c4912210313be223458f 0 (by decide +kernel) 125
private theorem h509 : ¬Fits 125 0x1e3ffffffffffffffffffffffffffd00 0x30c00000000000000000000000000030 0x2fdfa000000000000000000000000000 0x211080000000000000000000000000c6 := by
  exact walk_sound 114 _ _ _ _ 0x3c76f0f1b20e50934a7898a16e511440987a3424440a4e9148846e0a8f1631e252a5cb1a34e0a0b18811103c8080b4aeca8f14a92a81695d951895c29463840d 0 (by decide +kernel) 125
private theorem h510 : ¬Fits 125 0x1e3fffffffffffffffffffffffffff00 0x30c00000000000000000000000000030 0x2fdfa000000000000000000000000000 0x210000000000000000000000000000c6 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h507
  · intro e0 bit; exact h508
  · intro e0 e1 bit; exact h509
private theorem h511 : ¬Fits 125 0x1e3fffffffffffffffffffffffffff80 0x30c00000000000000000000000000030 0x2fd00000000000000000000000000000 0x210000000000000000000000000000c6 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h506
  · intro e0 bit; exact h510
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h512 : ¬Fits 125 0x1ebfffffffffffffffffffffffffff80 0x30c00000000000000000000000000030 0x2fd00000000000000000000000000000 0x21000000000000000000000000000084 := by
  apply split (p:=119) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h511
private theorem h513 : ¬Fits 125 0x1effffffffffffffffffffffffffff80 0x30c00000000000000000000000000030 0x2fd00000000000000000000000000000 0x21000000000000000000000000000000 := by
  apply split (p:=118) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h512
private theorem h514 : ¬Fits 125 0x1efffffffffffffffffffffffffffb80 0x300c0000000000000000000000000030 0x2fff4000000000000000000000000000 0x21000000000000000000000000000000 := by
  exact walk_sound 117 _ _ _ _ 0x7894b9d3c4ccb430444a044411a1263929d686488c0e7cf90504939d1e3949c3c403a26861c87223041d7679432787cf9634e959352718941c49492369c89e7a608081ad1ea84c41ca72e7cf881a459962e8d0891ca508834acc8f1a1d12622a5010108508828a4e0f0ea52a32ef09257a4c82436f4787103460b 0 (by decide +kernel) 125
private theorem h515 : ¬Fits 125 0x1efffffffffffffffffffffffffffb80 0x30000000000000000000000000000030 0x2fffffd0000000000000000000000000 0x21000000000000000000000000000000 := by
  exact walk_sound 117 _ _ _ _ 0x14a62c9891d5685d9826a1aa42ee9d182e7103a5255a203e81187163d220187cbad2c54814 0 (by decide +kernel) 125
private theorem h516 : ¬Fits 125 0x1efffffffffffffffffffffffffffb80 0x30000000000000000000000000000030 0x2fff4000000000000000000000000000 0x21084000000000000000000000000000 := by
  exact walk_sound 117 _ _ _ _ 0x95e2c22707b53c707177884d224450f3a2a4038c42e12144680a8c3e848a4605c90d10a91184494611369089b705c90d3c8491760609a13cd4aa85c90fa338a93240e3c709 0 (by decide +kernel) 125
private theorem h517 : ¬Fits 125 0x1effffffffffffffffffffffffffff80 0x30000000000000000000000000000030 0x2fff4000000000000000000000000000 0x21000000000000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h514
  · intro e0 bit; exact h515
  · intro e0 e1 bit; exact h516
private theorem h518 : ¬Fits 125 0x1e6ffffffffffffffffffffffffffd00 0x30783000000000000000000000000070 0x2fd00000000000000000000000000000 0x21840000000000000000000000000218 := by
  exact walk_sound 114 _ _ _ _ 0x3a768090e6e68b9f4a3c60a7058c25247920e3adcb8f143591120a8a193c7488c4a656172238d9e1e69a951485d1022345bd3a946916c70ba1404870c7080b21463851f4c3d1a01e286204249237243c6b6425132126350251c69b161a31e1f18946a54c79b981839d9f2c69b151ca5c18146df154878738323c588 0 (by decide +kernel) 125
private theorem h519 : ¬Fits 125 0x1e6ffffffffffffffffffffffffffd00 0x30180000000000000000000000000070 0x2fdfa000000000000000000000000000 0x21840000000000000000000000000218 := by
  exact walk_sound 114 _ _ _ _ 0xf51193c9071f3e4c6883c78aab6a5468f4a9c7a342306ad72b11be404531c2030b0b 0 (by decide +kernel) 125
private theorem h520 : ¬Fits 125 0x1e6ffffffffffffffffffffffffffd00 0x30180000000000000000000000000070 0x2fd00000000000000000000000000000 0x21c7080000000000000000000000021c := by
  exact walk_sound 114 _ _ _ _ 0xdd4a640d4e986c64c0c447cb0a7480912489128e1841ba12880f1b26f12964871399204453c42490a124351a42481e1722385be446139a5a5880f4e94d392839235244463a544cc0d228508f24dcb17469050f5079d951e38637403cea31e352226e5098e3c9471f7444618684db901e28588 0 (by decide +kernel) 125
private theorem h521 : ¬Fits 125 0x1e6ffffffffffffffffffffffffffd80 0x30180000000000000000000000000070 0x2fd00000000000000000000000000000 0x21840000000000000000000000000218 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h518
  · intro e0 bit; exact h519
  · intro e0 e1 bit; exact h520
private theorem h522 : ¬Fits 125 0x1e7ffffffffffffffffffffffffffd80 0x30180000000000000000000000000070 0x2fd00000000000000000000000000000 0x21840000000000000000000000000000 := by
  apply split (p:=116) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h521
private theorem h523 : ¬Fits 125 0x1e7ffffffffffffffffffffffffffd80 0x30000000000000000000000000000070 0x2fd7e800000000000000000000000000 0x21840000000000000000000000000000 := by
  exact walk_sound 116 _ _ _ _ 0x3de22443088b3c88922784880d626c9a82094fbd2a5071334e13923a9098e78acdb42c547a1788122f72f1b162ebda14307058a 0 (by decide +kernel) 125
private theorem h524 : ¬Fits 125 0x1e7ffffffffffffffffffffffffffd80 0x30000000000000000000000000000070 0x2fd00000000000000000000000000000 0x2194c200000000000000000000000000 := by
  exact walk_sound 116 _ _ _ _ 0x2e4c6102240e901a72dcb961c914241c4889b7884aa24660820444d33b2a4063e6e90a8a729098b78809934285a10242c73844490a51c408a44828e3830407871a79d1e22988a04c288251e71211484971a222863c4e4509e2e4902826818132828688 0 (by decide +kernel) 125
private theorem h525 : ¬Fits 125 0x1e7fffffffffffffffffffffffffff80 0x30000000000000000000000000000070 0x2fd00000000000000000000000000000 0x21840000000000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h522
  · intro e0 bit; exact h523
  · intro e0 e1 bit; exact h524
private theorem h526 : ¬Fits 125 0x1effffffffffffffffffffffffffff80 0x30000000000000000000000000000030 0x2fd00000000000000000000000000000 0x21840000000000000000000000000000 := by
  apply split (p:=119) (by decide)
  · intro bit; exact h525
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h527 : ¬Fits 125 0x1effffffffffffffffffffffffffffc0 0x30000000000000000000000000000030 0x2fd00000000000000000000000000000 0x21000000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h513
  · intro e0 bit; exact h517
  · intro e0 e1 bit; exact h526
private theorem h528 : ¬Fits 125 0x1eeffffffffffffffffffffffffffd80 0x30d86000000000000000000000000030 0x2d0000000000000000000000000002d0 0x23100000000000000000000000000000 := by
  exact walk_sound 116 _ _ _ _ 0x3c76809105250da2462890e6470c21386072042390b12a4450c7678c2142386213850fac2e486a446310372834f3826f9d101c285ab3a4caa828890943af0a9016ed115209518c108dc941e29ca326f9098468488a18911232691f11182d411348c996465149826290bc2c850381c486087880926169dc931c8101848e4a8b427c9197054bb82c2058a4c710bb4444687 0 (by decide +kernel) 125
private theorem h529 : ¬Fits 125 0x1eeffffffffffffffffffffffffffd80 0x30180000000000000000000000000030 0x2d0000000000000000000000000002d0 0x239c4000000000000000000000000000 := by
  exact walk_sound 116 _ _ _ _ 0x3b7874f224054d3c4c30d0d5e58a261639916265920d2690a2c303458f10e5f1e44348b83c48d33304c7292c6128e38e8d0d3e74b1e2e686222aec88d102c3bb4450fa5188d18c1a44ea1229108c0e8d0b72a4072a286530c3e7c80d4c9118c48f8a0d1ec4c964a3913e203111d7649f0f1a1c40a 0 (by decide +kernel) 125
private theorem h530 : ¬Fits 125 0x1eeffffffffffffffffffffffffffdc0 0x30180000000000000000000000000030 0x2d0000000000000000000000000002d0 0x23100000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h528
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h529
private theorem h531 : ¬Fits 125 0x1efffffffffffffffffffffffffffdc0 0x30180000000000000000000000000030 0x2d000000000000000000000000000000 0x23100000000000000000000000000000 := by
  apply split (p:=116) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h530
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h532 : ¬Fits 125 0x1efffffffffffffffffffffffffffdc0 0x30000000000000000000000000000030 0x2d168000000000000000000000000000 0x23100000000000000000000000000000 := by
  exact walk_sound 118 _ _ _ _ 0x11384e68c8c709090e6060d27405488d5c84ba92484e9142bcb121c296222c989a64e75817263ce221e5d915225961c4ee4890182d9a72aa528c2674f9740f458f4285d95184181b2e8169d30a96b238790b846493240e41d1d228908e2430aab40f080b6ef931330612973e60b1c5a5c5921ce93144a807934c48d222a9108f3ae4b8e1619a1f3298f921e8cd8f78f4b0b0e28688 0 (by decide +kernel) 125
private theorem h533 : ¬Fits 125 0x1efffffffffffffffffffffffffffdc0 0x30000000000000000000000000000030 0x2d000000000000000000000000000000 0x23118800000000000000000000000000 := by
  exact walk_sound 118 _ _ _ _ 0x15397a74e15326cf3b427ce1d3e393a93c659993058a2b4e586112a6903c4449da7343901b2684f14203cea020b0f0e248cf9538c47122231e394c5053a3e5872b3c554143080824461878716e15163e8ddbd225463b4a5141136311903250d1c724c60614b8b1748411aa744c78b6680922364852274548a33444cbb2e30e3426f880f161c40d 0 (by decide +kernel) 125
private theorem h534 : ¬Fits 125 0x1effffffffffffffffffffffffffffc0 0x30000000000000000000000000000030 0x2d000000000000000000000000000000 0x23100000000000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h531
  · intro e0 bit; exact h532
  · intro e0 e1 bit; exact h533
private theorem h535 : ¬Fits 125 0x1effffffffffffffffffffffffffffd0 0x30000000000000000000000000000030 0x2d000000000000000000000000000000 0x21000000000000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h527
  · intro e0 e1 bit; exact h534
private theorem h536 : ¬Fits 125 0x1fffffffffffffffffffffffffffffd0 0x30000000000000000000000000000000 0x2d000000000000000000000000000000 0x21000000000000000000000000000000 := by
  apply split (p:=120) (by decide)
  · intro bit; exact h535
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h537 : ¬Fits 125 0x1ffffffffffffffffffffffffffffff0 0x30000000000000000000000000000000 0x2d000000000000000000000000000000 0x20000000000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h479
  · intro e0 bit; exact h502
  · intro e0 e1 bit; exact h536
private theorem h538 : ¬Fits 125 0x1ffffffffffffffffffffffffffffd80 0x33dfef30000000000000000000000000 0x28000000000000000000000000000000 0x24000000000000000000000000000000 := by
  exact walk_sound 118 _ _ _ _ 0xfb544552241c48c2840f478c4485f131c453172c908a13e90b0744a4b266e7060a3ea05997c706232845b921e34f223c84e3e3aed010 0 (by decide +kernel) 125
private theorem h539 : ¬Fits 125 0x1ffffffffffffffffffffffffffffd80 0x33de6000000000000000000000000000 0x28140000000000000000000000000000 0x24000000000000000000000000000000 := by
  exact walk_sound 118 _ _ _ _ 0xf74e0f1220b4c9a366cc901aa4c194c9ca2650754172a346127084a224c350ba26288204a3109e2a351bb26407077890aa34e307a21a7110f4c48e91201dd18368cf101c99f1322290201480f0d1c554a76c5490c3c9081f6c44999388d2304450588 0 (by decide +kernel) 125
private theorem h540 : ¬Fits 125 0x1ffffffffffffffffffffffffffffd80 0x33de6000000000000000000000000000 0x28000000000000000000000000000000 0x24120000000000000000000000000000 := by
  exact walk_sound 118 _ _ _ _ 0x3e5448d8e564cc254c4882520691154251e161c353bb485539f2c3d0a42499e13223842e305d414448471a567080f3e947a376488a95448caf22505887a808244a385a37c586a73858fbe4030507 0 (by decide +kernel) 125
private theorem h541 : ¬Fits 125 0x1fffffffffffffffffffffffffffff80 0x33de6000000000000000000000000000 0x28000000000000000000000000000000 0x24000000000000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h538
  · intro e0 bit; exact h539
  · intro e0 e1 bit; exact h540
private theorem h542 : ¬Fits 125 0x1f7fffffffffffffffffffffffffff00 0x33ff3000000000000000000000000000 0x28a00000000000000000000000000000 0x24000000000000000000000000000048 := by
  exact walk_sound 117 _ _ _ _ 0x171f22c4f9c1cc50963088b11129c99746614a72ab4c1218297993678f941c6d29632c4c121494cb3263ccb42aec710163589f2c9108f24951242494c283248609469120f4a514991e24f1b22f080e1668cbd4a594123e945a822acb1014251221c9de1412a13a7784850c286491c24f0da23a65e2612ddf3c7a68688 0 (by decide +kernel) 125
private theorem h543 : ¬Fits 125 0x1f7fffffffffffffffffffffffffff00 0x33980000000000000000000000000000 0x28f14000000000000000000000000000 0x24000000000000000000000000000048 := by
  exact walk_sound 117 _ _ _ _ 0x1ef918c40808133a789a84c2d23828447204a394a14a384251e844226a5069036f4aaa507d19732a07a6446c8125c64a1d2e608b32e60b2f365062c3064f3630510251c95695263040a768899e465d1a310288303458f34344909f1c657181e285a31e710174ea5e141c948a93248d2c32edc0d1e28609 0 (by decide +kernel) 125
private theorem h544 : ¬Fits 125 0x1f77fffffffffffffffffffffffffe00 0x33bb9800000000000000000000000000 0x28a00000000000000000000000000514 0x24480000000000000000000000000048 := by
  exact walk_sound 115 _ _ _ _ 0xe0d925044d24183d8122c9479d4634e3326304905054d104c492945c5c909428c7207a3849f724878c16e92154a61e111c2cb253af090b38eca0e1a98b994650e202255b18203501f2089c16168dc967c446894c7de13209d421724c7387c6060a 0 (by decide +kernel) 125
private theorem h545 : ¬Fits 125 0x1f77fffffffffffffffffffffffffe00 0x33980000000000000000000000000000 0x28a00000000000000000000000000514 0x246c4800000000000000000000000048 := by
  exact walk_sound 115 _ _ _ _ 0x706d4206c949964a9848d7a7c61c345c6947cd4b14206cd163278b0e24f11954a49a9b204c4bc26909383868f1c2e386bb405933c264048b7090a22443889e4c552392c386ad3a5511f1c45198585898b4c5d8161c85b12203448a 0 (by decide +kernel) 125
private theorem h546 : ¬Fits 125 0x1f77ffffffffffffffffffffffffff00 0x33980000000000000000000000000000 0x28a00000000000000000000000000514 0x24480000000000000000000000000048 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h544
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h545
private theorem h547 : ¬Fits 125 0x1f7fffffffffffffffffffffffffff00 0x33980000000000000000000000000000 0x28a00000000000000000000000000000 0x24480000000000000000000000000048 := by
  apply split (p:=115) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h546
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h548 : ¬Fits 125 0x1f7fffffffffffffffffffffffffff80 0x33980000000000000000000000000000 0x28a00000000000000000000000000000 0x24000000000000000000000000000048 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h542
  · intro e0 bit; exact h543
  · intro e0 e1 bit; exact h547
private theorem h549 : ¬Fits 125 0x1fffffffffffffffffffffffffffff80 0x33980000000000000000000000000000 0x28a00000000000000000000000000000 0x24000000000000000000000000000000 := by
  apply split (p:=119) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h548
private theorem h550 : ¬Fits 125 0x1f6fffffffffffffffffffffffffff00 0x33ff3000000000000000000000000000 0x280000000000000000000000000002d0 0x24900000000000000000000000000000 := by
  exact walk_sound 116 _ _ _ _ 0x143a5248f91749ce0e647cc9e3e5c71c385503e223840b2a65da23080e9534d4a0e1694bbc283913c244068a5484b9e343c92542310322e3888b788cb1e40452b728347ac26810a61a2d2935c607884879b961649f0f18294b2426d11f7a80809 0 (by decide +kernel) 125
private theorem h551 : ¬Fits 125 0x1f6fffffffffffffffffffffffffff00 0x33980000000000000000000000000000 0x280000000000000000000000000002d0 0x24d92000000000000000000000000000 := by
  exact walk_sound 116 _ _ _ _ 0x1f3c4078e1c3464dae2e50d1b30458193059819283053e484cf1d2e71d171441412365d8192c74f9434a8b13182c4bc40497952c8c710427cb222494c93183d4bd4059212526498c5280a965661c8d2038588 0 (by decide +kernel) 125
private theorem h552 : ¬Fits 125 0x1f6fffffffffffffffffffffffffff80 0x33980000000000000000000000000000 0x280000000000000000000000000002d0 0x24900000000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h550
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h551
private theorem h553 : ¬Fits 125 0x1fefffffffffffffffffffffffffff80 0x33980000000000000000000000000000 0x28000000000000000000000000000280 0x24900000000000000000000000000000 := by
  apply split (p:=119) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h552
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h554 : ¬Fits 125 0x1fffffffffffffffffffffffffffff80 0x33980000000000000000000000000000 0x28000000000000000000000000000000 0x24900000000000000000000000000000 := by
  apply split (p:=116) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h553
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h555 : ¬Fits 125 0x1fffffffffffffffffffffffffffffc0 0x33980000000000000000000000000000 0x28000000000000000000000000000000 0x24000000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h541
  · intro e0 bit; exact h549
  · intro e0 e1 bit; exact h554
private theorem h556 : ¬Fits 125 0x1ebffffffffffffffffffffffffffe40 0x33776600000000000000000000000000 0x29400000000000000000000000000000 0x240000000000000000000000000000b4 := by
  exact walk_sound 116 _ _ _ _ 0xe91144890511728cba522b0c8f1825aa2308d38c12492ba28445a5306529542947a0745c7113e749a1385062776448a636e880b1c243206880a2442290bb2a3882134590bd2625427725061140a9189449060f50f8a0e468528f3cf8b923871128768498d 0 (by decide +kernel) 125
private theorem h557 : ¬Fits 125 0x1ebffffffffffffffffffffffffffe40 0x33660000000000000000000000000000 0x29694000000000000000000000000000 0x240000000000000000000000000000b4 := by
  exact walk_sound 116 _ _ _ _ 0xd5e384c487347c847a21e8cd9128d4b1d48492117a48706168cf13786539c42e13943a64d223e4850d16f13123c84c0e7284ca67c6080b1281c262ac4d9a2a68e0b12851153e91e961238fa72489d931c8dd9136818231a3c50c 0 (by decide +kernel) 125
private theorem h558 : ¬Fits 125 0x1ebffffffffffffffffffffffffffe40 0x33660000000000000000000000000000 0x29400000000000000000000000000000 0x242400000000000000000000000000b4 := by
  exact walk_sound 116 _ _ _ _ 0x729d0237c9d2120ce8d943060c9f423431016f52164a706a03a4059314f5da3267d0974a555971e187224a8c82446ec7921a31d9e2a8508c248911946e4b0c1c2ce24309492636406a534cc98d4289d911e3051b7290c213c4502224286a54a3513a225061d3078b1e3c65bbe342c309 0 (by decide +kernel) 125
private theorem h559 : ¬Fits 125 0x1ebfffffffffffffffffffffffffff40 0x33660000000000000000000000000000 0x29400000000000000000000000000000 0x240000000000000000000000000000b4 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h556
  · intro e0 bit; exact h557
  · intro e0 e1 bit; exact h558
private theorem h560 : ¬Fits 125 0x1effffffffffffffffffffffffffff40 0x33660000000000000000000000000000 0x29400000000000000000000000000000 0x24000000000000000000000000000024 := by
  apply split (p:=118) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h559
private theorem h561 : ¬Fits 125 0x1efffffffffffffffffffffffffffd40 0x33198000000000000000000000000000 0x29528000000000000000000000000000 0x24000000000000000000000000000024 := by
  exact walk_sound 117 _ _ _ _ 0x72c12110c5cc3d443c6a728651104878a22725830c1cb0c15387479172788965c6490c6a84ca272548213e412302c4430814bd0163c6c8925e70d13566cb0840946a23e384267c5088a7a9cb207c5c91b3245231283513030996211c3030b 0 (by decide +kernel) 125
private theorem h562 : ¬Fits 125 0x1efffffffffffffffffffffffffffd40 0x33000000000000000000000000000000 0x2956a940000000000000000000000000 0x24000000000000000000000000000024 := by
  exact walk_sound 117 _ _ _ _ 0x89aa0288130c4a806061e851112c58c884c8c80648e5d94183509f288d08f18914883ce8b0f0c94b2b3640f3a26ec30e1a28aa53498c246e48a1c628569c427d8af2870e1a2660b3c647888f3e909105c60b203a4091a344cb302e3c50d5a7caa048388b82868b2c344c6ae2e6d31c2e38aa636a8b941e1840b 0 (by decide +kernel) 125
private theorem h563 : ¬Fits 125 0x1efffffffffffffffffffffffffffd40 0x33000000000000000000000000000000 0x29528000000000000000000000000000 0x24120000000000000000000000000024 := by
  exact walk_sound 117 _ _ _ _ 0x3a5878b8c586cb16503c7216c809a438f490f2020d252688f921c8111946bcb122035d222c85190227d0964ce1e901a29c212a90bb12c286a3424cfba26347863280a257a44725403512a2e4452778d9c213e3040b 0 (by decide +kernel) 125
private theorem h564 : ¬Fits 125 0x1effffffffffffffffffffffffffff40 0x33000000000000000000000000000000 0x29528000000000000000000000000000 0x24000000000000000000000000000024 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h561
  · intro e0 bit; exact h562
  · intro e0 e1 bit; exact h563
private theorem h565 : ¬Fits 125 0x1ebfffffffffffffffffffffffffff00 0x330000000000000000000000000000cc 0x29e50000000000000000000000000000 0x24480000000000000000000000000024 := by
  exact walk_sound 116 _ _ _ _ 0x1ebb4a545ba405d1a022386ba44612241a39917388dd10262463a4250fa61a45ea12485d151c2dda22c8908f1681d127c4c80c10a8e164880694509528b40e8b8d1cdd0163ef8b0f429469e743c90e109489d4a3923c243d43a349113640595254c206a44034aac364859412e0f94529cf372c2482c1e70a362e48fa12275d171c2463638653271889b151e80e8e408c7b6322c68a 0 (by decide +kernel) 125
private theorem h566 : ¬Fits 125 0x1ebffffffffffffffffffffffffffd00 0x331980000000000000000000000000cc 0x29400000000000000000000000000000 0x24d92000000000000000000000000024 := by
  exact walk_sound 115 _ _ _ _ 0x7aedda02835d9c2a752922039496347d00d267cf8e42acb131e3149a328130c242928a7c588a0464903d2a39298545863e1c4040b 0 (by decide +kernel) 125
private theorem h567 : ¬Fits 125 0x1ebffffffffffffffffffffffffffd00 0x330000000000000000000000000000cc 0x2954a000000000000000000000000000 0x24d92000000000000000000000000024 := by
  exact walk_sound 115 _ _ _ _ 0xe9010389098d328cba328bcb0d183dd1d2e68d962480d1446b0b931a296a12e9130a2478f9238e8b9018d901740e8a11468073d203c588 0 (by decide +kernel) 125
private theorem h568 : ¬Fits 125 0x1ebffffffffffffffffffffffffffd00 0x330000000000000000000000000000cc 0x29400000000000000000000000000000 0x24db6c90000000000000000000000024 := by
  exact walk_sound 115 _ _ _ _ 0x1d292e7113b4c552231c49ea11e90f8d2859d1f1eacb1b46288ad2e5930f4084a0a18f12143878b0c427491e5260a0e10e591a2440da12c3453c405123e2a3073b4661222243522414716991c4440b 0 (by decide +kernel) 125
private theorem h569 : ¬Fits 125 0x1ebfffffffffffffffffffffffffff00 0x330000000000000000000000000000cc 0x29400000000000000000000000000000 0x24d92000000000000000000000000024 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h566
  · intro e0 bit; exact h567
  · intro e0 e1 bit; exact h568
private theorem h570 : ¬Fits 125 0x1ebfffffffffffffffffffffffffff40 0x330000000000000000000000000000cc 0x29400000000000000000000000000000 0x24480000000000000000000000000024 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h565
  · intro e0 e1 bit; exact h569
private theorem h571 : ¬Fits 125 0x1effffffffffffffffffffffffffff40 0x33000000000000000000000000000000 0x29400000000000000000000000000000 0x24480000000000000000000000000024 := by
  apply split (p:=118) (by decide)
  · intro bit; exact h570
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h572 : ¬Fits 125 0x1effffffffffffffffffffffffffffc0 0x33000000000000000000000000000000 0x29400000000000000000000000000000 0x24000000000000000000000000000024 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h560
  · intro e0 bit; exact h564
  · intro e0 e1 bit; exact h571
private theorem h573 : ¬Fits 125 0x1fffffffffffffffffffffffffffffc0 0x33000000000000000000000000000000 0x29400000000000000000000000000000 0x24000000000000000000000000000000 := by
  apply split (p:=120) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h572
private theorem h574 : ¬Fits 125 0x1edffffffffffffffffffffffffffe80 0x33ffcc00000000000000000000000000 0x28000000000000000000000000000168 0x25200000000000000000000000000000 := by
  exact walk_sound 116 _ _ _ _ 0x189c26a06a04a248271a7d2114c4939b22247af346d1b82c451bd267978f24405b84c4d2a34c3882a2674b1d282d23a283c6993c5921e1a512232495c121c403b74a653975e5870f4c75c941a65c92703880b765cc1f704889f3c3d5382a405b64e8dc9f181c4b25e6923d2455b9f1a7d390408858e7a449a54e60f207a84a0a 0 (by decide +kernel) 125
private theorem h575 : ¬Fits 125 0x1edffffffffffffffffffffffffffe80 0x33330000000000000000000000000000 0x28000000000000000000000000000168 0x25b48000000000000000000000000000 := by
  exact walk_sound 116 _ _ _ _ 0x1e3a6080b0c5680aa5423888b5a70b96307879f7c6858d7c84a1e4a5079e747103d263880a788ca1c445cc3034388a71e6d2a42e5cc9a38b8a901a28fbc425929f1479815183d09e1471798208179742bdd8b1838487 0 (by decide +kernel) 125
private theorem h576 : ¬Fits 125 0x1edffffffffffffffffffffffffffec0 0x33330000000000000000000000000000 0x28000000000000000000000000000168 0x25200000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h574
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h575
private theorem h577 : ¬Fits 125 0x1efffffffffffffffffffffffffffec0 0x33330000000000000000000000000000 0x28000000000000000000000000000028 0x25200000000000000000000000000000 := by
  apply split (p:=117) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h576
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h578 : ¬Fits 125 0x1edffffffffffffffffffffffffffa40 0x330cc000000000000000000000000198 0x28785000000000000000000000000028 0x25200000000000000000000000000000 := by
  exact walk_sound 115 _ _ _ _ 0x70e11101ce4e1748a04911ee9213427099e705848d7050ba54c48f211a55c18202430b526cc25288920f30bcb9216610943ae0b954a885ba222470c 0 (by decide +kernel) 125
private theorem h579 : ¬Fits 125 0x1edffffffffffffffffffffffffffa40 0x33000000000000000000000000000198 0x287a5e14000000000000000000000028 0x25200000000000000000000000000000 := by
  exact walk_sound 115 _ _ _ _ 0x3b48590a520311a32281a9620393167a6891c746cd21748cabb3c452a80c245936a8c824442d1241c248be405919f283511e1a71c181c2460f 0 (by decide +kernel) 125
private theorem h580 : ¬Fits 125 0x1edffffffffffffffffffffffffffa40 0x33000000000000000000000000000198 0x28785000000000000000000000000028 0x25294800000000000000000000000000 := by
  exact walk_sound 115 _ _ _ _ 0x7ad0d9420f1192429068b1cc8d983c68e104890322745080b18ed1944a698971a3861e465108f487088e0c8d18c4a8080636cca3b1c44589 0 (by decide +kernel) 125
private theorem h581 : ¬Fits 125 0x1edffffffffffffffffffffffffffe40 0x33000000000000000000000000000198 0x28785000000000000000000000000028 0x25200000000000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h578
  · intro e0 bit; exact h579
  · intro e0 e1 bit; exact h580
private theorem h582 : ¬Fits 125 0x1edffffffffffffffffffffffffffe40 0x33000000000000000000000000000198 0x28280000000000000000000000000028 0x256a4000000000000000000000000000 := by
  exact walk_sound 116 _ _ _ _ 0x1d233a59d9e3a6de2020f11921ee8e9442dcb921a19d20207920d242d0a22489c181839da22450f1838c0d8d187d11248e8a9016184bd44390a61c4d713308500f1c948ab30404a23058eac324430d747cc2372587a33c4102b28447234c90825745c6952c70f2e2834d2c2ae878e121858a 0 (by decide +kernel) 125
private theorem h583 : ¬Fits 125 0x1edffffffffffffffffffffffffffec0 0x33000000000000000000000000000198 0x28280000000000000000000000000028 0x25200000000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h581
  · intro e0 e1 bit; exact h582
private theorem h584 : ¬Fits 125 0x1efffffffffffffffffffffffffffec0 0x33000000000000000000000000000000 0x28280000000000000000000000000028 0x25200000000000000000000000000000 := by
  apply split (p:=117) (by decide)
  · intro bit; exact h583
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h585 : ¬Fits 125 0x1efffffffffffffffffffffffffff6c0 0x33066000000000000000000000000000 0x28000000000000000000000000000028 0x25252000000000000000000000000000 := by
  exact walk_sound 117 _ _ _ _ 0xf8f906c8cb0d6684ba33c4c80e689cba2443c69f3e411322e3c60a5c989a82488f1246c8b8f18a531858648a160594b91a40709 0 (by decide +kernel) 125
private theorem h586 : ¬Fits 125 0x1efffffffffffffffffffffffffff6c0 0x33000000000000000000000000000000 0x28050000000000000000000000000028 0x25252000000000000000000000000000 := by
  exact walk_sound 117 _ _ _ _ 0x3776e931614ad119489038e1ae8f184a807937278b232a98c101e1c63b4e59321184cea42e8d187188de961c444bc444d91d2e9c3904684717566c9915c5cc1f48348273cb8c121c9110f40f0b0e447c70d38e880f1424606 0 (by decide +kernel) 125
private theorem h587 : ¬Fits 125 0x1efffffffffffffffffffffffffff6c0 0x33000000000000000000000000000000 0x28000000000000000000000000000028 0x2525a4a4000000000000000000000000 := by
  exact walk_sound 117 _ _ _ _ 0x90a74e173e6ec0c383c5cca87a9ca3564912a354f448e22bce185455799666ca16 0 (by decide +kernel) 125
private theorem h588 : ¬Fits 125 0x1efffffffffffffffffffffffffffec0 0x33000000000000000000000000000000 0x28000000000000000000000000000028 0x25252000000000000000000000000000 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h585
  · intro e0 bit; exact h586
  · intro e0 e1 bit; exact h587
private theorem h589 : ¬Fits 125 0x1effffffffffffffffffffffffffffc0 0x33000000000000000000000000000000 0x28000000000000000000000000000028 0x25200000000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h577
  · intro e0 bit; exact h584
  · intro e0 e1 bit; exact h588
private theorem h590 : ¬Fits 125 0x1fffffffffffffffffffffffffffffc0 0x33000000000000000000000000000000 0x28000000000000000000000000000000 0x25200000000000000000000000000000 := by
  apply split (p:=120) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h589
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h591 : ¬Fits 125 0x1fffffffffffffffffffffffffffffe0 0x33000000000000000000000000000000 0x28000000000000000000000000000000 0x24000000000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h555
  · intro e0 bit; exact h573
  · intro e0 e1 bit; exact h590
private theorem h592 : ¬Fits 125 0x1f7ffffffffffffffffffffffffffe20 0x30f1e180000000000000000000000000 0x2a800000000000000000000000000000 0x24000000000000000000000000000048 := by
  exact walk_sound 117 _ _ _ _ 0x1d1f4e149a442848a1424428b3a8481e6c508a0403d03d2e3828c5054da424a13924e1531c1e2c5277c48f302ae460b1c25e212678e9024c8c974e9882632b8b10122d19f3c55411506090b4af89944e69f0e203051c364520b489858550655181e253a03c385a46e4478a4a8d1925494627763c89d7a69526568080d 0 (by decide +kernel) 125
private theorem h593 : ¬Fits 125 0x1f7ffffffffffffffffffffffffffe20 0x30e18000000000000000000000000000 0x2aaa8000000000000000000000000000 0x24000000000000000000000000000048 := by
  exact walk_sound 117 _ _ _ _ 0xf191a2e35714329d4121cb5e272a9509334c0d8c1c297202c8508a1c94ba832507a1425cf9f1cf8990122cc137ad0f9920cce9830c0d111ea0a9a1c35014469073e24405283064918404cea31c854962440e1b3c8df131a85f153029e0c1c2c485 0 (by decide +kernel) 125
private theorem h594 : ¬Fits 125 0x1f7ffffffffffffffffffffffffffe20 0x30e18000000000000000000000000000 0x2a800000000000000000000000000000 0x24240000000000000000000000000048 := by
  exact walk_sound 117 _ _ _ _ 0x78d99a4223949a2ea088d767cb2248407b53c5cebb284448c7694ab73c5509f243462140554a730a0c8f182589c345cc964c9448d44746a5785088f0a291353491a9b306d1921235e22249061d264472940590a52039095565c98f449481f3c402a246f47921ac4d18467098e46d9e15148cb292e3cc2d28ec80e18f0f9e2c9928f40eca10489d2a32e1448b 0 (by decide +kernel) 125
private theorem h595 : ¬Fits 125 0x1f7fffffffffffffffffffffffffff20 0x30e18000000000000000000000000000 0x2a800000000000000000000000000000 0x24000000000000000000000000000048 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h592
  · intro e0 bit; exact h593
  · intro e0 e1 bit; exact h594
private theorem h596 : ¬Fits 125 0x1f3ffffffffffffffffffffffffffe20 0x30f0c000000000000000000000000000 0x2ad50000000000000000000000000000 0x240000000000000000000000000000d8 := by
  exact walk_sound 116 _ _ _ _ 0x395448c8e4848da9263dba22e98bb3283478b7094ba17c508234a8c7207c4c88a18cd0947898a1d466503630286a6484159b268d3ba2a2863e44550b92638fa02c98ea92e3862454ec9103a896a31434589 0 (by decide +kernel) 125
private theorem h597 : ¬Fits 125 0x1f3ffffffffffffffffffffffffffe20 0x30c00000000000000000000000000000 0x2affd500000000000000000000000000 0x240000000000000000000000000000d8 := by
  exact walk_sound 116 _ _ _ _ 0x11b74c490a42441698387909016913241e15496526890918cce94469c60f4698a1a70547895281c0f182d0b8224068a32c0d246254c1940a5421789899c3260a165c7493c4e5489f5058ca32a4959c1a245ae265d3094078e0a4e949ba244060e 0 (by decide +kernel) 125
private theorem h598 : ¬Fits 125 0x1f3ffffffffffffffffffffffffffe20 0x30c00000000000000000000000000000 0x2ad50000000000000000000000000000 0x242400000000000000000000000000d8 := by
  exact walk_sound 116 _ _ _ _ 0xe0ea848cd0910ae9095426c88e1af9213483d41820545ab4458fb136612a50a90f131281e941a3c63934594124088925403c60940809232084885427c4aa705478c1ac4d1d3cf0a93465d5961c794186e2478c3a84b3c4a85016341458a 0 (by decide +kernel) 125
private theorem h599 : ¬Fits 125 0x1f3fffffffffffffffffffffffffff20 0x30c00000000000000000000000000000 0x2ad50000000000000000000000000000 0x240000000000000000000000000000d8 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h596
  · intro e0 bit; exact h597
  · intro e0 e1 bit; exact h598
private theorem h600 : ¬Fits 125 0x1f7fffffffffffffffffffffffffff20 0x30c00000000000000000000000000000 0x2ad50000000000000000000000000000 0x24000000000000000000000000000048 := by
  apply split (p:=118) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h599
private theorem h601 : ¬Fits 125 0x1f3ffffffffffffffffffffffffffe00 0x31f7c600000000000000000000000000 0x2a8000000000000000000000000000aa 0x24480000000000000000000000000048 := by
  exact walk_sound 115 _ _ _ _ 0x3e40410a11e4520d38989247c4870b3894ca638f099018a112246410bb243c5897090a20403c8a140490b62c5083a40691221a252a01681d971a39b3d4450e1b288dc1816252a51879c102438c3b3af1ba1767878a 0 (by decide +kernel) 125
private theorem h602 : ¬Fits 125 0x1f3ffffffffffffffffffffffffffe00 0x31c60000000000000000000000000000 0x2aaa80000000000000000000000000aa 0x24480000000000000000000000000048 := by
  exact walk_sound 115 _ _ _ _ 0x98e0f44d49904ad8f2414d8d144a9468e16d8d953464c0f5098b2d344070c 0 (by decide +kernel) 125
private theorem h603 : ¬Fits 125 0x1f3ffffffffffffffffffffffffffe00 0x31c60000000000000000000000000000 0x2a8000000000000000000000000000aa 0x246c4800000000000000000000000048 := by
  exact walk_sound 115 _ _ _ _ 0x1d27408dca5262dda4268508d24295182a9d20a289500d46f8b0e1e3171d2a8510b24f51964af898b18b0a9946310a1443851f6e51c3e1c40689 0 (by decide +kernel) 125
private theorem h604 : ¬Fits 125 0x1f3fffffffffffffffffffffffffff00 0x31c60000000000000000000000000000 0x2a8000000000000000000000000000aa 0x24480000000000000000000000000048 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h601
  · intro e0 bit; exact h602
  · intro e0 e1 bit; exact h603
private theorem h605 : ¬Fits 125 0x1f3ffffffffffffffffffffffffffe00 0x30f0c000000000000000000000000000 0x2a8000000000000000000000000000aa 0x256a400000000000000000000000004a := by
  exact walk_sound 115 _ _ _ _ 0x74bd0931e9471c4a446bb405ce1f2e4063b4858d963469e161a311202285816282c52b3c6121e1a513a448292be2c4461c445513926392104a6873e1e34589 0 (by decide +kernel) 125
private theorem h606 : ¬Fits 125 0x1f3ffffffffffffffffffffffffffe00 0x30c00000000000000000000000000000 0x2aaa80000000000000000000000000aa 0x256a400000000000000000000000004a := by
  exact walk_sound 115 _ _ _ _ 0x385268c8c789488e728ca1f785890d70889214234815307903b2c44709707cb1e3e410b728349253a7090a3ee8a8940d493b183c70b 0 (by decide +kernel) 125
private theorem h607 : ¬Fits 125 0x1f3ffffffffffffffffffffffffffe00 0x30c00000000000000000000000000000 0x2a8000000000000000000000000000aa 0x256f6a4000000000000000000000004a := by
  exact walk_sound 115 _ _ _ _ 0x1d1b46a5138445d1a31434f24268de97142d49c2c593904488515586880e24e1c9a203dd232429e23287cf931631ea130894b9225873a5c58a104c50c212235da526850a2223463a4658fbe2e3502014716152638589 0 (by decide +kernel) 125
private theorem h608 : ¬Fits 125 0x1f3fffffffffffffffffffffffffff00 0x30c00000000000000000000000000000 0x2a8000000000000000000000000000aa 0x256a400000000000000000000000004a := by
  apply split (p:=8) (by decide)
  · intro bit; exact h605
  · intro e0 bit; exact h606
  · intro e0 e1 bit; exact h607
private theorem h609 : ¬Fits 125 0x1f3fffffffffffffffffffffffffff20 0x30c00000000000000000000000000000 0x2a8000000000000000000000000000aa 0x24480000000000000000000000000048 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h604
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h608
private theorem h610 : ¬Fits 125 0x1f7fffffffffffffffffffffffffff20 0x30c00000000000000000000000000000 0x2a800000000000000000000000000000 0x24480000000000000000000000000048 := by
  apply split (p:=118) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h609
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h611 : ¬Fits 125 0x1f7fffffffffffffffffffffffffffa0 0x30c00000000000000000000000000000 0x2a800000000000000000000000000000 0x24000000000000000000000000000048 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h595
  · intro e0 bit; exact h600
  · intro e0 e1 bit; exact h610
private theorem h612 : ¬Fits 125 0x1fffffffffffffffffffffffffffffa0 0x30c00000000000000000000000000000 0x2a800000000000000000000000000000 0x24000000000000000000000000000000 := by
  apply split (p:=119) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h611
private theorem h613 : ¬Fits 125 0x1fdfffffffffffffffffffffffffff00 0x31e30000000000000000000000000000 0x2aaa0000000000000000000000000000 0x24000000000000000000000000000120 := by
  exact walk_sound 117 _ _ _ _ 0x10a37add31210b1016469070f18a0e172a54d103a74c0f1a99ca3289101a1a68c1c427898842f09101c292353e4cf2128491a14260a9834f888d16bca9726b4c163474c1e5a4c88b36ecb207c3c89848918231028609 0 (by decide +kernel) 125
private theorem h614 : ¬Fits 125 0x1fdfffffffffffffffffffffffffff00 0x30600000000000000000000000000000 0x2bff5000000000000000000000000000 0x24000000000000000000000000000120 := by
  exact walk_sound 117 _ _ _ _ 0xe4d16428c9923aa49a06e5070b3e808a924ccc0b1291d154881b90123c61f3c4de9c4e7dc3d4484c1a5c788a34c3c9373a5521e263c51d4a4101f223d33e2c2458d76bcc141e8cfa22a41e222295289168059d7a6850d6868ca33c388a24434f3330384993460c2e383503a209dc111c28608 0 (by decide +kernel) 125
private theorem h615 : ¬Fits 125 0x1fdfffffffffffffffffffffffffff20 0x30600000000000000000000000000000 0x2aaa0000000000000000000000000000 0x24000000000000000000000000000120 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h613
  · intro e0 bit; exact h614
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h616 : ¬Fits 125 0x1fffffffffffffffffffffffffffff20 0x30600000000000000000000000000000 0x2aaa0000000000000000000000000000 0x24000000000000000000000000000000 := by
  apply split (p:=117) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h615
private theorem h617 : ¬Fits 125 0x1fffffffffffffffffffffffffffff20 0x30000000000000000000000000000000 0x2aff5400000000000000000000000000 0x24000000000000000000000000000000 := by
  exact walk_sound 119 _ _ _ _ 0x171e269100b2484e15389068a36d8c8b20856124480a094698821625868a446971d229551c3e8878b1c98f2c2e718b52e68d1742a11286274f20669551554b13937450b182ee49b954819a02e7ce132c34abb2a949265240dac304498972a0a2948409a41a75291427db9620255173888f111e6ce9834d8a8e0a81b1848b898e202050c 0 (by decide +kernel) 125
private theorem h618 : ¬Fits 125 0x1ff7fffffffffffffffffffffffffd20 0x30000000000000000000000000000600 0x2abf5500000000000000000000000000 0x24480000000000000000000000000000 := by
  exact walk_sound 117 _ _ _ _ 0x153d4c8879240a8821745458e6468c227a4879d3254a3b264063438612a6203531e4e60a8e4e41d355268e1e74d8e951021da52231b1b2c78c9416f12923c8088b1035ea224e8e91486cb0b1aa0a1a4a450114a68b0b101478a 0 (by decide +kernel) 125
private theorem h619 : ¬Fits 125 0x1ff7fffffffffffffffffffffffffd20 0x30000000000000000000000000000600 0x2aaa0000000000000000000000000000 0x245a2400000000000000000000000000 := by
  exact walk_sound 117 _ _ _ _ 0x16a238751a27a889bb729080e10c13953084b1114acf983698d0d4490b1f705850f18a919750985123894a26745050e6674d1f6e5c7253c4533b243c60b 0 (by decide +kernel) 125
private theorem h620 : ¬Fits 125 0x1ff7ffffffffffffffffffffffffff20 0x30000000000000000000000000000600 0x2aaa0000000000000000000000000000 0x24480000000000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h618
  · intro e0 e1 bit; exact h619
private theorem h621 : ¬Fits 125 0x1fffffffffffffffffffffffffffff20 0x30000000000000000000000000000000 0x2aaa0000000000000000000000000000 0x24480000000000000000000000000000 := by
  apply split (p:=115) (by decide)
  · intro bit; exact h620
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h622 : ¬Fits 125 0x1fffffffffffffffffffffffffffffa0 0x30000000000000000000000000000000 0x2aaa0000000000000000000000000000 0x24000000000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h616
  · intro e0 bit; exact h617
  · intro e0 e1 bit; exact h621
private theorem h623 : ¬Fits 125 0x1f6ffffffffffffffffffffffffffe80 0x30000000000000000000000000000360 0x2bffd400000000000000000000000000 0x24900000000000000000000000000000 := by
  exact walk_sound 116 _ _ _ _ 0x89ea12489219209481c4e55494546480d14793154e3d499203519f209181222385a524653154e69699204d3ae4439ba13a7903976dcd1418e120c4235122181c7b7305940e508d08d3ed8a071e2c889 0 (by decide +kernel) 125
private theorem h624 : ¬Fits 125 0x1f6ffffffffffffffffffffffffffe80 0x30000000000000000000000000000360 0x2bd40000000000000000000000000000 0x24b49000000000000000000000000000 := by
  exact walk_sound 116 _ _ _ _ 0xe7098c182e78eb94255122483898b40e9293468cb91409492240f8a111824d92788918b28810122698b2d2e3048f3e80a1f6a5c79e66614bc224068a 0 (by decide +kernel) 125
private theorem h625 : ¬Fits 125 0x1f6fffffffffffffffffffffffffff80 0x30000000000000000000000000000360 0x2bd40000000000000000000000000000 0x24900000000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h623
  · intro e0 e1 bit; exact h624
private theorem h626 : ¬Fits 125 0x1f7fffffffffffffffffffffffffff80 0x30000000000000000000000000000060 0x2bd40000000000000000000000000000 0x24900000000000000000000000000000 := by
  apply split (p:=116) (by decide)
  · intro bit; exact h625
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h627 : ¬Fits 125 0x1f4ffffffffffffffffffffffffffe00 0x30706000000000000000000000000060 0x2a8000000000000000000000000003fc 0x25b48000000000000000000000000000 := by
  exact walk_sound 114 _ _ _ _ 0xe18963031313328c90d5878b192e6061f3e5468a7878aa3444471c7a5503c2a3480b5680b23444c6a2448c98c6464b251a95e171e29b26266cf162ebce8d4a35e1118f90963474b9c56606aa32a4d176a59e8e1828589 0 (by decide +kernel) 125
private theorem h628 : ¬Fits 125 0x1f4ffffffffffffffffffffffffffe00 0x30300000000000000000000000000060 0x2a8000000000000000000000000003fc 0x25ffe900000000000000000000000000 := by
  exact walk_sound 114 _ _ _ _ 0x74d8ca54c81ba12ac0e9a54a050d5a50aa426809a4345050b7480b2142286a4422d0382430710769481a1ab8b144a2c7312c4d18d463939d1a2c7ba465d23e243d0242085d932238609 0 (by decide +kernel) 125
private theorem h629 : ¬Fits 125 0x1f4ffffffffffffffffffffffffffe80 0x30300000000000000000000000000060 0x2a8000000000000000000000000003fc 0x25b48000000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h627
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h628
private theorem h630 : ¬Fits 125 0x1f6ffffffffffffffffffffffffffe80 0x30300000000000000000000000000060 0x2a8000000000000000000000000002a8 0x25b48000000000000000000000000000 := by
  apply split (p:=117) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h629
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h631 : ¬Fits 125 0x1f7ffffffffffffffffffffffffffe80 0x30300000000000000000000000000060 0x2a800000000000000000000000000000 0x25b48000000000000000000000000000 := by
  apply split (p:=116) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h630
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h632 : ¬Fits 125 0x1f7ffffffffffffffffffffffffffe80 0x30000000000000000000000000000060 0x2aaa8000000000000000000000000000 0x25b48000000000000000000000000000 := by
  exact walk_sound 117 _ _ _ _ 0x110c7cc0c971cace98446881216a1ea42491d972034f394658ea03840f9f2690fbc284470942f50143c78e907488d2244f4a1118f0f1a3c687964e6888c4a4929b2a7959838a9e0b1c34507 0 (by decide +kernel) 125
private theorem h633 : ¬Fits 125 0x1f7ffffffffffffffffffffffffffe80 0x30000000000000000000000000000060 0x2a800000000000000000000000000000 0x25b5b480000000000000000000000000 := by
  exact walk_sound 117 _ _ _ _ 0x94fb02864f2c3e7503e3e6593030a5d922a694be6e88b924c8ca2d305482a2e612134889c952431cba385472b445539216e95964c6d516204c63a4a50e222049ea22481a16222d30e349892324a8c91168d11142f4a12141c48d 0 (by decide +kernel) 125
private theorem h634 : ¬Fits 125 0x1f7fffffffffffffffffffffffffff80 0x30000000000000000000000000000060 0x2a800000000000000000000000000000 0x25b48000000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h631
  · intro e0 bit; exact h632
  · intro e0 e1 bit; exact h633
private theorem h635 : ¬Fits 125 0x1f7fffffffffffffffffffffffffffa0 0x30000000000000000000000000000060 0x2a800000000000000000000000000000 0x24900000000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h626
  · intro e0 e1 bit; exact h634
private theorem h636 : ¬Fits 125 0x1fffffffffffffffffffffffffffffa0 0x30000000000000000000000000000000 0x2a800000000000000000000000000000 0x24900000000000000000000000000000 := by
  apply split (p:=119) (by decide)
  · intro bit; exact h635
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h637 : ¬Fits 125 0x1fffffffffffffffffffffffffffffe0 0x30000000000000000000000000000000 0x2a800000000000000000000000000000 0x24000000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h612
  · intro e0 bit; exact h622
  · intro e0 e1 bit; exact h636
private theorem h638 : ¬Fits 125 0x1fbfffffffffffffffffffffffffff00 0x31e78c00000000000000000000000000 0x280000000000000000000000000000a0 0x26400000000000000000000000000000 := by
  exact walk_sound 117 _ _ _ _ 0x7c8c9a7489c511409c9a13ef0a8e2098b1a4e4942732dcb0f1878f9548f09101a25d9e20bcc17348cb091c7d2914af088e1ee9293468870c4078721724090f1439f2122e93114e9860a487c727724c7904a8d2924af0a0e44f0a1d725c62642e518d1424431626cd3330517a02a7d310489cabc2444bba3699b147c64b0b 0 (by decide +kernel) 125
private theorem h639 : ¬Fits 125 0x1f1ffffffffffffffffffffffffffe00 0x31f3e300000000000000000000000000 0x28a000000000000000000000000000a2 0x2640000000000000000000000000017e := by
  exact walk_sound 114 _ _ _ _ 0xe0e1548984924838e232480725344c60a5a5cb261c9cfb32e284a04431e121e2dd8b4a450be304949134889a4724490c747cc2178508a2442cfb91c4452e265d18a468080b3ef083c223cea128a5e13766860d 0 (by decide +kernel) 125
private theorem h640 : ¬Fits 125 0x1f1ffffffffffffffffffffffffffe00 0x31e30000000000000000000000000000 0x28a8a0000000000000000000000000a2 0x2640000000000000000000000000017e := by
  exact walk_sound 114 _ _ _ _ 0xcd911303d80c6c94922483d28e3c4d539409139c2e492901ae12933c78b0d14e5ea41c55299645868f44886a5785090a18ed0134a845926e84b9b626090c6054c264a411be2429191525c7954e65c8c202c689 0 (by decide +kernel) 125
private theorem h641 : ¬Fits 125 0x1f1fffffffffffffffffffffffffff00 0x31e30000000000000000000000000000 0x28a000000000000000000000000000a2 0x2640000000000000000000000000017e := by
  apply split (p:=8) (by decide)
  · intro bit; exact h639
  · intro e0 bit; exact h640
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h642 : ¬Fits 125 0x1f9fffffffffffffffffffffffffff00 0x31e30000000000000000000000000000 0x28a000000000000000000000000000a2 0x26400000000000000000000000000132 := by
  apply split (p:=119) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h641
private theorem h643 : ¬Fits 125 0x1fbfffffffffffffffffffffffffff00 0x31e30000000000000000000000000000 0x28a000000000000000000000000000a2 0x26400000000000000000000000000000 := by
  apply split (p:=117) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h642
private theorem h644 : ¬Fits 125 0x1fbfffffffffffffffffffffffffff00 0x31e30000000000000000000000000000 0x280000000000000000000000000000a0 0x26d90000000000000000000000000000 := by
  exact walk_sound 117 _ _ _ _ 0x586cf2044c87994c414192ca080c3c78d2c787d10928d4f172e74c8c102959c2ea081c2c6cc9838205234c3d0b22c4060d549cb1c3464a9f3a5d2b42a3c730226cd31303d3a27c5462040592bb203901d2055d934af0a2666f1e89102868b 0 (by decide +kernel) 125
private theorem h645 : ¬Fits 125 0x1fbfffffffffffffffffffffffffff40 0x31e30000000000000000000000000000 0x280000000000000000000000000000a0 0x26400000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h638
  · intro e0 bit; exact h643
  · intro e0 e1 bit; exact h644
private theorem h646 : ¬Fits 125 0x1f9ffffffffffffffffffffffffffe40 0x30706000000000000000000000000000 0x280000000000000000000000000001e0 0x27720000000000000000000000000000 := by
  exact walk_sound 116 _ _ _ _ 0x3b5860a0f5e709a71838fa41c5171a2a416943681010249119334ccc0c128520934b8e8a42e89101635dab2c8cbad2c449ac285d1162460cab764c78b3c9499f3a5c5a650ecb0d6e7c9a67a409254c3d2b428485173860faf284121664898231430486 0 (by decide +kernel) 125
private theorem h647 : ¬Fits 125 0x1f9ffffffffffffffffffffffffffe40 0x30600000000000000000000000000000 0x280000000000000000000000000001e0 0x27777200000000000000000000000000 := by
  exact walk_sound 116 _ _ _ _ 0x3c7884fbb3a70f35786d0211641e1f3098f921439d1e2ea53241641d9e2884c10168503928385095690ba84248a22482cfaf304868f78cd3111aa4e174e4061c48654144c648121cb5f242c94a28364c7ba3e5cea2302929c269dd921c24586 0 (by decide +kernel) 125
private theorem h648 : ¬Fits 125 0x1f9fffffffffffffffffffffffffff40 0x30600000000000000000000000000000 0x280000000000000000000000000001e0 0x27720000000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h646
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h647
private theorem h649 : ¬Fits 125 0x1fbfffffffffffffffffffffffffff40 0x30600000000000000000000000000000 0x280000000000000000000000000000a0 0x27720000000000000000000000000000 := by
  apply split (p:=117) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h648
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h650 : ¬Fits 125 0x1fbfffffffffffffffffffffffffff60 0x30600000000000000000000000000000 0x280000000000000000000000000000a0 0x26400000000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h645
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h649
private theorem h651 : ¬Fits 125 0x1fffffffffffffffffffffffffffff60 0x30600000000000000000000000000000 0x28000000000000000000000000000000 0x26400000000000000000000000000000 := by
  apply split (p:=118) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h650
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h652 : ¬Fits 125 0x1fbffffffffffffffffffffffffffe20 0x303000000000000000000000000000c0 0x28f14000000000000000000000000000 0x26400000000000000000000000000000 := by
  exact walk_sound 117 _ _ _ _ 0xb8b1a448078c52f4a9470ed13b4064d1c7a84924448880b388091d665c88c1ce55933035897288c68f427d0944088792567050c1c9c81a46350222c3cea52689d942238589466989476acb181ce519516a0d984a40c9f2c65a941c2c6ba464dd9b2e71c941c310a42c95d141c2c4bb3c612a11c411a32a89d1720311222894ca930444a47848aa632dc68f182c505 0 (by decide +kernel) 125
private theorem h653 : ¬Fits 125 0x1fbffffffffffffffffffffffffffe20 0x300000000000000000000000000000c0 0x28f9f140000000000000000000000000 0x26400000000000000000000000000000 := by
  exact walk_sound 117 _ _ _ _ 0x40d93914490b144c986a264509106a6c996526cd2a48b19163479ba3228908a76953250a248146c84b1b3e247b94258539385d413428d0914a8c885122dd1f283d2232025591308c82332b8b1012151212491f14202860e 0 (by decide +kernel) 125
private theorem h654 : ¬Fits 125 0x1fbffffffffffffffffffffffffffe20 0x300000000000000000000000000000c0 0x28f14000000000000000000000000000 0x26664000000000000000000000000000 := by
  exact walk_sound 117 _ _ _ _ 0x2970bcd991aa8c9a4a44624226d414488dd94203d81f3485b9a2a94f2a2c4d1302a715bc163078e 0 (by decide +kernel) 125
private theorem h655 : ¬Fits 125 0x1fbfffffffffffffffffffffffffff20 0x300000000000000000000000000000c0 0x28f14000000000000000000000000000 0x26400000000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h652
  · intro e0 bit; exact h653
  · intro e0 e1 bit; exact h654
private theorem h656 : ¬Fits 125 0x1fbfffffffffffffffffffffffffff20 0x300000000000000000000000000000c0 0x28500000000000000000000000000000 0x26d90000000000000000000000000000 := by
  exact walk_sound 118 _ _ _ _ 0x14dd31f3a79031346549046f0b9224f9c9c282cfa316911051a3de222679a1928288b04648e2124450a12a85d141c3da9f28a128c1e8d00c34bca9420284b54244f9f2c40e222898d92223939b34a481d4058d9c2a305a7442cdb02a4470a46f13134a84a0e44709a95c5890f6e70b955e7072242e8a0b4885d1544b5e9c46dd2161a9500f1828488 0 (by decide +kernel) 125
private theorem h657 : ¬Fits 125 0x1fbfffffffffffffffffffffffffff60 0x300000000000000000000000000000c0 0x28500000000000000000000000000000 0x26400000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h655
  · intro e0 e1 bit; exact h656
private theorem h658 : ¬Fits 125 0x1fffffffffffffffffffffffffffff60 0x30000000000000000000000000000000 0x28500000000000000000000000000000 0x26400000000000000000000000000000 := by
  apply split (p:=118) (by decide)
  · intro bit; exact h657
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h659 : ¬Fits 125 0x1ffffffffffffffffffffffffffffb60 0x300c0000000000000000000000000000 0x28000000000000000000000000000000 0x264c8000000000000000000000000000 := by
  exact walk_sound 119 _ _ _ _ 0x1e3a6c78f9d3a64d1c4ce9314348cc1f425c8111295d292898a2934449af34713923e68c9d6450811122df3c28989ba4e591a2263882c286d1221c4129826f0892166d40f5680a115865d17209938f3eb4c113e7c7937445338246979752f0705182c488 0 (by decide +kernel) 125
private theorem h660 : ¬Fits 125 0x1ffffffffffffffffffffffffffffb60 0x30000000000000000000000000000000 0x280a0000000000000000000000000000 0x264c8000000000000000000000000000 := by
  exact walk_sound 119 _ _ _ _ 0x106ee511b30e1297507880e3299d2f2e950951a318232eb0f142ce52194688a0d5098f312c3c70c16a5f292ab932a6858a94525cea42494b2d30404294038f1d783898c4a947a266508233ee87a666918a246f9e0d408078e188120f489d00f20910113ae890e1a18589 0 (by decide +kernel) 125
private theorem h661 : ¬Fits 125 0x1ffffffffffffffffffffffffffffb60 0x30000000000000000000000000000000 0x28000000000000000000000000000000 0x264d9320000000000000000000000000 := by
  exact walk_sound 119 _ _ _ _ 0x93b345da357cf0f057879f203c805955e9d31c4678e9f54f4b2956555a950a94963ed0f8b2a4c6363c9d293525899544915162ad121b40797ae2a4c914 0 (by decide +kernel) 125
private theorem h662 : ¬Fits 125 0x1fffffffffffffffffffffffffffff60 0x30000000000000000000000000000000 0x28000000000000000000000000000000 0x264c8000000000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h659
  · intro e0 bit; exact h660
  · intro e0 e1 bit; exact h661
private theorem h663 : ¬Fits 125 0x1fffffffffffffffffffffffffffffe0 0x30000000000000000000000000000000 0x28000000000000000000000000000000 0x26400000000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h651
  · intro e0 bit; exact h658
  · intro e0 e1 bit; exact h662
private theorem h664 : ¬Fits 125 0x1ffffffffffffffffffffffffffffff0 0x30000000000000000000000000000000 0x28000000000000000000000000000000 0x24000000000000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h591
  · intro e0 bit; exact h637
  · intro e0 e1 bit; exact h663
private theorem h665 : ¬Fits 125 0x1ffffffffffffffffffffffffffffff8 0x30000000000000000000000000000000 0x28000000000000000000000000000000 0x20000000000000000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h443
  · intro e0 bit; exact h537
  · intro e0 e1 bit; exact h664
private theorem h666 : ¬Fits 125 0x1ffffffffffffffffffffffffffffffc 0x30000000000000000000000000000000 0x20000000000000000000000000000000 0x20000000000000000000000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h276
  · intro e0 bit; exact h665
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h667 : ¬Fits 125 0x1ffffffffffffffffffffffffffffffe 0x20000000000000000000000000000000 0x20000000000000000000000000000000 0x20000000000000000000000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h666
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬TargetSums.Avoidable 125 3 := initial h667
end KG125At125

namespace KB125
theorem forced_125 : ¬TargetSums.Avoidable 125 3 := KG125At125.result
end KB125


theorem TargetSums.composite_125 : TargetSums.composite_125.Statement := KB125.forced_125
