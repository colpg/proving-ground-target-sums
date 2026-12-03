import TargetSums.Statements

namespace KS81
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
end KS81

namespace KS81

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

end KS81

namespace KS81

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
end KS81

namespace KG81At81
open KS81
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 81 0x1ffffffffffffffffefb0 0x3fffffe00000000000000 0x200000000000000000000 0x200000000000000000000 := by
  exact walk_sound 76 _ _ _ _ 0x8a7269839a1c54d240e5108b3c40415488940b1a6d193409ca282c34f2536947120e6ca964874e0924509a616285133c811081e6c3871a4858a40113942c6ca924e8cb9c10388123c70b883a10d9b341cd0b2a684045095098 0 (by decide +kernel) 81
private theorem h1 : ¬Fits 81 0x1ffdfffffffffffffe7b0 0x3fffffc00000000000000 0x200200000000000000000 0x200000000000000001000 := by
  exact walk_sound 74 _ _ _ _ 0xd8f309889538409103c4c4933865190266c8152c5041e3e989074044da64a4cd174858d922070a2622749a8121c7921e6d22642104a73278a8a 0 (by decide +kernel) 81
private theorem h2 : ¬Fits 81 0x1ffdfffffffffffffe7b0 0x3ffe00000000000000000 0x200600400000000000000 0x200000000000000001000 := by
  exact walk_sound 74 _ _ _ _ 0x15363c9961c4ca9e203c6993020a98488c7980a9068832689211c64d164290517 0 (by decide +kernel) 81
private theorem h3 : ¬Fits 81 0x1ffdfffffffffffffe7b0 0x3ffe00000000000000000 0x200200000000000000000 0x200400000000000001002 := by
  exact walk_sound 74 _ _ _ _ 0x7a44258a92245c79624386943ca139038a0a891c5079548409240840d1b42a128d30350982e5921126a07054254b201e14892404c2074e50a922288a09468888e284c384484840a 0 (by decide +kernel) 81
private theorem h4 : ¬Fits 81 0x1ffdfffffffffffffefb0 0x3ffe00000000000000000 0x200200000000000000000 0x200000000000000001000 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h1
  · intro e0 bit; exact h2
  · intro e0 e1 bit; exact h3
private theorem h5 : ¬Fits 81 0x1ffffffffffffffffefb0 0x3ffe00000000000000000 0x200200000000000000000 0x200000000000000000000 := by
  apply split (p:=69) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h4
private theorem h6 : ¬Fits 81 0x1ffffffffffffffffffb0 0x3ffe00000000000000000 0x200000000000000000000 0x200000000000000000000 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h5
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h7 : ¬Fits 81 0x1f7ffffffffffffffff80 0x3fffc0000000000000000 0x208000000000000000000 0x200000000000000000040 := by
  exact walk_sound 74 _ _ _ _ 0x21307cc28163cf11362909d1844a8f2a8c50b1a4cb0d267c88b0e6498f4085411382c6933028b984c3c7132e28ba7201d3972e1cba72628a984e6c68822390a43054a221a5cc253c20b903850ba51c3cea8461c70f489c8181e7059d345cf9c223088a2e3ca9e2e9c50f423928e22a0c133888da1503459c443cf24509c909 0 (by decide +kernel) 81
private theorem h8 : ¬Fits 81 0x1f7ffffffffffffffff80 0x3ffc00000000000000000 0x228800000000000000000 0x200000000000000000040 := by
  exact walk_sound 74 _ _ _ _ 0x2834392992220b17185528d107490920848922e514091c1ca12125d3891040aa3101cc963ca121d3238d923e94e941c7c72228405a824389a81c24aa71c20b121a552904c4439e2654d9c2a3c4992640ca62464e9a425858a 0 (by decide +kernel) 81
private theorem h9 : ¬Fits 81 0x1d7ffffffffffffffff00 0x3ffff8000000000000000 0x208000000000000000010 0x220000000000000000044 := by
  exact walk_sound 72 _ _ _ _ 0x2675093384898f3040a082650b094655290146c6a34264d12267079620287952c68c943248708223c81f2c74c96346cc0c 0 (by decide +kernel) 81
private theorem h10 : ¬Fits 81 0x1d7ffffffffffffffff00 0x3ffc00000000000000000 0x20c100000000000000010 0x220000000000000000044 := by
  exact walk_sound 72 _ _ _ _ 0x3e6462826385a22c3cd201e2c5222a44a181828c8e185908c142c4282830d241a28a99186900f1420c0f1a98b1028704103e4860b2650d101e485963e50689 0 (by decide +kernel) 81
private theorem h11 : ¬Fits 81 0x1d7ffffffffffffffff00 0x3ffc00000000000000000 0x208000000000000000010 0x224400000000000000044 := by
  exact walk_sound 72 _ _ _ _ 0x4c34a171084c104c54692243440d225c41f2c3050e3034ba320304952e24ba51e214161e60496329848c3264789465050b 0 (by decide +kernel) 81
private theorem h12 : ¬Fits 81 0x1d7ffffffffffffffff80 0x3ffc00000000000000000 0x208000000000000000010 0x220000000000000000044 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h9
  · intro e0 bit; exact h10
  · intro e0 e1 bit; exact h11
private theorem h13 : ¬Fits 81 0x1f7ffffffffffffffff80 0x3ffc00000000000000000 0x208000000000000000000 0x220000000000000000044 := by
  apply split (p:=77) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h12
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h14 : ¬Fits 81 0x1f7ffffffffffffffff90 0x3ffc00000000000000000 0x208000000000000000000 0x200000000000000000040 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h7
  · intro e0 bit; exact h8
  · intro e0 e1 bit; exact h13
private theorem h15 : ¬Fits 81 0x1e7fffffffffffffff790 0x3f87f0000000000000000 0x218400000000000000000 0x200000000000000000060 := by
  exact walk_sound 73 _ _ _ _ 0x1e243ca902e50515443840930589a02028ba51821398264c7093c5901a1a1d311205cc8c0e687112a684882a4451942283924044ca714207a626308a31c34a13126500d181cd0c286898c0e649a61c24c9d221cba52420f142a6cd951e5cea71c24c9b4e50504 0 (by decide +kernel) 81
private theorem h16 : ¬Fits 81 0x1e7fffffffffffffff790 0x3f8000000000000000000 0x218430800000000000000 0x200000000000000000060 := by
  exact walk_sound 73 _ _ _ _ 0x1a2838c0c303130e1a809112c84d95465120d08452932294b10 0 (by decide +kernel) 81
private theorem h17 : ¬Fits 81 0x1e7fffffffffffffff790 0x3f8000000000000000000 0x218400000000000000000 0x200400000000000000060 := by
  exact walk_sound 73 _ _ _ _ 0xca44e5070a324091818254161a64496249088c14212971e68514309090f106531034946a41028487 0 (by decide +kernel) 81
private theorem h18 : ¬Fits 81 0x1e7ffffffffffffffff90 0x3f8000000000000000000 0x218400000000000000000 0x200000000000000000060 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h15
  · intro e0 bit; exact h16
  · intro e0 e1 bit; exact h17
private theorem h19 : ¬Fits 81 0x1f7ffffffffffffffff90 0x3f8000000000000000000 0x218400000000000000000 0x200000000000000000040 := by
  apply split (p:=76) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h18
private theorem h20 : ¬Fits 81 0x1e7ffffffffffffffff80 0x3ff800000000000000000 0x208000000000000000020 0x210000000000000000042 := by
  exact walk_sound 73 _ _ _ _ 0xd1d1e70ba53030d141620c92462c40726685961e3440e4a3cb0e44446123e386884058b8e366869c40386080e84d8b2e489990e50b0b4e58fa80e3c48c4c5c716227890f1054a8f285c6163e3859820307084e6c71740405880e5488b188098e3088f94282c79d3834a952c30d954640589164c90c36894081a687a03a50a281e24d97307070a 0 (by decide +kernel) 81
private theorem h21 : ¬Fits 81 0x1e7ffffffffffffffff80 0x3f8000000000000000000 0x228800000000000000022 0x210000000000000000042 := by
  exact walk_sound 73 _ _ _ _ 0x2330852a6485c5874a6c6992a2c3884e3c9173a304174c4cb251820709169490c3289192103491426486a44881217163cc8c2864599287c78b12393932054a171c213973020b2320303a33238aa6183cb2820594104a4458a 0 (by decide +kernel) 81
private theorem h22 : ¬Fits 81 0x1e7ffffffffffffffff80 0x3f8000000000000000000 0x208000000000000000020 0x231000000000000000046 := by
  exact walk_sound 73 _ _ _ _ 0x469d4242e3d1150e6450b485c71624208a3101c6a82640d141420c9a1659112101c6253234a171a2cb9614493a2143840b2864617503c5154e490a84e88a91182039a303cd1516349950e38d131a20fa42039399169cb9344386083c58697165920b181c8a82678b1340306a05040509 0 (by decide +kernel) 81
private theorem h23 : ¬Fits 81 0x1e7ffffffffffffffff90 0x3f8000000000000000000 0x208000000000000000020 0x210000000000000000042 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h20
  · intro e0 bit; exact h21
  · intro e0 e1 bit; exact h22
private theorem h24 : ¬Fits 81 0x1f7ffffffffffffffff90 0x3f8000000000000000000 0x208000000000000000000 0x210000000000000000042 := by
  apply split (p:=76) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h23
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h25 : ¬Fits 81 0x1f7ffffffffffffffffb0 0x3f8000000000000000000 0x208000000000000000000 0x200000000000000000040 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h14
  · intro e0 bit; exact h19
  · intro e0 e1 bit; exact h24
private theorem h26 : ¬Fits 81 0x1ffffffffffffffffffb0 0x3f8000000000000000000 0x208000000000000000000 0x200000000000000000000 := by
  apply split (p:=75) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h25
private theorem h27 : ¬Fits 81 0x1fffffffffffffffffff0 0x3f8000000000000000000 0x200000000000000000000 0x200000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h6
  · intro e0 bit; exact h26
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h28 : ¬Fits 81 0x1bfffffffffffffffff60 0x3fff80000000000000000 0x240000000000000000000 0x200000000000000000008 := by
  exact walk_sound 75 _ _ _ _ 0x144e606923048a8d146d193307c9900a50a971864aa822189961e4120d144910d249c89e3c8428c3270ba04c3131412211893248f21344c8140ca139948648922aa0609247100a366c81a367940d1c38d212a38c261aa1115321882622552933c287904888d233e2872032907903e304251088b0b 0 (by decide +kernel) 81
private theorem h29 : ¬Fits 81 0x1bbffffffffffffffff20 0x3fff00000000000000000 0x244800000000000000000 0x200000000000000000088 := by
  exact walk_sound 73 _ _ _ _ 0x44588a0282d0112020d911e94a0d2a38a852e3d3120a2c9a61c6d2220a24916345878f3058a9c446460a 0 (by decide +kernel) 81
private theorem h30 : ¬Fits 81 0x1bbffffffffffffffff20 0x3fc000000000000000000 0x24d920000000000000000 0x200000000000000000088 := by
  exact walk_sound 73 _ _ _ _ 0x13141e513101658916165d20b14205912c38da11c34b1a189891714444052c5441520544052a8c597482c28a265d219304d3132430a242e34b9b4834809 0 (by decide +kernel) 81
private theorem h31 : ¬Fits 81 0x1bbffffffffffffffff20 0x3fc000000000000000000 0x244800000000000000000 0x20800000000000000008a := by
  exact walk_sound 73 _ _ _ _ 0x119726493151e90c9114886913028a22203119a228080c1294a90288c90d2e3d1131a5d10d482c48a1e9cd11403c48b50649201e24913406458a1088b092a9890a2a5850a4e3540b1c50b0e308c78d40888a32a485904650898283848a506479926345132a2cc281e30488466061124444124a98a161030a111044c141c2ca111a6068b125c7a816210141c3cf901a68c232e30505 0 (by decide +kernel) 81
private theorem h32 : ¬Fits 81 0x1bbffffffffffffffff60 0x3fc000000000000000000 0x244800000000000000000 0x200000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h29
  · intro e0 bit; exact h30
  · intro e0 e1 bit; exact h31
private theorem h33 : ¬Fits 81 0x1bfffffffffffffffff60 0x3fc000000000000000000 0x244800000000000000000 0x200000000000000000008 := by
  apply split (p:=74) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h32
private theorem h34 : ¬Fits 81 0x1bbffffffffffffffff20 0x3fff00000000000000000 0x240000000000000000090 0x204000000000000000008 := by
  exact walk_sound 73 _ _ _ _ 0xa0a464c8171a6479b2434626264c81f284451d2c304963470a96122ca14145901012344943038b144c286152a2c9951c24b9644686881a48989369880c3484c121e20a0d2a44c8a2e906944a4072134551924658585 0 (by decide +kernel) 81
private theorem h35 : ¬Fits 81 0x1bbffffffffffffffff20 0x3fc000000000000000000 0x249000000000000000092 0x204000000000000000008 := by
  exact walk_sound 73 _ _ _ _ 0x1293322ca1a143d2941a587231e305084a6c6991e585082244694483050b4a6c799249878814646a724a080c12794222c38b0b5028b951a5d30d14745281c2c4963030ca31c349a324891a84a5c594342869d2c38aa818404a03638b94143cb99144940b1c2440f1a4052242a0a18102ca97145c9281620608287471742a050d3054b8a2e60a8b106cca42e30485 0 (by decide +kernel) 81
private theorem h36 : ¬Fits 81 0x1bbffffffffffffffff20 0x3fc000000000000000000 0x240000000000000000090 0x20c100000000000000008 := by
  exact walk_sound 73 _ _ _ _ 0xca41e748931c5c8084e5c599444471b2044c1e22386a528606172e5480b34408981c5130e44a060b105d2a73440c1c2aa0595444468a 0 (by decide +kernel) 81
private theorem h37 : ¬Fits 81 0x1bbffffffffffffffff60 0x3fc000000000000000000 0x240000000000000000090 0x204000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h34
  · intro e0 bit; exact h35
  · intro e0 e1 bit; exact h36
private theorem h38 : ¬Fits 81 0x1bfffffffffffffffff60 0x3fc000000000000000000 0x240000000000000000000 0x204000000000000000008 := by
  apply split (p:=74) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h37
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h39 : ¬Fits 81 0x1bfffffffffffffffffe0 0x3fc000000000000000000 0x240000000000000000000 0x200000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h28
  · intro e0 bit; exact h33
  · intro e0 e1 bit; exact h38
private theorem h40 : ¬Fits 81 0x1bbffffffffffffffff40 0x3dfbc0000000000000000 0x264000000000000000000 0x200000000000000000088 := by
  exact walk_sound 73 _ _ _ _ 0x121b18508901450a0c2a8c60b1098b8f22686162e20a2720286982e28b911620e163258697308cf0f124d3141e40b972c34517504471b226528a1a245952838aa32220914224c924342049b1e7ca0f3e4c80e2284a1b405c606 0 (by decide +kernel) 81
private theorem h41 : ¬Fits 81 0x1bbffffffffffffffff40 0x3c7800000000000000000 0x277200000000000000000 0x200000000000000000088 := by
  exact walk_sound 73 _ _ _ _ 0x141a4c38da522a090f3c4481130549084c5c5993050414463cc1f4020609 0 (by decide +kernel) 81
private theorem h42 : ¬Fits 81 0x1bbffffffffffffffff40 0x3c7800000000000000000 0x264000000000000000000 0x21000000000000000008c := by
  exact walk_sound 73 _ _ _ _ 0x90b20485469628304952e3c5a62e34c0c3e4c7095094d8b2ea068c1099417165ca0e1248b0d2e9460b1018f932058c0d105c7222234598389888c2a80f952e2c7134c647144440a1c2220609485c713202460f1c30924122c3212038c181618d92363c5881c5061a4e4c68a 0 (by decide +kernel) 81
private theorem h43 : ¬Fits 81 0x1bbffffffffffffffff60 0x3c7800000000000000000 0x264000000000000000000 0x200000000000000000088 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h40
  · intro e0 bit; exact h41
  · intro e0 e1 bit; exact h42
private theorem h44 : ¬Fits 81 0x1bfffffffffffffffff60 0x3c7800000000000000000 0x264000000000000000000 0x200000000000000000008 := by
  apply split (p:=74) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h43
private theorem h45 : ¬Fits 81 0x1bfffffffffffffffff60 0x3c0000000000000000000 0x264c80000000000000000 0x200000000000000000008 := by
  exact walk_sound 75 _ _ _ _ 0xa0d0e20448921088d922090908125888f3698988369c9133c19026502048a3e68419366089426593121e31110509d1864a2530c1a64b153844d914e904884250d8d46553953028e0d40284a81014d2734404144428c281a3070b 0 (by decide +kernel) 81
private theorem h46 : ¬Fits 81 0x1bfffffffffffffffff60 0x3c0000000000000000000 0x264000000000000000000 0x204000000000000000008 := by
  exact walk_sound 75 _ _ _ _ 0x8cd1e4a593944c50510225048f3c388981a50426202541a1c508901250c0f32a0509102ce243e487901448b8f3a2cc15165878b106908d4ca048a2e9c68c0c9cb0b30546a0283cb91202861e2a48c90182c41b2a50a271e28c8a5030592302942444905972c805102e90728142060938507181a64a26203c421349930f245939a1a6940d1c2c305 0 (by decide +kernel) 81
private theorem h47 : ¬Fits 81 0x1bfffffffffffffffffe0 0x3c0000000000000000000 0x264000000000000000000 0x200000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h44
  · intro e0 bit; exact h45
  · intro e0 e1 bit; exact h46
private theorem h48 : ¬Fits 81 0x1bffffffffffffffffec0 0x3dfde0000000000000000 0x240000000000000000000 0x220000000000000000008 := by
  exact walk_sound 74 _ _ _ _ 0x38548152a1c6112a48e231c1c5a75064599207c7891878a1126a078c3e6930d1218917485942828a0a8a 0 (by decide +kernel) 81
private theorem h49 : ¬Fits 81 0x1bffffffffffffffffec0 0x3de000000000000000000 0x242400000000000000000 0x220000000000000000008 := by
  exact walk_sound 74 _ _ _ _ 0x5080a0d168869246586092a607184e9460b1490b102c4d1901230a0b42487154e3128b122832122353921618b161630c10463c5974634d861264aa81e2c72548a1094166448d50607192430492283489a243830a48407892c50615463448b2a5469346304922488c8b149cb8f246c6092860613364468a2a50492503c5121c2889c2a2c307 0 (by decide +kernel) 81
private theorem h50 : ¬Fits 81 0x1bffffffffffffffffec0 0x3de000000000000000000 0x240000000000000000000 0x222200000000000000008 := by
  exact walk_sound 74 _ _ _ _ 0x50789449919e1e50b8d2084b8d2e5458a1c50a0b3235192122831f2240c8a369880918993a244407941c294262638c241e2c4a22c392161e8c70a185c8a11e2d197462c51750344a42e38c111c4900e1628aa21c4d21048286090c74b8f304480e2a5c59648385062860c0d2e44aa02c30487 0 (by decide +kernel) 81
private theorem h51 : ¬Fits 81 0x1bfffffffffffffffffc0 0x3de000000000000000000 0x240000000000000000000 0x220000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h48
  · intro e0 bit; exact h49
  · intro e0 e1 bit; exact h50
private theorem h52 : ¬Fits 81 0x1bffffffffffffffffec0 0x3c3c00000000000000000 0x252000000000000000000 0x220000000000000000008 := by
  exact walk_sound 74 _ _ _ _ 0x4a44b092c34c15323c514303cca51a285a34c6061a50345932c30b1316a078a0e8d3a32c3851d2048c9114303a7223c69c2238d12184540e141c5a53230b954a304872a4c4924a3c60a48588a8346918a0e3099738a07092c586a34e44586 0 (by decide +kernel) 81
private theorem h53 : ¬Fits 81 0x1bffffffffffffffffec0 0x3c0000000000000000000 0x252520000000000000000 0x220000000000000000008 := by
  exact walk_sound 74 _ _ _ _ 0x139e1e5cc0e344078a1630c96365c5a42868c134c5059032314120e29413245498e0c54825181c48d 0 (by decide +kernel) 81
private theorem h54 : ¬Fits 81 0x1bffffffffffffffffec0 0x3c0000000000000000000 0x252000000000000000000 0x222200000000000000008 := by
  exact walk_sound 74 _ _ _ _ 0x27329458f2844c8c30588094a546974e4460a4c6069328406162438ba61a245063a5c69b1c80b902a5848a0c5891d203ca8c26244a71418587 0 (by decide +kernel) 81
private theorem h55 : ¬Fits 81 0x1bfffffffffffffffffc0 0x3c0000000000000000000 0x252000000000000000000 0x220000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h52
  · intro e0 bit; exact h53
  · intro e0 e1 bit; exact h54
private theorem h56 : ¬Fits 81 0x1bfffffffffffffffff80 0x3cf000000000000000000 0x240000000000000000000 0x231000000000000000008 := by
  exact walk_sound 74 _ _ _ _ 0x54c244e80b0c2e583885050c8a1a98a0c4c447992c3040a4038999185cc0d228c78a101d014206108e1e2cf0f245098e1a48a0e2a7080d108c7923234c191c8878c1060a261c2caa81a9110c146479d202ca95146518d1060f1f3638389 0 (by decide +kernel) 81
private theorem h57 : ¬Fits 81 0x1bfffffffffffffffff80 0x3c0000000000000000000 0x249000000000000000000 0x231000000000000000008 := by
  exact walk_sound 74 _ _ _ _ 0x263250f0e2690b8b324c58a126ca0f305848d28486154e3848a1074a0e2e6478a2c6c4934c4060b2a5861a4e3c59a4e5090c2a24407 0 (by decide +kernel) 81
private theorem h58 : ¬Fits 81 0x1bfffffffffffffffff80 0x3c0000000000000000000 0x240000000000000000000 0x239c40000000000000008 := by
  exact walk_sound 74 _ _ _ _ 0x94d1b3094d8e2e5078b4260796281c512323ca22201c48c4e90712182ce902250a0c16288161e5920f145cb0e229c68c0e24da6285070b50406923e3878a323891a24385952a347a81630388 0 (by decide +kernel) 81
private theorem h59 : ¬Fits 81 0x1bfffffffffffffffffc0 0x3c0000000000000000000 0x240000000000000000000 0x231000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h56
  · intro e0 bit; exact h57
  · intro e0 e1 bit; exact h58
private theorem h60 : ¬Fits 81 0x1bfffffffffffffffffe0 0x3c0000000000000000000 0x240000000000000000000 0x220000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h51
  · intro e0 bit; exact h55
  · intro e0 e1 bit; exact h59
private theorem h61 : ¬Fits 81 0x1bffffffffffffffffff0 0x3c0000000000000000000 0x240000000000000000000 0x200000000000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h39
  · intro e0 bit; exact h47
  · intro e0 e1 bit; exact h60
private theorem h62 : ¬Fits 81 0x1fffffffffffffffffff0 0x3c0000000000000000000 0x240000000000000000000 0x200000000000000000000 := by
  apply split (p:=78) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h61
private theorem h63 : ¬Fits 81 0x1fffffffffffffffffff8 0x3c0000000000000000000 0x200000000000000000000 0x200000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h27
  · intro e0 bit; exact h62
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h64 : ¬Fits 81 0x1fffffffffffffffffbc0 0x37fffec00000000000000 0x280000000000000000000 0x200000000000000000000 := by
  exact walk_sound 75 _ _ _ _ 0x1c68e36652101e44a8d22583a750486880c90697329cc251a1d3135058a8c46951241e8110e48a1390227d08e464d2a8229d314 0 (by decide +kernel) 81
private theorem h65 : ¬Fits 81 0x1fffffffffffffffffbc0 0x37fb00000000000000000 0x280a00000000000000000 0x200000000000000000000 := by
  exact walk_sound 75 _ _ _ _ 0x321cb1850344881a95188363c69d4a6c89c204cd243038c164e244184834592362caa62424a101a5d3120c653122a7c98938687a52224a8f464c38c 0 (by decide +kernel) 81
private theorem h66 : ¬Fits 81 0x1fffffffffffffffffbc0 0x37fb00000000000000000 0x280000000000000000000 0x200800000000000000000 := by
  exact walk_sound 75 _ _ _ _ 0x16328cba142a06a732607942c3860d3a9ce8c1c48a983e48806323899c2848395404c4a1241cf981e4500f229ca1b501c6912048a13304118e3e58588 0 (by decide +kernel) 81
private theorem h67 : ¬Fits 81 0x1ffffffffffffffffffc0 0x37fb00000000000000000 0x280000000000000000000 0x200000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h64
  · intro e0 bit; exact h65
  · intro e0 e1 bit; exact h66
private theorem h68 : ¬Fits 81 0x1ffffffffffffffffffc0 0x376000000000000000000 0x294000000000000000000 0x200000000000000000000 := by
  exact walk_sound 76 _ _ _ _ 0x8cd0d285c80a2e507924e4128b142509b1c50a8d165080f24a060e1218b141a98ca6142cc222685127265460e0c5d18f34888912a40e10225cb0d1c248223a3531a385460b206871c4638609108498d2a5c50c2a6079c48386094644499502c8162878497242861b28a0d0d0c74b0f26a088c245c69c423478a264449c4e4471126584a12a44d8b0c3c9124c5080e2a50e1e3434407 0 (by decide +kernel) 81
private theorem h69 : ¬Fits 81 0x1effffffffffffffffec0 0x377760000000000000000 0x280000000000000000028 0x210000000000000000000 := by
  exact walk_sound 74 _ _ _ _ 0x78910245c51450483912e30d9f20384914250617344cd061461328186d1210c3491b289099e309cb0b 0 (by decide +kernel) 81
private theorem h70 : ¬Fits 81 0x1effffffffffffffffec0 0x376000000000000000000 0x282800000000000000028 0x210000000000000000000 := by
  exact walk_sound 74 _ _ _ _ 0x109738511911698a8e40388233230523383cc22503c51c1698c0a228898c0c9cb8f266078a2e84b86469c594502c89f1c18616303ca2340304a12e44c151238e8b50386144e3caa3203479f248d4151c5c593363861e28349131c24b27223051c2438b931e24b271e3099112490091e584941e6caa73030507 0 (by decide +kernel) 81
private theorem h71 : ¬Fits 81 0x1effffffffffffffffec0 0x376000000000000000000 0x280000000000000000028 0x212100000000000000000 := by
  exact walk_sound 74 _ _ _ _ 0x693894c78696303c8a12e3099a202908d1e585174a4c6072e3489a145d091182ca273438b963044498344cc1f3c34586 0 (by decide +kernel) 81
private theorem h72 : ¬Fits 81 0x1efffffffffffffffffc0 0x376000000000000000000 0x280000000000000000028 0x210000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h69
  · intro e0 bit; exact h70
  · intro e0 e1 bit; exact h71
private theorem h73 : ¬Fits 81 0x1ffffffffffffffffffc0 0x376000000000000000000 0x280000000000000000000 0x210000000000000000000 := by
  apply split (p:=76) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h72
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h74 : ¬Fits 81 0x1ffffffffffffffffffe0 0x376000000000000000000 0x280000000000000000000 0x200000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h67
  · intro e0 bit; exact h68
  · intro e0 e1 bit; exact h73
private theorem h75 : ¬Fits 81 0x1d7ffffffffffffffff20 0x36fdb0000000000000000 0x2a8000000000000000000 0x200000000000000000050 := by
  exact walk_sound 73 _ _ _ _ 0x202e40c951420b15186130c1c2519214392922050d2532989890a5d1131a70e221a44697305c70a18389a5206449c4a5879e129090b 0 (by decide +kernel) 81
private theorem h76 : ¬Fits 81 0x1d7ffffffffffffffff20 0x36d800000000000000000 0x2ad500000000000000000 0x200000000000000000050 := by
  exact walk_sound 73 _ _ _ _ 0x44f0f308878c383892636311111e4138f18144194a305a52e41098225118f1628c24284d296502c4144440b201628689 0 (by decide +kernel) 81
private theorem h77 : ¬Fits 81 0x1d7ffffffffffffffff20 0x36d800000000000000000 0x2a8000000000000000000 0x204000000000000000050 := by
  exact walk_sound 73 _ _ _ _ 0x90b204a5c7a51c3cb0b14950181c5890e267c70b14906113028c921c2c498247c88f2c847a5162518a20587942234591303cb1c4430508464869c4e3079830289a11a245a33028c181230a9616a060e3c5c8a72630b93147d38b1a8cca34040405 0 (by decide +kernel) 81
private theorem h78 : ¬Fits 81 0x1d7ffffffffffffffffa0 0x36d800000000000000000 0x2a8000000000000000000 0x200000000000000000050 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h75
  · intro e0 bit; exact h76
  · intro e0 e1 bit; exact h77
private theorem h79 : ¬Fits 81 0x1dfffffffffffffffffa0 0x36d800000000000000000 0x2a8000000000000000000 0x200000000000000000010 := by
  apply split (p:=75) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h78
private theorem h80 : ¬Fits 81 0x1dfffffffffffffffffa0 0x360000000000000000000 0x2aaa00000000000000000 0x200000000000000000010 := by
  exact walk_sound 75 _ _ _ _ 0x945121650b0b1840d0a308c58e1278990325448a345048b269848a181cf981c58d8e1244ca61c30c0d2a3121f3681299124ca09164038542505993634499383c7a61a30d171e452934a4511e346d09e4224a9822508263034c0b0a507110a48f274a58d8f166cb054e94b922844f282828498302ce211c287a71a1540a0e54b8f1e8868b2a791163634f271424608 0 (by decide +kernel) 81
private theorem h81 : ¬Fits 81 0x1d7ffffffffffffffff80 0x36000000000000000006c 0x2bd400000000000000000 0x208000000000000000010 := by
  exact walk_sound 73 _ _ _ _ 0x4a50f8b245869822405112038b101c284203038b151628d241a310961a385222440aa1222891518946881624d921e94c8d2e493111c20da81e9918e2290c8f1035196206488d1250a0920749081431218185d31112586141088d0f2874413463860a285461848286a52a40aa04e304171e808882e506251a24587 0 (by decide +kernel) 81
private theorem h82 : ¬Fits 81 0x1d7ffffffffffffffff80 0x36000000000000000006c 0x2a8000000000000000000 0x218400000000000000010 := by
  exact walk_sound 73 _ _ _ _ 0x94b9c3044a0f326040b4a58715284840c4a5c79330384162e40a921e205253034c14202d31a1e6111014204a52e3499c1e31392204ce121828a981860a0d125c78d4a9938b14212143e58c8d4a5c688266869b4e3040b4c58693423c71a3448525222c487 0 (by decide +kernel) 81
private theorem h83 : ¬Fits 81 0x1d7ffffffffffffffffa0 0x36000000000000000006c 0x2a8000000000000000000 0x208000000000000000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h81
  · intro e0 e1 bit; exact h82
private theorem h84 : ¬Fits 81 0x1dfffffffffffffffffa0 0x360000000000000000000 0x2a8000000000000000000 0x208000000000000000010 := by
  apply split (p:=75) (by decide)
  · intro bit; exact h83
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h85 : ¬Fits 81 0x1dfffffffffffffffffe0 0x360000000000000000000 0x2a8000000000000000000 0x200000000000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h79
  · intro e0 bit; exact h80
  · intro e0 e1 bit; exact h84
private theorem h86 : ¬Fits 81 0x1ffffffffffffffffffe0 0x360000000000000000000 0x2a8000000000000000000 0x200000000000000000000 := by
  apply split (p:=77) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h85
private theorem h87 : ¬Fits 81 0x1dfffffffffffffffff80 0x37fec0000000000000000 0x280000000000000000014 0x220000000000000000000 := by
  exact walk_sound 74 _ _ _ _ 0x19302c6a14a64b981c4cc0b2840619509c58e284c81642386082ea04a5465d42522409082260b121c54b9a2aa0713206088e2464b08185d4271a589154a5899220350074c94a0a 0 (by decide +kernel) 81
private theorem h88 : ¬Fits 81 0x1dfffffffffffffffff80 0x37b000000000000000000 0x28a000000000000000014 0x220000000000000000000 := by
  exact walk_sound 74 _ _ _ _ 0x21264118f282ca15185930d1624997166118b1264d934a44e182ea12a32e58a0c2ea12a1367091d464900e20291171a5d40a1c60b0c2c8868b0e70911246070c3c3ca8f38446871a64d0f2c28d90183cc9a3a7c61e2028d9d2854c193838488 0 (by decide +kernel) 81
private theorem h89 : ¬Fits 81 0x1dfffffffffffffffff80 0x37b000000000000000000 0x280000000000000000014 0x228800000000000000000 := by
  exact walk_sound 74 _ _ _ _ 0x1e4670698248cb0c1854b8f105c6122c3859e3034895202cb9c144cf1116203a742388872a5c7972c345952a3ce151a5530e161c9a2202c5242a3c9a02234b97442c6154a5478a0e84811225858d205c78f4a4860a2898715444928a161c41d509cb9c186ce2418409973454d1a2430a982630b193428409 0 (by decide +kernel) 81
private theorem h90 : ¬Fits 81 0x1dfffffffffffffffffc0 0x37b000000000000000000 0x280000000000000000014 0x220000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h87
  · intro e0 bit; exact h88
  · intro e0 e1 bit; exact h89
private theorem h91 : ¬Fits 81 0x1dfffffffffffffffff40 0x366c00000000000000000 0x294000000000000000014 0x220000000000000000000 := by
  exact walk_sound 74 _ _ _ _ 0x4859096464ce111c3cb8b1264a97185940b122918c225c697229078b12553902e54b09503c5082a99027505870a4c60615443c50b344099628246214a344944a38c1f1a285884e94b8b2e28d131630c96144d00d1620f171c48c0d164cc0b266c80c14590a81e5098e5048486 0 (by decide +kernel) 81
private theorem h92 : ¬Fits 81 0x1dfffffffffffffffff40 0x360000000000000000000 0x295280000000000000014 0x220000000000000000000 := by
  exact walk_sound 74 _ _ _ _ 0x253638b1b14346932c2ca8c24a058a0c7cb912c3070a264c6a5182c4a32e38a131418b0a4e306912e4d1a42640a24323141324553900c344a44a4cb8b305cc171630d153034ba31c30488 0 (by decide +kernel) 81
private theorem h93 : ¬Fits 81 0x1dfffffffffffffffff40 0x360000000000000000000 0x294000000000000000014 0x224400000000000000000 := by
  exact walk_sound 74 _ _ _ _ 0x244c5cb0c3e50625322c81c2240d99182ca95205928c10252911668c891c40b15185d211122051e2274b1a1a2c9941c6928e1228a951e54a8d127530e4648ea71628406 0 (by decide +kernel) 81
private theorem h94 : ¬Fits 81 0x1dfffffffffffffffffc0 0x360000000000000000000 0x294000000000000000014 0x220000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h91
  · intro e0 bit; exact h92
  · intro e0 e1 bit; exact h93
private theorem h95 : ¬Fits 81 0x1dfffffffffffffffffc0 0x360000000000000000000 0x280000000000000000014 0x231000000000000000000 := by
  exact walk_sound 75 _ _ _ _ 0x8346451a3c714191e7068f2e28b2214305a4424879b367059018392a4224059a1c449201a3c52522489961c34a9c184d28f1c1c42524409a51c34c16185d30b141ca961854e9016692952230a27242cba81a385080c98c0d504079428345882a4c895403860a24687971a6878a1630a1b1c4d40d168cda8166cca228185162234c96166510c145cf271e20389 0 (by decide +kernel) 81
private theorem h96 : ¬Fits 81 0x1dfffffffffffffffffe0 0x360000000000000000000 0x280000000000000000014 0x220000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h90
  · intro e0 bit; exact h94
  · intro e0 e1 bit; exact h95
private theorem h97 : ¬Fits 81 0x1ffffffffffffffffffe0 0x360000000000000000000 0x280000000000000000000 0x220000000000000000000 := by
  apply split (p:=77) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h96
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h98 : ¬Fits 81 0x1fffffffffffffffffff0 0x360000000000000000000 0x280000000000000000000 0x200000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h74
  · intro e0 bit; exact h86
  · intro e0 e1 bit; exact h97
private theorem h99 : ¬Fits 81 0x1efffffffffffffffff90 0x31c600000000000000000 0x2d0000000000000000000 0x200000000000000000020 := by
  exact walk_sound 75 _ _ _ _ 0x1193184cc8d1454d8d329468a127889026a070f2c9c6964a84589105d1181850c111050c0e389870d1680c0f2644808289879a383858c2a685151e285a62a44d261620c154c686890850f9044a13241c34588366539c385c59b1e507a62a2849e2e507880890f0d207098b20a069a5098509185889c26710111c652923c74b18122101b2668b231a38d152858c251824b21266d0114a38587 0 (by decide +kernel) 81
private theorem h100 : ¬Fits 81 0x1efffffffffffffffff90 0x318000000000000000000 0x2db400000000000000000 0x200000000000000000020 := by
  exact walk_sound 75 _ _ _ _ 0x242a2d4171c11396166138c1a90b0c5058596502c6041254a922a5c7043a5938e126500d16289223a4489a2894689184ce232a3c8944e6c8253654e0f182c5074a3c9131c58c8b0e4128f20947960e30e104a306233aa0b914670718443898d421138a2c90b19163d0941c58c8f24486872e50610224838a4840791364c69f2c5110d0e60b261e2c488 0 (by decide +kernel) 81
private theorem h101 : ¬Fits 81 0x1e7ffffffffffffffff80 0x339800000000000000000 0x2d000000000000000005a 0x208000000000000000020 := by
  exact walk_sound 73 _ _ _ _ 0x13a53e3c8952c304972a306a0323ca92222c9951e6d28c1624895165c90b1828ba12c3878a2a985a718885091c5879b205448a38446154a3450b106938d40993161e31299185938b1a253951a6c98d1054b9510a06091464911324848a2a644934c3c40c3a5082734348181e6111010289a82c5cb8e5048587 0 (by decide +kernel) 81
private theorem h102 : ¬Fits 81 0x1e7ffffffffffffffff80 0x318000000000000000000 0x2d000000000000000005a 0x228800000000000000022 := by
  exact walk_sound 73 _ _ _ _ 0xfa24c80c8f228878d462c9161060c2210246a81840617165128f12391951854c881c54c10388c70c0e48c87229c6882a88e17424c8142a3c40e1298b0e344c48c284c6174c3c488244c71b48344971ea0825282038a 0 (by decide +kernel) 81
private theorem h103 : ¬Fits 81 0x1e7ffffffffffffffff90 0x318000000000000000000 0x2d000000000000000005a 0x208000000000000000020 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h101
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h102
private theorem h104 : ¬Fits 81 0x1efffffffffffffffff90 0x318000000000000000000 0x2d0000000000000000000 0x208000000000000000020 := by
  apply split (p:=75) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h103
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h105 : ¬Fits 81 0x1efffffffffffffffffd0 0x318000000000000000000 0x2d0000000000000000000 0x200000000000000000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h99
  · intro e0 bit; exact h100
  · intro e0 e1 bit; exact h104
private theorem h106 : ¬Fits 81 0x1ffffffffffffffffffd0 0x318000000000000000000 0x2d0000000000000000000 0x200000000000000000000 := by
  apply split (p:=76) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h105
private theorem h107 : ¬Fits 81 0x1ffffffffffffffffff50 0x306000000000000000000 0x2d6800000000000000000 0x200000000000000000000 := by
  exact walk_sound 76 _ _ _ _ 0x228ca042454591424861b364cea74e40791125c98b2664f8d186d2213064e143890a8b264d323442c90a424861b1a9c90d2e382192a2d0271a29195165920b185d28d143c6111860a0b305141614103183880c9b4044818328079132606a81e6cb252228488 0 (by decide +kernel) 81
private theorem h108 : ¬Fits 81 0x1ffffffffffffffffff50 0x300000000000000000000 0x2d7ad0000000000000000 0x200000000000000000000 := by
  exact walk_sound 76 _ _ _ _ 0x4068f91083ce1a164cc1d327111a0830f163a44fa43e192944454a15084480d1e19116344831e1264da51698f1f20952954a5889f2e74e17464128828485862c5468c3684d28305c509441040940245153c85021224078e 0 (by decide +kernel) 81
private theorem h109 : ¬Fits 81 0x1ffffffffffffffffff50 0x300000000000000000000 0x2d6800000000000000000 0x204000000000000000000 := by
  exact walk_sound 76 _ _ _ _ 0x1844610182045392103d09520551101e24b96204c8933e48ca61a30b191248f8d18587134c3442610305a32c38b0e444c60b4e3d2181848a8e125530d162020a425481530387a42c38c1c203c419206488f4860fa646585933c4c68c2494c992a2c615467c81a22393971844a0e1a949112a8c70d0828486 0 (by decide +kernel) 81
private theorem h110 : ¬Fits 81 0x1ffffffffffffffffffd0 0x300000000000000000000 0x2d6800000000000000000 0x200000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h107
  · intro e0 bit; exact h108
  · intro e0 e1 bit; exact h109
private theorem h111 : ¬Fits 81 0x1efffffffffffffffff80 0x30c000000000000000030 0x2fd000000000000000000 0x210000000000000000000 := by
  exact walk_sound 74 _ _ _ _ 0x1f2a2ca9a1630b8c363c51b443840d305061244386974a64f1636288151a2c78f506cb102858693364060b12a0b0d345858e3e5069c2c287172c5859750485082e445922e2c6124e3130d109ca8c2895388165910e2ea04231a28487 0 (by decide +kernel) 81
private theorem h112 : ¬Fits 81 0x1efffffffffffffffff80 0x300000000000000000030 0x2fff40000000000000000 0x210000000000000000000 := by
  exact walk_sound 74 _ _ _ _ 0xb8e4a6861b2c60688305c698267c78e1260e982638f234ea0f8f5044a902844c990e4518c1050d96345cc9810350182260a0d0e60aa21a3058a 0 (by decide +kernel) 81
private theorem h113 : ¬Fits 81 0x1efffffffffffffffff80 0x300000000000000000030 0x2fd000000000000000000 0x218400000000000000000 := by
  exact walk_sound 74 _ _ _ _ 0x273055414383131a1c48b8f0e348a42a30a8b2e5050d103cc8d347ca0e284079b4074e0b148c994207c7933228a141c2d318247c88c424091718648231e2858832547954648b0b4c546a732a068b42606102c3918f1a60a8c285528f1620389 0 (by decide +kernel) 81
private theorem h114 : ¬Fits 81 0x1efffffffffffffffffc0 0x300000000000000000030 0x2fd000000000000000000 0x210000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h111
  · intro e0 bit; exact h112
  · intro e0 e1 bit; exact h113
private theorem h115 : ¬Fits 81 0x1efffffffffffffffffc0 0x300000000000000000030 0x2d0000000000000000000 0x231000000000000000000 := by
  exact walk_sound 75 _ _ _ _ 0x184c74ca42a7cb9a488490f3c551111890b8b2c68a8c504850f2e2cd934a3c58710351101a58d8e1458b8f2a7080c1654a903279112185519f2e391102664314282c38a1a212953e98c8f107ca8e2c5040b0e94911227c80e2ea130f32a0687102929b1c58d8a1864b0d269470a1654a8b229c78a5058a8b2a3911218209971c28e111a1c309 0 (by decide +kernel) 81
private theorem h116 : ¬Fits 81 0x1efffffffffffffffffd0 0x300000000000000000030 0x2d0000000000000000000 0x210000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h114
  · intro e0 e1 bit; exact h115
private theorem h117 : ¬Fits 81 0x1ffffffffffffffffffd0 0x300000000000000000000 0x2d0000000000000000000 0x210000000000000000000 := by
  apply split (p:=76) (by decide)
  · intro bit; exact h116
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h118 : ¬Fits 81 0x1fffffffffffffffffff0 0x300000000000000000000 0x2d0000000000000000000 0x200000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h106
  · intro e0 bit; exact h110
  · intro e0 e1 bit; exact h117
private theorem h119 : ¬Fits 81 0x1ffffffffffffffffff80 0x33de60000000000000000 0x280000000000000000000 0x240000000000000000000 := by
  exact walk_sound 75 _ _ _ _ 0xc92205098e1a6cc133444708485879e262c41c30a060a0e78c0d32a068c50448152640707264c3973c4451a2e30e28282c4152450fa81c44b12144540f1a4c9a54ea0809 0 (by decide +kernel) 81
private theorem h120 : ¬Fits 81 0x1ffffffffffffffffff80 0x339800000000000000000 0x28a000000000000000000 0x240000000000000000000 := by
  exact walk_sound 75 _ _ _ _ 0x95121423892536251111a5c48b442c8951a606271a245253840ba8182caa81a88c114034496468060a10586a1223899f207cb12225c615303040a3a4881530285a8328940a1824814125898c1454d8a32a058d286c4984a385a3325518a186cc9e3434407 0 (by decide +kernel) 81
private theorem h121 : ¬Fits 81 0x1ffffffffffffffffff80 0x339800000000000000000 0x280000000000000000000 0x249000000000000000000 := by
  exact walk_sound 75 _ _ _ _ 0x4e95313303051e2240b18182c49a4e6c796209870b1070a0e1c685932c2c99920345144e453141e6108c14690a64e40487 0 (by decide +kernel) 81
private theorem h122 : ¬Fits 81 0x1ffffffffffffffffffc0 0x339800000000000000000 0x280000000000000000000 0x240000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h119
  · intro e0 bit; exact h120
  · intro e0 e1 bit; exact h121
private theorem h123 : ¬Fits 81 0x1efffffffffffffffff40 0x336600000000000000000 0x294000000000000000000 0x240000000000000000024 := by
  exact walk_sound 74 _ _ _ _ 0x139e244c514243889e24346153638c234e305152830a944868586127920f2824c06165910f2e2ce931c6c5892a5071e248078a189cb0928a088b2a58897483848638508131e308912838c97504c688 0 (by decide +kernel) 81
private theorem h124 : ¬Fits 81 0x1efffffffffffffffff40 0x330000000000000000000 0x295280000000000000000 0x240000000000000000024 := by
  exact walk_sound 74 _ _ _ _ 0x3929d18404174c406942828aa51e18d184e986081654b8d283c30e4a34511301929b2c6d39a1a5cb8d3a54786102c9252e38d1838483081458c881e7488a305ce8e1818589 0 (by decide +kernel) 81
private theorem h125 : ¬Fits 81 0x1efffffffffffffffff40 0x330000000000000000000 0x294000000000000000000 0x244800000000000000024 := by
  exact walk_sound 74 _ _ _ _ 0x90c992c90d0c324c7084a68717504440b4e6479224345142c30ba41e2c4233438c941e30aa7225d010102c4a42834c171230a9816510101820a1a1c5d20e106521b32504942830b261634506 0 (by decide +kernel) 81
private theorem h126 : ¬Fits 81 0x1efffffffffffffffffc0 0x330000000000000000000 0x294000000000000000000 0x240000000000000000024 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h123
  · intro e0 bit; exact h124
  · intro e0 e1 bit; exact h125
private theorem h127 : ¬Fits 81 0x1ffffffffffffffffffc0 0x330000000000000000000 0x294000000000000000000 0x240000000000000000000 := by
  apply split (p:=76) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h126
private theorem h128 : ¬Fits 81 0x1ffffffffffffffffffc0 0x330000000000000000000 0x280000000000000000000 0x252000000000000000000 := by
  exact walk_sound 76 _ _ _ _ 0xe3e8ca25505c89b3664a164850695301c60d2c4ce0e22252152250a0e2640509181901a1c58b0c144888c327880e122d296409ce0d0c90c0e286058612687132a586984838a23121858a48547243430a180c4cd911624a131c893a22c44c0c1e8ca0f285830b2e445a81c305073094d0d2e58a90147c9112c9868a32a138e121c6132c3caa7202d111206469718488073235190162cc23181c49924889a72828308 0 (by decide +kernel) 81
private theorem h129 : ¬Fits 81 0x1ffffffffffffffffffe0 0x330000000000000000000 0x280000000000000000000 0x240000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h122
  · intro e0 bit; exact h127
  · intro e0 e1 bit; exact h128
private theorem h130 : ¬Fits 81 0x1f7ffffffffffffffff20 0x30e180000000000000000 0x2a8000000000000000000 0x240000000000000000048 := by
  exact walk_sound 74 _ _ _ _ 0x94d0d246c48c2c60499203c28a50647191e6890d328c6144a7c289166cc8e2a5070a26647943e4048b424c7952a405144a40c9d1c2c4853258b0c34947093238916164930c146c88a40988914a40688 0 (by decide +kernel) 81
private theorem h131 : ¬Fits 81 0x1f7ffffffffffffffff20 0x30c000000000000000000 0x2ad500000000000000000 0x240000000000000000048 := by
  exact walk_sound 74 _ _ _ _ 0x4c9530d2a2cc0d283c6153224aa51834da71888d1f0a2c5242240d0c349468a2054d192c44b8b263c80c1c95216165cb961430f152a30c1e422c488 0 (by decide +kernel) 81
private theorem h132 : ¬Fits 81 0x1f7ffffffffffffffff20 0x30c000000000000000000 0x2a8000000000000000000 0x244800000000000000048 := by
  exact walk_sound 74 _ _ _ _ 0x242a70599248cc0c4e78b0e4c5861b50385894c6469332384912248ca11e385a63630a951628a15186110d16244232c293961e30a1a18512901a251a4169888e1860691302cc0e363c5894030894206c98e2c987251e28405 0 (by decide +kernel) 81
private theorem h133 : ¬Fits 81 0x1f7ffffffffffffffffa0 0x30c000000000000000000 0x2a8000000000000000000 0x240000000000000000048 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h130
  · intro e0 bit; exact h131
  · intro e0 e1 bit; exact h132
private theorem h134 : ¬Fits 81 0x1ffffffffffffffffffa0 0x30c000000000000000000 0x2a8000000000000000000 0x240000000000000000000 := by
  apply split (p:=75) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h133
private theorem h135 : ¬Fits 81 0x1ffffffffffffffffffa0 0x300000000000000000000 0x2aaa00000000000000000 0x240000000000000000000 := by
  exact walk_sound 76 _ _ _ _ 0x1b4e90b8f1890a0e2a8c78c168ca0e269080c2a5471a4a8890d3e4c697101478a1248999205879a4a2c71a2e713132c612161a8c913125c91712591101028612302cba11e30e1e2e68a141460c8b1a70a903434c981260e8e143041b4a88c8d325c69c203851c1a48aa31a2c9a4166528a1824287 0 (by decide +kernel) 81
private theorem h136 : ¬Fits 81 0x1ffffffffffffffffffa0 0x300000000000000000000 0x2a8000000000000000000 0x249000000000000000000 := by
  exact walk_sound 76 _ _ _ _ 0x70c902a68f932045012188931434309171658a0a0e246984c6069a2e2cd911c24e8f2068c0c2e3928d141d1962a2ca111c413171e5928e182529714493101660a8a3a54ea116243883294d0f262cc8d226860924607953e4068a344481714689251c2c826266d321343cc8b2224405 0 (by decide +kernel) 81
private theorem h137 : ¬Fits 81 0x1ffffffffffffffffffe0 0x300000000000000000000 0x2a8000000000000000000 0x240000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h134
  · intro e0 bit; exact h135
  · intro e0 e1 bit; exact h136
private theorem h138 : ¬Fits 81 0x1ffffffffffffffffff60 0x306000000000000000000 0x280000000000000000000 0x264000000000000000000 := by
  exact walk_sound 76 _ _ _ _ 0xa2734854242c3899914248142c347a64868713363ca211c245864a54810364cd101635090264108f165528d303c51014986090c2101b3e64b0c1a4498e3688f8d167ce13467cb151430998186520b1a24a96144940f1690992308c90c30945164c3d40c1a20b262a40c9250344932a3c8a61e28da6208cba31424417208c8a82c2c305 0 (by decide +kernel) 81
private theorem h139 : ¬Fits 81 0x1ffffffffffffffffff60 0x300000000000000000000 0x285000000000000000000 0x264000000000000000000 := by
  exact walk_sound 76 _ _ _ _ 0x5c2a826651921e68c8a224490f365080a12593151c68a8e144c98f406508a1220c252c3cb174a3c7152e548183c89090288cb0b2260b1714307184051226245860e4870718185070b12a0d8d4e5cb0b124cd0c2a8c60b1414406 0 (by decide +kernel) 81
private theorem h140 : ¬Fits 81 0x1ffffffffffffffffff60 0x300000000000000000000 0x280000000000000000000 0x264c80000000000000000 := by
  exact walk_sound 76 _ _ _ _ 0x249881b10991a5506c8272a98b054e40b95504d0271860b152450c233031097325c60b3c54e1528806931888aa022906861624f1c2e8139424444a63a4ce9422245912c40b22242c8972058f8c162440a 0 (by decide +kernel) 81
private theorem h141 : ¬Fits 81 0x1ffffffffffffffffffe0 0x300000000000000000000 0x280000000000000000000 0x264000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h138
  · intro e0 bit; exact h139
  · intro e0 e1 bit; exact h140
private theorem h142 : ¬Fits 81 0x1fffffffffffffffffff0 0x300000000000000000000 0x280000000000000000000 0x240000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h129
  · intro e0 bit; exact h137
  · intro e0 e1 bit; exact h141
private theorem h143 : ¬Fits 81 0x1fffffffffffffffffff8 0x300000000000000000000 0x280000000000000000000 0x200000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h98
  · intro e0 bit; exact h118
  · intro e0 e1 bit; exact h142
private theorem h144 : ¬Fits 81 0x1fffffffffffffffffffc 0x300000000000000000000 0x200000000000000000000 0x200000000000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h63
  · intro e0 bit; exact h143
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h145 : ¬Fits 81 0x1fffffffffffffffffffe 0x200000000000000000000 0x200000000000000000000 0x200000000000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h144
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬TargetSums.Avoidable 81 3 := initial h145
end KG81At81

namespace KB81
theorem forced_81 : ¬TargetSums.Avoidable 81 3 := KG81At81.result
end KB81


theorem TargetSums.composite_81 : TargetSums.composite_81.Statement := KB81.forced_81
