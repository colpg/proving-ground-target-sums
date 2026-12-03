import TargetSums.Statements

namespace KardashevSum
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
end KardashevSum

namespace KardashevSum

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

end KardashevSum

namespace KardashevSum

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
end KardashevSum


namespace KardashevGuided48
open KardashevSum
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 48 0xffffffffffb0 0x1fff000000000 0x1000000000000 0x1000000000000 := by
  exact walk_sound 44 _ _ _ _ 0x3869224447152010a0f2010a881a5c40724107102c249130a40a89285479426205082214a901a20291244c5090e349891e1038f1c54b0f2a40491205ca070a24a840840416082038f1e5050b0e2858b1a4428f122c48e223438b1a2038f105858f102c2082c5ca85224c2921c24691103c810104448f0a40509163c791123c2972c3458f0e347872e3c7871a3c3972c5420f1c50c0c 0 (by decide +kernel) 48
private theorem h1 : ¬Fits 48 0xfbffffffff90 0x1ffe000000000 0x1040000000000 0x1000000000040 := by
  exact walk_sound 42 _ _ _ _ 0xc1e585121e2ca8b1428b0b102c69620546892c5050a1c4c6072c1c80e1a50b93164069022286932e3c60e2050c131c4050c1a2051610285141c2838b2258611305c917165078b14348140e2070d2620b882228691103889016586162460484 0 (by decide +kernel) 48
private theorem h2 : ¬Fits 48 0xfbffffffff90 0x1fc0000000000 0x10c2000000000 0x1000000000040 := by
  exact walk_sound 42 _ _ _ _ 0xd182448c14205141054487144878e145ca8f1438a9414588111a44414184cc071048c16283c4941c58b8a2e4020b 0 (by decide +kernel) 48
private theorem h3 : ¬Fits 48 0xfbffffffff90 0x1fc0000000000 0x1040000000000 0x1080000000042 := by
  exact walk_sound 42 _ _ _ _ 0x144cb8e1a307101028612101c715202c897142480b10384891a3ca181638a0c201c80f205458a223ca12286040b181c58d24387891e3880b0e307142a5ca92162460e2234504 0 (by decide +kernel) 48
private theorem h4 : ¬Fits 48 0xfbffffffffb0 0x1fc0000000000 0x1040000000000 0x1000000000040 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h1
  · intro e0 bit; exact h2
  · intro e0 e1 bit; exact h3
private theorem h5 : ¬Fits 48 0xffffffffffb0 0x1fc0000000000 0x1040000000000 0x1000000000000 := by
  apply split (p:=42) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h4
private theorem h6 : ¬Fits 48 0xfffffffffff0 0x1fc0000000000 0x1000000000000 0x1000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h5
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h7 : ¬Fits 48 0xdfffffffff60 0x1fffc00000000 0x1200000000000 0x1000000000008 := by
  exact walk_sound 42 _ _ _ _ 0x2034805225490c282440a104428d2e24a052814b0e2428509241451412404931258b8b 0 (by decide +kernel) 48
private theorem h8 : ¬Fits 48 0xdfffffffff60 0x1fe0000000000 0x1224000000000 0x1000000000008 := by
  exact walk_sound 42 _ _ _ _ 0x28346091a24509165c508284c78e1e5890c1e244101c4460b2c2828d162c508185840520349132e28690124458f2c20a0d164c48f2630506 0 (by decide +kernel) 48
private theorem h9 : ¬Fits 48 0xdfffffffff60 0x1fe0000000000 0x1200000000000 0x1020000000008 := by
  exact walk_sound 42 _ _ _ _ 0x121a30b961a2c69016202882e50b141a2898d102098b1e4cc171824512303c50e1624710262c709105478c143071212146941e2c610243049312346152c344161e2888e282c286 0 (by decide +kernel) 48
private theorem h10 : ¬Fits 48 0xdfffffffffe0 0x1fe0000000000 0x1200000000000 0x1000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h7
  · intro e0 bit; exact h8
  · intro e0 e1 bit; exact h9
private theorem h11 : ¬Fits 48 0xdfffffffffe0 0x1e00000000000 0x1320000000000 0x1000000000008 := by
  exact walk_sound 43 _ _ _ _ 0x3c9911c2440b1658c0b2c2888c0c3090c103450b2254c1526206092c3cb161a385860a48409104c48a1e4c48f0a24a0f245440f2c5c8850c34b8d3014b942014796205470b1854689162030d16586091e3c78d1430b12104ca0c12286082c5c6971848991302468c1c344922e248161818287 0 (by decide +kernel) 48
private theorem h12 : ¬Fits 48 0xdfffffffffe0 0x1e00000000000 0x1200000000000 0x1100000000008 := by
  exact walk_sound 43 _ _ _ _ 0x1c2858a2c50b9224287150e2480c1428a8c0e20b0b125878a1050a8b20584880e48a981a286871e2c717102c615144cb871218a0b1c48b171a385061c3050b0e4050c283cc072c28893143048d145080a162cb8a0e40607283858c2c2860c2a2c3081a4450e1230a8b12446891c5850e1a546090c2860a1a30c090e5448b1430a8a0c2c6951260a0f14487171434b8a1c445860e3038b1a48a090c505932e28405 0 (by decide +kernel) 48
private theorem h13 : ¬Fits 48 0xdffffffffff0 0x1e00000000000 0x1200000000000 0x1000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h10
  · intro e0 bit; exact h11
  · intro e0 e1 bit; exact h12
private theorem h14 : ¬Fits 48 0xfffffffffff0 0x1e00000000000 0x1200000000000 0x1000000000000 := by
  apply split (p:=45) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h13
private theorem h15 : ¬Fits 48 0xfffffffffff8 0x1e00000000000 0x1000000000000 0x1000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h6
  · intro e0 bit; exact h14
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h16 : ¬Fits 48 0xffffffffffe0 0x1bb0000000000 0x1400000000000 0x1000000000000 := by
  exact walk_sound 44 _ _ _ _ 0x303922e4050c0e305901a4c78d1618695164c616125470c1a50b8f1e3050b243c60f2848797141c81012185131a484912c2c40e1a2470b1c2430e2818b0c1240b0c12206121c246942a18b8f1440992101c8152c349180e403091e5068d28545882c385971a2ca182418a16302c70d1e5c60b1e40792201c8871044b8d1c20a930c603961c50505 0 (by decide +kernel) 48
private theorem h17 : ¬Fits 48 0xffffffffffe0 0x1b00000000000 0x1540000000000 0x1000000000000 := by
  exact walk_sound 44 _ _ _ _ 0x50795285c50b1430409183850c262840c2c3458e222c48714486881458618184040b12247961a5c50c1c5c90a2e3c5870a4c709124c6071c386161240814301c28a0e4c6852e147160a3849420403952238695304c90f124071818208162830889142ca0a102468d1650a0e2a4ca080a4898d225c816283448c142481112146102a44808282c386 0 (by decide +kernel) 48
private theorem h18 : ¬Fits 48 0xffffffffffe0 0x1b00000000000 0x1400000000000 0x1100000000000 := by
  exact walk_sound 44 _ _ _ _ 0x61120505171630713162888f0e207152e203082c5060a1e30a8a243ca17101c48e2a38609102898f143498a101860b0c2880b125868f2658689282c60d2030488283050926284121c2c713162050d103080a265c4860e38b0b1e1ca10162c50c204c5071830511141c40c1458409205c4902854c172c4050c1c34587162c397122060c101cb0e26546102a40a102450b182e28305 0 (by decide +kernel) 48
private theorem h19 : ¬Fits 48 0xfffffffffff0 0x1b00000000000 0x1400000000000 0x1000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h16
  · intro e0 bit; exact h17
  · intro e0 e1 bit; exact h18
private theorem h20 : ¬Fits 48 0xffffffffffd0 0x18c0000000000 0x1680000000000 0x1000000000000 := by
  exact walk_sound 44 _ _ _ _ 0x7941a487171c48713302458d10348880e289962a345101a246941620a0d123498914386961448a0b0e10890305c80e1a28617204058a0e385872e30a8a1e2898d223861716447091034a0c122ca091034a8b16506122250b89082090f1a48c0a2434511303048e125440d1e38804242c386 0 (by decide +kernel) 48
private theorem h21 : ¬Fits 48 0xffffffffffd0 0x1800000000000 0x16b4000000000 0x1000000000000 := by
  exact walk_sound 44 _ _ _ _ 0x171e24892183070c1648616283420a205478808484102e4cb0e1a3820a121851616444042c545132420a8f283449308503082258597205c40b2c4c410243c71222307972854484185ca0f26485101e28a8d2c1031508407941424407 0 (by decide +kernel) 48
private theorem h22 : ¬Fits 48 0xffffffffffd0 0x1800000000000 0x1680000000000 0x1080000000000 := by
  exact walk_sound 44 _ _ _ _ 0x995183038c103460a182ca0a2420a0b0e38a08145480b10488870c246941a20816145481622304161838a97101c48f1c24b0e245c9161c2060b1430b0d285cb90162470d1e20517121c304 0 (by decide +kernel) 48
private theorem h23 : ¬Fits 48 0xfffffffffff0 0x1800000000000 0x1680000000000 0x1000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h20
  · intro e0 bit; exact h21
  · intro e0 e1 bit; exact h22
private theorem h24 : ¬Fits 48 0xffffffffffe0 0x1980000000000 0x1400000000000 0x1200000000000 := by
  exact walk_sound 44 _ _ _ _ 0xd12584890e50b981454612121c38c0c2868916548092c4458a2238995265860a0e4460a1e4c4872040a89205c5061048a171840415202c4891820617123098b141898d2e2c8172e54c0b122858c1c583091e24a8a185480c1e34407243c4892e2c40b1a28816121cb141a2859414209151a3cc0e1a3048a2c34a962844b880e3c70c262838b141c89516206152c3c90d2a28b182e24305 0 (by decide +kernel) 48
private theorem h25 : ¬Fits 48 0xffffffffffe0 0x1800000000000 0x1540000000000 0x1200000000000 := by
  exact walk_sound 44 _ _ _ _ 0x98f28346872a3048d284cb890e206151a2870b2c24405242859026284931c20a9312286112e5468c104460a14386090a1c710262478b18344881828689263068e28202851a30694162871028346112a34c09103068b1c4c492182c80e121480e2820386 0 (by decide +kernel) 48
private theorem h26 : ¬Fits 48 0xffffffffffe0 0x1800000000000 0x1400000000000 0x1320000000000 := by
  exact walk_sound 44 _ _ _ _ 0xc202892450b0c1e40617303860b26507121624989164c814122050c2a2848b143ca0a1220a162a3860a205ca8b125c78a0a2030f265888f1618a0e1a34517121840e18347101a2cb8b1224b0f262060f12207971618287 0 (by decide +kernel) 48
private theorem h27 : ¬Fits 48 0xfffffffffff0 0x1800000000000 0x1400000000000 0x1200000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h24
  · intro e0 bit; exact h25
  · intro e0 e1 bit; exact h26
private theorem h28 : ¬Fits 48 0xfffffffffff8 0x1800000000000 0x1400000000000 0x1000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h19
  · intro e0 bit; exact h23
  · intro e0 e1 bit; exact h27
private theorem h29 : ¬Fits 48 0xfffffffffffc 0x1800000000000 0x1000000000000 0x1000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h15
  · intro e0 bit; exact h28
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h30 : ¬Fits 48 0xfffffffffffe 0x1000000000000 0x1000000000000 0x1000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h29
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬TargetSums.Avoidable 48 3 := initial h30
end KardashevGuided48

namespace IntervalBounds
theorem forced_48 : ¬TargetSums.Avoidable 48 3 := KardashevGuided48.result
end IntervalBounds


namespace KardashevGuided49
open KardashevSum
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 49 0x1ffffffffffb0 0x3ffe000000000 0x2000000000000 0x2000000000000 := by
  exact walk_sound 45 _ _ _ _ 0x48a8f2c44a122044717303c7961e38987123c28e126040a2650c112834387124898a0e1040e241c8040e4078e2c584892044a07201438f1258693084ca10142c48b1e2820f08608880e3c80b1e2881222289111a1c3910e208042c1c51030347081a344181a4038d1e1cc1628145171610a8c 0 (by decide +kernel) 49
private theorem h1 : ¬Fits 49 0x1f7ffffffff90 0x3ffc000000000 0x2080000000000 0x2000000000040 := by
  exact walk_sound 43 _ _ _ _ 0x6161e44b0b2c3c50d302c40c24588121a2448d1c2ca8a1a2888e122498c0e50393183c5950e486180e3c997162890f2240b961a34587204ca922e38a071c28b8d105c5910e34393102cb872a3c50b1620a07302099518288941a4cb981a48484 0 (by decide +kernel) 49
private theorem h2 : ¬Fits 49 0x1f7ffffffff90 0x3f80000000000 0x2184000000000 0x2000000000040 := by
  exact walk_sound 43 _ _ _ _ 0xa8d122478a104c5121054b090e60a0d263488f0e242112a20b10146048c204c398145478d1a247961034788302820b 0 (by decide +kernel) 49
private theorem h3 : ¬Fits 49 0x1f7ffffffff90 0x3f80000000000 0x2080000000000 0x2100000000042 := by
  exact walk_sound 43 _ _ _ _ 0xe4c70d1838808144c407263c78c0e1c59230284961c20a081c2448d262470e18403931e6058a283c5981a30393243c48f1c404071c38a153040a0b12306892a38504 0 (by decide +kernel) 49
private theorem h4 : ¬Fits 49 0x1f7ffffffffb0 0x3f80000000000 0x2080000000000 0x2000000000040 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h1
  · intro e0 bit; exact h2
  · intro e0 e1 bit; exact h3
private theorem h5 : ¬Fits 49 0x1ffffffffffb0 0x3f80000000000 0x2080000000000 0x2000000000000 := by
  apply split (p:=43) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h4
private theorem h6 : ¬Fits 49 0x1fffffffffff0 0x3f80000000000 0x2000000000000 0x2000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h5
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h7 : ¬Fits 49 0x1bfffffffff60 0x3fff800000000 0x2400000000000 0x2000000000008 := by
  exact walk_sound 43 _ _ _ _ 0x2230b8d14347100a1888f2030518122050a1e448181e5440a2c3868a12484151c405131458c0b 0 (by decide +kernel) 49
private theorem h8 : ¬Fits 49 0x1bfffffffff60 0x3fc0000000000 0x2448000000000 0x2000000000008 := by
  exact walk_sound 43 _ _ _ _ 0x48a8e202469514345981420915145070e205050c122070f2c4c88b20485051e2c58c1030b880a4078e266050a2024b85223480f2c48506 0 (by decide +kernel) 49
private theorem h9 : ¬Fits 49 0x1bfffffffff60 0x3fc0000000000 0x2400000000000 0x2040000000008 := by
  exact walk_sound 43 _ _ _ _ 0x406102e34a0b1a305882254b90283450d28304082e2c51818248121e3850b1240b9616287091050b93103068822304852a5460e2030496282468c2048688123078d145470d2c2c286 0 (by decide +kernel) 49
private theorem h10 : ¬Fits 49 0x1bfffffffffe0 0x3fc0000000000 0x2400000000000 0x2000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h7
  · intro e0 bit; exact h8
  · intro e0 e1 bit; exact h9
private theorem h11 : ¬Fits 49 0x1bfffffffffe0 0x3c00000000000 0x2640000000000 0x2000000000008 := by
  exact walk_sound 44 _ _ _ _ 0xf283c689102ca0f1434a0a223030c262c40f222c70b1a4440c123cb911e385860a4c8081248b89142479512345051054a092c5cc0a2c5480620586151c2c88d2a3c6080c2c617284c6091e3098d142c3142e404082a3048b1630417143461526247961a249882c247951818287 0 (by decide +kernel) 49
private theorem h12 : ¬Fits 49 0x1bfffffffffe0 0x3c00000000000 0x2400000000000 0x2200000000008 := by
  exact walk_sound 44 _ _ _ _ 0x2c2c58c283050f2c1c4911a2858b181c414162448f14207961644b89101c89824289071a2c7981044c0a26603890c58a97305068a0c487062e2c38e143049128288091a5488d1634a8a0e5c6871c2438b123c5101a54586103c4922c2c50d0c3c60a2c4cb0b12485892e2868b14406090c3c68d2030487125860b1434496141860b2258494303850f1c6050d3028514161838c302c61018504860e1c3143028405 0 (by decide +kernel) 49
private theorem h13 : ¬Fits 49 0x1bffffffffff0 0x3c00000000000 0x2400000000000 0x2000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h10
  · intro e0 bit; exact h11
  · intro e0 e1 bit; exact h12
private theorem h14 : ¬Fits 49 0x1fffffffffff0 0x3c00000000000 0x2400000000000 0x2000000000000 := by
  apply split (p:=46) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h13
private theorem h15 : ¬Fits 49 0x1fffffffffff8 0x3c00000000000 0x2000000000000 0x2000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h6
  · intro e0 bit; exact h14
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h16 : ¬Fits 49 0x1ffffffffffe0 0x3760000000000 0x2800000000000 0x2000000000000 := by
  exact walk_sound 45 _ _ _ _ 0xa3034607182c88d263868b0c4c6951c48616123878c28389182c3c5112c30a091e6050726386981228b8d1260b8b105070d24284951c384862844a131838c09103068c123070c283430c1e2890b2450407224cc071638806121c7921a1cb8b102c4930e38a890e50b0d303068e1e40612183c691261c5961c50505 0 (by decide +kernel) 49
private theorem h17 : ¬Fits 49 0x1ffffffffffe0 0x3600000000000 0x2a80000000000 0x2000000000000 := by
  exact walk_sound 45 _ _ _ _ 0x305878b1434688123060a2448508303458d2a2c487164c6081a446111a5440b1238c091c286142c38813161c2941e24696181c70e18407160e144951634a8c0a446872a2c395125080e123ca921c5438d202460822487982634809143cc0a104078d163c6171c5cb961014c121e4c7941a2470c123c6951214992223c4902a2c386 0 (by decide +kernel) 49
private theorem h18 : ¬Fits 49 0x1dfffffffffc0 0x37b0000000000 0x2800000000014 0x2200000000000 := by
  exact walk_sound 43 _ _ _ _ 0x20b182c5c68f0e44a8c165c50d205c3951628a8b0e2078d243c611142048e1a2488f2c5c693202880c2c2c38c1a1c787245c4880e34b891c3ca0c101c59712386882e305912a585902860506 0 (by decide +kernel) 49
private theorem h19 : ¬Fits 49 0x1dfffffffffc0 0x3600000000000 0x2940000000014 0x2200000000000 := by
  exact walk_sound 43 _ _ _ _ 0x142c30689163440a1a5058a245c5080c38606283c58914546922e3830d123880c2240609105ca8d14345971420893163098b102c58820305162e24307 0 (by decide +kernel) 49
private theorem h20 : ¬Fits 49 0x1dfffffffffc0 0x3600000000000 0x2800000000014 0x2310000000000 := by
  exact walk_sound 43 _ _ _ _ 0x186950c5851616186121c4060a163c3881e303941e4ca981018c0b103050f1e5c50c2a20389 0 (by decide +kernel) 49
private theorem h21 : ¬Fits 49 0x1dfffffffffe0 0x3600000000000 0x2800000000014 0x2200000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h18
  · intro e0 bit; exact h19
  · intro e0 e1 bit; exact h20
private theorem h22 : ¬Fits 49 0x1ffffffffffe0 0x3600000000000 0x2800000000000 0x2200000000000 := by
  apply split (p:=45) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h21
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h23 : ¬Fits 49 0x1fffffffffff0 0x3600000000000 0x2800000000000 0x2000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h16
  · intro e0 bit; exact h17
  · intro e0 e1 bit; exact h22
private theorem h24 : ¬Fits 49 0x1ffffffffffd0 0x3180000000000 0x2d00000000000 0x2000000000000 := by
  exact walk_sound 45 _ _ _ _ 0x58f1e2c70c1e1ca1812245881a604071438b951c2888d1228c0b10487891c6048a1e34b0a2a2c3842624998223858a1a54590141c9980e5460b2c2880e1a5c78e18305101e2440a1a24694122068d165cb0c2444c090834412124c884124478c1c44b09105470e262c386 0 (by decide +kernel) 49
private theorem h25 : ¬Fits 49 0x1ffffffffffd0 0x3000000000000 0x2d68000000000 0x2000000000000 := by
  exact walk_sound 45 _ _ _ _ 0x3c88f123498c1e6080f182c7121034b8b082888f1c3c40b242c618265c80d16105090c604042224b0c124c4951a2c4881e289172a283162e443043028b14204c78e24308932c2458f16109972a306921440b8a1c485112e1031720602181424407 0 (by decide +kernel) 49
private theorem h26 : ¬Fits 49 0x1ffffffffffd0 0x3000000000000 0x2d00000000000 0x2100000000000 := by
  exact walk_sound 45 _ _ _ _ 0x152c3c9102430a8a103468c182c817283850d10544071634388143068b1a549870c248951c2058e1654513225c60d103cb8f2260407123440e1e248142030c151e5c40c16284081a58a13303c50b123870e1030911121c304 0 (by decide +kernel) 49
private theorem h27 : ¬Fits 49 0x1fffffffffff0 0x3000000000000 0x2d00000000000 0x2000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h24
  · intro e0 bit; exact h25
  · intro e0 e1 bit; exact h26
private theorem h28 : ¬Fits 49 0x1ffffffffffe0 0x3300000000000 0x2800000000000 0x2400000000000 := by
  exact walk_sound 45 _ _ _ _ 0x2e50b0d24246871818518122cb8d124430b142c7111250c0f2e30507303850b282438f165449814184141650c0e2020708162460d102cb09184058a0c38817102c812143c80b2228718162488d183c9970c247892c2450c203080d101cb10123868b103468a1444817121ca8d143cb0a103890f203c609204068e22604071c50c0a0e2c7072248588161ca973024305 0 (by decide +kernel) 49
private theorem h29 : ¬Fits 49 0x1ffffffffffe0 0x3000000000000 0x2a80000000000 0x2400000000000 := by
  exact walk_sound 45 _ _ _ _ 0xd205868d122490a0e586091e60487102cb1014386151220293182c614142480b1c28a09122050c2c248981a3c608103450d30304850e48b971e2c50b122060d124060e1e4c5080a2c58c1a5458a2634b121c3c798122070d1640b0b123860b1858485142c7941a20386 0 (by decide +kernel) 49
private theorem h30 : ¬Fits 49 0x1ffffffffffe0 0x3000000000000 0x2800000000000 0x2640000000000 := by
  exact walk_sound 45 _ _ _ _ 0xc0a48805122c68c2c60c0c1638994262c493122c5902c2c4881434b0a123050f28284882858714284c78e282c495162478a0a20310265c70d1618c0b1a309890c2090c1a4c68b2c34c0e12507151a2090912204181618287 0 (by decide +kernel) 49
private theorem h31 : ¬Fits 49 0x1fffffffffff0 0x3000000000000 0x2800000000000 0x2400000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h28
  · intro e0 bit; exact h29
  · intro e0 e1 bit; exact h30
private theorem h32 : ¬Fits 49 0x1fffffffffff8 0x3000000000000 0x2800000000000 0x2000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h23
  · intro e0 bit; exact h27
  · intro e0 e1 bit; exact h31
private theorem h33 : ¬Fits 49 0x1fffffffffffc 0x3000000000000 0x2000000000000 0x2000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h15
  · intro e0 bit; exact h32
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h34 : ¬Fits 49 0x1fffffffffffe 0x2000000000000 0x2000000000000 0x2000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h33
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬TargetSums.Avoidable 49 3 := initial h34
end KardashevGuided49

namespace IntervalBounds
theorem forced_49 : ¬TargetSums.Avoidable 49 3 := KardashevGuided49.result
end IntervalBounds


namespace KardashevGuided50
open KardashevSum
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 50 0x3ffffffffffb0 0x7ffc000000000 0x4000000000000 0x4000000000000 := by
  exact walk_sound 46 _ _ _ _ 0xa0e28604131e5448f2214b8e0860804245888f261c7092044a8928205041250c121c34c09265050d32205121c3cb840a24391241480f2c108181a40c131250a902460391101049210588140a10a11142c40a1c4c38d08247880a2c80d0a286921a28591104440b221048a1a38c88242838a2210c0e203c38e14103982a147971610b0c 0 (by decide +kernel) 50
private theorem h1 : ¬Fits 50 0x3efffffffff90 0x7ff8000000000 0x4100000000000 0x4000000000040 := by
  exact walk_sound 44 _ _ _ _ 0x30b95124871030285931a28519162068d2c3c88d1220c0a1c506072c1c9101a58890166498e1e44c072a3cc0b14487911c60b8d262c3961a48a8e0e4070a1c3440a164040e10509960e5478a164c4180e50a8c165440d1c505181c48484 0 (by decide +kernel) 50
private theorem h2 : ¬Fits 50 0x3efffffffff90 0x7f00000000000 0x4308000000000 0x4000000000040 := by
  exact walk_sound 44 _ _ _ _ 0x2c304891a2840a282081414243991838697124440c141061120286891a4498722506121e3068f2e20788302820b 0 (by decide +kernel) 50
private theorem h3 : ¬Fits 50 0x3efffffffff90 0x7f00000000000 0x4100000000000 0x4200000000042 := by
  exact walk_sound 44 _ _ _ _ 0x265078e183c8081c2ca080e307082a346071a40b0c26645092430415103848c1a3c80f1c50610181c70f284cc0b144040b3034b0d0e1ca121e2478e222c407165ca163230b8b1234a0f2438504 0 (by decide +kernel) 50
private theorem h4 : ¬Fits 50 0x3efffffffffb0 0x7f00000000000 0x4100000000000 0x4000000000040 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h1
  · intro e0 bit; exact h2
  · intro e0 e1 bit; exact h3
private theorem h5 : ¬Fits 50 0x3ffffffffffb0 0x7f00000000000 0x4100000000000 0x4000000000000 := by
  apply split (p:=44) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h4
private theorem h6 : ¬Fits 50 0x3fffffffffff0 0x7f00000000000 0x4000000000000 0x4000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h5
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h7 : ¬Fits 50 0x37fffffffff60 0x7fff000000000 0x4800000000000 0x4000000000008 := by
  exact walk_sound 44 _ _ _ _ 0x151a348051e1888a263071812206971e409910a3cc912c286162828b8e1e244881a208962a24b851a249882c144951260897245090f18405132458c8b 0 (by decide +kernel) 50
private theorem h8 : ¬Fits 50 0x37fffffffff60 0x7f80000000000 0x4890000000000 0x4000000000008 := by
  exact walk_sound 44 _ _ _ _ 0x5860d1238599143458c282c5081458a8f1c38a17183c488223c90b1e34a8c141468c1c3040c2a202881a4078c246458d2840485284468b282490f2830506 0 (by decide +kernel) 50
private theorem h9 : ¬Fits 50 0x37fffffffff60 0x7f80000000000 0x4800000000000 0x4080000000008 := by
  exact walk_sound 44 _ _ _ _ 0x81e548092e64b0c122c60c1620a171260b8d14546081c5458b20606091e4c78e2e2c48c30586101c244141e3070a1c4c6090a6080c1c5c6092a2c68a205c688243078d204490e302c286 0 (by decide +kernel) 50
private theorem h10 : ¬Fits 50 0x37fffffffffe0 0x7f80000000000 0x4800000000000 0x4000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h7
  · intro e0 bit; exact h8
  · intro e0 e1 bit; exact h9
private theorem h11 : ¬Fits 50 0x37fffffffffe0 0x7800000000000 0x4c80000000000 0x4000000000008 := by
  exact walk_sound 45 _ _ _ _ 0x5ca8f1c2840b20385162c2890c0c30a0d103cb8b262ca92103048f2e6090c1c2c3052e48a151024a151228b8c2a3828a20487892a5091630647921234c852258805205c5112c3cc0e1650a90304c78d162030b1a549981c4c6091c3cc0d1448a901040a0c123c58c10406161a58798123c5151a249142a247941818287 0 (by decide +kernel) 50
private theorem h12 : ¬Fits 50 0x37fffffffffe0 0x7800000000000 0x4800000000000 0x4400000000008 := by
  exact walk_sound 45 _ _ _ _ 0x5478e2e38614242858e0e2490d143ca8c0e20615182480f142078f1638b89101cb962a3068e0e385912020696142c80c2c643890c2c896325480a0c346170c2c38e1430b94302c50b1824696223458d30283951a1c88e1630b8a14389122c5c586103cb8b143430f185c68c162458e1248b98143888a28284862e4830d26304872e3490b143c497141860f225c48b305870a123858c282c50e1c28512161838f2c6058f20349890c546143028405 0 (by decide +kernel) 50
private theorem h13 : ¬Fits 50 0x37ffffffffff0 0x7800000000000 0x4800000000000 0x4000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h10
  · intro e0 bit; exact h11
  · intro e0 e1 bit; exact h12
private theorem h14 : ¬Fits 50 0x3fffffffffff0 0x7800000000000 0x4800000000000 0x4000000000000 := by
  apply split (p:=47) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h13
private theorem h15 : ¬Fits 50 0x3fffffffffff8 0x7800000000000 0x4000000000000 0x4000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h6
  · intro e0 bit; exact h14
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h16 : ¬Fits 50 0x3ffffffffffe0 0x6ec0000000000 0x5000000000000 0x4000000000000 := by
  exact walk_sound 46 _ _ _ _ 0x7142c34607182c9091a4088d1618c0b2e4c70a2c2cc091c5460b2c4cb8c222890f1840a1622645072040709305468922584922e2c40e163448f1c30b0e121869316583122634490182440c1430490184c686183c50e2c187931a203921638a9024184982a34b1316208141c2498e121c8932a1c98b26385911a3cc8c22407920e3030926207162650505 0 (by decide +kernel) 50
private theorem h17 : ¬Fits 50 0x3ffffffffffe0 0x6c00000000000 0x5500000000000 0x4000000000000 := by
  exact walk_sound 46 _ _ _ _ 0x5951460b96182850b20204951e284971420c8c163898b121c6141a207171860a92102c48e1050c081430793244c611161c2951c24893181c70e184c9970e1468d0e3458a123c2920a402912438a102a4ca8e0a54a0c1038a8d16285891c4448a1e585081e3c58c183878d2c34a880a3cc1024602961a247081c24813121471028448092c2c386 0 (by decide +kernel) 50
private theorem h18 : ¬Fits 50 0x3ffffffffffe0 0x6c00000000000 0x5000000000000 0x4400000000000 := by
  exact walk_sound 46 _ _ _ _ 0xc263c413243468b1e4860e224850b301c41016406153220314182088c142c7942a2880f2c20389305c80e123440a2a3050d16545080c2c606285458918506992a5090d124458c2248609105868a2054508242858e145c5882234a8b1060b8a165871330243071e58c081e1cb12162c510301cc1714445071038712142048e1a24590303880a1c3490b0e306871458a1812203921c3898c10587103030a0d2240a9020388173228305 0 (by decide +kernel) 50
private theorem h19 : ¬Fits 50 0x3fffffffffff0 0x6c00000000000 0x5000000000000 0x4000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h16
  · intro e0 bit; exact h17
  · intro e0 e1 bit; exact h18
private theorem h20 : ¬Fits 50 0x3ffffffffffd0 0x6300000000000 0x5a00000000000 0x4000000000000 := by
  exact walk_sound 46 _ _ _ _ 0x305901e3c70d181c88f242458d1620914101c50f165470a223448c2a2c4181a2468c2e5448a225860d2e28b8b0e10b93323858a18448962a3058a0e4c5872c30495244c6962e3890f2444488182848a2a2440e2e2c79718387121650c89084c7132a3c488264860e30544881a4870c1210a0e2a2c386 0 (by decide +kernel) 50
private theorem h21 : ¬Fits 50 0x3ffffffffffd0 0x6000000000000 0x5ad0000000000 0x4000000000000 := by
  exact walk_sound 46 _ _ _ _ 0x20488091a5060d182040c1654c982e3420a2240a8f1034612184c5183238c141a105090c18c841430799305c89028402161a242142650c16124cb950c5890c2e1030a122c6152e5078e1c1880f3238b89183020b24606142c54a8f242880c143898a18585040c5c613203c7981424407 0 (by decide +kernel) 50
private theorem h22 : ¬Fits 50 0x3ffffffffffd0 0x6000000000000 0x5a00000000000 0x4200000000000 := by
  exact walk_sound 46 _ _ _ _ 0x100c203932e3090b14185081a3068b184490714344171a1c70f0e2050e2e2c710241c309245850d1038a96144c8982e3840d30408932a64407125870f125c6102844a8c3064b93301c88c16286151a20b942e48c973030589263870e1044992121c304 0 (by decide +kernel) 50
private theorem h23 : ¬Fits 50 0x3fffffffffff0 0x6000000000000 0x5a00000000000 0x4000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h20
  · intro e0 bit; exact h21
  · intro e0 e1 bit; exact h22
private theorem h24 : ¬Fits 50 0x3ffffffffffe0 0x6600000000000 0x5000000000000 0x4800000000000 := by
  exact walk_sound 46 _ _ _ _ 0x60d0e50c8c2e4c5092c28606203448b203048d122c51722249962e18b8c141c98d14307090e408161234b0a0c206123064510103480b122460c1040c09185868a0c38798102c5902a64a961a30589243460c2e1848e26344941a28609203cb0d101c88e123ca8b102c68a16508152e64c090e5ca132c2c68a1e34b8a1020c0d26304953034a94245859132203901c20597141cc0b0e4478b103c915225851518606973224305 0 (by decide +kernel) 50
private theorem h25 : ¬Fits 50 0x3ffffffffffe0 0x6000000000000 0x5500000000000 0x4800000000000 := by
  exact walk_sound 46 _ _ _ _ 0x1222388091a347091834507283848c1658999121c414162468a243879812202932830590165450920547102a40a85102860a2c308991a286082a3850a20304850e388171a3858e1e2440a183449114388141420291163069716288151e3878d1838689102868b28585891c3858e162428f182c5161a20386 0 (by decide +kernel) 50
private theorem h26 : ¬Fits 50 0x3ffffffffffe0 0x6000000000000 0x5000000000000 0x4c80000000000 := by
  exact walk_sound 46 _ _ _ _ 0xb8622385892620612285498d182c795282c48c285058b204c5891028594304448e1c604882a5c70d1e2860e28547092c2c48b141440622349181c34586263868d1850486104460d1c4868b2450c8c12387171a2070a1a207951618287 0 (by decide +kernel) 50
private theorem h27 : ¬Fits 50 0x3fffffffffff0 0x6000000000000 0x5000000000000 0x4800000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h24
  · intro e0 bit; exact h25
  · intro e0 e1 bit; exact h26
private theorem h28 : ¬Fits 50 0x3fffffffffff8 0x6000000000000 0x5000000000000 0x4000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h19
  · intro e0 bit; exact h23
  · intro e0 e1 bit; exact h27
private theorem h29 : ¬Fits 50 0x3fffffffffffc 0x6000000000000 0x4000000000000 0x4000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h15
  · intro e0 bit; exact h28
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h30 : ¬Fits 50 0x3fffffffffffe 0x4000000000000 0x4000000000000 0x4000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h29
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬TargetSums.Avoidable 50 3 := initial h30
end KardashevGuided50

namespace IntervalBounds
theorem forced_50 : ¬TargetSums.Avoidable 50 3 := KardashevGuided50.result
end IntervalBounds


namespace KardashevGuided51
open KardashevSum
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 51 0x7ffffffffffb0 0xfff8000000000 0x8000000000000 0x8000000000000 := by
  exact walk_sound 47 _ _ _ _ 0x1c54817261cc9524108173244c961e3c9871c249942240687322050528649900a2040726505052e24c102648a070a44296305c4851a447190e244912620b101c1cc88244c50b082c38a1644208142068512349871e509911e40409222851228148071e2851232107981a10b8c 0 (by decide +kernel) 51
private theorem h1 : ¬Fits 51 0x7dfffffffff90 0xfff0000000000 0x8200000000000 0x8000000000040 := by
  exact walk_sound 45 _ _ _ _ 0x4c6193054714242ca10142860b102c9102c3c98d122c78e165c5091e4858e103c895181c90d223838c0e50c0f20385931858b871e1cb8b144c60f2458c911a38a0b0e489902e34c0e0e405181a203912a344161e2050c285c399162068720587172044484 0 (by decide +kernel) 51
private theorem h2 : ¬Fits 51 0x7dfffffffff90 0xfe00000000000 0x8610000000000 0x8000000000040 := by
  exact walk_sound 45 _ _ _ _ 0x3034489182840a2220a9514243982a38c09284c6882648b842464b101a34490284438a2a2498f1a306902e20789282820b 0 (by decide +kernel) 51
private theorem h3 : ¬Fits 51 0x7dfffffffff90 0xfe00000000000 0x8200000000000 0x8400000000042 := by
  exact walk_sound 45 _ _ _ _ 0x192028707183c8082034a15101c70d103c68d2c30399244c5092638410183848b1a3488b2a2c70c181cc8f322c512305870f1c1c6182a487891638a0e1c203903230a8b123480f2c38504 0 (by decide +kernel) 51
private theorem h4 : ¬Fits 51 0x7dfffffffffb0 0xfe00000000000 0x8200000000000 0x8000000000040 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h1
  · intro e0 bit; exact h2
  · intro e0 e1 bit; exact h3
private theorem h5 : ¬Fits 51 0x7ffffffffffb0 0xfe00000000000 0x8200000000000 0x8000000000000 := by
  apply split (p:=45) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h4
private theorem h6 : ¬Fits 51 0x7fffffffffff0 0xfe00000000000 0x8000000000000 0x8000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h5
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h7 : ¬Fits 51 0x6ffffffffff60 0xfffe000000000 0x9000000000000 0x8000000000008 := by
  exact walk_sound 45 _ _ _ _ 0x131a34985223cc8c1848c89104c9111430b903044a08225c7111c304120a3c885286430c3050a8b 0 (by decide +kernel) 51
private theorem h8 : ¬Fits 51 0x6ffffffffff60 0xff00000000000 0x9120000000000 0x8000000000008 := by
  exact walk_sound 45 _ _ _ _ 0x40b8f18246892e2890d184458a1040a972c58712305c60c12209142c4c78c284c505143460d1034716101498f1860993202480c245488d1244610224c506 0 (by decide +kernel) 51
private theorem h9 : ¬Fits 51 0x6ffffffffff60 0xff00000000000 0x9000000000000 0x8100000000008 := by
  exact walk_sound 45 _ _ _ _ 0x1848b992e3070d322458f122c4082e24c90166068a2c286881e3050b16646091e5478a322c48f2e3448d1e40709106078c1a3c90c1214b8e183888c122cb091a307131a20791144c7142e2c286 0 (by decide +kernel) 51
private theorem h10 : ¬Fits 51 0x6ffffffffffe0 0xff00000000000 0x9000000000000 0x8000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h7
  · intro e0 bit; exact h8
  · intro e0 e1 bit; exact h9
private theorem h11 : ¬Fits 51 0x6ffffffffffe0 0xf000000000000 0x9900000000000 0x8000000000008 := by
  exact walk_sound 46 _ _ _ _ 0x141e5880d203440b224050e282898c0c28a8e103cb8b2e2c69510304902e646191c2c3052254808122088d2a2451118209130a4c70c1c5cc962a304142e1479032385903050791182030c1a2ca8822645941824714323450e2c4041028304931e507882c5c6902458c09243c98e1a2491712407981818287 0 (by decide +kernel) 51
private theorem h12 : ¬Fits 51 0x6ffffffffffe0 0xf000000000000 0x9000000000000 0x8800000000008 := by
  exact walk_sound 46 _ _ _ _ 0x30347911e3088f1438607126458a203c60710586091a3c5081e6058c2a24407325870c0e3c58d3220c8d3228894261c4862634a0d1c2830d1e6030b0e58b8c1424c19142c48d285c693142c58d3228396121c88e0e2c7191428819161840e282858d0c406171a28895162458f1248a19145068a2a284861e3031522304872a30491122c50d302830c1e60490305c78a124458d282c50e1a28516161838c1c645992030a890c2ca153228405 0 (by decide +kernel) 51
private theorem h13 : ¬Fits 51 0x6fffffffffff0 0xf000000000000 0x9000000000000 0x8000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h10
  · intro e0 bit; exact h11
  · intro e0 e1 bit; exact h12
private theorem h14 : ¬Fits 51 0x7fffffffffff0 0xf000000000000 0x9000000000000 0x8000000000000 := by
  apply split (p:=48) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h13
private theorem h15 : ¬Fits 51 0x7fffffffffff8 0xf000000000000 0x8000000000000 0x8000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h6
  · intro e0 bit; exact h14
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h16 : ¬Fits 51 0x7ffffffffffe0 0xdd80000000000 0xa000000000000 0x8000000000000 := by
  exact walk_sound 47 _ _ _ _ 0x3ca921a30389222c70d265068b0c48695323c515166048d1c30596303c88c144c78c2c605071c408091e249961a5ca98322c4141c40a0a12407181c243111a50a8c1c304881a3cb0c122c7951a1868c2a5478a1c40b061e586880e4ca8e304468e22403090e3cb8d2a64588222c9862050a982050b962224b071844790224870d2a249161e50505 0 (by decide +kernel) 51
private theorem h17 : ¬Fits 51 0x7ffffffffffe0 0xd800000000000 0xaa00000000000 0x8000000000000 := by
  exact walk_sound 47 _ _ _ _ 0x2a38517305c60a1a384092c3c5142c284191a2c895162438a2a28411263099528205891e5cb8d14308912430913161c296182450d181c78e18407160e1458d123cb8c0a3c593165cb911244594201c4871e5c910301c69512304162a2c50d1234a091430c0a104878f164c6161c4079710146081e409931464689182848f1a644852614c1118487892a604922e2c386 0 (by decide +kernel) 51
private theorem h18 : ¬Fits 51 0x77fffffffffc0 0xdec0000000000 0xa000000000014 0x8800000000000 := by
  exact walk_sound 45 _ _ _ _ 0x38c17322c6880e44b8c2e1cc8a323868f2c283901828b0b0e20591203c61314204901a44589222cb15322c995202868e185c587164438b221c919122058f324470f28546081e4cb19223848e222060d284c88e1e48506 0 (by decide +kernel) 51
private theorem h19 : ¬Fits 51 0x77fffffffffc0 0xd800000000000 0xa500000000014 0x8800000000000 := by
  exact walk_sound 45 _ _ _ _ 0x2838b98223848c123440a2c3850918505080c3858a0c5088b123090d2a5890c1a24b8b183490c1220a9718345192064508323c58e2c2c40d14585881c305123224307 0 (by decide +kernel) 51
private theorem h20 : ¬Fits 51 0x77fffffffffc0 0xd800000000000 0xa000000000014 0x8c40000000000 := by
  exact walk_sound 45 _ _ _ _ 0x7902e3cc0b1848716262868f0e206910e545131018c95103050f1e5850f3020389 0 (by decide +kernel) 51
private theorem h21 : ¬Fits 51 0x77fffffffffe0 0xd800000000000 0xa000000000014 0x8800000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h18
  · intro e0 bit; exact h19
  · intro e0 e1 bit; exact h20
private theorem h22 : ¬Fits 51 0x7ffffffffffe0 0xd800000000000 0xa000000000000 0x8800000000000 := by
  apply split (p:=47) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h21
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h23 : ¬Fits 51 0x7fffffffffff0 0xd800000000000 0xa000000000000 0x8000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h16
  · intro e0 bit; exact h17
  · intro e0 e1 bit; exact h22
private theorem h24 : ¬Fits 51 0x7ffffffffffd0 0xc600000000000 0xb400000000000 0x8000000000000 := by
  exact walk_sound 47 _ _ _ _ 0x64b8f223868e0e54692123c60b1040c880e2880c28345101a2470a1620b0d1238b09143840c1a38516302c384205080f123050d2448b172c3058a0e445872c30796304c6962e385941c48c91122050c182458b2c244101a2c40b2e3080b1e58484082cc111e4891618307182e2440d24388892c2c386 0 (by decide +kernel) 51
private theorem h25 : ¬Fits 51 0x7ffffffffffd0 0xc000000000000 0xb5a0000000000 0x8000000000000 := by
  exact walk_sound 47 _ _ _ _ 0xf325c7891a4c60d2030808182c78f10645841454795243c4112e4c90d2634819163420a1218a0c263058414608902420a8d0c20a860850b8c1828c952860b0b1a60b1120208982c286951e3878e1818718122480c285cb99242860b1e2859314642061c64613203c5981424407 0 (by decide +kernel) 51
private theorem h26 : ¬Fits 51 0x7ffffffffffd0 0xc000000000000 0xb400000000000 0x8400000000000 := by
  exact walk_sound 47 _ _ _ _ 0x304062864612322c90c103450f182ca95302c50d105c7071c64b881434c8b225c9870c248171a3c40e165c5132064c0f1030a0b2444618101c48e1e34709184c90f2844a941e64392182c50c1c20698245880c1624c0f1c2870d103cb93121c304 0 (by decide +kernel) 51
private theorem h27 : ¬Fits 51 0x7fffffffffff0 0xc000000000000 0xb400000000000 0x8000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h24
  · intro e0 bit; exact h25
  · intro e0 e1 bit; exact h26
private theorem h28 : ¬Fits 51 0x7ffffffffffe0 0xcc00000000000 0xa000000000000 0x9000000000000 := by
  exact walk_sound 47 _ _ _ _ 0x112860a12125c38c0c288091658609225058a2244493305870c141ca0e14347090e3c7173024816141840d245068b106070b122460c1030a89183c68a0c2870f2e2058d1a2888c16447061c2c4961e3070b321848f1c24c121a30a1022646880e486091c38588203451032243932e3450f2e2840d205890f182458a2034b942c2038c2020619141c50e0e44c8b10447992024305 0 (by decide +kernel) 51
private theorem h29 : ¬Fits 51 0x7ffffffffffe0 0xc000000000000 0xaa00000000000 0x9000000000000 := by
  exact walk_sound 47 _ _ _ _ 0x2a4c6101234a8d122ca0a0e546091e384871024c0d144070f2e244051e5460b202cb0a124058e2e20b09102450c1a5490d1e3040822288111824287185c48d123858f1a244181a2490c1640b0a10146951830b8b1440696183880f1864589102860b2c60589143058e16242891c305161a20386 0 (by decide +kernel) 51
private theorem h30 : ¬Fits 51 0x7ffffffffffe0 0xc000000000000 0xa000000000000 0x9900000000000 := by
  exact walk_sound 47 _ _ _ _ 0x78e3244418185c48b1a5070c1660a062a2c48d2a2458c1658597122050e2a348891c3c88a1220b161c40a8a16246952c3c497162478a0a2030c302c9993024586282c68e2a24308223069128345952c40490225c688124081732207961618287 0 (by decide +kernel) 51
private theorem h31 : ¬Fits 51 0x7fffffffffff0 0xc000000000000 0xa000000000000 0x9000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h28
  · intro e0 bit; exact h29
  · intro e0 e1 bit; exact h30
private theorem h32 : ¬Fits 51 0x7fffffffffff8 0xc000000000000 0xa000000000000 0x8000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h23
  · intro e0 bit; exact h27
  · intro e0 e1 bit; exact h31
private theorem h33 : ¬Fits 51 0x7fffffffffffc 0xc000000000000 0x8000000000000 0x8000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h15
  · intro e0 bit; exact h32
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h34 : ¬Fits 51 0x7fffffffffffe 0x8000000000000 0x8000000000000 0x8000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h33
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬TargetSums.Avoidable 51 3 := initial h34
end KardashevGuided51

namespace IntervalBounds
theorem forced_51 : ¬TargetSums.Avoidable 51 3 := KardashevGuided51.result
end IntervalBounds


namespace KardashevGuided52
open KardashevSum
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 52 0xfffffffffffb0 0x1fff0000000000 0x10000000000000 0x10000000000000 := by
  exact walk_sound 48 _ _ _ _ 0xf2848c961e3481132142192864a891e50411085c88828483972c3c7930e388843024b111a4c719102820e1a14a892250a0d2240693285450a3464788201498726486982c649902c2420d2e6438d222020f2410a072c142190e3490926285881a48a8d0a2868f1034690082469320349121e2870e123c8071e2c5092068493202c6872a20407282498432144972210c0c 0 (by decide +kernel) 52
private theorem h1 : ¬Fits 52 0xfbfffffffff90 0x1ffe0000000000 0x10400000000000 0x10000000000040 := by
  exact walk_sound 46 _ _ _ _ 0x152c3cd141c3890c282859516285141620910284cb8d124041814387083260607123070e0e34a8e163c70f226438c12507941e5458a2c3c88f3428694262c38d2640c111a64717202880d102038e141c8072c283881448b0f0e205932828c082c3c393185471120585982248484 0 (by decide +kernel) 52
private theorem h2 : ¬Fits 52 0xfbfffffffff90 0x1fc00000000000 0x10c20000000000 0x10000000000040 := by
  exact walk_sound 46 _ _ _ _ 0xc0c1238497142078a1e2079514243992e586920e5068e10649891064b10143449028483911268b0e225478d1c30c081e6468c302820b 0 (by decide +kernel) 52
private theorem h3 : ¬Fits 52 0xfbfffffffff90 0x1fc00000000000 0x10400000000000 0x10800000000042 := by
  exact walk_sound 46 _ _ _ _ 0xb3250d10204838c1e404111a5840718384151820712181ca91262848c28406881e5c7091620698203878d103490c0e50795286458a1a6068d10306880e48c16263c48f1a5471116203951664616162460d202c88f2638504 0 (by decide +kernel) 52
private theorem h4 : ¬Fits 52 0xfbfffffffffb0 0x1fc00000000000 0x10400000000000 0x10000000000040 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h1
  · intro e0 bit; exact h2
  · intro e0 e1 bit; exact h3
private theorem h5 : ¬Fits 52 0xfffffffffffb0 0x1fc00000000000 0x10400000000000 0x10000000000000 := by
  apply split (p:=46) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h4
private theorem h6 : ¬Fits 52 0xffffffffffff0 0x1fc00000000000 0x10000000000000 0x10000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h5
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h7 : ¬Fits 52 0xdffffffffff60 0x1fffc000000000 0x12000000000000 0x10000000000008 := by
  exact walk_sound 46 _ _ _ _ 0x122a2850d2014a111450612322440d0a5c90a2a28c0a2a20b181c14691244061322345121a54c0c3230b0b 0 (by decide +kernel) 52
private theorem h8 : ¬Fits 52 0xdffffffffff60 0x1fe00000000000 0x12240000000000 0x10000000000008 := by
  exact walk_sound 46 _ _ _ _ 0x48c981e3848d12605131a34a8b1420a953028c8e1854c142c347901e2440c303858e1e3cb0c141498f162cc0a10287171014417145478c2e50809242c896263c88d166448f3030506 0 (by decide +kernel) 52
private theorem h9 : ¬Fits 52 0xdffffffffff60 0x1fe00000000000 0x12000000000000 0x10200000000008 := by
  exact walk_sound 46 _ _ _ _ 0xb911c3888d2a68a0b225448b1040b173068b0d1460a1722405082228b8b243cc0c123ca8f18645891438a9012385181c2440e2e5858c1a2ca0c1214518203081818248962e2458d1838c0d103c7882258716322c286 0 (by decide +kernel) 52
private theorem h10 : ¬Fits 52 0xdffffffffffe0 0x1fe00000000000 0x12000000000000 0x10000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h7
  · intro e0 bit; exact h8
  · intro e0 e1 bit; exact h9
private theorem h11 : ¬Fits 52 0xdffffffffffe0 0x1e000000000000 0x13200000000000 0x10000000000008 := by
  exact walk_sound 47 _ _ _ _ 0x40b90263061512205971c287951450606145870814605941628a8818248102e60c8e161828e2020808124498914305141e2448c20343183258698103c8191c2cb8e2024688123c71716203151c2c6152e688951824a0e185068a2040d182e4041022546091c30a8b103080d1c44a89243c5101a2471912407151818287 0 (by decide +kernel) 52
private theorem h12 : ¬Fits 52 0xdffffffffffc0 0x1ef00000000000 0x12000000000000 0x11000000000008 := by
  exact walk_sound 46 _ _ _ _ 0x44a8d1a1880c2a2c50d202c48c2424b133428a92145c6090c3068620446090e5c989242458a1e38989141868f2250c89206080e0c28610164098b144470e1438a8b0c1c7931c2ca8f183cb090c60a892c54a0f2e68508 0 (by decide +kernel) 52
private theorem h13 : ¬Fits 52 0xdffffffffffc0 0x1e000000000000 0x12900000000000 0x11000000000008 := by
  exact walk_sound 46 _ _ _ _ 0x2434a0b242830f1a5030b0e5c80c1824a1634308091a60614142ca9816645072840391182838b1e30511205ca99302c308 0 (by decide +kernel) 52
private theorem h14 : ¬Fits 52 0xdffffffffffc0 0x1e000000000000 0x12000000000000 0x11880000000008 := by
  exact walk_sound 46 _ _ _ _ 0xb0b1c6078c243c50e1c1c4891828696181c4181e2480d142078e1644b09101c898345c7110e3c58d18206113228795261c486 0 (by decide +kernel) 52
private theorem h15 : ¬Fits 52 0xdffffffffffe0 0x1e000000000000 0x12000000000000 0x11000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h12
  · intro e0 bit; exact h13
  · intro e0 e1 bit; exact h14
private theorem h16 : ¬Fits 52 0xdfffffffffff0 0x1e000000000000 0x12000000000000 0x10000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h10
  · intro e0 bit; exact h11
  · intro e0 e1 bit; exact h15
private theorem h17 : ¬Fits 52 0xffffffffffff0 0x1e000000000000 0x12000000000000 0x10000000000000 := by
  apply split (p:=49) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h16
private theorem h18 : ¬Fits 52 0xffffffffffff8 0x1e000000000000 0x10000000000000 0x10000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h6
  · intro e0 bit; exact h17
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h19 : ¬Fits 52 0xfffffffffffc0 0x1bfd8000000000 0x14000000000000 0x10000000000000 := by
  exact walk_sound 47 _ _ _ _ 0xa0b204031412309981e4c6871e5cc8b10385910c4c7070c44a8b223498f1844c131c44907184430f125440f2c44a0a 0 (by decide +kernel) 52
private theorem h20 : ¬Fits 52 0xfffffffffffc0 0x1bb00000000000 0x14a00000000000 0x10000000000000 := by
  exact walk_sound 47 _ _ _ _ 0x1a3450d2a284921a2cb971c2430f2a2c994301869522249101c4c609103ca141824490185c6861e3c50e225c30f2634407 0 (by decide +kernel) 52
private theorem h21 : ¬Fits 52 0xfffffffffffc0 0x1bb00000000000 0x14000000000000 0x10800000000000 := by
  exact walk_sound 47 _ _ _ _ 0x38b12343868c0e3859322248111a2c311286479318187171428b0b16506091a386191e4460a283c60c1850507243860e12607921e6069322589150c48b983464588 0 (by decide +kernel) 52
private theorem h22 : ¬Fits 52 0xfffffffffffe0 0x1bb00000000000 0x14000000000000 0x10000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h19
  · intro e0 bit; exact h20
  · intro e0 e1 bit; exact h21
private theorem h23 : ¬Fits 52 0xfffffffffffe0 0x1b000000000000 0x15400000000000 0x10000000000000 := by
  exact walk_sound 48 _ _ _ _ 0x595145cc8e1828a1a20204971e28a991420a8d1640b0b121c59618205141850995102c48e1c20c182028611224c68f2a245870a307091a346071c3c6112060385122438f32345131e2459232609921c50917262881626304192e5868a1c3448f262450d3260508263c80f16608981c28696202028a26309152c4c6171a2460a1c245112c544853034c9114484131e54c9a302c386 0 (by decide +kernel) 52
private theorem h24 : ¬Fits 52 0xeffffffffffc0 0x1bd80000000000 0x14000000000014 0x11000000000000 := by
  exact walk_sound 46 _ _ _ _ 0x2cc981c50d0c14203981e3038b14288103028390202890a0e208122828409183c6892064b173438910142c80d322c3901a1cc0c2c3891a12203921c3070724304072038719103038c0e5c41a30583921c50506 0 (by decide +kernel) 52
private theorem h25 : ¬Fits 52 0xeffffffffffc0 0x1b000000000000 0x14a00000000014 0x11000000000000 := by
  exact walk_sound 46 _ _ _ _ 0x161e5cc8f162470e1a2050b2e3c515165c5080c34606143490b124450d3250b9a22446892c44615283048830405091c2c9971420b13163c4971620a0f1a50588164051218588933424307 0 (by decide +kernel) 52
private theorem h26 : ¬Fits 52 0xeffffffffffc0 0x1b000000000000 0x14000000000014 0x11880000000000 := by
  exact walk_sound 46 _ _ _ _ 0x8071054a06301cc8a182c80e304c5111c1c40d181cb902a203191e20890182878c285c5103220389 0 (by decide +kernel) 52
private theorem h27 : ¬Fits 52 0xeffffffffffe0 0x1b000000000000 0x14000000000014 0x11000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h24
  · intro e0 bit; exact h25
  · intro e0 e1 bit; exact h26
private theorem h28 : ¬Fits 52 0xfffffffffffe0 0x1b000000000000 0x14000000000000 0x11000000000000 := by
  apply split (p:=48) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h27
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h29 : ¬Fits 52 0xffffffffffff0 0x1b000000000000 0x14000000000000 0x10000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h22
  · intro e0 bit; exact h23
  · intro e0 e1 bit; exact h28
private theorem h30 : ¬Fits 52 0xfffffffffffd0 0x18c00000000000 0x16800000000000 0x10000000000000 := by
  exact walk_sound 48 _ _ _ _ 0xc091e3c70e1c1c693242478b1030a880e286152c2c48c142c5161a2480a1620a1826247181228b8e183070a2e6058708504991c6448d144488c2468b181e3c58a0e4890b0e58b8c1e54b0e1a44b8d2838a8f204c90910606891e60488306480b1e60618286448408405941244209125098c203cb0910644991c3c8882c2c386 0 (by decide +kernel) 52
private theorem h31 : ¬Fits 52 0xfffffffffffd0 0x18000000000000 0x16b40000000000 0x10000000000000 := by
  exact walk_sound 48 _ _ _ _ 0x122264d141c3c48d2830794182440c165479a303420a1c3c80f10588112e389922a5c996206868e1a105090c1860b1e18484305c58c1268c9120502182e5868a2858c9514503082610b892a1031620183082044b86205878e1a386061e64495224491a1a50c17184490a203c50b2828617141030d3210890222c9111424407 0 (by decide +kernel) 52
private theorem h32 : ¬Fits 52 0xfffffffffffd0 0x18000000000000 0x16800000000000 0x10800000000000 := by
  exact walk_sound 48 _ _ _ _ 0x60895204088c16387180e2068a1e3058a1434b08303838e166040a204058e265c386125c8982e3c4101a605133240d112020795163470a324c40712387901c2488826587942444a901e68b13182c5101c646993058510162468d1c54d0f1040b14121c304 0 (by decide +kernel) 52
private theorem h33 : ¬Fits 52 0xffffffffffff0 0x18000000000000 0x16800000000000 0x10000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h30
  · intro e0 bit; exact h31
  · intro e0 e1 bit; exact h32
private theorem h34 : ¬Fits 52 0xfffffffffffe0 0x19800000000000 0x14000000000000 0x12000000000000 := by
  exact walk_sound 48 _ _ _ _ 0x203860e2e64c0c124050c0c40709165c889242458a1a344991c3c60a0e6080a185c4872038c091e5c5061050c8d1e2060d1c2c48b1a346081e6448f2a34506324068c26205951a28910162871418185892e34611265058612187191c3c50c1c587061e30b8d101c992124080b102c80a1c50b0b3068487286078d122878e302840c244c78a1824b8e1a4c996101c80c1034a0a0e3080728585881c306952024305 0 (by decide +kernel) 52
private theorem h35 : ¬Fits 52 0xfffffffffffe0 0x18000000000000 0x15400000000000 0x12000000000000 := by
  exact walk_sound 48 _ _ _ _ 0xa102a3848d1a3848d2a28396202490d2c54487104c8092028b961664798122028a18305901e645091e647161058a89324c58a1860a161a3c6082a3850e24304850e5cc16123078b1e28689105850c1a24b8c2038b0a101498d1834c0b1440c921c44792222c4882a3c58e342c48a122c70e121448e16305911a20386 0 (by decide +kernel) 52
private theorem h36 : ¬Fits 52 0xfffffffffffe0 0x18000000000000 0x14000000000000 0x13200000000000 := by
  exact walk_sound 48 _ _ _ _ 0x613122c9860a3c28d2654a161a305941e58589262458c1640295162440a1c585111238817142440c1e5c7102a5c48c1c5c60e12485891e282880c3cb14305091a30285862a306901458486104870d1c5468b24647091828c8d104079334207971618287 0 (by decide +kernel) 52
private theorem h37 : ¬Fits 52 0xffffffffffff0 0x18000000000000 0x14000000000000 0x12000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h34
  · intro e0 bit; exact h35
  · intro e0 e1 bit; exact h36
private theorem h38 : ¬Fits 52 0xffffffffffff8 0x18000000000000 0x14000000000000 0x10000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h29
  · intro e0 bit; exact h33
  · intro e0 e1 bit; exact h37
private theorem h39 : ¬Fits 52 0xffffffffffffc 0x18000000000000 0x10000000000000 0x10000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h18
  · intro e0 bit; exact h38
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h40 : ¬Fits 52 0xffffffffffffe 0x10000000000000 0x10000000000000 0x10000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h39
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬TargetSums.Avoidable 52 3 := initial h40
end KardashevGuided52

namespace IntervalBounds
theorem forced_52 : ¬TargetSums.Avoidable 52 3 := KardashevGuided52.result
end IntervalBounds


namespace KardashevGuided53
open KardashevSum
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 53 0x1fffffffffffb0 0x3ffe0000000000 0x20000000000000 0x20000000000000 := by
  exact walk_sound 49 _ _ _ _ 0x3cc92265c78d0e3c98e2c38a891e207912814b8e245c6842a6899a2c3cd072a6448e1a6840a08443982e3c9171248a122a3c80e0e24511081c708283c3930e5879a20544921a3cc87246469a26549161240c872438494142c7191e4820e082c71a1e3c290086448d283c40e222840e1e50412083420826249051c4440e2220c97341c6963414c0c 0 (by decide +kernel) 53
private theorem h1 : ¬Fits 53 0x1f7fffffffff90 0x3ffc0000000000 0x20800000000000 0x20000000000040 := by
  exact walk_sound 47 _ _ _ _ 0xb10283c496185450b2c4450a2a2c4102e547941a246911c24c8a164490b14384092a44a97181c712302498e201c79134586901c2c717341c78f2a2c516163c88b1a38a8b0e4c8992860707201cb8a26344131634411265c5910e2c9171e1c4131c38a0b3028b8e0e5060e202c696225ca182848484 0 (by decide +kernel) 53
private theorem h2 : ¬Fits 53 0x1f7fffffffff90 0x3f800000000000 0x21840000000000 0x20000000000040 := by
  exact walk_sound 47 _ _ _ _ 0x1a1824609182840c14384102e284872c3870d0e50a842264a0c2c4070d1240a920e44b9a1e3c9071a3089a10406142e2820b 0 (by decide +kernel) 53
private theorem h3 : ¬Fits 53 0x1f7fffffffff90 0x3f800000000000 0x20800000000000 0x21000000000042 := by
  exact walk_sound 47 _ _ _ _ 0x8982e4450d0e30790103c78a2e2038c1e2068d1034b8c0e40b191424a8b1a207881c245881a68b931e3880c10608072a6879a162890f286078e10387880e4cc17283c48e1e20a971c407080e389992230d0b1268d0d182490f2c38504 0 (by decide +kernel) 53
private theorem h4 : ¬Fits 53 0x1f7fffffffffb0 0x3f800000000000 0x20800000000000 0x20000000000040 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h1
  · intro e0 bit; exact h2
  · intro e0 e1 bit; exact h3
private theorem h5 : ¬Fits 53 0x1fffffffffffb0 0x3f800000000000 0x20800000000000 0x20000000000000 := by
  apply split (p:=47) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h4
private theorem h6 : ¬Fits 53 0x1ffffffffffff0 0x3f800000000000 0x20000000000000 0x20000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h5
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h7 : ¬Fits 53 0x1bffffffffff60 0x3fff8000000000 0x24000000000000 0x20000000000008 := by
  exact walk_sound 47 _ _ _ _ 0x131a2850d2014a86225851318389952e24410346460a30687171e3089328487901450508286029a0a5c3083234b0b 0 (by decide +kernel) 53
private theorem h8 : ¬Fits 53 0x1bffffffffff60 0x3fc00000000000 0x24480000000000 0x20000000000008 := by
  exact walk_sound 47 _ _ _ _ 0x122c6480e12247093228a0d1c4858a1034a99303c7121c5cd10143870f12207912c345941e3ca8c141478c1638c8a104c89810149922c5458d2c404932e5069626409112450506 0 (by decide +kernel) 53
private theorem h9 : ¬Fits 53 0x1bffffffffff60 0x3fc00000000000 0x24000000000000 0x20400000000008 := by
  exact walk_sound 47 _ _ _ _ 0x5c61a1c40695122c78916208902a5c68a2c607111420708302ca8f343049a1a28a0f143c5891e64690126878a2238488284cd17243070d1c586090a20c9424308161824c101a3860e283440f263c4192a38a94302c286 0 (by decide +kernel) 53
private theorem h10 : ¬Fits 53 0x1bffffffffffe0 0x3fc00000000000 0x24000000000000 0x20000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h7
  · intro e0 bit; exact h8
  · intro e0 e1 bit; exact h9
private theorem h11 : ¬Fits 53 0x1bffffffffffe0 0x3c000000000000 0x26400000000000 0x20000000000008 := by
  exact walk_sound 48 _ _ _ _ 0x346088d1830488164c88a2a5451618186171e2060c165458b2c206092260c191c2c305344041032204912e245122254a18283899a325848c3464606206870b305c5891e34608323c71216203161c2c794224468c123c7951a28718222088810586092a3c79816206191a386951e2468c1428b8d1238798123c8971818287 0 (by decide +kernel) 53
private theorem h12 : ¬Fits 53 0x1bffffffffffc0 0x3de00000000000 0x24000000000000 0x22000000000008 := by
  exact walk_sound 47 _ _ _ _ 0x6981a50d161a3430f185868a1a3c5892c404952628b0e14486090c386061a486090e686891e5458a1e40c89141868e2e4cd093240786142488b185058a1e3870a1e545860e3061a165848c185848634586142054508 0 (by decide +kernel) 53
private theorem h13 : ¬Fits 53 0x1bffffffffffc0 0x3c000000000000 0x25200000000000 0x22000000000008 := by
  exact walk_sound 47 _ _ _ _ 0xc92282c88a0c4c79230185871c3c61630308091a5490a205850b1c4459a141ca910e54707164860c1444d0c342c308 0 (by decide +kernel) 53
private theorem h14 : ¬Fits 53 0x1bffffffffffc0 0x3c000000000000 0x24000000000000 0x23100000000008 := by
  exact walk_sound 47 _ _ _ _ 0x6070f1668389184c88a1c383892a4850d1e30388303c48c1a2840e202c817122039030487110e3c58e1a208113428715281c486 0 (by decide +kernel) 53
private theorem h15 : ¬Fits 53 0x1bffffffffffe0 0x3c000000000000 0x24000000000000 0x22000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h12
  · intro e0 bit; exact h13
  · intro e0 e1 bit; exact h14
private theorem h16 : ¬Fits 53 0x1bfffffffffff0 0x3c000000000000 0x24000000000000 0x20000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h10
  · intro e0 bit; exact h11
  · intro e0 e1 bit; exact h15
private theorem h17 : ¬Fits 53 0x1ffffffffffff0 0x3c000000000000 0x24000000000000 0x20000000000000 := by
  apply split (p:=50) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h16
private theorem h18 : ¬Fits 53 0x1ffffffffffff8 0x3c000000000000 0x20000000000000 0x20000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h6
  · intro e0 bit; exact h17
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h19 : ¬Fits 53 0x1fffffffffffc0 0x37fb0000000000 0x28000000000000 0x20000000000000 := by
  exact walk_sound 48 _ _ _ _ 0x132a2cc0b2638806242498e1e506972a2c4131254410285c718222ca0d3024b07184478f245c48b2c3ca0a 0 (by decide +kernel) 53
private theorem h20 : ¬Fits 53 0x1fffffffffffc0 0x37600000000000 0x29400000000000 0x20000000000000 := by
  exact walk_sound 48 _ _ _ _ 0x141e288941424a8e163cd0e1218899164c8990c48b11123081120304881c3c716182458f343430d1e3c511226030f2c34407 0 (by decide +kernel) 53
private theorem h21 : ¬Fits 53 0x1fffffffffffc0 0x37600000000000 0x28000000000000 0x21000000000000 := by
  exact walk_sound 48 _ _ _ _ 0x8972e305101a303921a305942224a921a2c3132e6880c14506061c3c512205c58f342471818304961850d11343050e1e30c19141c7101a4048a1e3cc8d24587922a68588 0 (by decide +kernel) 53
private theorem h22 : ¬Fits 53 0x1fffffffffffe0 0x37600000000000 0x28000000000000 0x20000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h19
  · intro e0 bit; exact h20
  · intro e0 e1 bit; exact h21
private theorem h23 : ¬Fits 53 0x1fffffffffffe0 0x36000000000000 0x2a800000000000 0x20000000000000 := by
  exact walk_sound 49 _ _ _ _ 0xc8a165cd0d1828b8d1638409303c50c3428416182c716162438d2e3040e3230a8c2c205892260c901a286142e688151e54a0b0e14c0e124048c0e3c70c2440c070a2468b2438b8c0a6458d2624b8d265c89420144912e50c160e2c39412304182e3c50c142c48d282450d32284141e3c595186071116648080a5090e2e547942c3448c1c2480c2e24293106888d2624816322c386 0 (by decide +kernel) 53
private theorem h24 : ¬Fits 53 0x1dffffffffffc0 0x37b00000000000 0x28000000000014 0x22000000000000 := by
  exact walk_sound 47 _ _ _ _ 0xb34308880e44b991a6438b145c88d184c5071668518161c4151638c901e546151420497184c5891e2cc9a16247172028d101a68587203c3932e306951434709102c3932e2c80c165098c102c7990e3858e262060b243c6102250506 0 (by decide +kernel) 53
private theorem h25 : ¬Fits 53 0x1dffffffffffc0 0x36000000000000 0x29400000000014 0x22000000000000 := by
  exact walk_sound 47 _ _ _ _ 0x2c60d102024a8e1c64488142cc0e142cc0a101858e1818b1316247171a5cb9628386892e2c6152a304882e54c8b1c2871030284151c2c81a162078a2e2c4113428c0c3224307 0 (by decide +kernel) 53
private theorem h26 : ¬Fits 53 0x1dffffffffffc0 0x36000000000000 0x28000000000014 0x23100000000000 := by
  exact walk_sound 47 _ _ _ _ 0x6101060d181e345911a30718182870e0e2078c0e287141018b8f102c80c1440b8b28685103220389 0 (by decide +kernel) 53
private theorem h27 : ¬Fits 53 0x1dffffffffffe0 0x36000000000000 0x28000000000014 0x22000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h24
  · intro e0 bit; exact h25
  · intro e0 e1 bit; exact h26
private theorem h28 : ¬Fits 53 0x1fffffffffffe0 0x36000000000000 0x28000000000000 0x22000000000000 := by
  apply split (p:=49) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h27
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h29 : ¬Fits 53 0x1ffffffffffff0 0x36000000000000 0x28000000000000 0x20000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h22
  · intro e0 bit; exact h23
  · intro e0 e1 bit; exact h28
private theorem h30 : ¬Fits 53 0x1fffffffffffd0 0x31800000000000 0x2d000000000000 0x20000000000000 := by
  exact walk_sound 49 _ _ _ _ 0x5c78f1c34907262ca091e446881e5c4071438b0e182460a1c28b8a12388981620c0f124cc89143c70c1868515342c3841a64719122c5112464810162838e161c8181824b95325098d3234a0e1850b151220b8d143448f1660488224070b163c78b1868a181210214163c893345060e2044b891068c9a1c48a0e2e2c386 0 (by decide +kernel) 53
private theorem h31 : ¬Fits 53 0x1fffffffffffd0 0x30000000000000 0x2d680000000000 0x20000000000000 := by
  exact walk_sound 49 _ _ _ _ 0xc2a547892248c0c2264609103058f1664684145478f1058811204c5922e5488d343420a121840c0840a0a166040c342831022504971a2c5151464c0d204041a2e64c1610342192e28410221858c3040c971e38c0e1818c91184cd092444314326431124287901e286161448d0a0818a8c224089a1424407 0 (by decide +kernel) 53
private theorem h32 : ¬Fits 53 0x1fffffffffffd0 0x30000000000000 0x2d000000000000 0x21000000000000 := by
  exact walk_sound 49 _ _ _ _ 0x2444b111454612161c40d1e3850c1640a15162868834345871c1cd081430d0b3250b870c24c113230b8d102c70f262c50c342c6101620695163868a266440712387092e4898d205098f1a54a8d182c50e1c686941a4078f202c4961a3868f1044895121c304 0 (by decide +kernel) 53
private theorem h33 : ¬Fits 53 0x1ffffffffffff0 0x30000000000000 0x2d000000000000 0x20000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h30
  · intro e0 bit; exact h31
  · intro e0 e1 bit; exact h32
private theorem h34 : ¬Fits 53 0x1fffffffffffe0 0x33000000000000 0x28000000000000 0x24000000000000 := by
  exact walk_sound 49 _ _ _ _ 0xe1a6489634586091224606184068916588892448b0b14386892c24b1a1e4460a0e6480a1a3848720408160e24d19141841632347881c3880b126448c102cd091e4868a0c3070d1e5840b1a505112e54690165c68a1a6830b125478c1e50d06123c88e123498a182c70b0c507151a203942024518162060d1448a13121cc90302450f28685081a5498a14304903034814302038b182061a141c6910e34b8b104088b2424305 0 (by decide +kernel) 53
private theorem h35 : ¬Fits 53 0x1fffffffffffe0 0x30000000000000 0x2a800000000000 0x24000000000000 := by
  exact walk_sound 49 _ _ _ _ 0x1522589091a305891a245072e3c709163ca19121c414222448e1a2870c1638b113224405145c90b2040b0a1240d0e2e20b962a34493123450c244cb0f1e304161e289931824287304c68e1c2470d1e2c78e1e2441814305191a24b0a2034c0a1014a0f1848a8b142458a24487131e3061a16244161e2c8141624510164050b121458a125861a1a20386 0 (by decide +kernel) 53
private theorem h36 : ¬Fits 53 0x1fffffffffffe0 0x30000000000000 0x28000000000000 0x26400000000000 := by
  exact walk_sound 49 _ _ _ _ 0x26246081c2ca930a389142e3860b1850a0f2a2c48d2e3058c164878b1220511344448e204c5091050b8f203c7102e5050c1c58c0c1e24a8c124c78a0a203141c4cd0f161880b1a40517121841418347151a2ca16185c6891c2cd0d104068a34208981618287 0 (by decide +kernel) 53
private theorem h37 : ¬Fits 53 0x1ffffffffffff0 0x30000000000000 0x28000000000000 0x24000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h34
  · intro e0 bit; exact h35
  · intro e0 e1 bit; exact h36
private theorem h38 : ¬Fits 53 0x1ffffffffffff8 0x30000000000000 0x28000000000000 0x20000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h29
  · intro e0 bit; exact h33
  · intro e0 e1 bit; exact h37
private theorem h39 : ¬Fits 53 0x1ffffffffffffc 0x30000000000000 0x20000000000000 0x20000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h18
  · intro e0 bit; exact h38
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h40 : ¬Fits 53 0x1ffffffffffffe 0x20000000000000 0x20000000000000 0x20000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h39
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬TargetSums.Avoidable 53 3 := initial h40
end KardashevGuided53

namespace IntervalBounds
theorem forced_53 : ¬TargetSums.Avoidable 53 3 := KardashevGuided53.result
end IntervalBounds


namespace KardashevGuided54
open KardashevSum
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 54 0x3fffffffffefb0 0x7fffffc0000000 0x40000000000000 0x40000000000000 := by
  exact walk_sound 49 _ _ _ _ 0x131c4848a2a4c2052410d081a28a8b1e44387104029a1224b0d1c4468a224058b264ca09104c21b242090a2814c921e10292243820532683893064397 0 (by decide +kernel) 54
private theorem h1 : ¬Fits 54 0x3fffffffffefb0 0x7ffc0000000000 0x40040000000000 0x40000000000000 := by
  exact walk_sound 49 _ _ _ _ 0x404122e6080f265ca16225448f0a3c7072a60210104c7992e3c7192838b84305868f1a6439122684921c6440a20387920e109872e347091e6c90d263cb85143c90f265c68d125478828484161c6881a124841a0e4870d1244c882e50c962c2470d1a1cd151e249882a6450b 0 (by decide +kernel) 54
private theorem h2 : ¬Fits 54 0x3fffffffffffb0 0x7ffc0000000000 0x40000000000000 0x40000000000000 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h1
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h3 : ¬Fits 54 0x3effffffffff90 0x7ff80000000000 0x41000000000000 0x40000000000040 := by
  exact walk_sound 48 _ _ _ _ 0x586193654792206850b2e2c50a2c2c40f22547951a2471a14287081268c0c0e40c891c403872240d8c2e385892420812341c4121e48b0b1428c151e4458d1a5c5871a4cb9a283cc8e3240719144c6881c68c0a2838c8f1434814221c3941620c102830a0e2e28b08145439b145078a3430d183248484 0 (by decide +kernel) 54
private theorem h4 : ¬Fits 54 0x3effffffffff90 0x7f000000000000 0x43080000000000 0x40000000000040 := by
  exact walk_sound 48 _ _ _ _ 0x343c48c12345082e2880824605090e3cc981a3c61a2a5c49422546162038609225498710608093458791241ca0e2464417243ca0c322820b 0 (by decide +kernel) 54
private theorem h5 : ¬Fits 54 0x3effffffffff90 0x7f000000000000 0x41000000000000 0x42000000000042 := by
  exact walk_sound 48 _ _ _ _ 0x80b306cb8d1a4838c2c3c808223c519302038b1a3c4172e20a900e40694142439b2434411103848b26347941e38b8d103498c0e44d96203c9162a44d8b1458994325cc111038c080e30c141e2480f104cb8e202038e324081916249951a2498f2838504 0 (by decide +kernel) 54
private theorem h6 : ¬Fits 54 0x3effffffffffb0 0x7f000000000000 0x41000000000000 0x40000000000040 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h3
  · intro e0 bit; exact h4
  · intro e0 e1 bit; exact h5
private theorem h7 : ¬Fits 54 0x3fffffffffffb0 0x7f000000000000 0x41000000000000 0x40000000000000 := by
  apply split (p:=48) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h6
private theorem h8 : ¬Fits 54 0x3ffffffffffff0 0x7f000000000000 0x40000000000000 0x40000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h2
  · intro e0 bit; exact h7
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h9 : ¬Fits 54 0x37ffffffffff60 0x7fff0000000000 0x48000000000000 0x40000000000008 := by
  exact walk_sound 48 _ _ _ _ 0x14202880534447951848d091040414184428c2e3489a363ca171044b19343870e24206143424d8c3040a8b 0 (by decide +kernel) 54
private theorem h10 : ¬Fits 54 0x37ffffffffff60 0x7f800000000000 0x48900000000000 0x40000000000008 := by
  exact walk_sound 48 _ _ _ _ 0xa973444609244869330245151a3cb0b1420a1b3430c0e1a3cd10144878a26304881e3cc971c2c78d2e305051a3c58c16284142250c880a48b0a146068c2c348092224a982234914342490f3430506 0 (by decide +kernel) 54
private theorem h11 : ¬Fits 54 0x37ffffffffff60 0x7f800000000000 0x48000000000000 0x40800000000008 := by
  exact walk_sound 48 _ _ _ _ 0x48d19343c88d2c3058d122c4132048c8d1450b1922445081c20c8b165879a18245941a28918142870b124098d3464809202878a3238488303c6101e546090a6858c20646092c64613123488f1c64688283c9081840a9a3238895342c286 0 (by decide +kernel) 54
private theorem h12 : ¬Fits 54 0x37ffffffffffe0 0x7f800000000000 0x48000000000000 0x40000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h9
  · intro e0 bit; exact h10
  · intro e0 e1 bit; exact h11
private theorem h13 : ¬Fits 54 0x37ffffffffffe0 0x78000000000000 0x4c800000000000 0x40000000000008 := by
  exact walk_sound 49 _ _ _ _ 0x2c68c8c2424b0e1868488165098a1a6451718186181a20916165858e2e20609223c419323470b0c14d9010449081248888302450e24247931038d192c54a110a5c699366860a226870b2c68c8f182489a1820a8f184c5880c3878b3268c8e18249120c44c0d1440c9220208082e304951c28a161620c9a1a306971e24b0d144c88d124841a12409161818287 0 (by decide +kernel) 54
private theorem h14 : ¬Fits 54 0x37ffffffffffc0 0x7bc00000000000 0x48000000000000 0x44000000000008 := by
  exact walk_sound 48 _ _ _ _ 0x225cc8e2c38310185468a32445892e4848c3428b8c14586090c3c6062a4c6090e588891a2458a3640695122830d1c5c99b1234c173430706142470b1a5058a123868a223cb0b0c1c7122a1c58d343069712189113454508 0 (by decide +kernel) 54
private theorem h15 : ¬Fits 54 0x37ffffffffffc0 0x78000000000000 0x4a400000000000 0x44000000000008 := by
  exact walk_sound 48 _ _ _ _ 0xa912c6470a0c34686183030b0e3850b1868b0f324038a1e303891a5878a1a5c50b183059a141c716201c60a341c58f123050e2030b99342c308 0 (by decide +kernel) 54
private theorem h16 : ¬Fits 54 0x37ffffffffffc0 0x78000000000000 0x48000000000000 0x46200000000008 := by
  exact walk_sound 48 _ _ _ _ 0x2e3848b1c5c48c324850e1e1c496162878f181c419163448c202840e1e2c78c2a244072264b8d144038a263c58d1a204113428718281c486 0 (by decide +kernel) 54
private theorem h17 : ¬Fits 54 0x37ffffffffffe0 0x78000000000000 0x48000000000000 0x44000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h14
  · intro e0 bit; exact h15
  · intro e0 e1 bit; exact h16
private theorem h18 : ¬Fits 54 0x37fffffffffff0 0x78000000000000 0x48000000000000 0x40000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h12
  · intro e0 bit; exact h13
  · intro e0 e1 bit; exact h17
private theorem h19 : ¬Fits 54 0x3ffffffffffff0 0x78000000000000 0x48000000000000 0x40000000000000 := by
  apply split (p:=51) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h18
private theorem h20 : ¬Fits 54 0x3ffffffffffff8 0x78000000000000 0x40000000000000 0x40000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h8
  · intro e0 bit; exact h19
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h21 : ¬Fits 54 0x3fffffffffffc0 0x6ff60000000000 0x50000000000000 0x40000000000000 := by
  exact walk_sound 49 _ _ _ _ 0x70b3030718201890926447971a24899162090b1c34a8e224ca97265c9102830d152254918265c408266460f2c38a0a 0 (by decide +kernel) 54
private theorem h22 : ¬Fits 54 0x3fffffffffffc0 0x6ec00000000000 0x52800000000000 0x40000000000000 := by
  exact walk_sound 49 _ _ _ _ 0x151a2861a1424a0d1630c0e12186171650d061e28b991e444921640a94182441b1c30a1518247091e54686183cb121e288932e2c3122a34407 0 (by decide +kernel) 54
private theorem h23 : ¬Fits 54 0x3fffffffffffc0 0x6ec00000000000 0x50000000000000 0x42000000000000 := by
  exact walk_sound 49 _ _ _ _ 0x2060b8d1434b0c0e4c88b0e38989265c68b0c2c898363860a2a3030e2428b98162cb0c124448e183cb17363c88c1460a0c1848b0a0e507171c24d0f186030d1c446160e54c0f326c588 0 (by decide +kernel) 54
private theorem h24 : ¬Fits 54 0x3fffffffffffe0 0x6ec00000000000 0x50000000000000 0x40000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h21
  · intro e0 bit; exact h22
  · intro e0 e1 bit; exact h23
private theorem h25 : ¬Fits 54 0x3fffffffffffe0 0x6c000000000000 0x55000000000000 0x40000000000000 := by
  exact walk_sound 50 _ _ _ _ 0x7952e28c1b1e305171c2c610102458c202878d2e284171c3458d225c5890e34c0d1038d0c2c30b88162468e1068d101430494363ca8c1e34c09161c29914307091a28607283870c2e648900e1458f2e3c6192c682960a44a10345080d125ca95201ca941820597266470e1434c0b123cc89143c596182840f1c3459a266870e1a5c8080a2c70f1054b10143c5171a2460e182441324604852e34d17225880f2a6c916342c386 0 (by decide +kernel) 54
private theorem h26 : ¬Fits 54 0x3bffffffffffc0 0x6f600000000000 0x50000000000014 0x44000000000000 := by
  exact walk_sound 48 _ _ _ _ 0x303ca0f1e20391286880e0e2c518303461a141c60b182898b0e2070e2048b0a102460e282c48b24507162028a0a1c3cb8b0e346871c6848828386102830412103881610309101850506 0 (by decide +kernel) 54
private theorem h27 : ¬Fits 54 0x3bffffffffffc0 0x6c000000000000 0x52800000000014 0x44000000000000 := by
  exact walk_sound 48 _ _ _ _ 0x122c5cd8f1a24a8b1c3cd0910287191828699142030a1a30686185058914546922c60b951434493263068b2a304882a50d10142c815322840e2c3858c1868c0b106488f2c2c40e1828a172a24307 0 (by decide +kernel) 54
private theorem h28 : ¬Fits 54 0x3bffffffffffc0 0x6c000000000000 0x50000000000014 0x46200000000000 := by
  exact walk_sound 48 _ _ _ _ 0x6070c5861a1e3c60b246460e2a3050d2a3c3881a403992650406283c417263050f302ca1814606920c50c9b3420389 0 (by decide +kernel) 54
private theorem h29 : ¬Fits 54 0x3bffffffffffe0 0x6c000000000000 0x50000000000014 0x44000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h26
  · intro e0 bit; exact h27
  · intro e0 e1 bit; exact h28
private theorem h30 : ¬Fits 54 0x3fffffffffffe0 0x6c000000000000 0x50000000000000 0x44000000000000 := by
  apply split (p:=50) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h29
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h31 : ¬Fits 54 0x3ffffffffffff0 0x6c000000000000 0x50000000000000 0x40000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h24
  · intro e0 bit; exact h25
  · intro e0 e1 bit; exact h30
private theorem h32 : ¬Fits 54 0x3fffffffffffd0 0x63000000000000 0x5a000000000000 0x40000000000000 := by
  exact walk_sound 50 _ _ _ _ 0x3c794303c90e1a3438f165049a1e5c6881a5c4071438b8b1824d8d1430518142490c322c4171e24819122871a184060d1454b0a2e68587084cc8e3024c8a1a2cd0c246880f16283891c2c38a2e309093060890263459a2838612163c71128244171c2898b142490b32244101a3c68b2c3c79a163091332242112a54b8b266071a2a308112e244102648a8e1c4c896302c386 0 (by decide +kernel) 54
private theorem h33 : ¬Fits 54 0x3fffffffffffd0 0x60000000000000 0x5ad00000000000 0x40000000000000 := by
  exact walk_sound 50 _ _ _ _ 0x34b0f12445981844a8c1c5460b263c78f163420a2c40c0f10308912e309161644c182c34a8e08284861e442192a44b8a163c88b346ca11204830c1668c981a28a961454b1a10608882618c9b3068b962c40c0a0c5880d22648181e387920c687111850d89246470d2868a84264851032286961430d0a081851a185c80b1a44a131424407 0 (by decide +kernel) 54
private theorem h34 : ¬Fits 54 0x3fffffffffffd0 0x60000000000000 0x5a000000000000 0x42000000000000 := by
  exact walk_sound 50 _ _ _ _ 0x38895322c59a365c91a185050c182c3881a4060a182c8152c4858a1a20d100e385930e205101c2c9981e486870c24c8d246cd0e1434416203c98b1440d1218645881e585901c28c14101c4871a209141c24c0e205048f3054a95182c5121c2cc8d1e3ca191e305892e487111438890103cb881c34a8a121c304 0 (by decide +kernel) 54
private theorem h35 : ¬Fits 54 0x3ffffffffffff0 0x60000000000000 0x5a000000000000 0x40000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h32
  · intro e0 bit; exact h33
  · intro e0 e1 bit; exact h34
private theorem h36 : ¬Fits 54 0x3fffffffffffc0 0x67300000000000 0x50000000000000 0x48000000000000 := by
  exact walk_sound 49 _ _ _ _ 0xc3038490322c40d20286932c2438d2860d0f242450d182c90f28685082454c131e3048f204069128584071c3840d2c2838f201c69716208922240486 0 (by decide +kernel) 54
private theorem h37 : ¬Fits 54 0x3fffffffffffc0 0x66000000000000 0x52800000000000 0x48000000000000 := by
  exact walk_sound 49 _ _ _ _ 0x1c60c8b2038808103870b123858c2a344102c248131a283081834a15102c71a1430a0f182059310286180c2c4982c44615223ca8b0c2479a1a24714143088c30243113234407 0 (by decide +kernel) 54
private theorem h38 : ¬Fits 54 0x3fffffffffffc0 0x66000000000000 0x50000000000000 0x4a400000000000 := by
  exact walk_sound 49 _ _ _ _ 0x1e38c192e44b1b14284891a3030f1c4048b324048d125c58a1c484982c6c70f182838c1e28919121c98d16408170e24a913228308 0 (by decide +kernel) 54
private theorem h39 : ¬Fits 54 0x3fffffffffffe0 0x66000000000000 0x50000000000000 0x48000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h36
  · intro e0 bit; exact h37
  · intro e0 e1 bit; exact h38
private theorem h40 : ¬Fits 54 0x3fffffffffffe0 0x60000000000000 0x55000000000000 0x48000000000000 := by
  exact walk_sound 50 _ _ _ _ 0x2460897142468a1824717141cd182048609203c71414243882a4048920287981644d091014a8e14485902c40b8a122cb8e34585152e24c931a28611306448914304191c2871418242872e58c8b1c404911c3c5971e3498b1220b0b184870d124c60e263cc8a1014a951848b0b144481a1e3858f183ca0b122050c1638a0b126080b203848514284992c288131a20386 0 (by decide +kernel) 54
private theorem h41 : ¬Fits 54 0x3fffffffffffe0 0x60000000000000 0x50000000000000 0x4c800000000000 := by
  exact walk_sound 50 _ _ _ _ 0x2c8932a687050a6470c185848b1a5c70c1660a141058589285460b2444819162440a1e60790142470f1e505091044c8f346c70d302848c1c68a991a4458934304971e282880c5c4901a3c70c1618b8e1a3059712184151c347161a2cc162c404901e6468818484901e5c48812588981618287 0 (by decide +kernel) 54
private theorem h42 : ¬Fits 54 0x3ffffffffffff0 0x60000000000000 0x50000000000000 0x48000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h39
  · intro e0 bit; exact h40
  · intro e0 e1 bit; exact h41
private theorem h43 : ¬Fits 54 0x3ffffffffffff8 0x60000000000000 0x50000000000000 0x40000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h31
  · intro e0 bit; exact h35
  · intro e0 e1 bit; exact h42
private theorem h44 : ¬Fits 54 0x3ffffffffffffc 0x60000000000000 0x40000000000000 0x40000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h20
  · intro e0 bit; exact h43
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h45 : ¬Fits 54 0x3ffffffffffffe 0x40000000000000 0x40000000000000 0x40000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h44
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬TargetSums.Avoidable 54 3 := initial h45
end KardashevGuided54

namespace IntervalBounds
theorem forced_54 : ¬TargetSums.Avoidable 54 3 := KardashevGuided54.result
end IntervalBounds


namespace KardashevGuided55
open KardashevSum
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 55 0x7fffffffffefb0 0xffffff80000000 0x80000000000000 0x80000000000000 := by
  exact walk_sound 50 _ _ _ _ 0x5285481222143913628710243ca0a221c705246c4912c4878e0a2cb07284c2111a10391144c39a323828e0a10585124c392241039a326c4092e3c398 0 (by decide +kernel) 55
private theorem h1 : ¬Fits 55 0x7fffffffffefb0 0xfff80000000000 0x80080000000000 0x80000000000000 := by
  exact walk_sound 50 _ _ _ _ 0x81b2450c901e342142e6ca893658d971c6cb1b2a3c89b0e4479b123c71b10288130e6478d2848c171e487871c686952840b8514409040e64d142860d881a1039a1228d0928543892c3cd90085c489223480f321c3923624b95225878e1234d082e48884346450b 0 (by decide +kernel) 55
private theorem h2 : ¬Fits 55 0x7fffffffffffb0 0xfff80000000000 0x80000000000000 0x80000000000000 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h1
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h3 : ¬Fits 55 0x7dffffffffff90 0xfff00000000000 0x82000000000000 0x80000000000040 := by
  exact walk_sound 49 _ _ _ _ 0xf303478c143c48f1258617142c78b1e2850d162070f1030b0f1640c8d1234890166c517224868a1c205922c24b1832303931848990323838d1c606921c2c9921058d871e3490d302c517163c88a1a38b8b0e4cc9b246c70a2040d0a283441414405872644d1918444142e6878a1c1c5933038c941e1cb0c14208871a64d983448484 0 (by decide +kernel) 55
private theorem h4 : ¬Fits 55 0x7dffffffffff90 0xfe000000000000 0x86100000000000 0x80000000000040 := by
  exact walk_sound 49 _ _ _ _ 0x6c789182480a10345121044c0a121c6191a5c88d36488901e304932a6038d32206182e3c8920e3c9891a48d88323c68e302820b 0 (by decide +kernel) 55
private theorem h5 : ¬Fits 55 0x7dffffffffff90 0xfe000000000000 0x82000000000000 0x84000000000042 := by
  exact walk_sound 49 _ _ _ _ 0x324038d1a4838c322858e202090f1454d19101c68d106068816606072038a8a125c58d104468e123048d2e40d892a6478e30484113630399323c89b16289133668b921c4440e203440732547891a387881a3470d1c20391202cc8c2a68589244c68f2e38504 0 (by decide +kernel) 55
private theorem h6 : ¬Fits 55 0x7dffffffffffb0 0xfe000000000000 0x82000000000000 0x80000000000040 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h3
  · intro e0 bit; exact h4
  · intro e0 e1 bit; exact h5
private theorem h7 : ¬Fits 55 0x7fffffffffffb0 0xfe000000000000 0x82000000000000 0x80000000000000 := by
  apply split (p:=49) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h6
private theorem h8 : ¬Fits 55 0x7ffffffffffff0 0xfe000000000000 0x80000000000000 0x80000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h2
  · intro e0 bit; exact h7
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h9 : ¬Fits 55 0x6fffffffffff60 0xfffe0000000000 0x90000000000000 0x80000000000008 := by
  exact walk_sound 49 _ _ _ _ 0xa951448693324028a0c44a9b1830a13302440c1e4850d14607913628c16326c70f2a447122628a140a20d8f3254b0b 0 (by decide +kernel) 55
private theorem h10 : ¬Fits 55 0x6fffffffffff60 0xff000000000000 0x91200000000000 0x80000000000008 := by
  exact walk_sound 49 _ _ _ _ 0x152c6c88b124088d166448a1664690262c5081a5cd9a1e3879a1a58d10145460a1a4c60910307981c2c58f1a5860a0a6c68b1c545081c40611342028f2e28a8f185cb90124040c3220b0f284468b322478f3630506 0 (by decide +kernel) 55
private theorem h11 : ¬Fits 55 0x6fffffffffff60 0xff000000000000 0x90000000000000 0x81000000000008 := by
  exact walk_sound 49 _ _ _ _ 0x18684111c5488d2e385902e2c41a2024a1a1a28a16346090a1044b9a164079b1824a8e1440b0a203c58922686952c6cc111440491163c6141c244112e64712183480e2e304853240d9624308981824d0a302468f20546882230788223cd8e1254814362c286 0 (by decide +kernel) 55
private theorem h12 : ¬Fits 55 0x6fffffffffffe0 0xff000000000000 0x90000000000000 0x80000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h9
  · intro e0 bit; exact h10
  · intro e0 e1 bit; exact h11
private theorem h13 : ¬Fits 55 0x6fffffffffffe0 0xf0000000000000 0x99000000000000 0x80000000000008 := by
  exact walk_sound 50 _ _ _ _ 0x143cb1b3448689324048d362440b2a4850f2828d0c0c58d991a2081a165058f2e20609183c4173668d0d1c2c305324441024204911020b0914189082060d0c2c545181a64d8a1a44d8e1658d9a323448f1c30417242469616203111c2c69a3444609204830f1e6468a246cd1210447981824b11143cb0b106860d2248b0f123890a144c689164889912408981818287 0 (by decide +kernel) 55
private theorem h14 : ¬Fits 55 0x6fffffffffffc0 0xf7800000000000 0x90000000000000 0x88000000000008 := by
  exact walk_sound 49 _ _ _ _ 0x226cc141628691141880c363850d322c498222481a146068a2e284861a3430d3230487323848d2e2c50f2030699122830c1c5ca091860b9b1a3c30a123058e302c5111c445132c5c5860e3c70e2c1c58f363061912188903250508 0 (by decide +kernel) 55
private theorem h15 : ¬Fits 55 0x6fffffffffffc0 0xf0000000000000 0x94800000000000 0x88000000000008 := by
  exact walk_sound 49 _ _ _ _ 0x548961a3068a0c38686186830b0e3870b1830d9a32409970e246981e28698142cc1b166c5072e4038d361c5901c34b0c143878c362c308 0 (by decide +kernel) 55
private theorem h16 : ¬Fits 55 0x6fffffffffffc0 0xf0000000000000 0x90000000000000 0x8c400000000008 := by
  exact walk_sound 49 _ _ _ _ 0xc0e282cd971230c8d143860d0e244971a2850f181c41a223448c2028410222c79912203912e68a0e1440391243c58e2020a913628a162a1c486 0 (by decide +kernel) 55
private theorem h17 : ¬Fits 55 0x6fffffffffffe0 0xf0000000000000 0x90000000000000 0x88000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h14
  · intro e0 bit; exact h15
  · intro e0 e1 bit; exact h16
private theorem h18 : ¬Fits 55 0x6ffffffffffff0 0xf0000000000000 0x90000000000000 0x80000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h12
  · intro e0 bit; exact h13
  · intro e0 e1 bit; exact h17
private theorem h19 : ¬Fits 55 0x7ffffffffffff0 0xf0000000000000 0x90000000000000 0x80000000000000 := by
  apply split (p:=52) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h18
private theorem h20 : ¬Fits 55 0x7ffffffffffff8 0xf0000000000000 0x80000000000000 0x80000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h8
  · intro e0 bit; exact h19
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h21 : ¬Fits 55 0x7fffffffffffc0 0xdfec0000000000 0xa0000000000000 0x80000000000000 := by
  exact walk_sound 50 _ _ _ _ 0x225c718221c7172018793203cc0d1e54399302c40d1654b17226488b22389980e3068f2a4089524245922c3ca0a 0 (by decide +kernel) 55
private theorem h22 : ¬Fits 55 0x7fffffffffffc0 0xdd800000000000 0xa5000000000000 0x80000000000000 := by
  exact walk_sound 50 _ _ _ _ 0x5880a246c5092e4058b343848618585932a6c3113260d11123080e2e304881c4460f363048c1c3cd8d0c507941e288901e6830f3034407 0 (by decide +kernel) 55
private theorem h23 : ¬Fits 55 0x7fffffffffffc0 0xdd800000000000 0xa0000000000000 0x84000000000000 := by
  exact walk_sound 50 _ _ _ _ 0x44c982028892181c88b1a3449024345861c6c70f14586061c68517362c998182489a184cc96223c60a1a3878c1a44799141c80e12305131e18d0d1848a132458588 0 (by decide +kernel) 55
private theorem h24 : ¬Fits 55 0x7fffffffffffe0 0xdd800000000000 0xa0000000000000 0x80000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h21
  · intro e0 bit; exact h22
  · intro e0 e1 bit; exact h23
private theorem h25 : ¬Fits 55 0x77ffffffffffa0 0xdb600000000000 0xaa000000000000 0x80000000000010 := by
  exact walk_sound 49 _ _ _ _ 0xb94346470a18385891e5848a243cd8a105478e28245931230d0e223cd101014b0f1e209972828b93225c6891c384911a644852e28c111e548902c6c587 0 (by decide +kernel) 55
private theorem h26 : ¬Fits 55 0x77ffffffffffa0 0xd8000000000000 0xaaa80000000000 0x80000000000010 := by
  exact walk_sound 49 _ _ _ _ 0x4c58c1c24698181c58e262c6122060385166c48f1c64611186c48f2a24c8f2644994201448b1a6ca1a361c58f2c24608 0 (by decide +kernel) 55
private theorem h27 : ¬Fits 55 0x77ffffffffffa0 0xd8000000000000 0xaa000000000000 0x82000000000010 := by
  exact walk_sound 49 _ _ _ _ 0x71b1e305181c2c808126048c20287181420c0d1638d8b121ca9a326870822346171a6040b1244708323c70a1834c911434798122c385 0 (by decide +kernel) 55
private theorem h28 : ¬Fits 55 0x77ffffffffffe0 0xd8000000000000 0xaa000000000000 0x80000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h25
  · intro e0 bit; exact h26
  · intro e0 e1 bit; exact h27
private theorem h29 : ¬Fits 55 0x7fffffffffffe0 0xd8000000000000 0xaa000000000000 0x80000000000000 := by
  apply split (p:=51) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h28
private theorem h30 : ¬Fits 55 0x77ffffffffffc0 0xdec00000000000 0xa0000000000014 0x88000000000000 := by
  exact walk_sound 49 _ _ _ _ 0x588141e3c4072664d90241c58a265c68c26283911c28c0a0e2078e32648112e30b8a102480e322c48f166cb9a122c91420286981c34a8b0e448871e2860f2e2878e122058e32548901834a171820791261cc0e165c7141030692161c6102250506 0 (by decide +kernel) 55
private theorem h31 : ¬Fits 55 0x77ffffffffffc0 0xd8000000000000 0xa5000000000014 0x88000000000000 := by
  exact walk_sound 49 _ _ _ _ 0xe36388092c3470e362440a32385891c2868b3028406262868d2228317145458922286992c6860c1a24b0b1834c8c1220a94363480a1c40d0a1028c8f1640c8b1054891282c40c2028c923424307 0 (by decide +kernel) 55
private theorem h32 : ¬Fits 55 0x77ffffffffffc0 0xd8000000000000 0xa0000000000014 0x8c400000000000 := by
  exact walk_sound 49 _ _ _ _ 0x89b143cd8c164880c1c6c98a1c3c3881e4439228544062a3040b20305101e2c79a145c6923620389 0 (by decide +kernel) 55
private theorem h33 : ¬Fits 55 0x77ffffffffffe0 0xd8000000000000 0xa0000000000014 0x88000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h30
  · intro e0 bit; exact h31
  · intro e0 e1 bit; exact h32
private theorem h34 : ¬Fits 55 0x7fffffffffffe0 0xd8000000000000 0xa0000000000000 0x88000000000000 := by
  apply split (p:=51) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h33
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h35 : ¬Fits 55 0x7ffffffffffff0 0xd8000000000000 0xa0000000000000 0x80000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h24
  · intro e0 bit; exact h29
  · intro e0 e1 bit; exact h34
private theorem h36 : ¬Fits 55 0x7fffffffffffd0 0xc6000000000000 0xb4000000000000 0x80000000000000 := by
  exact walk_sound 51 _ _ _ _ 0x1660c96343478e1c4838d2c3c709363c89b1220918101c51a303058d122c70a1c28b8a123851b1620c982c3c48d2058d89143c88c1a34515362c384243898f2e6c48c1444c8c1850816366860b141c70b0e48c0c141091a3258512263461a363838a1a68a89106090a2030509222cd091054810164078f2e2c61b30644842638c151c5089518447931220c8d36387922e2071b322c386 0 (by decide +kernel) 55
private theorem h37 : ¬Fits 55 0x7fffffffffffd0 0xc0000000000000 0xb5a00000000000 0x80000000000000 := by
  exact walk_sound 51 _ _ _ _ 0x205c7892234b8c1a4860e2c3058e1e6c684143c7882044719184c9102268c941a20b8d08284860864906222460b1e1889b1040606182cc8d1654b171654b0a2e6cd093248b092810d9a3024c960c60b922240416083489a2834c8f1c40a17304860d2e50491124ca91286c21526485101634516162c50f3628206145cc1036488941424407 0 (by decide +kernel) 55
private theorem h38 : ¬Fits 55 0x7fffffffffffd0 0xc0000000000000 0xb4000000000000 0x84000000000000 := by
  exact walk_sound 51 _ _ _ _ 0x8903040d8c141c610341c40d2c305111a2c8172e5458a1a20b1b201c89b1028610164470c106c6870c24d12363c50d103c810262c510344871a1620896163080a1c505880e2468d1034a0e12489952a40a0c2258b15182c5171038d0d1a58d15303c80b126c58e283c7121e207191040b0a121c304 0 (by decide +kernel) 55
private theorem h39 : ¬Fits 55 0x7ffffffffffff0 0xc0000000000000 0xb4000000000000 0x80000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h36
  · intro e0 bit; exact h37
  · intro e0 e1 bit; exact h38
private theorem h40 : ¬Fits 55 0x7fffffffffffc0 0xce600000000000 0xa0000000000000 0x90000000000000 := by
  exact walk_sound 50 _ _ _ _ 0xd323c48a1a2c40b182881528243942e6c80d1228912166c5082458c1214304903234992322038c222099b141c7910e50d8b104460d3640486 0 (by decide +kernel) 55
private theorem h41 : ¬Fits 55 0x7fffffffffffc0 0xcc000000000000 0xa5000000000000 0x90000000000000 := by
  exact walk_sound 50 _ _ _ _ 0xd1b2e3c7882e3880b125c58c16346082e40b89245068a0c3870d1e6040b1c385102a68c17102ca111428c061624b8d183c88a265c5861238593162488d143088a1c1878f2c34407 0 (by decide +kernel) 55
private theorem h42 : ¬Fits 55 0x7fffffffffffc0 0xcc000000000000 0xa0000000000000 0x94800000000000 := by
  exact walk_sound 50 _ _ _ _ 0x54896225c3982c24898181870e122cd101234718162860e1254d8f2230507164050c1c2438e1e2c8133624c193428308 0 (by decide +kernel) 55
private theorem h43 : ¬Fits 55 0x7fffffffffffe0 0xcc000000000000 0xa0000000000000 0x90000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h40
  · intro e0 bit; exact h41
  · intro e0 e1 bit; exact h42
private theorem h44 : ¬Fits 55 0x7fffffffffffe0 0xc0000000000000 0xaa000000000000 0x90000000000000 := by
  exact walk_sound 51 _ _ _ _ 0x3cc901c2c48d1a2c48f30283992440495202c795142438826304922a3451a322cb13246c4880a346193448590224c91a142478b1c482892c60b95124c68a18446191e3c6081a6078a16546090a1cb97163861012647092a3c59a1c2869516244171a3051b1a24b0a2840b1914202991a306951628818146c90e323c60e282c4881c345942c2c499202c81b121450b123079b1a20386 0 (by decide +kernel) 55
private theorem h45 : ¬Fits 55 0x7fffffffffffe0 0xc0000000000000 0xa0000000000000 0x99000000000000 := by
  exact walk_sound 51 _ _ _ _ 0x1258d0c0a548130a408122854b8b2c5061716246162658591166c488146c99936505092e2c51334284882c647941e388982c2460e2c687111624d8d1234a0b1414406283880d1e3888b0c3c70d263cc090c20a8e1a3c98d165868a14646892454d8d1040d891e34c09103cb191618287 0 (by decide +kernel) 55
private theorem h46 : ¬Fits 55 0x7ffffffffffff0 0xc0000000000000 0xa0000000000000 0x90000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h43
  · intro e0 bit; exact h44
  · intro e0 e1 bit; exact h45
private theorem h47 : ¬Fits 55 0x7ffffffffffff8 0xc0000000000000 0xa0000000000000 0x80000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h35
  · intro e0 bit; exact h39
  · intro e0 e1 bit; exact h46
private theorem h48 : ¬Fits 55 0x7ffffffffffffc 0xc0000000000000 0x80000000000000 0x80000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h20
  · intro e0 bit; exact h47
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h49 : ¬Fits 55 0x7ffffffffffffe 0x80000000000000 0x80000000000000 0x80000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h48
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬TargetSums.Avoidable 55 3 := initial h49
end KardashevGuided55

namespace IntervalBounds
theorem forced_55 : ¬TargetSums.Avoidable 55 3 := KardashevGuided55.result
end IntervalBounds


theorem TargetSums.band_48_55 : TargetSums.band_48_55.Statement := by
  intro n lo hi
  by_cases h48 : n = 48
  · exact h48 ▸ IntervalBounds.forced_48
  by_cases h49 : n = 49
  · exact h49 ▸ IntervalBounds.forced_49
  by_cases h50 : n = 50
  · exact h50 ▸ IntervalBounds.forced_50
  by_cases h51 : n = 51
  · exact h51 ▸ IntervalBounds.forced_51
  by_cases h52 : n = 52
  · exact h52 ▸ IntervalBounds.forced_52
  by_cases h53 : n = 53
  · exact h53 ▸ IntervalBounds.forced_53
  by_cases h54 : n = 54
  · exact h54 ▸ IntervalBounds.forced_54
  have e : n=55 := by omega
  exact e ▸ IntervalBounds.forced_55
