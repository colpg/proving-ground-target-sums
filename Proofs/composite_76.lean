import TargetSums.Statements

namespace KS76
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
end KS76

namespace KS76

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

end KS76

namespace KS76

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
end KS76

namespace KG76At76
open KS76
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 76 0xfffffffffffffffefb0 0x1ffffff0000000000000 0x10000000000000000000 0x10000000000000000000 := by
  exact walk_sound 71 _ _ _ _ 0x23144d0914a548a53e38389362c49b1a45185082122332789220a704a02c344a144409891a4ca16324c70b28389a2202128908147904a10c9d3c448a5363cb07402c98a467cb9a242c39948106970a24a874a80e18 0 (by decide +kernel) 76
private theorem h1 : ¬Fits 76 0xfffffffffffffffefb0 0x1fff0000000000000000 0x10010000000000000000 0x10000000000000000000 := by
  exact walk_sound 71 _ _ _ _ 0x2526449924a4879124386871e8cf1c444929512390952a850083050d172a58f91244870536549a21e1479d261039a288ca922270a093640e243a98d933e4840a244c8931a3878f3638808081c9904a7cf0a14247250e50f952e6d2912a4881f324c48e3c40f143c4838f34806854820f960e392993c4c7940e391891e38d104a4c81f4884c9a2c5450b 0 (by decide +kernel) 76
private theorem h2 : ¬Fits 76 0xfffffffffffffffffb0 0x1fff0000000000000000 0x10000000000000000000 0x10000000000000000000 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h1
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h3 : ¬Fits 76 0xfbfffffffffffffff80 0x1fffe000000000000000 0x10400000000000000000 0x10000000000000000040 := by
  exact walk_sound 69 _ _ _ _ 0x1b4289296242c7a11c3c78e4828594349458d2c3869436445872a8ca0d306090a185108f1c50a0a2c8c8072238a07327898a4438a191654b93343441e106900a284cfa63878c881664f182a6cd0d3c44c112e9840d3650513341d10e1e2080e34712221078b8b2070f152e70d11182050e4888d1c18745243038e0e3838e25463851e1058c1e4688909 0 (by decide +kernel) 76
private theorem h4 : ¬Fits 76 0xfbfffffffffffffff80 0x1ffe0000000000000000 0x11440000000000000000 0x10000000000000000040 := by
  exact walk_sound 69 _ _ _ _ 0x44547103e4440f4630a9e1a20a121270c12245048e0e4499510511080e511991c70b1c284059e283ca0932847081a5881540443932290a8f184091a3c5858a 0 (by decide +kernel) 76
private theorem h5 : ¬Fits 76 0xfbfffffffffffffff80 0x1ffe0000000000000000 0x10400000000000000000 0x11000000000000000044 := by
  exact walk_sound 69 _ _ _ _ 0x2426604162090f931a209131828e931a44f101824a96125500f1054909248c48c2a58c94142d123263858d2a70a8b1478a961454b8c44285882458a8a20546153c3c508348501b2c34c12182c6132c41318206ca0d12708122038a08289480a2c389161468e241c20b144a60607 0 (by decide +kernel) 76
private theorem h6 : ¬Fits 76 0xfbfffffffffffffff90 0x1ffe0000000000000000 0x10400000000000000000 0x10000000000000000040 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h3
  · intro e0 bit; exact h4
  · intro e0 e1 bit; exact h5
private theorem h7 : ¬Fits 76 0xfbfffffffffffffff90 0x1fc00000000000000000 0x10c20000000000000000 0x10000000000000000040 := by
  exact walk_sound 70 _ _ _ _ 0x243e5080e143491518250961a5849146305082e54797144118f105c7902e846a410284872a58717186078e1a487912c5440e3a850263048d872e8132512848a52c40b212a40a14144900e1024913144900c10608141254f201a1cc153a4120a4a1c69b2250f8a103c6152234924181ca140e4920e125cb1746484192a6cb151e484221c24c9f282820b 0 (by decide +kernel) 76
private theorem h8 : ¬Fits 76 0xf3fffffffffffffff80 0x1ffc0000000000000000 0x10400000000000000020 0x10800000000000000042 := by
  exact walk_sound 68 _ _ _ _ 0x2d12044986134c484181a905880e90b92263440e40547152a344152438a2218203a1307099f383c48f4c6071218487882854794442cf171c211161c491101620387243498e20511a6484c80b1e60a8d2c3089e202c4922430b11482068f4248a15443c4943448b9c306c70a 0 (by decide +kernel) 76
private theorem h9 : ¬Fits 76 0xf3fffffffffffffff80 0x1fc00000000000000000 0x11440000000000000022 0x10800000000000000042 := by
  exact walk_sound 68 _ _ _ _ 0x10a44a40a8b0e94a0d28445871054692245c6082e8c40e124101f184c9081a49093327d192163ca181650a0b12392132040b8e1044c082a7880c0e68a8e2c8460f2a84816424458a 0 (by decide +kernel) 76
private theorem h10 : ¬Fits 76 0xf3fffffffffffffff80 0x1fc00000000000000000 0x10400000000000000020 0x11880000000000000046 := by
  exact walk_sound 68 _ _ _ _ 0xa174638c0f4a90a0a1648c8e30447080e34d8e205c78a105080b1a649080e310951a60b0d165498d305500b1420a1b184ce8f1465212448c81118203a42c352171c5498d1069119165890c105880b2a8058c0e5d213264490d4a40509 0 (by decide +kernel) 76
private theorem h11 : ¬Fits 76 0xf3fffffffffffffff90 0x1fc00000000000000000 0x10400000000000000020 0x10800000000000000042 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h8
  · intro e0 bit; exact h9
  · intro e0 e1 bit; exact h10
private theorem h12 : ¬Fits 76 0xfbfffffffffffffff90 0x1fc00000000000000000 0x10400000000000000000 0x10800000000000000042 := by
  apply split (p:=71) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h11
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h13 : ¬Fits 76 0xfbfffffffffffffffb0 0x1fc00000000000000000 0x10400000000000000000 0x10000000000000000040 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h6
  · intro e0 bit; exact h7
  · intro e0 e1 bit; exact h12
private theorem h14 : ¬Fits 76 0xfffffffffffffffffb0 0x1fc00000000000000000 0x10400000000000000000 0x10000000000000000000 := by
  apply split (p:=70) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h13
private theorem h15 : ¬Fits 76 0xffffffffffffffffff0 0x1fc00000000000000000 0x10000000000000000000 0x10000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h2
  · intro e0 bit; exact h14
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h16 : ¬Fits 76 0xdffffffffffffffff60 0x1fffc000000000000000 0x12000000000000000000 0x10000000000000000008 := by
  exact walk_sound 70 _ _ _ _ 0x2234349151a28f121a4cd9a26402941c4461444443142c40c0a2a7869b4a6d2851844f0f1a8861a282441b0a24c1f3844a94123cf992a6130a206c996185d20d1c94a9148411951c507a2265cd9c2a88e9a1888e1922287a41a78b0b 0 (by decide +kernel) 76
private theorem h17 : ¬Fits 76 0xddfffffffffffffff20 0x1fff8000000000000000 0x12240000000000000000 0x10000000000000000088 := by
  exact walk_sound 68 _ _ _ _ 0x192e78ba12834a921c4828b268471732842892458792365919c426460a 0 (by decide +kernel) 76
private theorem h18 : ¬Fits 76 0xddfffffffffffffff20 0x1fe00000000000000000 0x126c9000000000000000 0x10000000000000000088 := by
  exact walk_sound 68 _ _ _ _ 0x84c8f228480b2858592442c508266072026646984a5c8880a5ca082c58405288458b481450f2470c98425890c322cfa22c34b114234809 0 (by decide +kernel) 76
private theorem h19 : ¬Fits 76 0xddfffffffffffffff20 0x1fe00000000000000000 0x12240000000000000000 0x1040000000000000008a := by
  exact walk_sound 68 _ _ _ _ 0x48e204c48c8f487088a464c5154c406163898609403c8143c486944c34a2316245092a30f0f122cc8d443c493427858a108c889288490a225110d462c7212438a241e34e164a5c8241e44d141c24524263ca121a28a16164cd8f182441e2e30e9448546082878d141c2ca13124932516209961a5091a3030505 0 (by decide +kernel) 76
private theorem h20 : ¬Fits 76 0xddfffffffffffffff60 0x1fe00000000000000000 0x12240000000000000000 0x10000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h17
  · intro e0 bit; exact h18
  · intro e0 e1 bit; exact h19
private theorem h21 : ¬Fits 76 0xdffffffffffffffff60 0x1fe00000000000000000 0x12240000000000000000 0x10000000000000000008 := by
  apply split (p:=69) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h20
private theorem h22 : ¬Fits 76 0xddfffffffffffffff20 0x1fff8000000000000000 0x12000000000000000090 0x10200000000000000008 := by
  exact walk_sound 68 _ _ _ _ 0x1128848951a30998204c6923c586094290d181668b0a22908091a4098e288850c265459348384972690d0d1074b892e30ba41e2118d226ca8a2c5c9a42038610263d2124458585 0 (by decide +kernel) 76
private theorem h23 : ¬Fits 76 0xddfffffffffffffff20 0x1fe00000000000000000 0x12480000000000000092 0x10200000000000000008 := by
  exact walk_sound 68 _ _ _ _ 0x252e58d0a1e80a0d2c5060a1080c0d2a485082238695443050b405879330205171e80920203049d3470a1216905142a34ba11a285241c2c4962830ca11c34a2124807941434d911c4528c2024e941c4920a1e54b8a289058e1220a24148cb91102cc10146910b10312931c4d00a1a48a8a2a5c78b1058a203030485 0 (by decide +kernel) 76
private theorem h24 : ¬Fits 76 0xddfffffffffffffff20 0x1fe00000000000000000 0x12000000000000000090 0x10608000000000000008 := by
  exact walk_sound 68 _ _ _ _ 0x83c8909e2244823322caa210447102840b911c350131854990165088e244caa0182c41b2888d102e5120b3e4468a 0 (by decide +kernel) 76
private theorem h25 : ¬Fits 76 0xddfffffffffffffff60 0x1fe00000000000000000 0x12000000000000000090 0x10200000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h22
  · intro e0 bit; exact h23
  · intro e0 e1 bit; exact h24
private theorem h26 : ¬Fits 76 0xdffffffffffffffff60 0x1fe00000000000000000 0x12000000000000000000 0x10200000000000000008 := by
  apply split (p:=69) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h25
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h27 : ¬Fits 76 0xdffffffffffffffffe0 0x1fe00000000000000000 0x12000000000000000000 0x10000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h16
  · intro e0 bit; exact h21
  · intro e0 e1 bit; exact h26
private theorem h28 : ¬Fits 76 0xddfffffffffffffff40 0x1efde000000000000000 0x13200000000000000000 0x10000000000000000088 := by
  exact walk_sound 68 _ _ _ _ 0x253030a24202890f185128c162090f4664617265c80a1a60b921c2c41124350251e24e961e4090d144d191228c50d1254d0e2a8c8882c948911a6909f4c204981e5079b26407212a38e1b3a60606 0 (by decide +kernel) 76
private theorem h29 : ¬Fits 76 0xddfffffffffffffff40 0x1e3c0000000000000000 0x13b90000000000000000 0x10000000000000000088 := by
  exact walk_sound 68 _ _ _ _ 0x2890716486479d22409952420893163c8141040f0f2264c1f4a20609 0 (by decide +kernel) 76
private theorem h30 : ¬Fits 76 0xddfffffffffffffff40 0x1e3c0000000000000000 0x13200000000000000000 0x1080000000000000008c := by
  exact walk_sound 68 _ _ _ _ 0x852a43e50696129490f1684c8d24507091c5459248346081c84a0b3040709224c6963c305880c786902e20a261a2cc1e4c312162c2c7212a38b25103049a2238c941854921122c32516392190c5888b1044a974a4c68a 0 (by decide +kernel) 76
private theorem h31 : ¬Fits 76 0xddfffffffffffffff60 0x1e3c0000000000000000 0x13200000000000000000 0x10000000000000000088 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h28
  · intro e0 bit; exact h29
  · intro e0 e1 bit; exact h30
private theorem h32 : ¬Fits 76 0xdffffffffffffffff60 0x1e3c0000000000000000 0x13200000000000000000 0x10000000000000000008 := by
  apply split (p:=69) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h31
private theorem h33 : ¬Fits 76 0xdffffffffffffffff60 0x1e000000000000000000 0x13264000000000000000 0x10000000000000000008 := by
  exact walk_sound 70 _ _ _ _ 0x246caa34c70d921074d9236989081258d0f247098834649152a78d2310245114848c1a1e35221129109e486078d4278b15324489f1220e181a7ce18147529d462029a3440b994a3070b 0 (by decide +kernel) 76
private theorem h34 : ¬Fits 76 0xdffffffffffffffff60 0x1e000000000000000000 0x13200000000000000000 0x10200000000000000008 := by
  exact walk_sound 70 _ _ _ _ 0x194054914424c514123cc0a226069442404a12a38a1220251131e5120a12205944c58514243c5952a20aa41228b1f1a3030b4458e131e78c0a1864812309860b106ca98144d20c165d2a016589103c5d10a103049e1e38c0d2a487882a908172c7cc0d2a8520d1c2c305 0 (by decide +kernel) 76
private theorem h35 : ¬Fits 76 0xdffffffffffffffffe0 0x1e000000000000000000 0x13200000000000000000 0x10000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h32
  · intro e0 bit; exact h33
  · intro e0 e1 bit; exact h34
private theorem h36 : ¬Fits 76 0xdfffffffffffffffec0 0x1efef000000000000000 0x12000000000000000000 0x11000000000000000008 := by
  exact walk_sound 69 _ _ _ _ 0x1724409920e307a02454e8e0e2d1a5242ca8b323c48c2858a96183c9a01a243192458823288ca8a 0 (by decide +kernel) 76
private theorem h37 : ¬Fits 76 0xdfffffffffffffffec0 0x1ef00000000000000000 0x12120000000000000000 0x11000000000000000008 := by
  exact walk_sound 69 _ _ _ _ 0x212c2c5922a304a22c38a0f403058a3e3c8152a246194638920162450642607171a8880b0c60f241a24b11423c5954a8c9141234e931c5128c125059f243830a4824b0e3e3448b2c38f0c1284f8b147090f265c6092c38e111a28a18125d00f1464a172a2c307 0 (by decide +kernel) 76
private theorem h38 : ¬Fits 76 0xdfffffffffffffffec0 0x1ef00000000000000000 0x12000000000000000000 0x11110000000000000008 := by
  exact walk_sound 69 _ _ _ _ 0x890a2223cc10484c6971e2c524342ca0b26245061650a0a2880809185512330385252638b221e2c48d283890d2428612242ca211628aa31a251961c5cc951628a12384100a1824314465c715242c99f1c283152034a9c3c30487 0 (by decide +kernel) 76
private theorem h39 : ¬Fits 76 0xdffffffffffffffffc0 0x1ef00000000000000000 0x12000000000000000000 0x11000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h36
  · intro e0 bit; exact h37
  · intro e0 e1 bit; exact h38
private theorem h40 : ¬Fits 76 0xdffffffffffffffffc0 0x1e000000000000000000 0x12900000000000000000 0x11000000000000000008 := by
  exact walk_sound 70 _ _ _ _ 0x90c8c2e5111418449101280d0d269088c146898d4c546123638a1e1a245062484a8e36488171418b121e98b094a2830b0e7888f3038c9a1c2858c2e58d1e3a58c0e2c2c9990e287182c5c31540303891a792264a4478a26587963e3450b4258614483459b4830b13169078a0e5d12522385151a48716181cb142a38a14182528a0e2d01c18489090e58da21e3051c2c44a921c2838c2a589092a646a2222c308 0 (by decide +kernel) 76
private theorem h41 : ¬Fits 76 0xdffffffffffffffff80 0x1e780000000000000000 0x12000000000000000000 0x11880000000000000008 := by
  exact walk_sound 69 _ _ _ _ 0x2446890131848b88226850d4260616305040a286061c2648f0f142039b244081c1c3c5951648c0d2c4128d102c9171a6469f1e30415202ca231a9460a283ca0b2c6451a3e344214a38389 0 (by decide +kernel) 76
private theorem h42 : ¬Fits 76 0xdffffffffffffffff80 0x1e000000000000000000 0x12480000000000000000 0x11880000000000000008 := by
  exact walk_sound 69 _ _ _ _ 0x84a0e2c4cf95164c98b1424d101e506922c30a241c24508484c716145c7182030597247478b2c90b982a24407 0 (by decide +kernel) 76
private theorem h43 : ¬Fits 76 0xdffffffffffffffff80 0x1e000000000000000000 0x12000000000000000000 0x11ce2000000000000008 := by
  exact walk_sound 69 _ _ _ _ 0x90d973088b8e345078b30487981434c0f3a403891890913182c8952a2c521223c99f1e28c1a4834607125d0a52c2c916243c5181448b0b3058ba31630388 0 (by decide +kernel) 76
private theorem h44 : ¬Fits 76 0xdffffffffffffffffc0 0x1e000000000000000000 0x12000000000000000000 0x11880000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h41
  · intro e0 bit; exact h42
  · intro e0 e1 bit; exact h43
private theorem h45 : ¬Fits 76 0xdffffffffffffffffe0 0x1e000000000000000000 0x12000000000000000000 0x11000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h39
  · intro e0 bit; exact h40
  · intro e0 e1 bit; exact h44
private theorem h46 : ¬Fits 76 0xdfffffffffffffffff0 0x1e000000000000000000 0x12000000000000000000 0x10000000000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h27
  · intro e0 bit; exact h35
  · intro e0 e1 bit; exact h45
private theorem h47 : ¬Fits 76 0xffffffffffffffffff0 0x1e000000000000000000 0x12000000000000000000 0x10000000000000000000 := by
  apply split (p:=73) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h46
private theorem h48 : ¬Fits 76 0xffffffffffffffffff8 0x1e000000000000000000 0x10000000000000000000 0x10000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h15
  · intro e0 bit; exact h47
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h49 : ¬Fits 76 0xfffffffffffffffffc0 0x1bfd8000000000000000 0x14000000000000000000 0x10000000000000000000 := by
  exact walk_sound 71 _ _ _ _ 0x1e2670e121a2c8161c310182460d1220189920e6cf1312451981e9091b287ce230e34914207871a2c2c40d3c1d289105880b4a64d8f38989163c607193020c1f1a2c78e1640c12125ca1f2418a902444d13126491a4824a172a8098718683184838b094840ba618548933a45225464871c308d1194280f1e24812161624606468460630644a34288a0a 0 (by decide +kernel) 76
private theorem h50 : ¬Fits 76 0xfffffffffffffffffc0 0x1bb00000000000000000 0x14a00000000000000000 0x10000000000000000000 := by
  exact walk_sound 71 _ _ _ _ 0x48606962e405152a3c7924a2c50938447182034597243cc231838486223c6924628597484d21528307063c8079548608171a449251a3849f3234b90182ca981c5cf0e182441c2834c9714309101e5518e18251152a40a13124908a1854a20343431d263c9942230b24383478a16505202238c16126d1a41618592425099d2a50e1e3434407 0 (by decide +kernel) 76
private theorem h51 : ¬Fits 76 0xf7ffffffffffffffec0 0x1bbbb000000000000000 0x14000000000000000028 0x10800000000000000000 := by
  exact walk_sound 69 _ _ _ _ 0x1a41115145c6120e40c993c40709385461534185192630d964c550861a54c192654998148cb0b 0 (by decide +kernel) 76
private theorem h52 : ¬Fits 76 0xf7ffffffffffffffec0 0x1bb00000000000000000 0x14140000000000000028 0x10800000000000000000 := by
  exact walk_sound 69 _ _ _ _ 0x10253a40b0e402c81618292951e6070f142cc0a1a4c6064048790283c50e2c9510b2644591403830c302c79b267528c12351931c4908e1860920203529428386191e34b092c7488c149119412586941e30b942290791283caa03a30507 0 (by decide +kernel) 76
private theorem h53 : ¬Fits 76 0xf7ffffffffffffffec0 0x1bb00000000000000000 0x14000000000000000028 0x10908000000000000000 := by
  exact walk_sound 69 _ _ _ _ 0x1a886122634b11465862234405232c2872226303a3262899d2230592445c7142c44491404c9991c6cb244c34586 0 (by decide +kernel) 76
private theorem h54 : ¬Fits 76 0xf7fffffffffffffffc0 0x1bb00000000000000000 0x14000000000000000028 0x10800000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h51
  · intro e0 bit; exact h52
  · intro e0 e1 bit; exact h53
private theorem h55 : ¬Fits 76 0xfffffffffffffffffc0 0x1bb00000000000000000 0x14000000000000000000 0x10800000000000000000 := by
  apply split (p:=71) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h54
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h56 : ¬Fits 76 0xfffffffffffffffffe0 0x1bb00000000000000000 0x14000000000000000000 0x10000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h49
  · intro e0 bit; exact h50
  · intro e0 e1 bit; exact h55
private theorem h57 : ¬Fits 76 0xeffffffffffffffffa0 0x1b6c0000000000000000 0x15400000000000000000 0x10000000000000000010 := by
  exact walk_sound 70 _ _ _ _ 0x42992a5263ca1516292991c5879e1c2c50c224c5144c38589304078c2c905893c28e111e4860d166108f4a8920c1420f0e1a6079a2828a231a245a42c30c22463071b2a5c61324351203a852901014f911e60d8f1894b0c2634a0c0a20aa01888c903440891443c58a2e3d08f267cd241058b9a4628689364c8142e284154a8460e124cb8a28488181c650931214a8e4274a8d308469138707202070c0c4448587 0 (by decide +kernel) 76
private theorem h58 : ¬Fits 76 0xeffffffffffffffffa0 0x1b000000000000000000 0x15550000000000000000 0x10000000000000000010 := by
  exact walk_sound 70 _ _ _ _ 0x48445971874a933c2c7091c3880d2c28ba5143039a283878f1c24aa51c3099418952252a2488f122c8070a4cc0b2c60689303c79f1a30d133638a0b1288f0726952242624aa528408921614a202e2d1122868b0a126081f1c28905408c507285ca8b3058c221424608 0 (by decide +kernel) 76
private theorem h59 : ¬Fits 76 0xebfffffffffffffff80 0x1b00000000000000006c 0x15ea0000000000000000 0x10400000000000000010 := by
  exact walk_sound 68 _ _ _ _ 0x264a907961a34b0a3c647144c38508364c718144d20d18885153c54519247c6881624e0e1e4c6933890708244c788425c5912a2069b1a412981264c091660908143129718544944820f971e64a8f4a3860a2a486922c4098e1820b1b4c20c241a24587 0 (by decide +kernel) 76
private theorem h60 : ¬Fits 76 0xebfffffffffffffff80 0x1b00000000000000006c 0x15400000000000000000 0x10c20000000000000010 := by
  exact walk_sound 68 _ _ _ _ 0x8a11e8d29c1a3cc0b4250710264840c4a487a226384131e4081c1e205212834992202d0921e51090142048b463cb0c2c34b921829115185060d1250b0d2e8858a108532526553141a211951a5c90c102cc9422507142c4851d222c487 0 (by decide +kernel) 76
private theorem h61 : ¬Fits 76 0xebfffffffffffffffa0 0x1b00000000000000006c 0x15400000000000000000 0x10400000000000000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h59
  · intro e0 e1 bit; exact h60
private theorem h62 : ¬Fits 76 0xeffffffffffffffffa0 0x1b000000000000000000 0x15400000000000000000 0x10400000000000000010 := by
  apply split (p:=70) (by decide)
  · intro bit; exact h61
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h63 : ¬Fits 76 0xeffffffffffffffffe0 0x1b000000000000000000 0x15400000000000000000 0x10000000000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h57
  · intro e0 bit; exact h58
  · intro e0 e1 bit; exact h62
private theorem h64 : ¬Fits 76 0xfffffffffffffffffe0 0x1b000000000000000000 0x15400000000000000000 0x10000000000000000000 := by
  apply split (p:=72) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h63
private theorem h65 : ¬Fits 76 0xeffffffffffffffff80 0x1bff6000000000000000 0x14000000000000000014 0x11000000000000000000 := by
  exact walk_sound 69 _ _ _ _ 0x80a0e305080c3c38a163c386081e80b08308490e2440714448040c2c6091224406a0427ca0a 0 (by decide +kernel) 76
private theorem h66 : ¬Fits 76 0xeffffffffffffffff80 0x1bd80000000000000000 0x14500000000000000014 0x11000000000000000000 := by
  exact walk_sound 69 _ _ _ _ 0x408ca0b305061a4234589286900b12512a246813202c5061a2848c1c1c4051d2634a141438b101868f8d161cb8d224110e1854c132c446872848f901848b0a4a38488 0 (by decide +kernel) 76
private theorem h67 : ¬Fits 76 0xeffffffffffffffff80 0x1bd80000000000000000 0x14000000000000000014 0x11440000000000000000 := by
  exact walk_sound 69 _ _ _ _ 0x9163e88a0c1c50788286070b3e4c68e322cc1330445880e98f8c221d0991e585a42a3ca25161c61c202c51f343c9a42234aa028311a43c283a33434793167890c1440b0c3848f8a161c41e2830a1e1840c0e2430e203c28409 0 (by decide +kernel) 76
private theorem h68 : ¬Fits 76 0xeffffffffffffffffc0 0x1bd80000000000000000 0x14000000000000000014 0x11000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h65
  · intro e0 bit; exact h66
  · intro e0 e1 bit; exact h67
private theorem h69 : ¬Fits 76 0xeffffffffffffffff40 0x1b360000000000000000 0x14a00000000000000014 0x11000000000000000000 := by
  exact walk_sound 69 _ _ _ _ 0x89015285058926546183a8c5891488c0d2850589325cb11129078a105d1152238516263081d1e285951c4cb0c1e687094a5d28a1621012164098b1850b0a348868b106490e185068b3438c9018288a61e4d28e4248486 0 (by decide +kernel) 76
private theorem h70 : ¬Fits 76 0xeffffffffffffffff40 0x1b000000000000000000 0x14a94000000000000014 0x11000000000000000000 := by
  exact walk_sound 69 _ _ _ _ 0x4a90b8d4c585971c2c5062a5c5102654f0c1624d16245c3153e306912a908952888c8c2468b960c344a3285c5932a2c62528348a11c30488 0 (by decide +kernel) 76
private theorem h71 : ¬Fits 76 0xeffffffffffffffff40 0x1b000000000000000000 0x14a00000000000000014 0x11220000000000000000 := by
  exact walk_sound 69 _ _ _ _ 0x12972430a122c2c81b1e40b0b28448173c3040940585a22e38a9818490111220525484890d164ca8e2e90709147ca8f26986892c907241628406 0 (by decide +kernel) 76
private theorem h72 : ¬Fits 76 0xeffffffffffffffffc0 0x1b000000000000000000 0x14a00000000000000014 0x11000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h69
  · intro e0 bit; exact h70
  · intro e0 e1 bit; exact h71
private theorem h73 : ¬Fits 76 0xeffffffffffffffffc0 0x1b000000000000000000 0x14000000000000000014 0x11880000000000000000 := by
  exact walk_sound 70 _ _ _ _ 0xf3c54b8b2270d9e3c3cc8d323528c167ce0f243480c1c90b0b1644b121e28b8a2460b0d2a54e0f1c1c41c24408171a50a0c264458a0e54918202cba43260a252a8c68e142031042686932c2c41f4a4481e1c30521383cb0d2e3c50b42587124634596462d1a03e185113058a211828c211e20389 0 (by decide +kernel) 76
private theorem h74 : ¬Fits 76 0xeffffffffffffffffe0 0x1b000000000000000000 0x14000000000000000014 0x11000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h68
  · intro e0 bit; exact h72
  · intro e0 e1 bit; exact h73
private theorem h75 : ¬Fits 76 0xfffffffffffffffffe0 0x1b000000000000000000 0x14000000000000000000 0x11000000000000000000 := by
  apply split (p:=72) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h74
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h76 : ¬Fits 76 0xffffffffffffffffff0 0x1b000000000000000000 0x14000000000000000000 0x10000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h56
  · intro e0 bit; exact h64
  · intro e0 e1 bit; exact h75
private theorem h77 : ¬Fits 76 0xf7fffffffffffffff90 0x18e30000000000000000 0x16800000000000000000 0x10000000000000000020 := by
  exact walk_sound 70 _ _ _ _ 0x88b8c465068a44586974234509323080c363879126350a4162441d2a30a142220a23483459e263d2932020c97407928b1854c91142c812225920b106061f1c8530d12112a4485c5883280b8b2c3ca1514246961e20d17245c98b3458da21424618184ca222238b1124509a2322441b364c91e3e347122a50c2018248212658d844038587 0 (by decide +kernel) 76
private theorem h78 : ¬Fits 76 0xf7fffffffffffffff90 0x18c00000000000000000 0x16da0000000000000000 0x10000000000000000020 := by
  exact walk_sound 70 _ _ _ _ 0x222a2d2961c105942435223222cb8c08252902454b8e085118e129058a3a60896369448c1c5d09928949102c40d8f182c5071e48c0e224c5872a8c7a23e650260e30ba018311a43c5c8a34238c251c4c68f2e7ce1c3a50714263cc8724646150e289131a3cc9c3e2c488 0 (by decide +kernel) 76
private theorem h79 : ¬Fits 76 0xf3fffffffffffffff80 0x19cc0000000000000000 0x1680000000000000005a 0x10400000000000000020 := by
  exact walk_sound 68 _ _ _ _ 0x12a0402c8981250c8c1a8ca0b2e50589405c592442c60a2a5470a3c4d18c3a284a12a3cb181228997186110d142c41244350244a4478c444c61a2c344a52834a241a20a971e2120c1228f0d2268a8a1c5c9221e2062530348221e5cd101028d252c5d18e3c48587 0 (by decide +kernel) 76
private theorem h80 : ¬Fits 76 0xf3fffffffffffffff80 0x18c00000000000000000 0x1680000000000000005a 0x11440000000000000022 := by
  exact walk_sound 68 _ _ _ _ 0x5983a7cb8f364078d464441246246902c2c9141e247244654723264099c1c303952e2091c4298f132054a0f10384a32238a971230916184110f122090f1c48f8d1268ca2282038a 0 (by decide +kernel) 76
private theorem h81 : ¬Fits 76 0xf3fffffffffffffff90 0x18c00000000000000000 0x1680000000000000005a 0x10400000000000000020 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h79
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h80
private theorem h82 : ¬Fits 76 0xf7fffffffffffffff90 0x18c00000000000000000 0x16800000000000000000 0x10400000000000000020 := by
  apply split (p:=70) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h81
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h83 : ¬Fits 76 0xf7fffffffffffffffd0 0x18c00000000000000000 0x16800000000000000000 0x10000000000000000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h77
  · intro e0 bit; exact h78
  · intro e0 e1 bit; exact h82
private theorem h84 : ¬Fits 76 0xfffffffffffffffffd0 0x18c00000000000000000 0x16800000000000000000 0x10000000000000000000 := by
  apply split (p:=71) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h83
private theorem h85 : ¬Fits 76 0xfffffffffffffffff50 0x18300000000000000000 0x16b40000000000000000 0x10000000000000000000 := by
  exact walk_sound 71 _ _ _ _ 0x88a0e30543151648614204d0151e60889324c9a21a30aa34454a203a2ce8d4a2c90a4288a8d2864704205108d144c7a01630b201a2898c265059b46891a1141030c2684d192e8889030391912060b214028488 0 (by decide +kernel) 76
private theorem h86 : ¬Fits 76 0xfffffffffffffffff50 0x18000000000000000000 0x16bd6800000000000000 0x10000000000000000000 := by
  exact walk_sound 71 _ _ _ _ 0x2494c0b3260ba1341061f483d01e1480aa52a50484224069914688a02c54b9436449962664c9f18305902474e0a3c41008464858624482082065299348c51712744092e60f153e4078e 0 (by decide +kernel) 76
private theorem h87 : ¬Fits 76 0xfffffffffffffffff50 0x18000000000000000000 0x16b40000000000000000 0x10200000000000000000 := by
  exact walk_sound 71 _ _ _ _ 0x2890715425c817103ce112058789444c893327c68c284c499403461c2c4c688422060b4a5471a2a305a51e78b181260e8d162020a3a548102e3ca963c40788208cc112e7521c2e2cb991a309122a310a4424088e3e546143a38698207470d0828486 0 (by decide +kernel) 76
private theorem h88 : ¬Fits 76 0xfffffffffffffffffd0 0x18000000000000000000 0x16b40000000000000000 0x10000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h85
  · intro e0 bit; exact h86
  · intro e0 e1 bit; exact h87
private theorem h89 : ¬Fits 76 0xf7fffffffffffffff80 0x18600000000000000030 0x17e80000000000000000 0x10800000000000000000 := by
  exact walk_sound 69 _ _ _ _ 0x206458f2a30d25144910e1034893268870d4290b152c2c7a42c40a8f364060b128c90d2e5858e4848b0e1e4858d34485082c4c6144c344242e611081644f0e2c8c41e1a28487 0 (by decide +kernel) 76
private theorem h90 : ¬Fits 76 0xf7fffffffffffffff80 0x18000000000000000030 0x17ffa000000000000000 0x10800000000000000000 := by
  exact walk_sound 69 _ _ _ _ 0x288088c224c688305c99c1e3849c309098b488c89520508950e4100c10910252e5840d3a588160e5489d1a3058a 0 (by decide +kernel) 76
private theorem h91 : ¬Fits 76 0xf7fffffffffffffff80 0x18000000000000000030 0x17e80000000000000000 0x10c20000000000000000 := by
  exact walk_sound 69 _ _ _ _ 0x22691942830d951c8498f0e34f951854a0a1a20e171a2cd141c38b0f4858d2516290163c78a191450a8e166128c464861c2a7878a1620b251e7508b40506944a3089e2430a141a6511f1620389 0 (by decide +kernel) 76
private theorem h92 : ¬Fits 76 0xf7fffffffffffffffc0 0x18000000000000000030 0x17e80000000000000000 0x10800000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h89
  · intro e0 bit; exact h90
  · intro e0 e1 bit; exact h91
private theorem h93 : ¬Fits 76 0xf7fffffffffffffffc0 0x18000000000000000030 0x16800000000000000000 0x11880000000000000000 := by
  exact walk_sound 70 _ _ _ _ 0x102464c214840f192c68f901e40911187ca0b3030b141648fa4161c40d3a48695303850f304d010182ca152050fa23a30aa02c389980c5510b0e28688488ca0f109078e2a5040b0e509931c5d08f327468710291191c586182a9070a165c6261e28915165508c106ce1f1a1c309 0 (by decide +kernel) 76
private theorem h94 : ¬Fits 76 0xf7fffffffffffffffd0 0x18000000000000000030 0x16800000000000000000 0x10800000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h92
  · intro e0 e1 bit; exact h93
private theorem h95 : ¬Fits 76 0xfffffffffffffffffd0 0x18000000000000000000 0x16800000000000000000 0x10800000000000000000 := by
  apply split (p:=71) (by decide)
  · intro bit; exact h94
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h96 : ¬Fits 76 0xffffffffffffffffff0 0x18000000000000000000 0x16800000000000000000 0x10000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h84
  · intro e0 bit; exact h88
  · intro e0 e1 bit; exact h95
private theorem h97 : ¬Fits 76 0xfffffffffffffffff80 0x19ef3000000000000000 0x14000000000000000000 0x12000000000000000000 := by
  exact walk_sound 70 _ _ _ _ 0x1c412141a4c8114c38413203cb0c1620a974830507364c6902234616226080e0e54b912828d9c422c41324911911e7050c2e3c6a24238e1f448c809 0 (by decide +kernel) 76
private theorem h98 : ¬Fits 76 0xfffffffffffffffff80 0x19cc0000000000000000 0x14500000000000000000 0x12000000000000000000 := by
  exact walk_sound 70 _ _ _ _ 0x4cf9e4a786122824a19122ca1b1a5d10d1229013204888c165118d2e3d10d128120c142088c2238c1e428090c2848608148d31616586a314304a52e28b0a3c4058d2c644933e385962431121268cd9e4c34407 0 (by decide +kernel) 76
private theorem h99 : ¬Fits 76 0xfffffffffffffffff80 0x19cc0000000000000000 0x14000000000000000000 0x12480000000000000000 := by
  exact walk_sound 70 _ _ _ _ 0x2e84f941828c8e20585892464798209470b105c90e282c9241a29122225caa01828c214440487 0 (by decide +kernel) 76
private theorem h100 : ¬Fits 76 0xfffffffffffffffffc0 0x19cc0000000000000000 0x14000000000000000000 0x12000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h97
  · intro e0 bit; exact h98
  · intro e0 e1 bit; exact h99
private theorem h101 : ¬Fits 76 0xf7fffffffffffffff40 0x19b30000000000000000 0x14a00000000000000000 0x12000000000000000024 := by
  exact walk_sound 69 _ _ _ _ 0x64464813145872024346232638c251828994188cfa6161849c285030b4a4c594282c4942c3899b1e286112624c1c222ca25225100e1218613268c6111894718324c688 0 (by decide +kernel) 76
private theorem h102 : ¬Fits 76 0xf7fffffffffffffff40 0x19800000000000000000 0x14a94000000000000000 0x12000000000000000024 := by
  exact walk_sound 69 _ _ _ _ 0x232620c262034a0f144d18f0c60f8c102c8151a50f0d1460c982c9490d3060b86102d2941c5ca08146471822289a11818589 0 (by decide +kernel) 76
private theorem h103 : ¬Fits 76 0xf7fffffffffffffff40 0x19800000000000000000 0x14a00000000000000000 0x12240000000000000024 := by
  exact walk_sound 69 _ _ _ _ 0x232860b1f2a309141c210171c4c991102d1931e5128d1454a0c2a8c78b1080a8e224078c288c891404040b122d2132824624262c89b20304142238aa51c20ba332504922e30c1e1634506 0 (by decide +kernel) 76
private theorem h104 : ¬Fits 76 0xf7fffffffffffffffc0 0x19800000000000000000 0x14a00000000000000000 0x12000000000000000024 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h101
  · intro e0 bit; exact h102
  · intro e0 e1 bit; exact h103
private theorem h105 : ¬Fits 76 0xfffffffffffffffffc0 0x19800000000000000000 0x14a00000000000000000 0x12000000000000000000 := by
  apply split (p:=71) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h104
private theorem h106 : ¬Fits 76 0xfffffffffffffffffc0 0x19800000000000000000 0x14000000000000000000 0x12900000000000000000 := by
  exact walk_sound 71 _ _ _ _ 0x64f234a44d992c84a0c2c3c8893e5c8942a985091818f171c60b8c1468c963c40709168121d283431f2438a9316184932a34b1f1c40f090c2c5232238b0c2c30c111624a251c952a24a4460f40447932a18592463860a0e4d1931a5c4932028d0d225508d14649a21c243902a3ca9e202c5903234b22201ca1e4c2caa3181c497207499c2828308 0 (by decide +kernel) 76
private theorem h107 : ¬Fits 76 0xfffffffffffffffffe0 0x19800000000000000000 0x14000000000000000000 0x12000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h100
  · intro e0 bit; exact h105
  · intro e0 e1 bit; exact h106
private theorem h108 : ¬Fits 76 0xfbfffffffffffffff20 0x1870c000000000000000 0x15400000000000000000 0x12000000000000000048 := by
  exact walk_sound 69 _ _ _ _ 0x4901218489892a847851480a8e262890d2c3861f429428916592252e288101e3cd10122ce0e1e3cf9014387102c7470b1214a15184100e123c98b2c8460a303c5133240688 0 (by decide +kernel) 76
private theorem h109 : ¬Fits 76 0xfbfffffffffffffff20 0x18600000000000000000 0x156a8000000000000000 0x12000000000000000048 := by
  exact walk_sound 69 _ _ _ _ 0x8cb0b2e9078c2a5869548310250a2c5261a40d0c1e8868a30749964858591364060e464459722286142230b9c3e2c488 0 (by decide +kernel) 76
private theorem h110 : ¬Fits 76 0xfbfffffffffffffff20 0x18600000000000000000 0x15400000000000000000 0x12240000000000000048 := by
  exact walk_sound 69 _ _ _ _ 0x222e5892230306992c38714185d18e16252981a9098e12446924a385a12a30c141628a15185510d16244222628b961e30a18183d0901a24f13165060c225859c1c405894a5881634847241e28405 0 (by decide +kernel) 76
private theorem h111 : ¬Fits 76 0xfbfffffffffffffffa0 0x18600000000000000000 0x15400000000000000000 0x12000000000000000048 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h108
  · intro e0 bit; exact h109
  · intro e0 e1 bit; exact h110
private theorem h112 : ¬Fits 76 0xfffffffffffffffffa0 0x18600000000000000000 0x15400000000000000000 0x12000000000000000000 := by
  apply split (p:=70) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h111
private theorem h113 : ¬Fits 76 0xfffffffffffffffffa0 0x18000000000000000000 0x15550000000000000000 0x12000000000000000000 := by
  exact walk_sound 71 _ _ _ _ 0xf8d144890f1888a8e246878c1678b0e1e6c80c2a511202634816101478a124ce102a58a221638b97204cb18426469c3a4c4962a24b9e202050c1c609201e30aa332793182a4c58d444869b206070a18209a02c349121c28994165128a1824287 0 (by decide +kernel) 76
private theorem h114 : ¬Fits 76 0xfffffffffffffffffa0 0x18000000000000000000 0x15400000000000000000 0x12480000000000000000 := by
  exact walk_sound 71 _ _ _ _ 0x4889d2c68e8e2040d92188498c2c4c59928283891a510981a48a0e124c98c2c4d20d141d1a3342ca9042487914038609465451726405992a2899d362c487104d293164cd0c1250a0f227880d1430912146910e1658ba51c94e0b2224405 0 (by decide +kernel) 76
private theorem h115 : ¬Fits 76 0xfffffffffffffffffe0 0x18000000000000000000 0x15400000000000000000 0x12000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h112
  · intro e0 bit; exact h113
  · intro e0 e1 bit; exact h114
private theorem h116 : ¬Fits 76 0xfffffffffffffffff60 0x18300000000000000000 0x14000000000000000000 0x13200000000000000000 := by
  exact walk_sound 71 _ _ _ _ 0x2c791a22038c151424b941a3c8a22c38b0f383848b0c3ca90243cd901634c902630e0f1658a194430486107091f345060d225c7143e7468b3a4109c325c50c4a5061b3c2c6892a5050e483c5991c489992430aa5143908f4a30688245881424906893c58799183c5172240ba51424414209489d2c2c305 0 (by decide +kernel) 76
private theorem h117 : ¬Fits 76 0xfffffffffffffffff60 0x18000000000000000000 0x14280000000000000000 0x13200000000000000000 := by
  exact walk_sound 71 _ _ _ _ 0x14465cf2428288a12a3cda0202849e38388131c28b931e74c1b142441546507974a511201e38ba5205ca922a50f16165898a1838621288d19b18392961c5908e16251971a4c88b1254a8c308860b1414406 0 (by decide +kernel) 76
private theorem h118 : ¬Fits 76 0xfffffffffffffffff60 0x18000000000000000000 0x14000000000000000000 0x13264000000000000000 := by
  exact walk_sound 71 _ _ _ _ 0x162c2a64a890a0183ce9f409118b2a8108d3088815464cb852688c134c48a194254616405c60b1e7cc16285500c2c712124a98a9f1a185893088e932224a8c2658e11122d191204ca1216650904634d923a91325162440a 0 (by decide +kernel) 76
private theorem h119 : ¬Fits 76 0xfffffffffffffffffe0 0x18000000000000000000 0x14000000000000000000 0x13200000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h116
  · intro e0 bit; exact h117
  · intro e0 e1 bit; exact h118
private theorem h120 : ¬Fits 76 0xffffffffffffffffff0 0x18000000000000000000 0x14000000000000000000 0x12000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h107
  · intro e0 bit; exact h115
  · intro e0 e1 bit; exact h119
private theorem h121 : ¬Fits 76 0xffffffffffffffffff8 0x18000000000000000000 0x14000000000000000000 0x10000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h76
  · intro e0 bit; exact h96
  · intro e0 e1 bit; exact h120
private theorem h122 : ¬Fits 76 0xffffffffffffffffffc 0x18000000000000000000 0x10000000000000000000 0x10000000000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h48
  · intro e0 bit; exact h121
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h123 : ¬Fits 76 0xffffffffffffffffffe 0x10000000000000000000 0x10000000000000000000 0x10000000000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h122
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬TargetSums.Avoidable 76 3 := initial h123
end KG76At76

namespace KB76
theorem forced_76 : ¬TargetSums.Avoidable 76 3 := KG76At76.result
end KB76


theorem TargetSums.composite_76 : TargetSums.composite_76.Statement := KB76.forced_76
