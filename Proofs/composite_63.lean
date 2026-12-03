import TargetSums.Statements

namespace KS63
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
end KS63

namespace KS63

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

end KS63

namespace KS63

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
end KS63

namespace KG63At63
open KS63
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 63 0x7fffffffffffefb0 0xffffff8000000000 0x8000000000000000 0x8000000000000000 := by
  exact walk_sound 58 _ _ _ _ 0x3c3478d2c6841d2468e951a4058f3c34f1d1048a042a5891f26547092a5428b3a20388225438a2c20485367c81c2844b942e40798 0 (by decide +kernel) 63
private theorem h1 : ¬Fits 63 0x7fffffffffffefb0 0xfff8000000000000 0x8008000000000000 0x8000000000000000 := by
  exact walk_sound 58 _ _ _ _ 0xd181c34c9e1c3c90e1a7cc15125089b3070b9d207cb121c3c71e081cb8e2844a9412387912c4040a1e4c9073a505153c14e922840e912a3cc9138147921a28f171e748933c54f89264069426483923834c933e74f161c4c6923e38e1c2a7850b 0 (by decide +kernel) 63
private theorem h2 : ¬Fits 63 0x7fffffffffffffb0 0xfff8000000000000 0x8000000000000000 0x8000000000000000 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h1
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h3 : ¬Fits 63 0x7dffffffffffff80 0xffff000000000000 0x8200000000000000 0x8000000000000040 := by
  exact walk_sound 56 _ _ _ _ 0x1f163c99a1638d0b1a586953c2c38b1a64e0f3474714201c7153c2891e36344071a6ca903c7061a2a3cc8a323c39e226c3983a44690383038c226c41f1e1ce953a608971660909 0 (by decide +kernel) 63
private theorem h4 : ¬Fits 63 0x7dffffffffffff80 0xfff0000000000000 0x8a20000000000000 0x8000000000000040 := by
  exact walk_sound 56 _ _ _ _ 0x4490c12748101c1ca94227848d1c7480b2444e0e1044b1c0e54d8f2a643892c7c58a 0 (by decide +kernel) 63
private theorem h5 : ¬Fits 63 0x7dffffffffffff80 0xfff0000000000000 0x8200000000000000 0x8800000000000044 := by
  exact walk_sound 56 _ _ _ _ 0x153e786883a4060a1e3c60924384111e7461a3e28599242c8131628e961434e8a162090e1444f0a106ce9a3c4c80c16649973c34495387489410447132028a8f246c4952028495205c7081a586942660607 0 (by decide +kernel) 63
private theorem h6 : ¬Fits 63 0x7dffffffffffff90 0xfff0000000000000 0x8200000000000000 0x8000000000000040 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h3
  · intro e0 bit; exact h4
  · intro e0 e1 bit; exact h5
private theorem h7 : ¬Fits 63 0x7dffffffffffff90 0xfe00000000000000 0x8610000000000000 0x8000000000000040 := by
  exact walk_sound 57 _ _ _ _ 0x147090f1824d1812485081e605111040f8a121cb12183099c1a5cd150e54f881c6469c3c384133058819144080c10248933e2099c1a1c4162228a153e3ce911a706071e4c48c285c410203c987343089a2e2820b 0 (by decide +kernel) 63
private theorem h8 : ¬Fits 63 0x7dffffffffffff90 0xfe00000000000000 0x8200000000000000 0x8400000000000042 := by
  exact walk_sound 57 _ _ _ _ 0x131e70f1b203888d22504163e2038c1a4458e203070a105058f1474a99101cd8e1a48d8d105470b222069b3a303932248f901424e8b1e1cf8b1a40388205cd081c24d9f1e3458f1a747981e2471c20444113a3039136407922c4c88b1444d9e3c3478c0e3c71d2c38a1b1a20d1b1c4cd8c101c98d247889f1e24c8f1c6c90f104071c1844d8b101c6931c5898b2e7498f20308952e405891864f0d2e50a8f1270c8d3e38504 0 (by decide +kernel) 63
private theorem h9 : ¬Fits 63 0x7dffffffffffffb0 0xfe00000000000000 0x8200000000000000 0x8000000000000040 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h6
  · intro e0 bit; exact h7
  · intro e0 e1 bit; exact h8
private theorem h10 : ¬Fits 63 0x7fffffffffffffb0 0xfe00000000000000 0x8200000000000000 0x8000000000000000 := by
  apply split (p:=57) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h9
private theorem h11 : ¬Fits 63 0x7ffffffffffffff0 0xfe00000000000000 0x8000000000000000 0x8000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h2
  · intro e0 bit; exact h10
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h12 : ¬Fits 63 0x6fffffffffffff60 0xfffe000000000000 0x9000000000000000 0x8000000000000008 := by
  exact walk_sound 57 _ _ _ _ 0x40e951448c91264ce900a448861e54a9f1848d111e30e94122078c2a60d99343c60626509971c447851a70c9b1420e102a5c9881e146051a608183254b0b 0 (by decide +kernel) 63
private theorem h13 : ¬Fits 63 0x6fffffffffffff60 0xff00000000000000 0x9120000000000000 0x8000000000000008 := by
  exact walk_sound 57 _ _ _ _ 0xf15323c88c2e4c48e203489d1228f14164ce8b1420e941850e0d2c3c70b1e34f9e1e4448a3a485113630488223091f2a50594242099f3c305051a38990164459d142080d1844f1d101499c143441a3a3498c324c6973034809227cf141a44a8b2a74f89263c9923a30506 0 (by decide +kernel) 63
private theorem h14 : ¬Fits 63 0x6fffffffffffff60 0xff00000000000000 0x9000000000000000 0x8100000000000008 := by
  exact walk_sound 57 _ _ _ _ 0x5cb1d363c88e284470d34386121644a8e226c60b103ca9b284088b2e3451c3c68892142060e222081b142ce8f1440d971824b9e3a3c5103c285161e2c492203491a3238790127868f206c7091060f111e2060b2034a8f1060f8c121491c3c2c90c2250f8c126890b207c48d1e3c60c2a24c9f1a2079a184cc0f10548992a7c70f26549112c2c286 0 (by decide +kernel) 63
private theorem h15 : ¬Fits 63 0x6fffffffffffffe0 0xff00000000000000 0x9000000000000000 0x8000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h12
  · intro e0 bit; exact h13
  · intro e0 e1 bit; exact h14
private theorem h16 : ¬Fits 63 0x6fffffffffffff60 0xf1e0000000000000 0x9900000000000000 0x8000000000000008 := by
  exact walk_sound 57 _ _ _ _ 0xf3a6478d242480d1820a0f163c495382c4062230e8d16649972238a11226840c126ca0c24245861e3c41a3e345123c688102420893104081b103049a1a3088a28745882c44614382869226687892630793145899c1a248111044e081250e902a60a993e30305 0 (by decide +kernel) 63
private theorem h17 : ¬Fits 63 0x6fffffffffffff60 0xf000000000000000 0x9932000000000000 0x8000000000000008 := by
  exact walk_sound 57 _ _ _ _ 0x1432404102a204922618b1f3c245052274a1a3624a1e185c29c18246992c305153030792346470b 0 (by decide +kernel) 63
private theorem h18 : ¬Fits 63 0x6fffffffffffff60 0xf000000000000000 0x9900000000000000 0x8100000000000008 := by
  exact walk_sound 57 _ _ _ _ 0x2c7ce9122346122024e111250909102cf9d242899e3828f8c0c4c8152834588263c5163c3059432705923e2060924486913a3c4153e74e911a28c8d1c2c305 0 (by decide +kernel) 63
private theorem h19 : ¬Fits 63 0x6fffffffffffffe0 0xf000000000000000 0x9900000000000000 0x8000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h16
  · intro e0 bit; exact h17
  · intro e0 e1 bit; exact h18
private theorem h20 : ¬Fits 63 0x6fffffffffffffc0 0xf780000000000000 0x9000000000000000 0x8800000000000008 := by
  exact walk_sound 57 _ _ _ _ 0x1b2060693143880a0c3c8091868a901438912162478e263099c1438b8d126868e1c4851e3c304862c347152a283151e6c6090e6c8091e34e8c162880f186881b122831a1638710161889e0c24a17363ca89223c7061430a0b267058a36484913e345112628a9f161839a1c30a8e3e1c593204c6132c506890c50b143a54508 0 (by decide +kernel) 63
private theorem h21 : ¬Fits 63 0x6fffffffffffffc0 0xf000000000000000 0x9480000000000000 0x8800000000000008 := by
  exact walk_sound 57 _ _ _ _ 0x1438749893c3460a2c44613242450628347122a283132c3c99d1418587162c70a302c60a32589143040c8a1e7c3891a7c90a287c50b1c5059b24705073c3050f2c3038d3638818141c5911c1cc19182888f185481f222c308 0 (by decide +kernel) 63
private theorem h22 : ¬Fits 63 0x6fffffffffffffc0 0xf000000000000000 0x9000000000000000 0x8c40000000000008 := by
  exact walk_sound 57 _ _ _ _ 0x71d3e70797166498a265048c2474895162880e1448d8c0e24c90162c68f145890f2c2c607106cf9e16445093050691362450832445143030597142cf9e12203902874e12144c8080e4050f163c88d206468822504123664514203441f1c1c486 0 (by decide +kernel) 63
private theorem h23 : ¬Fits 63 0x6fffffffffffffe0 0xf000000000000000 0x9000000000000000 0x8800000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h20
  · intro e0 bit; exact h21
  · intro e0 e1 bit; exact h22
private theorem h24 : ¬Fits 63 0x6ffffffffffffff0 0xf000000000000000 0x9000000000000000 0x8000000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h15
  · intro e0 bit; exact h19
  · intro e0 e1 bit; exact h23
private theorem h25 : ¬Fits 63 0x7ffffffffffffff0 0xf000000000000000 0x9000000000000000 0x8000000000000000 := by
  apply split (p:=60) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h24
private theorem h26 : ¬Fits 63 0x7ffffffffffffff8 0xf000000000000000 0x8000000000000000 0x8000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h11
  · intro e0 bit; exact h25
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h27 : ¬Fits 63 0x7fffffffffffffc0 0xdfec000000000000 0xa000000000000000 0x8000000000000000 := by
  exact walk_sound 58 _ _ _ _ 0x2a58d900e44c8e185491d22708062848b93126080f22786872c444953e2c4111a1c5882e40599363c8981c44f8b22744952074e062a74495122ca1f0e306891c4059b24788172a449972c64a0a 0 (by decide +kernel) 63
private theorem h28 : ¬Fits 63 0x7fffffffffffffc0 0xdd80000000000000 0xa500000000000000 0x8000000000000000 := by
  exact walk_sound 58 _ _ _ _ 0x3238690144469e1424e8a242c61e1c243111478596246c31434708911c2468e1644d0c122050f223091f18247152038f0c3a786861c6888c1a5c78a2278711382c3121e507943634407 0 (by decide +kernel) 63
private theorem h29 : ¬Fits 63 0x7fffffffffffffc0 0xdd80000000000000 0xa000000000000000 0x8400000000000000 := by
  exact walk_sound 58 _ _ _ _ 0x40899364050d2630393263059518388892a7c68b0c54e1b302c78b243c50b1e28f0c0c3c88a2c745911858e8c122c98e1e6c70c1c646982630d8e1238b911828c141248c8f1848b8f2c6c60a0e308120e3c61b1c2480c2a287161878f861a54a112658588 0 (by decide +kernel) 63
private theorem h30 : ¬Fits 63 0x7fffffffffffffe0 0xdd80000000000000 0xa000000000000000 0x8000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h27
  · intro e0 bit; exact h28
  · intro e0 e1 bit; exact h29
private theorem h31 : ¬Fits 63 0x77ffffffffffffa0 0xdb60000000000000 0xaa00000000000000 0x8000000000000010 := by
  exact walk_sound 57 _ _ _ _ 0x71d30347113a2c50d1c2c491243c59e122880c1650f0c1420b141e40689166c88c1e7460e224cb18202028e2430f9238582882a40b1f205058a2c4c9133e3449026208981c24d9f204099b121480d3a40f111264518184ca963240587 0 (by decide +kernel) 63
private theorem h32 : ¬Fits 63 0x77ffffffffffffa0 0xd800000000000000 0xaaa8000000000000 0x8000000000000010 := by
  exact walk_sound 57 _ _ _ _ 0x1d263089c1c248151458e8a181cd941234e8e1850e14201c29616344981e7068c1e4c992141c69f3624e8d1264e891860a101e14b94164c69426585092c745143a2839e2a549171424608 0 (by decide +kernel) 63
private theorem h33 : ¬Fits 63 0x77ffffffffffffa0 0xd800000000000000 0xaa00000000000000 0x8200000000000010 := by
  exact walk_sound 57 _ _ _ _ 0x1d3c4859c262060d242080d1028d15164890a1024b11183c90c1434909247058a1040f9128205932238c1f1624398225c9151420a12244868c3828e933e2058922446913a3841a1060f1c242479e102861e2268c9f3a3c60a1e746931e20c1f122c385 0 (by decide +kernel) 63
private theorem h34 : ¬Fits 63 0x77ffffffffffffe0 0xd800000000000000 0xaa00000000000000 0x8000000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h31
  · intro e0 bit; exact h32
  · intro e0 e1 bit; exact h33
private theorem h35 : ¬Fits 63 0x7fffffffffffffe0 0xd800000000000000 0xaa00000000000000 0x8000000000000000 := by
  apply split (p:=59) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h34
private theorem h36 : ¬Fits 63 0x77ffffffffffffc0 0xdec0000000000000 0xa000000000000014 0x8800000000000000 := by
  exact walk_sound 57 _ _ _ _ 0x227851d2420a0b3234592142c4072e70712241cc92144888d164061d141cc0f1a6c90a3c70587104c91d223080d184888d2470508126888b226c58922344951a70f8f225060d264868c3e40510243879d161c890183cd0d0e44a191844b922e38488224c78e3a24c9018348942a706082e2cd992a4870f1c40a8d2078f88182c490244ca962650506 0 (by decide +kernel) 63
private theorem h37 : ¬Fits 63 0x77ffffffffffffc0 0xd800000000000000 0xa500000000000014 0x8800000000000000 := by
  exact walk_sound 57 _ _ _ _ 0x344ce94203478b263040930347141644488146c70b1e4c48a1e4048f382c5080c6c88d2244506185061d1624a913c3490b386cf8a3c44689207088c1a5491e182441b1c6088b20245131a3c49b3c745083634511222859326308982e2c410223089e1620d141640e0c1458a1d2424307 0 (by decide +kernel) 63
private theorem h38 : ¬Fits 63 0x77ffffffffffffc0 0xd800000000000000 0xa000000000000014 0x8c40000000000000 := by
  exact walk_sound 57 _ _ _ _ 0x1c1878a8d3a7c51a1a60c0c163c90c1c70a8b3a3478a384c6922e383881850692222838d1e2cd1f3868a0e142030d3a7ca882238f8c144850f1630a0b266459c0c2899b3820389 0 (by decide +kernel) 63
private theorem h39 : ¬Fits 63 0x77ffffffffffffe0 0xd800000000000000 0xa000000000000014 0x8800000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h36
  · intro e0 bit; exact h37
  · intro e0 e1 bit; exact h38
private theorem h40 : ¬Fits 63 0x7fffffffffffffe0 0xd800000000000000 0xa000000000000000 0x8800000000000000 := by
  apply split (p:=59) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h39
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h41 : ¬Fits 63 0x7ffffffffffffff0 0xd800000000000000 0xa000000000000000 0x8000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h30
  · intro e0 bit; exact h35
  · intro e0 e1 bit; exact h40
private theorem h42 : ¬Fits 63 0x7bffffffffffff90 0xc718000000000000 0xb400000000000000 0x8000000000000020 := by
  exact walk_sound 57 _ _ _ _ 0xe90144880a125090f267c5891070a08227468b36748082e7458c24487883a34484345890b105890b1c5448f105c98b226c5091840f131c44f9b1220c93365868e2a604903238587 0 (by decide +kernel) 63
private theorem h43 : ¬Fits 63 0x7bffffffffffff90 0xc600000000000000 0xb6d0000000000000 0x8000000000000020 := by
  exact walk_sound 57 _ _ _ _ 0x322c704243c69b345c604123c80428707092c3051c22486123a70e0d203890c16283942458d0b0e3ce07185478a0870a9a3e6cc931a40b8f2874a0e24443921e1c50f1c34a9f3a2c488 0 (by decide +kernel) 63
private theorem h44 : ¬Fits 63 0x7bffffffffffff90 0xc600000000000000 0xb400000000000000 0x8200000000000020 := by
  exact walk_sound 57 _ _ _ _ 0xf933a4480d1e4848e3c487122630392363c98e123888c207c488287c49a3e2038a1c7ce0f162ca091a4860a1e5470a1a5860a124878a2a7050b1040c961e7c68928404132c3048a2e4478e1030d101a54688143c89c242c384 0 (by decide +kernel) 63
private theorem h45 : ¬Fits 63 0x7bffffffffffffd0 0xc600000000000000 0xb400000000000000 0x8000000000000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h42
  · intro e0 bit; exact h43
  · intro e0 e1 bit; exact h44
private theorem h46 : ¬Fits 63 0x7fffffffffffffd0 0xc600000000000000 0xb400000000000000 0x8000000000000000 := by
  apply split (p:=58) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h45
private theorem h47 : ¬Fits 63 0x7fffffffffffff50 0xc180000000000000 0xb5a0000000000000 0x8000000000000000 := by
  exact walk_sound 58 _ _ _ _ 0x1a1e6c90c1c44d892448d093434c912274e0b364851f1c349101c107181a28e13187c5123e282062a48d1e1a7c81b245061e3828488 0 (by decide +kernel) 63
private theorem h48 : ¬Fits 63 0x7fffffffffffff50 0xc000000000000000 0xb5eb400000000000 0x8000000000000000 := by
  exact walk_sound 58 _ _ _ _ 0x146cc8c2878516161089e325c6043c4480d3618c953430f10225cb08305c61c245c89f0820504264078e 0 (by decide +kernel) 63
private theorem h49 : ¬Fits 63 0x7fffffffffffff50 0xc000000000000000 0xb5a0000000000000 0x8100000000000000 := by
  exact walk_sound 58 _ _ _ _ 0x1e1c3cf9f3a3c4912448c8d1838e8c202060b2e3071216647103c2c404146080f2a607882044b163a34612241061e20386141a40d8d0828486 0 (by decide +kernel) 63
private theorem h50 : ¬Fits 63 0x7fffffffffffffd0 0xc000000000000000 0xb5a0000000000000 0x8000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h47
  · intro e0 bit; exact h48
  · intro e0 e1 bit; exact h49
private theorem h51 : ¬Fits 63 0x7bffffffffffffc0 0xc000000000000030 0xbf40000000000000 0x8400000000000000 := by
  exact walk_sound 57 _ _ _ _ 0x384cd12143098d103480e2a6858a3e5088b1c6861120405882a6859a327c61e1434d8e1e34a1b1620389303461724207991c249963654a111820d131a68810107460b147470c187040d286469c2c447941e40818182c49b1e38d951c3480a104c7991a20b8f1640d9f1424386 0 (by decide +kernel) 63
private theorem h52 : ¬Fits 63 0x7bffffffffffffc0 0xc000000000000030 0xb400000000000000 0x8c40000000000000 := by
  exact walk_sound 57 _ _ _ _ 0x1c1e2c6163470f91243058b183890e3e2c3881a6470a1e3460b2a58a9e366c70f201c50d10709083e4858722547111a1c40a3a486101828593243c41c1a1c309 0 (by decide +kernel) 63
private theorem h53 : ¬Fits 63 0x7bffffffffffffd0 0xc000000000000030 0xb400000000000000 0x8400000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h51
  · intro e0 e1 bit; exact h52
private theorem h54 : ¬Fits 63 0x7fffffffffffffd0 0xc000000000000000 0xb400000000000000 0x8400000000000000 := by
  apply split (p:=58) (by decide)
  · intro bit; exact h53
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h55 : ¬Fits 63 0x7ffffffffffffff0 0xc000000000000000 0xb400000000000000 0x8000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h46
  · intro e0 bit; exact h50
  · intro e0 e1 bit; exact h54
private theorem h56 : ¬Fits 63 0x7fffffffffffffc0 0xce60000000000000 0xa000000000000000 0x9000000000000000 := by
  exact walk_sound 58 _ _ _ _ 0xa1e38485893e486941c2c4181a2c992144c61214588090e50e10242450e1e2ca1d32284153638e1e3a30788143490d2e28609303c5112e2c68c382c91f1a20397263480c1c2098f2c30507163c610263839a2260e0b105490e2228c8d3e40486 0 (by decide +kernel) 63
private theorem h57 : ¬Fits 63 0x7fffffffffffffc0 0xcc00000000000000 0xa500000000000000 0x9000000000000000 := by
  exact walk_sound 58 _ _ _ _ 0x3c309881c3840b163ca8a28785881a446153e205893c4c60f3c3040e2620e9c3e2491c1a2830836406922830f08166ca0d3c28e083c74a90325040b384451f2848c8c0c2c4981c28994183c88a2c7c58612385933678a091c3ce8a1838a0b20704861e3c89d2a64f9a3c34407 0 (by decide +kernel) 63
private theorem h58 : ¬Fits 63 0x7fffffffffffffc0 0xcc00000000000000 0xa000000000000000 0x9480000000000000 := by
  exact walk_sound 58 _ _ _ _ 0xe4c91528583931844a891440999123030f20286981c245863a38a061234895341858a363460d1a2c4933a6c88f32345912c3860a0e4c60d123480a225c5112a384871e3c590201c81c0e24a193428308 0 (by decide +kernel) 63
private theorem h59 : ¬Fits 63 0x7fffffffffffffe0 0xcc00000000000000 0xa000000000000000 0x9000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h56
  · intro e0 bit; exact h57
  · intro e0 e1 bit; exact h58
private theorem h60 : ¬Fits 63 0x7fffffffffffffa0 0xc300000000000000 0xaa00000000000000 0x9000000000000000 := by
  exact walk_sound 58 _ _ _ _ 0xe193e7480e3a50589384c494123858e2828a9d162441f283058b1a24d1e14387892e4cd9e142029e2230d123a2c5132050c8d144029c163460e163c88c1e3ce0b1220e8e1850905145868e226868d2c7848b2e40514262c693144470b1214a10263848f3e28a1a3834407 0 (by decide +kernel) 63
private theorem h61 : ¬Fits 63 0x7fffffffffffffa0 0xc000000000000000 0xaaa8000000000000 0x9000000000000000 := by
  exact walk_sound 58 _ _ _ _ 0xa8f184c50c163888c3444d8a123c80f2e2c70a343ca98324c494202050c164061d2234a8e1a3cc8a1820b901a3478e144c99d1824287 0 (by decide +kernel) 63
private theorem h62 : ¬Fits 63 0x7fffffffffffffa0 0xc000000000000000 0xaa00000000000000 0x9240000000000000 := by
  exact walk_sound 58 _ _ _ _ 0xc245ce1d1c30d17184848d322c68c282490c263450724787951824e901648e0a121c411362c8891c4068a203c5943438b0b2224405 0 (by decide +kernel) 63
private theorem h63 : ¬Fits 63 0x7fffffffffffffe0 0xc000000000000000 0xaa00000000000000 0x9000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h60
  · intro e0 bit; exact h61
  · intro e0 e1 bit; exact h62
private theorem h64 : ¬Fits 63 0x7fffffffffffffe0 0xc000000000000000 0xa000000000000000 0x9900000000000000 := by
  exact walk_sound 59 _ _ _ _ 0x12146163e74a9716589951a14c122868a8c2a3860b2838a933e2c4890a5cf15282c994182ca1020645891028c121a3c892242848d1c445131c6c509105888f2a5478e3a50a1c1470b8d1838a133a3870b1260f921254e8b14144063a70c89283c90d1c3c8091618a10185c58d2a4059532584861074a8d2e50f8d167ce11144860d124878b164c61d1a2090c203ce0d123c88a2c6c488285881d1618287 0 (by decide +kernel) 63
private theorem h65 : ¬Fits 63 0x7ffffffffffffff0 0xc000000000000000 0xa000000000000000 0x9000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h59
  · intro e0 bit; exact h63
  · intro e0 e1 bit; exact h64
private theorem h66 : ¬Fits 63 0x7ffffffffffffff8 0xc000000000000000 0xa000000000000000 0x8000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h41
  · intro e0 bit; exact h55
  · intro e0 e1 bit; exact h65
private theorem h67 : ¬Fits 63 0x7ffffffffffffffc 0xc000000000000000 0x8000000000000000 0x8000000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h26
  · intro e0 bit; exact h66
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h68 : ¬Fits 63 0x7ffffffffffffffe 0x8000000000000000 0x8000000000000000 0x8000000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h67
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬TargetSums.Avoidable 63 3 := initial h68
end KG63At63

namespace KB63
theorem forced_63 : ¬TargetSums.Avoidable 63 3 := KG63At63.result
end KB63


theorem TargetSums.composite_63 : TargetSums.composite_63.Statement := KB63.forced_63
