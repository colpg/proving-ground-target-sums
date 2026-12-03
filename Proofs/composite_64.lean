import TargetSums.Statements

namespace KS64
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
end KS64

namespace KS64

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

end KS64

namespace KS64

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
end KS64

namespace KG64At64
open KS64
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 64 0xffffffffffffefb0 0x1ffffff0000000000 0x10000000000000000 0x10000000000000000 := by
  exact walk_sound 59 _ _ _ _ 0x68a0e2cf840a70c852420d963840d0b0e4828b321051e2874c951c684193e4c6841458a8a26644140a5449f081c7881228d9f2234d883248b931e44818 0 (by decide +kernel) 64
private theorem h1 : ¬Fits 64 0xffffffffffffefb0 0x1fff0000000000000 0x10010000000000000 0x10000000000000000 := by
  exact walk_sound 59 _ _ _ _ 0x70c0f1a48f121c4870d0e3ce972880e1512347941c4cf954044917287cf161a3c914203c893081cd111e60914126879322508081438a1332248053c44c93321c88510789073a447132028f971e6888d20609891a20e16107c90708388151c10f08105101f2c4048d1c1c8131c3490d10644922a7c50b 0 (by decide +kernel) 64
private theorem h2 : ¬Fits 64 0xffffffffffffffb0 0x1fff0000000000000 0x10000000000000000 0x10000000000000000 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h1
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h3 : ¬Fits 64 0xfbffffffffffff80 0x1fffe000000000000 0x10400000000000000 0x10000000000000040 := by
  exact walk_sound 57 _ _ _ _ 0x246480f1e3050b226c58d1c30b9f161c5162a70a072c547142640390265d00a1c5850730706883248e8b2080b133e28c0b2a38c141e50b0a207889416744103830d0a2050b193040f1a3458909 0 (by decide +kernel) 64
private theorem h4 : ¬Fits 64 0xfbffffffffffff80 0x1ffe0000000000000 0x11440000000000000 0x10000000000000040 := by
  exact walk_sound 57 _ _ _ _ 0x449141240a0e0e60e99283880b2848a991c20a0d20688872a707933064b12388058a 0 (by decide +kernel) 64
private theorem h5 : ¬Fits 64 0xfbffffffffffff80 0x1ffe0000000000000 0x10400000000000000 0x11000000000000044 := by
  exact walk_sound 57 _ _ _ _ 0x143e348881e6c60a1e58609265440e2c7c614326c69a402859a242c9951628f101448e8a16209161448f0a1034e9c3e3c80c163ca193e34492202071920289121448f8e10488143e60607 0 (by decide +kernel) 64
private theorem h6 : ¬Fits 64 0xfbffffffffffff90 0x1ffe0000000000000 0x10400000000000000 0x10000000000000040 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h3
  · intro e0 bit; exact h4
  · intro e0 e1 bit; exact h5
private theorem h7 : ¬Fits 64 0xfbffffffffffff90 0x1fc00000000000000 0x10c20000000000000 0x10000000000000040 := by
  exact walk_sound 58 _ _ _ _ 0x1b2028914182479b1248508226c511242081b1424397143050e1a20c192a550072424e9f1a50f9a0e34d192e588151e4089f1024710304440e2474687105c889244c81b403ca922e483911878709243cc083654a8f125891b302820b 0 (by decide +kernel) 64
private theorem h8 : ¬Fits 64 0xfbffffffffffff90 0x1fc00000000000000 0x10400000000000000 0x10800000000000042 := by
  exact walk_sound 58 _ _ _ _ 0x4869f3c607921a3ca882a34407183c90b184060f142090b1e28e95342039c1c3499f1a20e8e164840e307c6071c48c901424f0b1e1d00b1a403882644e881c24496163078d1e64f0f1e2471918408881a48e8c0e40f9c203c910206088b1468d9f1634f8d0e3490e32407101c3441b383899e18203942620c9e1e24f101c4088f106c8193a30a9c162038d3e38f131e44a8c2c4c80b124cd1f1a507891260d193c38504 0 (by decide +kernel) 64
private theorem h9 : ¬Fits 64 0xfbffffffffffffb0 0x1fc00000000000000 0x10400000000000000 0x10000000000000040 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h6
  · intro e0 bit; exact h7
  · intro e0 e1 bit; exact h8
private theorem h10 : ¬Fits 64 0xffffffffffffffb0 0x1fc00000000000000 0x10400000000000000 0x10000000000000000 := by
  apply split (p:=58) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h9
private theorem h11 : ¬Fits 64 0xfffffffffffffff0 0x1fc00000000000000 0x10000000000000000 0x10000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h2
  · intro e0 bit; exact h10
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h12 : ¬Fits 64 0xdfffffffffffff60 0x1fffc000000000000 0x12000000000000000 0x10000000000000008 := by
  exact walk_sound 58 _ _ _ _ 0x6478d262869336788053a50c910c4ca953e3070d283ce091040698123cd173644a1e144051e1a3860d3040b88364ce081c5c8923250b0b 0 (by decide +kernel) 64
private theorem h13 : ¬Fits 64 0xdfffffffffffff60 0x1fe00000000000000 0x12240000000000000 0x10000000000000008 := by
  exact walk_sound 58 _ _ _ _ 0x992384c88c1a706092048691362450e207848b244cf8b1420c0f1848e8d2a3c711383471b347c5911e2450f3c4c5123e304882830a1f226c70b243cb8b104c78d326cf0c141460f224059316785081c2880c2a78e880a5029d1454f0f1e4861314349981a404962224c0e2e7cd962834a17242c81a1c64f85122cb9622507153c30506 0 (by decide +kernel) 64
private theorem h14 : ¬Fits 64 0xdfffffffffffff60 0x1fe00000000000000 0x12000000000000000 0x10200000000000008 := by
  exact walk_sound 58 _ _ _ _ 0x2030498383cf111c50f0e1a6890c404c59a243871f182c41d224089a30345113e6889214208131040e0a165058f2a2869134406092e6cf10144079a1a285171c2c4901c34a103474890126880f2678709105081c3c487121030a131a387082c7c6090a6cf203e4861026786093a385913a246932230815127868834686172e3c4121a4851732649201c4c9172c2c286 0 (by decide +kernel) 64
private theorem h15 : ¬Fits 64 0xdfffffffffffffe0 0x1fe00000000000000 0x12000000000000000 0x10000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h12
  · intro e0 bit; exact h13
  · intro e0 e1 bit; exact h14
private theorem h16 : ¬Fits 64 0xdfffffffffffff60 0x1e3c0000000000000 0x13200000000000000 0x10000000000000008 := by
  exact walk_sound 58 _ _ _ _ 0x1c74d0f1a4c4902a304151a2c90922745880c4461e1a2c79d187c90e266088c1270a8c30485862644a083e34518306889d2420890104499c103049c1a3080a2080f8b105c80c206850d24384133c3c494183c90a2650d8d1244888207c4091e3c814304cb9e3e30305 0 (by decide +kernel) 64
private theorem h17 : ¬Fits 64 0xdfffffffffffff60 0x1e000000000000000 0x13264000000000000 0x10000000000000008 := by
  exact walk_sound 58 _ _ _ _ 0x113448412242048f242091b102450f24789992a78a1c2634f982a484062064b1530749191054614325c70b 0 (by decide +kernel) 64
private theorem h18 : ¬Fits 64 0xdfffffffffffff60 0x1e000000000000000 0x13200000000000000 0x10200000000000008 := by
  exact walk_sound 58 _ _ _ _ 0x132258e9e20346952024e941248909102cd0f1248514127450e38346063240b12282c4112c28797182c819402c99b205cb0a10304991834a1e1e20a912c74e8f1a28d0d1c2c305 0 (by decide +kernel) 64
private theorem h19 : ¬Fits 64 0xdfffffffffffffe0 0x1e000000000000000 0x13200000000000000 0x10000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h16
  · intro e0 bit; exact h17
  · intro e0 e1 bit; exact h18
private theorem h20 : ¬Fits 64 0xdfffffffffffffc0 0x1ef00000000000000 0x12000000000000000 0x11000000000000008 := by
  exact walk_sound 58 _ _ _ _ 0x44f8e1e2871014188131230f942228890162468f1e30a9d143cb0d127068e223458a30746090c5c80e1e34506207c6090e2ce12125069e182c50b1e4c60d4038e091418d8c1c3d00b0c447191a1848f1e2cd0f1a3ca892474706145c61f282c812382c51c262499b1a2878e146c61c1c5500b0c1c69218487971c1c596222c71c1230a921858d0d12189143e54508 0 (by decide +kernel) 64
private theorem h21 : ¬Fits 64 0xdfffffffffffffc0 0x1e000000000000000 0x12900000000000000 0x11000000000000008 := by
  exact walk_sound 58 _ _ _ _ 0x54e8c2624d8e1828692184c9891418a8c1c48b0a0c50b8f2878506161c5181c6450b1854c191c2c6193a6858e1c2899c401c48d343c5121c5868a164078b2448f8f141ce11146ca0c0e3c78e206450716307920e34e0c14407101854b14222c308 0 (by decide +kernel) 64
private theorem h22 : ¬Fits 64 0xdfffffffffffffc0 0x1e000000000000000 0x12000000000000000 0x11880000000000008 := by
  exact walk_sound 58 _ _ _ _ 0xa326cf1d1278a0b3e505141230b911644a8b144ca0a24646071270b0b207878a343c5902e2c607107879c3c7c6111424c921a4c60914206151444e0c164100b3838f1f122039d2a6841d262871128444071a7478b1844692323441a244cd8c104479f18289111a7c41f1c1c486 0 (by decide +kernel) 64
private theorem h23 : ¬Fits 64 0xdfffffffffffffe0 0x1e000000000000000 0x12000000000000000 0x11000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h20
  · intro e0 bit; exact h21
  · intro e0 e1 bit; exact h22
private theorem h24 : ¬Fits 64 0xdffffffffffffff0 0x1e000000000000000 0x12000000000000000 0x10000000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h15
  · intro e0 bit; exact h19
  · intro e0 e1 bit; exact h23
private theorem h25 : ¬Fits 64 0xfffffffffffffff0 0x1e000000000000000 0x12000000000000000 0x10000000000000000 := by
  apply split (p:=61) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h24
private theorem h26 : ¬Fits 64 0xfffffffffffffff8 0x1e000000000000000 0x10000000000000000 0x10000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h11
  · intro e0 bit; exact h25
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h27 : ¬Fits 64 0xffffffffffffffc0 0x1bfd8000000000000 0x14000000000000000 0x10000000000000000 := by
  exact walk_sound 59 _ _ _ _ 0x10384839218589123a40312224c4980e3879c28786982258718287900b104c89f122069f3460710382c912124c7950c449893468a9a1051007181c60e2024d973048d8d1c68c090c548192c30e181058a0a 0 (by decide +kernel) 64
private theorem h28 : ¬Fits 64 0xffffffffffffffc0 0x1bb00000000000000 0x14a00000000000000 0x10000000000000000 := by
  exact walk_sound 59 _ _ _ _ 0xd0e1a3cd101444f8a125460e242cb9e1c243103e2cf133818a132a78e0f1c24c101a8090b2270609107490c247460926808112430d163c3430f283089b1e285911c44f0b0c58b1426547963834407 0 (by decide +kernel) 64
private theorem h29 : ¬Fits 64 0xffffffffffffffc0 0x1bb00000000000000 0x14000000000000000 0x10800000000000000 := by
  exact walk_sound 59 _ _ _ _ 0x2c5089d385050d203039022305961a38711124c71e1a2c313364480f1828d8b1e38a8f142c98a2630313222891e16409861860d0c125c90e207070c1c68692325061c1e2471422305171c248991e3089b1e5089b182838c1c809072064709204060f2a289113a1868a1864c112858588 0 (by decide +kernel) 64
private theorem h30 : ¬Fits 64 0xffffffffffffffe0 0x1bb00000000000000 0x14000000000000000 0x10000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h27
  · intro e0 bit; exact h28
  · intro e0 e1 bit; exact h29
private theorem h31 : ¬Fits 64 0xefffffffffffffa0 0x1b6c0000000000000 0x15400000000000000 0x10000000000000010 := by
  exact walk_sound 58 _ _ _ _ 0xc13326480e2c8058a2048589266c79f12288101648d8c1420b941e44e89166080c246060e144ca1c202028f2430d8e18502882e30292364cb203e5058a2a4c71528449a01a2488e105cc8e12207122058c9b382429f3c70f111c6c6143640587 0 (by decide +kernel) 64
private theorem h32 : ¬Fits 64 0xefffffffffffffa0 0x1b000000000000000 0x15550000000000000 0x10000000000000010 := by
  exact walk_sound 58 _ _ _ _ 0x7898c1e747091a505113c28607384448d3c3860c2878e14201c291242c50b12607971a305993a7cf1c0a44e123064a102014e131658a091c6850b34283941a2c8181424608 0 (by decide +kernel) 64
private theorem h33 : ¬Fits 64 0xefffffffffffffa0 0x1b000000000000000 0x15400000000000000 0x10400000000000010 := by
  exact walk_sound 58 _ _ _ _ 0xf1f222c81010306961054688146c88b2648508127088c1e7c60a2a384953c2c5082e6c890102c8941c6cd991624399245c89614207961464b8d1874510263cb0d102c48f1e3491e1c205123c5888d20544903c2050c1c4869a1c550111e3050e223498e103cb18122c385 0 (by decide +kernel) 64
private theorem h34 : ¬Fits 64 0xefffffffffffffe0 0x1b000000000000000 0x15400000000000000 0x10000000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h31
  · intro e0 bit; exact h32
  · intro e0 e1 bit; exact h33
private theorem h35 : ¬Fits 64 0xffffffffffffffe0 0x1b000000000000000 0x15400000000000000 0x10000000000000000 := by
  apply split (p:=60) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h34
private theorem h36 : ¬Fits 64 0xefffffffffffffc0 0x1bd80000000000000 0x14000000000000014 0x11000000000000000 := by
  exact walk_sound 58 _ _ _ _ 0x247cf1d242090b34385933c2c407346ce0e24649073048513324468f3830d9c141c8911a38c8c147cc9e161c40c1840a1238284092e4c58e3c2c4901a2491a243091e2028f141c48a9d161c8901860e0d0e6880c246c7091040f1218509181c3040f3448712367440c10487123e50506 0 (by decide +kernel) 64
private theorem h37 : ¬Fits 64 0xefffffffffffffc0 0x1b000000000000000 0x14a00000000000014 0x11000000000000000 := by
  exact walk_sound 58 _ _ _ _ 0x202834a102040590222049d2038a1d222440a40445901e24513282471e162840630486922a28313205060b124491b1834a9e225051d22344953a446112474a153e304883474e132024513282479c322841c2228615142c9901848a16162088f184089c1620d93163c70c145071f2424307 0 (by decide +kernel) 64
private theorem h38 : ¬Fits 64 0xefffffffffffffc0 0x1b000000000000000 0x14000000000000014 0x11880000000000000 := by
  exact walk_sound 58 _ _ _ _ 0x6321861f3c2038b3270fa034286953630590203071c282ca8e1e28e8e1a54d0e0e205921a4c88a0e3868b3874d901c284063038695105c80c1440991163868b205c59b381851418685191e20389 0 (by decide +kernel) 64
private theorem h39 : ¬Fits 64 0xefffffffffffffe0 0x1b000000000000000 0x14000000000000014 0x11000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h36
  · intro e0 bit; exact h37
  · intro e0 e1 bit; exact h38
private theorem h40 : ¬Fits 64 0xffffffffffffffe0 0x1b000000000000000 0x14000000000000000 0x11000000000000000 := by
  apply split (p:=60) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h39
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h41 : ¬Fits 64 0xfffffffffffffff0 0x1b000000000000000 0x14000000000000000 0x10000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h30
  · intro e0 bit; exact h35
  · intro e0 e1 bit; exact h40
private theorem h42 : ¬Fits 64 0xf7ffffffffffff90 0x18e30000000000000 0x16800000000000000 0x10000000000000020 := by
  exact walk_sound 58 _ _ _ _ 0x3c445131e28490143c89d162440c1a44414383458f3c444173c2c6133a2c88f1078689086ce111620f97164ca893020d132868509184c88e1a48e09107099230347143e248903838587 0 (by decide +kernel) 64
private theorem h43 : ¬Fits 64 0xf7ffffffffffff90 0x18c00000000000000 0x16da0000000000000 0x10000000000000020 := by
  exact walk_sound 58 _ _ _ _ 0x3c5c60e085080d304c70c0824a100858e8e127460a3644a921838b8c2854710206460b141c916362c3933a1c61a1e749112c6cd2038487131a5099a2480a1e3654a0e1a48392201c51d223498d307c7973c2c488 0 (by decide +kernel) 64
private theorem h44 : ¬Fits 64 0xf7ffffffffffff90 0x18c00000000000000 0x16800000000000000 0x10400000000000020 := by
  exact walk_sound 58 _ _ _ _ 0x187888f1a3c7891c7098e2c3c607244ce0f24207093e38611163c488242c7891e60c880e2879f3a485933a2c4911e305101a385132c30509225850f3e285883670c8f163448f2420c1c18245192228b1c1030c8e1a40e88144ca1e242c384 0 (by decide +kernel) 64
private theorem h45 : ¬Fits 64 0xf7ffffffffffffd0 0x18c00000000000000 0x16800000000000000 0x10000000000000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h42
  · intro e0 bit; exact h43
  · intro e0 e1 bit; exact h44
private theorem h46 : ¬Fits 64 0xffffffffffffffd0 0x18c00000000000000 0x16800000000000000 0x10000000000000000 := by
  apply split (p:=59) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h45
private theorem h47 : ¬Fits 64 0xffffffffffffff50 0x18300000000000000 0x16b40000000000000 0x10000000000000000 := by
  exact walk_sound 59 _ _ _ _ 0x243c90c3664791124cd0c3658a94385ce92146870d283c704286868a2c7c61434345123a28206181091f2674f91203c9922248990307891c3a28488 0 (by decide +kernel) 64
private theorem h48 : ¬Fits 64 0xffffffffffffff50 0x18000000000000000 0x16bd6800000000000 0x10000000000000000 := by
  exact walk_sound 59 _ _ _ _ 0xc70d1210745182e2c98f2868d943c4480d3844a9a2c6458f1840d91305cd182e40f9730245042480c8b2668b9320184082c6c78e 0 (by decide +kernel) 64
private theorem h49 : ¬Fits 64 0xffffffffffffff50 0x18000000000000000 0x16b40000000000000 0x10200000000000000 := by
  exact walk_sound 59 _ _ _ _ 0x7992278fa022447892c74893343460f3a30a88182cc8f1c485961e48b093c2c404147d0171e40c8f1058897163458c244ca1f22385941a44e0d0828486 0 (by decide +kernel) 64
private theorem h50 : ¬Fits 64 0xffffffffffffffd0 0x18000000000000000 0x16b40000000000000 0x10000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h47
  · intro e0 bit; exact h48
  · intro e0 e1 bit; exact h49
private theorem h51 : ¬Fits 64 0xf7ffffffffffffc0 0x18000000000000030 0x17e80000000000000 0x10800000000000000 := by
  exact walk_sound 58 _ _ _ _ 0x4499c262c60f1a206901c5471f1628e1b284458f3230e921e6850b1054d8b326100e3e2869e246c693382c407125068c242079e1c2499a3854a111820e121a40e9e182c5192a30a9e1034a1c2a3ca8f2044d0c1624e131c78a0e223c5082848d0d104078b1c70f1f1424386 0 (by decide +kernel) 64
private theorem h52 : ¬Fits 64 0xf7ffffffffffffc0 0x18000000000000030 0x16800000000000000 0x11880000000000000 := by
  exact walk_sound 58 _ _ _ _ 0xc9e2a68f122c4460e3468619243cc8b0e2068c2428a10182ca1120706153a70d8e1c3838a1a20e12103c88b0e4478e1838c9d0e2051e1e3089b142c9921e20c9d1a1c309 0 (by decide +kernel) 64
private theorem h53 : ¬Fits 64 0xf7ffffffffffffd0 0x18000000000000030 0x16800000000000000 0x10800000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h51
  · intro e0 e1 bit; exact h52
private theorem h54 : ¬Fits 64 0xffffffffffffffd0 0x18000000000000000 0x16800000000000000 0x10800000000000000 := by
  apply split (p:=59) (by decide)
  · intro bit; exact h53
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h55 : ¬Fits 64 0xfffffffffffffff0 0x18000000000000000 0x16800000000000000 0x10000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h46
  · intro e0 bit; exact h50
  · intro e0 e1 bit; exact h54
private theorem h56 : ¬Fits 64 0xffffffffffffffc0 0x19cc0000000000000 0x14000000000000000 0x12000000000000000 := by
  exact walk_sound 59 _ _ _ _ 0xc14144080b125868f1e5470b106480b286068a263490a2e40487324ce113c4848a224859e2470508246870e3e70f0f2c20512205c50c126470a246c58d2070590246c6880e60a0d224c708284cd8c141cd10184c88e0e3098a28745882a48b111e3c68a3840486 0 (by decide +kernel) 64
private theorem h57 : ¬Fits 64 0xffffffffffffffc0 0x19800000000000000 0x14a00000000000000 0x12000000000000000 := by
  exact walk_sound 59 _ _ _ _ 0xd1c1e4840a1e4040b164098a203078b108088c1e790081624f8f1838f8c10387883a6d009247068a0c30e131a6ca1f102ca1f1450f9b3a78c8e1a5040b3c7c88a247850e323030b125888a205068c2038d0c1458d0b0c2470b38504913c28613222c7101218d8a227859c3e34407 0 (by decide +kernel) 64
private theorem h58 : ¬Fits 64 0xffffffffffffffc0 0x19800000000000000 0x14000000000000000 0x12900000000000000 := by
  exact walk_sound 59 _ _ _ _ 0x10284c6992c7490c3c58889304499a123030c1c40510323848b34787140c246121a6c30b147878c1c445892674a0f3444592303860a0e5c70d164c80a205450b3238487203480b3c486920e4ce871250a953a28308 0 (by decide +kernel) 64
private theorem h59 : ¬Fits 64 0xffffffffffffffe0 0x19800000000000000 0x14000000000000000 0x12000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h56
  · intro e0 bit; exact h57
  · intro e0 e1 bit; exact h58
private theorem h60 : ¬Fits 64 0xffffffffffffffa0 0x18600000000000000 0x15400000000000000 0x12000000000000000 := by
  exact walk_sound 59 _ _ _ _ 0x1e3e6501e243850e242c48a3a48491323858f3c485111c74589107090c26486893e287921260993386c5080a78a0b283078c1a7858a2a4088a387c5931838f121860a1d162441c1a30a160a28b8c1c48a0d1838c85122ce101454f89167c78a28645890a4851a1c248101428c9f3a34407 0 (by decide +kernel) 64
private theorem h61 : ¬Fits 64 0xffffffffffffffa0 0x18000000000000000 0x15550000000000000 0x12000000000000000 := by
  exact walk_sound 59 _ _ _ _ 0x6470c287460b1c4c61a1e60509324081f1c54b173854c1c2c24a10102860e3a30d121a5870d206850c107c88d184870a2678c8a1824287 0 (by decide +kernel) 64
private theorem h62 : ¬Fits 64 0xffffffffffffffa0 0x18000000000000000 0x15400000000000000 0x12480000000000000 := by
  exact walk_sound 59 _ _ _ _ 0x70a1a3a7890c364c6141234a8c1a5048c2638a0d141c9953c4878c12307121640f9d14243882270591123880d14406941c2cc133824405 0 (by decide +kernel) 64
private theorem h63 : ¬Fits 64 0xffffffffffffffe0 0x18000000000000000 0x15400000000000000 0x12000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h60
  · intro e0 bit; exact h61
  · intro e0 e1 bit; exact h62
private theorem h64 : ¬Fits 64 0xffffffffffffffe0 0x18000000000000000 0x14000000000000000 0x13200000000000000 := by
  exact walk_sound 60 _ _ _ _ 0x8112c54b962e4c60d30649942a786142e2cb952848b1e2c7d00b12749111250592222ca10342c4881468a9c1e40509203c90a2440e0a1220c111e68d8f1c50a1b1474b94143070e3a3878f1624d8b1a4c4953c2c505101861c20384941e5c78e1e4048b0c504901c4858d2a445983258486103cd941a5481c1a2ce931444f0d123ca0b223861b3e344111a407971a248101448e09105871b1618287 0 (by decide +kernel) 64
private theorem h65 : ¬Fits 64 0xfffffffffffffff0 0x18000000000000000 0x14000000000000000 0x12000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h59
  · intro e0 bit; exact h63
  · intro e0 e1 bit; exact h64
private theorem h66 : ¬Fits 64 0xfffffffffffffff8 0x18000000000000000 0x14000000000000000 0x10000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h41
  · intro e0 bit; exact h55
  · intro e0 e1 bit; exact h65
private theorem h67 : ¬Fits 64 0xfffffffffffffffc 0x18000000000000000 0x10000000000000000 0x10000000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h26
  · intro e0 bit; exact h66
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h68 : ¬Fits 64 0xfffffffffffffffe 0x10000000000000000 0x10000000000000000 0x10000000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h67
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬TargetSums.Avoidable 64 3 := initial h68
end KG64At64

namespace KB64
theorem forced_64 : ¬TargetSums.Avoidable 64 3 := KG64At64.result
end KB64


theorem TargetSums.composite_64 : TargetSums.composite_64.Statement := KB64.forced_64
