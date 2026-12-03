import TargetSums.Statements

namespace KS95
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
end KS95

namespace KS95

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

end KS95

namespace KS95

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
end KS95

namespace KG95At95
open KS95
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 95 0x7fffffffffffffffffffefb0 0xffffff800000000000000000 0x800000000000000000000000 0x800000000000000000000000 := by
  exact walk_sound 90 _ _ _ _ 0x8900914a8f933aa089c36256951a8149034b489536b11263aad0142a64e112440a2026591a24040eaa2048d900e4960a2a8541b384491d266421628b57202c44a1b5a6951c1e3c8241a38f13362971e4270b17345560d4a9cfa02240ca94864e8444410922879798 0 (by decide +kernel) 95
private theorem h1 : ¬Fits 95 0x7ff7ffffffffffffffffe7b0 0xffffff000000000000000000 0x800800000000000000000000 0x800000000000000000001000 := by
  exact walk_sound 88 _ _ _ _ 0xb1b1e6cb2222b4e0d26b8910343522e262468f347069a2e708133678b964e50415428c7a248bc9071a40c280e5c49f528902d36857912c20b200ea522f44b89083a7d22050504ae3220ea93ea90993a648265a4cf2d5ca4a8a 0 (by decide +kernel) 95
private theorem h2 : ¬Fits 95 0x7ff7ffffffffffffffffe7b0 0xfff800000000000000000000 0x801801000000000000000000 0x800000000000000000001000 := by
  exact walk_sound 88 _ _ _ _ 0x78d8f2678b0e2c54a28223c69b44acfa7286c78a288869546789144c892924664c1846bc6a708752a11c716074878517 0 (by decide +kernel) 95
private theorem h3 : ¬Fits 95 0x7ff7ffffffffffffffffe7b0 0xfff800000000000000000000 0x800800000000000000000000 0x801000000000000000001002 := by
  exact walk_sound 88 _ _ _ _ 0x2450bcd9c2670f112820392248c893485c798265cc151e386aa30394204e74b2540544945274a9946a8fa9305d00e303479142bcb965e44d9d125570f1c144ae2a88f2e5e3c29b32b09840e94d943674a9d22711af282539c389ce913238f14504c39142891a05e4840a 0 (by decide +kernel) 95
private theorem h4 : ¬Fits 95 0x7ff7ffffffffffffffffefb0 0xfff800000000000000000000 0x800800000000000000000000 0x800000000000000000001000 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h1
  · intro e0 bit; exact h2
  · intro e0 e1 bit; exact h3
private theorem h5 : ¬Fits 95 0x7fffffffffffffffffffefb0 0xfff800000000000000000000 0x800800000000000000000000 0x800000000000000000000000 := by
  apply split (p:=83) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h4
private theorem h6 : ¬Fits 95 0x7fffffffffffffffffffffb0 0xfff800000000000000000000 0x800000000000000000000000 0x800000000000000000000000 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h5
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h7 : ¬Fits 95 0x7dfffffffffffffffffffd80 0xffffff800000000000000000 0x820000000000000000000000 0x800000000000000000000040 := by
  exact walk_sound 87 _ _ _ _ 0x10192e94c112838a181a80a18324cc0d0e3ce1c263552f467cf2922a4c0b2a28c973a50d1d485c687463c3973ca888c285940b3e6498f2635229467889f54bc51346a45112e7922a5e60eae565129c341c9964c79012 0 (by decide +kernel) 95
private theorem h8 : ¬Fits 95 0x7dfffffffffffffffffffd80 0xffff00000000000000000000 0x824100000000000000000000 0x800000000000000000000040 := by
  exact walk_sound 87 _ _ _ _ 0x489261a3870a1a405a91621311208cf1b50b071058911a13c54d285e34815385d296105ce9440a46ab4a7070f 0 (by decide +kernel) 95
private theorem h9 : ¬Fits 95 0x7dfffffffffffffffffffd80 0xffff00000000000000000000 0x820000000000000000000000 0x804000000000000000000040 := by
  exact walk_sound 87 _ _ _ _ 0x17a83840f113260719544858f2268517363859a4c3d50b2060c1c1e6570c22b850b1a80a9638bc70d2668a255c44587305c79c345549c26bce1c5e4c58d4a68d0726649ac241c52e3468e8c326d49e1e386172e2cb171c28b1d3a8cb100e787953a38b932e383995c4c51032990243c50e2046797185c6c688 0 (by decide +kernel) 95
private theorem h10 : ¬Fits 95 0x7dffffffffffffffffffff80 0xffff00000000000000000000 0x820000000000000000000000 0x800000000000000000000040 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h7
  · intro e0 bit; exact h8
  · intro e0 e1 bit; exact h9
private theorem h11 : ¬Fits 95 0x7dffffffffffffffffffff80 0xfff000000000000000000000 0x8a2000000000000000000000 0x800000000000000000000040 := by
  exact walk_sound 88 _ _ _ _ 0x4a5c92c3638d1b22217161c6841a542082e28254ab2e7091b26b090832b4a091c1cd9a127c78c2c949891074aa62624a2526b04880e8138f5074c1e3264a0e226cba02cb4b9d3c3889f30a4a1016a06953238e925a40709324c79758307084a7109c1a58d155a3081c3a991110e992153698a8f2e60aa21040bad245499c4c6929f525858a 0 (by decide +kernel) 95
private theorem h12 : ¬Fits 95 0x75ffffffffffffffffffff00 0xffffe0000000000000000000 0x820000000000000000000010 0x880000000000000000000044 := by
  exact walk_sound 86 _ _ _ _ 0x367552f5284e124ab9591345d38e5640a082e3cd1c2a50b0e2a84c9b20288a13a808292a84d122a4cd1c2e614162028eae5a4491a3260e0a2e40a2524384192678d1524588975cb4b9a28a4c0c 0 (by decide +kernel) 95
private theorem h13 : ¬Fits 95 0x75ffffffffffffffffffff00 0xfff000000000000000000000 0x830400000000000000000010 0x880000000000000000000044 := by
  exact walk_sound 86 _ _ _ _ 0x16aa3c3c6272a3cd0e16948143a3cc974c4c78b143161b2264c8e3094b0c1468e902ea088c30987af18285885070917304061b309c88d147899438a068c3abc78a1074ea91e34bad54b8d9d1840f912c54a911079592182d39f2868d0f2060f96524859d5a50689 0 (by decide +kernel) 95
private theorem h14 : ¬Fits 95 0x75ffffffffffffffffffff00 0xfff000000000000000000000 0x820000000000000000000010 0x891000000000000000000044 := by
  exact walk_sound 86 _ _ _ _ 0x12182a5d29128745193e605082c60612362882a363539424514131a214142260a0e107160e2a9c8881828e1328b8f0d32a979018251972c64e901258e963c547885044b2a382149c2ea08881274ba81c2102820246165854d1d34a8789565050b 0 (by decide +kernel) 95
private theorem h15 : ¬Fits 95 0x75ffffffffffffffffffff80 0xfff000000000000000000000 0x820000000000000000000010 0x880000000000000000000044 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h12
  · intro e0 bit; exact h13
  · intro e0 e1 bit; exact h14
private theorem h16 : ¬Fits 95 0x7dffffffffffffffffffff80 0xfff000000000000000000000 0x820000000000000000000000 0x880000000000000000000044 := by
  apply split (p:=91) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h15
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h17 : ¬Fits 95 0x7dffffffffffffffffffff90 0xfff000000000000000000000 0x820000000000000000000000 0x800000000000000000000040 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h10
  · intro e0 bit; exact h11
  · intro e0 e1 bit; exact h16
private theorem h18 : ¬Fits 95 0x79effffffffffffffffff780 0xfffffc000000000000000000 0x861000000000000000000000 0x800000000000000000000860 := by
  exact walk_sound 85 _ _ _ _ 0xf8e2a7c61d5e3869b3240bab1e24fae1a303a84650d9b38303933848c27263849d3a30817221ce981c5cf1b444841a20acc9536496151e6cb92345c62b1c256aa327108f44b0a0a 0 (by decide +kernel) 95
private theorem h19 : ¬Fits 95 0x79effffffffffffffffff780 0xfe1fc0000000000000000000 0x8e7100000000000000000000 0x800000000000000000000860 := by
  exact walk_sound 85 _ _ _ _ 0x2e4040e8a3074f0c0e5d71c22acd0d3c78509106cb093ca070a2eb86ae141d0125c44823286d7a9122840f 0 (by decide +kernel) 95
private theorem h20 : ¬Fits 95 0x79effffffffffffffffff780 0xfe1fc0000000000000000000 0x861000000000000000000000 0x8800000000000000000008e6 := by
  exact walk_sound 85 _ _ _ _ 0x566879e5e4481a3c40c1a2228f19149178e1024c1d2064a901454e8e2e9c88c10707183a29010425070924b0c1b5868687 0 (by decide +kernel) 95
private theorem h21 : ¬Fits 95 0x79effffffffffffffffff790 0xfe1fc0000000000000000000 0x861000000000000000000000 0x800000000000000000000860 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h18
  · intro e0 bit; exact h19
  · intro e0 e1 bit; exact h20
private theorem h22 : ¬Fits 95 0x79fffffffffffffffffff790 0xfe1fc0000000000000000000 0x861000000000000000000000 0x800000000000000000000060 := by
  apply split (p:=84) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h21
private theorem h23 : ¬Fits 95 0x79fffffffffffffffffff790 0xfe0000000000000000000000 0x8610c2000000000000000000 0x800000000000000000000060 := by
  exact walk_sound 87 _ _ _ _ 0x48d0a3038d9c1430d9a146d50f1c34a185454f13268c413524d62e1278fa036753934c44e185044b10 0 (by decide +kernel) 95
private theorem h24 : ¬Fits 95 0x79fffffffffffffffffff790 0xfe0000000000000000000000 0x861000000000000000000000 0x801000000000000000000060 := by
  exact walk_sound 87 _ _ _ _ 0xb109e30a8a133a385145e6491e343460956549163434d94363049b2e44dad223050836a8c8f3448d0d1468c8a36b090f106cf8f2ab0890346968d38acc221028487 0 (by decide +kernel) 95
private theorem h25 : ¬Fits 95 0x79ffffffffffffffffffff90 0xfe0000000000000000000000 0x861000000000000000000000 0x800000000000000000000060 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h22
  · intro e0 bit; exact h23
  · intro e0 e1 bit; exact h24
private theorem h26 : ¬Fits 95 0x7dffffffffffffffffffff90 0xfe0000000000000000000000 0x861000000000000000000000 0x800000000000000000000040 := by
  apply split (p:=90) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h25
private theorem h27 : ¬Fits 95 0x79fffffffffffffffffffb80 0xfffff8000000000000000000 0x820000000000000000000020 0x840000000000000000000042 := by
  exact walk_sound 86 _ _ _ _ 0x40609ad328038c2674b15201d0a926206a8343c9a62450a9e20552941e24a9a566c9983ab0e0e 0 (by decide +kernel) 95
private theorem h28 : ¬Fits 95 0x79fffffffffffffffffffb80 0xffe000000000000000000000 0x822080000000000000000020 0x840000000000000000000042 := by
  exact walk_sound 86 _ _ _ _ 0x17981a60b8f1c44b1e1a5d6121e216982c714901e64d0d2ca488c38b470b4e709a424307082294b17223071136b080b101cf0d2860f0716455931c9131126545a75a6910b2064f8c3c5070b1e549ab3634b952c30ba02264ca53c40589 0 (by decide +kernel) 95
private theorem h29 : ¬Fits 95 0x79fffffffffffffffffffb80 0xffe000000000000000000000 0x820000000000000000000020 0x842100000000000000000042 := by
  exact walk_sound 86 _ _ _ _ 0x98d569c99c3a5d61b1870f0b1060c9e1668a27202c4073834c1d2c1c5a02a8490d103961a1874f101c9c8933230e924c5070d10a8f9034414131838c953234daf1c3040744589143c2cca82e64c8e0eb509a5e40591504140d32a4b26341c789 0 (by decide +kernel) 95
private theorem h30 : ¬Fits 95 0x79ffffffffffffffffffff80 0xffe000000000000000000000 0x820000000000000000000020 0x840000000000000000000042 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h27
  · intro e0 bit; exact h28
  · intro e0 e1 bit; exact h29
private theorem h31 : ¬Fits 95 0x79ffffffffffffffffffff80 0xfe0000000000000000000000 0x8a2000000000000000000022 0x840000000000000000000042 := by
  exact walk_sound 87 _ _ _ _ 0x5474c961a5561a2048d93161d61a2274c121a40b9c1878697182c3885a6c920367460830ac992464d50c1038495507059f1868c8f3ea89081a7951322b17ae52786a93c2c7a92650f935e4840b386c61d503c5891ca0a8f365c490526889b56447085034b1c1270e0d1058e2d203039428256ac3c38c161a7ca90183d0173a1d122244179a2eb4610265d12f304458a 0 (by decide +kernel) 95
private theorem h32 : ¬Fits 95 0x71fffffffffffffffffffd80 0xfe7f00000000000000000000 0x820000000000000000000030 0x8c4000000000000000000046 := by
  exact walk_sound 85 _ _ _ _ 0x16991ebc71424a880b1ab4a903a8058738a498d10b571c1ca4d0f565060b3c2cb1f1c7d70e1820d0f2c6c419383859d205c6a0524058c0e8c8992aa0713403899f1e795ae1834ca0567c80a 0 (by decide +kernel) 95
private theorem h33 : ¬Fits 95 0x71fffffffffffffffffffd80 0xfe0000000000000000000000 0x824100000000000000000030 0x8c4000000000000000000046 := by
  exact walk_sound 85 _ _ _ _ 0x546462b2a4469a3c28ca22c345ac3230f191634c1b186578e16a4508546071d362c61f2abc88f1468f2a1c48eaa3c614982068c0b2230407 0 (by decide +kernel) 95
private theorem h34 : ¬Fits 95 0x71fffffffffffffffffffd80 0xfe0000000000000000000000 0x820000000000000000000030 0x8c4620000000000000000046 := by
  exact walk_sound 85 _ _ _ _ 0x5478f185a7c720384c79f3845393201cb1a1e7578f0e285ab3040f951e38d1c1e65293106d50f34a87880e3509724748293a4cc2e1e2842f1a64d2f1e2cdaf242038c 0 (by decide +kernel) 95
private theorem h35 : ¬Fits 95 0x71ffffffffffffffffffff80 0xfe0000000000000000000000 0x820000000000000000000030 0x8c4000000000000000000046 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h32
  · intro e0 bit; exact h33
  · intro e0 e1 bit; exact h34
private theorem h36 : ¬Fits 95 0x79ffffffffffffffffffff80 0xfe0000000000000000000000 0x820000000000000000000020 0x8c4000000000000000000046 := by
  apply split (p:=91) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h35
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h37 : ¬Fits 95 0x79ffffffffffffffffffff90 0xfe0000000000000000000000 0x820000000000000000000020 0x840000000000000000000042 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h30
  · intro e0 bit; exact h31
  · intro e0 e1 bit; exact h36
private theorem h38 : ¬Fits 95 0x7dffffffffffffffffffff90 0xfe0000000000000000000000 0x820000000000000000000000 0x840000000000000000000042 := by
  apply split (p:=90) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h37
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h39 : ¬Fits 95 0x7dffffffffffffffffffffb0 0xfe0000000000000000000000 0x820000000000000000000000 0x800000000000000000000040 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h17
  · intro e0 bit; exact h26
  · intro e0 e1 bit; exact h38
private theorem h40 : ¬Fits 95 0x7fffffffffffffffffffffb0 0xfe0000000000000000000000 0x820000000000000000000000 0x800000000000000000000000 := by
  apply split (p:=89) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h39
private theorem h41 : ¬Fits 95 0x7ffffffffffffffffffffff0 0xfe0000000000000000000000 0x800000000000000000000000 0x800000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h6
  · intro e0 bit; exact h40
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h42 : ¬Fits 95 0x6ffffffffffffffffffff760 0xffffffc00000000000000000 0x900000000000000000000000 0x800000000000000000000008 := by
  exact walk_sound 88 _ _ _ _ 0x4c793101e485054461215268081d1ca8a975a9d5272271699229d22338b499856a128f4468f96 0 (by decide +kernel) 95
private theorem h43 : ¬Fits 95 0x6ffffffffffffffffffff760 0xfffe00000000000000000000 0x901200000000000000000000 0x800000000000000000000008 := by
  exact walk_sound 88 _ _ _ _ 0x7570d10a84193034f1b5270a194e708992a7431946bc6095e5561456251ad46bc28614789983640c1718a079d466868e 0 (by decide +kernel) 95
private theorem h44 : ¬Fits 95 0x6ffffffffffffffffffff760 0xfffe00000000000000000000 0x900000000000000000000000 0x801000000000000000000008 := by
  exact walk_sound 88 _ _ _ _ 0x4a5d1163a30698343cc252a3451514786a93a8099b584c8054880a9634386193838ea7284432e303ca1c2ca4c0d1458c0a3a9480d2cb8897347129b0a30c9c2248c0f4090b8c2a754275850488 0 (by decide +kernel) 95
private theorem h45 : ¬Fits 95 0x6fffffffffffffffffffff60 0xfffe00000000000000000000 0x900000000000000000000000 0x800000000000000000000008 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h42
  · intro e0 bit; exact h43
  · intro e0 e1 bit; exact h44
private theorem h46 : ¬Fits 95 0x6effffffffffffffffffff20 0xfffc00000000000000000000 0x912000000000000000000000 0x800000000000000000000088 := by
  exact walk_sound 87 _ _ _ _ 0xa96a44244faf5cacf10302d0972868808426909730908941ab4b0d368080532b09185a4828b32605964e4472238b4c8512a0f123aa0b0f50414135058e1a546460a 0 (by decide +kernel) 95
private theorem h47 : ¬Fits 95 0x6effffffffffffffffffff20 0xff0000000000000000000000 0x936480000000000000000000 0x800000000000000000000088 := by
  exact walk_sound 87 _ _ _ _ 0x2c3040c9c143d1982c7550a202d59b22686171a2d5191a60617583458a1090e0f307458e2678e29203918d3a5950f187151944b4e0b28b8b0a2220298382cf9b1620b9b1e596101014c1b10695101669591582c28a2480b1310b8f184858998323c90c40b8a1a146500a1a4d5963c68fab1434809 0 (by decide +kernel) 95
private theorem h48 : ¬Fits 95 0x6cffffffffffffffffffff00 0xfff800000000000000000000 0x912000000000000000000048 0x82000000000000000000008a := by
  exact walk_sound 85 _ _ _ _ 0x253248d991a7d38f1230d95207888d105c8895a7ca182840f921e206282a4161f106d5141c2d40b2c646a93845390162579b2ca480942a878b10b8e0e32b080d26b0b9b546060a 0 (by decide +kernel) 95
private theorem h49 : ¬Fits 95 0x6cffffffffffffffffffff00 0xff0000000000000000000000 0x95a90000000000000000004a 0x82000000000000000000008a := by
  exact walk_sound 85 _ _ _ _ 0x56a8c8c16648991e886ad3a6160c144529058306994e9860f1cacb133a5858e3cb078d2eb48af5cb0b0c5a705905eb8e912c60912504470914b8d1b163d78c32593921a29091306ca0d1674f2c1e30488 0 (by decide +kernel) 95
private theorem h50 : ¬Fits 95 0x6cffffffffffffffffffff00 0xff0000000000000000000000 0x912000000000000000000048 0x86100000000000000000008e := by
  exact walk_sound 85 _ _ _ _ 0xbd59d2860f0b24a4d93386c60f586079e2c4088a546889d3a2c5132a50daa24406162c40e2a20304ae5a6c81a54b890d307861e564c69c4eb46aa5abc5891484499187479c5e3c48b4e30a9f1a7578f1270e27322c508 0 (by decide +kernel) 95
private theorem h51 : ¬Fits 95 0x6cffffffffffffffffffff20 0xff0000000000000000000000 0x912000000000000000000048 0x82000000000000000000008a := by
  apply split (p:=5) (by decide)
  · intro bit; exact h48
  · intro e0 bit; exact h49
  · intro e0 e1 bit; exact h50
private theorem h52 : ¬Fits 95 0x6effffffffffffffffffff20 0xff0000000000000000000000 0x912000000000000000000000 0x82000000000000000000008a := by
  apply split (p:=89) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h51
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h53 : ¬Fits 95 0x6effffffffffffffffffff60 0xff0000000000000000000000 0x912000000000000000000000 0x800000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h46
  · intro e0 bit; exact h47
  · intro e0 e1 bit; exact h52
private theorem h54 : ¬Fits 95 0x6fffffffffffffffffffff60 0xff0000000000000000000000 0x912000000000000000000000 0x800000000000000000000008 := by
  apply split (p:=88) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h53
private theorem h55 : ¬Fits 95 0x6effffffffffffffffffff20 0xfffc00000000000000000000 0x900000000000000000000090 0x810000000000000000000008 := by
  exact walk_sound 87 _ _ _ _ 0x6961f204851f323cc9c1634d8e306c51b4e4868c28a8c8d30ac710365cd914e4852c2c304982228aad5698a1118a8b0f347470916b471a32a490a3abc8091aaca12267471b3c2512722286212054f9b142d09e2084a8e1248f1b52686883c60915344449a1e5c80c3e6911e18695121e20a0d506c8ae32545173a5d1941a68b8c587d12f20389173454d133824c99463c92a5a58585 0 (by decide +kernel) 95
private theorem h56 : ¬Fits 95 0x6cffffffffffffffffffff00 0xfff800000000000000000000 0x924000000000000000000092 0x810000000000000000000048 := by
  exact walk_sound 85 _ _ _ _ 0x3a6069a4e40519582959d2828b992074d8e102d2162e78b8d1468d0a3a8890b1030f94244ce8e38585a0564050d5a50a9d2e345184028e2b1c2c4105664ea15660609 0 (by decide +kernel) 95
private theorem h57 : ¬Fits 95 0x6cffffffffffffffffffff00 0xff0000000000000000000000 0x96d200000000000000000096 0x810000000000000000000048 := by
  exact walk_sound 85 _ _ _ _ 0x169a3c34c1e1854d8d1634b201c707971a2d0291a2949d20787961835018186548e1a2978a4870c0a563070b1248e8f2a5c90c345852a5c3869a56b8920527cd2726509932a286ae3638e984a3c61012b8e1d1c4881728bc80a1e88b17365468a28a092f1638488 0 (by decide +kernel) 95
private theorem h58 : ¬Fits 95 0x6cffffffffffffffffffff00 0xff0000000000000000000000 0x924000000000000000000092 0x85080000000000000000004a := by
  exact walk_sound 85 _ _ _ _ 0x16172e5571b1c60e0d16916a01668b8b143d5971e78d0f1a68a9434a478c14215202260d111a5ce0d3044a8f1420c98267150e1a5948f52bc60a16a162e326068f5a68e8b36bc7881464c0e2aac78a3235314245cbab4040609 0 (by decide +kernel) 95
private theorem h59 : ¬Fits 95 0x6cffffffffffffffffffff20 0xff0000000000000000000000 0x924000000000000000000092 0x810000000000000000000048 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h56
  · intro e0 bit; exact h57
  · intro e0 e1 bit; exact h58
private theorem h60 : ¬Fits 95 0x6effffffffffffffffffff20 0xff0000000000000000000000 0x924000000000000000000092 0x810000000000000000000008 := by
  apply split (p:=89) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h59
private theorem h61 : ¬Fits 95 0x6effffffffffffffffffff20 0xff0000000000000000000000 0x900000000000000000000090 0x830400000000000000000008 := by
  exact walk_sound 87 _ _ _ _ 0x4c6265aac5aa40452142e4159a1ea4a1116690a5164472f3044c2e22386ac28646985a6470c4c58a244e4c80b2a5c89a2e3c71a1264719523460b1098b8f2890a11104d717206cc14347090f0a614941698921384468a 0 (by decide +kernel) 95
private theorem h62 : ¬Fits 95 0x6effffffffffffffffffff60 0xff0000000000000000000000 0x900000000000000000000090 0x810000000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h55
  · intro e0 bit; exact h60
  · intro e0 e1 bit; exact h61
private theorem h63 : ¬Fits 95 0x6fffffffffffffffffffff60 0xff0000000000000000000000 0x900000000000000000000000 0x810000000000000000000008 := by
  apply split (p:=88) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h62
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h64 : ¬Fits 95 0x6fffffffffffffffffffffe0 0xff0000000000000000000000 0x900000000000000000000000 0x800000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h45
  · intro e0 bit; exact h54
  · intro e0 e1 bit; exact h63
private theorem h65 : ¬Fits 95 0x6effffffffffffffffffff40 0xf7ef00000000000000000000 0x990000000000000000000000 0x800000000000000000000088 := by
  exact walk_sound 87 _ _ _ _ 0xacb8f367458c3264597543480a2c6481d2c3461a5e38f2a1e3058856647a72440daf142c61a3c40e171620eae20286a72e44d9d1628a1a1c65511162159d228d5101a84daa3c3c4a63438c16243d41c28593131a28e103041096226159126716a74028689486881b243470e3a79592222171d42a48112e7559a102541c2868cac2640f0e28296153e88e105860606 0 (by decide +kernel) 95
private theorem h66 : ¬Fits 95 0x6effffffffffffffffffff40 0xf1e000000000000000000000 0x9dc800000000000000000000 0x800000000000000000000088 := by
  exact walk_sound 87 _ _ _ _ 0x366859b54347134a553a02e64d121e6559a206531524210952658c8d166c81d26504152048b9d283cca7226cc2b2820609 0 (by decide +kernel) 95
private theorem h67 : ¬Fits 95 0x6efffffffffffffffffffb40 0xf1fc78000000000000000000 0x990000000000000000000000 0x84000000000000000000008c := by
  exact walk_sound 86 _ _ _ _ 0x2d3838d1d105950f12316181e64a8e1864b8f3aa87891618f90286c7232854ba8262c32e3230e162618d2a1e2c41c3094a8c2c5c7294eac98d 0 (by decide +kernel) 95
private theorem h68 : ¬Fits 95 0x6efffffffffffffffffffb40 0xf1e000000000000000000000 0x992640000000000000000000 0x84000000000000000000008c := by
  exact walk_sound 86 _ _ _ _ 0x50848292640f0d1060b0c36a088d16b4f8b5c7841d5044611484d59c2aace123670d0816397151a64b0b1c7869c2840d2a2220609 0 (by decide +kernel) 95
private theorem h69 : ¬Fits 95 0x6efffffffffffffffffffb40 0xf1e000000000000000000000 0x990000000000000000000000 0x84210000000000000000008c := by
  exact walk_sound 86 _ _ _ _ 0x284c34a9912acc8c1e3162d343531b2aaca0c12acc10306060f16b8d8c32b8c8c1a98b8f3430d2a26384ab3448d1d1c2ce1a126d40e1a304293040d98182cc98186d5101c2479622707171234f941a5150f182c406 0 (by decide +kernel) 95
private theorem h70 : ¬Fits 95 0x6effffffffffffffffffff40 0xf1e000000000000000000000 0x990000000000000000000000 0x84000000000000000000008c := by
  apply split (p:=10) (by decide)
  · intro bit; exact h67
  · intro e0 bit; exact h68
  · intro e0 e1 bit; exact h69
private theorem h71 : ¬Fits 95 0x6effffffffffffffffffff60 0xf1e000000000000000000000 0x990000000000000000000000 0x800000000000000000000088 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h65
  · intro e0 bit; exact h66
  · intro e0 e1 bit; exact h70
private theorem h72 : ¬Fits 95 0x6fffffffffffffffffffff60 0xf1e000000000000000000000 0x990000000000000000000000 0x800000000000000000000008 := by
  apply split (p:=88) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h71
private theorem h73 : ¬Fits 95 0x6fffffffffffffffffffff60 0xf00000000000000000000000 0x993200000000000000000000 0x800000000000000000000008 := by
  exact walk_sound 89 _ _ _ _ 0xeab366080e3c5089c2421017207491d366d293242049f3a5519c1e60cad584c4195ab091c5a7cf0812289944c452a826493a1285c6253e60b0d128cc095ab4c962aac92c22b0d8d1220fae58a151b1aa8aae2a64c0a56691af14b568a1014d1f424c81046bc51b4c44e175ca8e2b1a3070b 0 (by decide +kernel) 95
private theorem h74 : ¬Fits 95 0x6effffffffffffffffffff40 0xf000000000000000000000f0 0x9dc800000000000000000000 0x810000000000000000000008 := by
  exact walk_sound 87 _ _ _ _ 0x795242e445a1204ce0d5064798304050c30b0f92288889d4c3860b10554a12864da71c3c5203849391146568d182d3972878c101474ca51e20d291a6c52916ace0f30bc510363d2941c5148f50345081824c2a3638a991c5948e1234c1e186d6901e20b94344d6af3250c922cb481a18b4b14388040d3e70e08346550f1a38586 0 (by decide +kernel) 95
private theorem h75 : ¬Fits 95 0x6effffffffffffffffffff40 0xf000000000000000000000f0 0x990000000000000000000000 0x850800000000000000000008 := by
  exact walk_sound 87 _ _ _ _ 0xb8c282440a23205909828a8e925650a8a3654a091eb4e115c509944a4c40d3444d0838b491012a8b0d368098e56547945444809545481858387992c38e281e2848816355222c40416403cd8a2a8469b5c407a916889143a2cf12484c5883848f141a6d28e5c2c48a3c98d0b28a09281434606 0 (by decide +kernel) 95
private theorem h76 : ¬Fits 95 0x6effffffffffffffffffff60 0xf000000000000000000000f0 0x990000000000000000000000 0x810000000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h74
  · intro e0 e1 bit; exact h75
private theorem h77 : ¬Fits 95 0x6fffffffffffffffffffff60 0xf00000000000000000000000 0x990000000000000000000000 0x810000000000000000000008 := by
  apply split (p:=88) (by decide)
  · intro bit; exact h76
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h78 : ¬Fits 95 0x6fffffffffffffffffffffe0 0xf00000000000000000000000 0x990000000000000000000000 0x800000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h72
  · intro e0 bit; exact h73
  · intro e0 e1 bit; exact h77
private theorem h79 : ¬Fits 95 0x6ffffffffffffffffffffec0 0xf7f780000000000000000000 0x900000000000000000000000 0x880000000000000000000008 := by
  exact walk_sound 88 _ _ _ _ 0x1a546c817404cd2f241c6162a3cb232a48e2e1e590af1c1c5a53640b981c2cf9c28a870b38ac789184979e2270b2f1e30b9c2c8c98c326d21f1a2431756bcb16305c82d2250e1b3c7ca8a 0 (by decide +kernel) 95
private theorem h80 : ¬Fits 95 0x6f7ffffffffffffffffffe40 0xf7ef00000000000000000000 0x909000000000000000000000 0x880000000000000000000118 := by
  exact walk_sound 86 _ _ _ _ 0x50647894c44a14544861d5e3448b5c38a9c1a78a9f243049d34a4c8b14ad61d3c3d2172861791182570e2858b0f186d4911a297182260e1112bce9a4a4878a386140e1444c945454586 0 (by decide +kernel) 95
private theorem h81 : ¬Fits 95 0x6f7ffffffffffffffffffe40 0xf78000000000000000000000 0x91b120000000000000000000 0x880000000000000000000118 := by
  exact walk_sound 86 _ _ _ _ 0x546481830307173e44c2c202d606347c71f5a3c5972640c2c1834cac1a184994040c1c1c18d2c1e2d0a81cbd09c28747153a2cc9a1864a900c2469e304881e1cb89172694a0c127c7933a34d29243830a 0 (by decide +kernel) 95
private theorem h82 : ¬Fits 95 0x6f7ffffffffffffffffffe40 0xf78000000000000000000000 0x909000000000000000000000 0x89100000000000000000011a := by
  exact walk_sound 86 _ _ _ _ 0xa4b1e32a07153a345aa4248e1424304a82c44bae2238f151c6d70d182c52b3434f10387069b584048c367c898544871d1ea0a0c2ca0a1e1624506 0 (by decide +kernel) 95
private theorem h83 : ¬Fits 95 0x6f7ffffffffffffffffffec0 0xf78000000000000000000000 0x909000000000000000000000 0x880000000000000000000118 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h80
  · intro e0 bit; exact h81
  · intro e0 e1 bit; exact h82
private theorem h84 : ¬Fits 95 0x6ffffffffffffffffffffec0 0xf78000000000000000000000 0x909000000000000000000000 0x880000000000000000000008 := by
  apply split (p:=87) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h83
private theorem h85 : ¬Fits 95 0x6f7ffffffffffffffffffe40 0xf7ef00000000000000000000 0x900000000000000000000120 0x888800000000000000000008 := by
  exact walk_sound 86 _ _ _ _ 0x5a6479c36407282c44c2f202ca9b16551921c2831c3064518524469c2c44b0b5a5c609 0 (by decide +kernel) 95
private theorem h86 : ¬Fits 95 0x6f7ffffffffffffffffffe40 0xf78000000000000000000000 0x912000000000000000000122 0x888800000000000000000008 := by
  exact walk_sound 86 _ _ _ _ 0x5ab4e8d3064691567079a284070a5064820363c7193e30ca8223c5895268596302871a322ce2b1c286193838d2c1e2cdab2235413503058a3438e8b409c80d129d78d2a2cd1f2038f0f26647195e3858a36413951c756902c6d3a01430486 0 (by decide +kernel) 95
private theorem h87 : ¬Fits 95 0x6f7ffffffffffffffffffe40 0xf78000000000000000000000 0x900000000000000000000120 0x899910000000000000000008 := by
  exact walk_sound 86 _ _ _ _ 0x90f2840a4e133c3d2971c70690506c715302c6954238d2c242c5293638c1b1a2ce981c79592122831a527c81a303851b3834ba2264048c 0 (by decide +kernel) 95
private theorem h88 : ¬Fits 95 0x6f7ffffffffffffffffffec0 0xf78000000000000000000000 0x900000000000000000000120 0x888800000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h85
  · intro e0 bit; exact h86
  · intro e0 e1 bit; exact h87
private theorem h89 : ¬Fits 95 0x6ffffffffffffffffffffec0 0xf78000000000000000000000 0x900000000000000000000000 0x888800000000000000000008 := by
  apply split (p:=87) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h88
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h90 : ¬Fits 95 0x6fffffffffffffffffffffc0 0xf78000000000000000000000 0x900000000000000000000000 0x880000000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h79
  · intro e0 bit; exact h84
  · intro e0 e1 bit; exact h89
private theorem h91 : ¬Fits 95 0x6f7ffffffffffffffffffe80 0xf3f3c0000000000000000000 0x948000000000000000000000 0x880000000000000000000118 := by
  exact walk_sound 86 _ _ _ _ 0x293044e201230f8e246461e1aa490c121d517225cb8d126d78f18291202068b0a225cb91365449e483c50718b4d923628f25583849a3e249af2434e1b587c88b 0 (by decide +kernel) 95
private theorem h92 : ¬Fits 95 0x6f7ffffffffffffffffffe80 0xf0f000000000000000000000 0x96d200000000000000000000 0x880000000000000000000118 := by
  exact walk_sound 86 _ _ _ _ 0x15ac5678689446079c1c2971e2448897229490a181cc2d323cdaa223970e2e413111874e2d1c2838b 0 (by decide +kernel) 95
private theorem h93 : ¬Fits 95 0x6f7ffffffffffffffffffe80 0xf0f000000000000000000000 0x948000000000000000000000 0x8a200000000000000000011c := by
  exact walk_sound 86 _ _ _ _ 0x58948142654789586488d545c71a263078a585481c5e3079d2a30e2c1c3450b4c5c918363461d3a30e291e345a422589af2430a9e1a617891680f2a2c3c507 0 (by decide +kernel) 95
private theorem h94 : ¬Fits 95 0x6f7ffffffffffffffffffec0 0xf0f000000000000000000000 0x948000000000000000000000 0x880000000000000000000118 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h91
  · intro e0 bit; exact h92
  · intro e0 e1 bit; exact h93
private theorem h95 : ¬Fits 95 0x6ffffffffffffffffffffec0 0xf0f000000000000000000000 0x948000000000000000000000 0x880000000000000000000008 := by
  apply split (p:=87) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h94
private theorem h96 : ¬Fits 95 0x6ffffffffffffffffffffec0 0xf00000000000000000000000 0x949480000000000000000000 0x880000000000000000000008 := by
  exact walk_sound 88 _ _ _ _ 0x17526479a362871b3440aad2cbd70a16316192eb94aa5c6cd1430bcf90366838b5c7099324543202c4838a325c91c3c40f931c18bac2661790181c48d 0 (by decide +kernel) 95
private theorem h97 : ¬Fits 95 0x6ffffffffffffffffffffec0 0xf00000000000000000000000 0x948000000000000000000000 0x888800000000000000000008 := by
  exact walk_sound 88 _ _ _ _ 0x2c5a6098d2e807945a5c897342c61f3630f16202552d5e6088d565880f445088c143969f3634c18203121322596921c80d0e327c90d122832d3634a9a2438f11286c81a3838cae1c245063474b1f5c407963840bae2024aa324b56091418587 0 (by decide +kernel) 95
private theorem h98 : ¬Fits 95 0x6fffffffffffffffffffffc0 0xf00000000000000000000000 0x948000000000000000000000 0x880000000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h95
  · intro e0 bit; exact h96
  · intro e0 e1 bit; exact h97
private theorem h99 : ¬Fits 95 0x6fffffffffffffffffffff80 0xf3c000000000000000000000 0x900000000000000000000000 0x8c4000000000000000000008 := by
  exact walk_sound 88 _ _ _ _ 0x10913478ca7303cd9c0e305173830d951c1c4273444d1a10286a72e357141a7c40c1a5cd8f3e35193182052f384d49a4e6850c1e64d8d36b078a101ce98227481d14bc70f16bce923a30e951c34f1a3a38e2f203442e3848f95203569a58745a0543c608305c71f563859b3838eac1634e1e526060a5e3ca1e3e3441f2e405973231114524060a325491a56306883854d1d3638389 0 (by decide +kernel) 95
private theorem h100 : ¬Fits 95 0x6fffffffffffffffffffff80 0xf00000000000000000000000 0x924000000000000000000000 0x8c4000000000000000000008 := by
  exact walk_sound 88 _ _ _ _ 0xb57ac2c4941a1a6c713426489a30345982e44daa1c2c5095a7c79c2e30bad1c246a63450b901e30e8b5a3848a106d59c1c78d1a1e293182670a8a1275410182d1112850a911840dae5a3c597584962e243ce8c2a24407 0 (by decide +kernel) 95
private theorem h101 : ¬Fits 95 0x6fffffffffffffffffffff80 0xf00000000000000000000000 0x900000000000000000000000 0x8e7100000000000000000008 := by
  exact walk_sound 88 _ _ _ _ 0xb171734bcb1530acd8d367450e2454d0a3684a8f16b8d0f5e709962c4c38a403891a1e6489c284038918b4c9f388c9923e305ae566489f248888c1629117247479c2078a0f14b8c0d2088a0e3e7072b1a3038958ad31c1c25095207ce0e165169e1a688af1c3c52c3a48c9d1480a0e1674d9a1a6578f1630388 0 (by decide +kernel) 95
private theorem h102 : ¬Fits 95 0x6fffffffffffffffffffffc0 0xf00000000000000000000000 0x900000000000000000000000 0x8c4000000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h99
  · intro e0 bit; exact h100
  · intro e0 e1 bit; exact h101
private theorem h103 : ¬Fits 95 0x6fffffffffffffffffffffe0 0xf00000000000000000000000 0x900000000000000000000000 0x880000000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h90
  · intro e0 bit; exact h98
  · intro e0 e1 bit; exact h102
private theorem h104 : ¬Fits 95 0x6ffffffffffffffffffffff0 0xf00000000000000000000000 0x900000000000000000000000 0x800000000000000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h64
  · intro e0 bit; exact h78
  · intro e0 e1 bit; exact h103
private theorem h105 : ¬Fits 95 0x7ffffffffffffffffffffff0 0xf00000000000000000000000 0x900000000000000000000000 0x800000000000000000000000 := by
  apply split (p:=92) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h104
private theorem h106 : ¬Fits 95 0x7ffffffffffffffffffffff8 0xf00000000000000000000000 0x800000000000000000000000 0x800000000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h41
  · intro e0 bit; exact h105
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h107 : ¬Fits 95 0x7ffffffffffffffffffffbc0 0xdffffb000000000000000000 0xa00000000000000000000000 0x800000000000000000000000 := by
  exact walk_sound 89 _ _ _ _ 0x6c4ad526500e4088aa4208911b0e6558f3c8439b5a249273c68c0c36605a956815ac3eb46aa165878e2a951a83a3c7154a7519e4290f94 0 (by decide +kernel) 95
private theorem h108 : ¬Fits 95 0x7ffffffffffffffffffffbc0 0xdfec00000000000000000000 0xa02800000000000000000000 0x800000000000000000000000 := by
  exact walk_sound 89 _ _ _ _ 0x5150d52786905234488561ce0b54244212e605a9566ce9c207d5af346d6181c947173a608093c7c717543c48832684ae1a2d19b2c6d68e166d7921220e96464069e28546ac5c4831a3274e12349159312acc91243cc2c2224f973e54311423d02e5a4c38c 0 (by decide +kernel) 95
private theorem h109 : ¬Fits 95 0x7ffffffffffffffffffffbc0 0xdfec00000000000000000000 0xa00000000000000000000000 0x802000000000000000000000 := by
  exact walk_sound 89 _ _ _ _ 0x8572d5e4d4941624c9f384979b0e6528f1a7cd075aa4f9a2c74a282c3861d1e94f961cac8964048a9630b1512201939c266ce120e6d0212a4c49d3448c1c0e60d101e5d40f3abca1822a0d871a7caa01e78a152670b94203109a5a3072b5e58588 0 (by decide +kernel) 95
private theorem h110 : ¬Fits 95 0x7fffffffffffffffffffffc0 0xdfec00000000000000000000 0xa00000000000000000000000 0x800000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h107
  · intro e0 bit; exact h108
  · intro e0 e1 bit; exact h109
private theorem h111 : ¬Fits 95 0x7affffffffffffffffffff40 0xddbb00000000000000000000 0xa50000000000000000000000 0x8000000000000000000000a0 := by
  exact walk_sound 87 _ _ _ _ 0x16161e6cc8a1a6cc0b3eb868a189099232bc80f36bc6ad5c38609484ca953a2499e52bc590525091e2c2c49a32248a7282861b3ebcd0d0c6072b24747ae363cf94223089124786964850f2b1a3c5272650b991824eac2238e1f22795961250ea2362c3213658fa72450c972cacc1f4c68688 0 (by decide +kernel) 95
private theorem h112 : ¬Fits 95 0x7affffffffffffffffffff40 0xdd8000000000000000000000 0xa54a00000000000000000000 0x8000000000000000000000a0 := by
  exact walk_sound 87 _ _ _ _ 0x5840c0b2e6060d2254e8b32a89101454c8d34a088f30b880f349868b14257151a5ce8a1c48c9130b878d167459732b068f30b46ae18384864a6c99b526850d383d412185d40e142ce0f50589995060e2a3434e9616307062c6071952347a830a54273e4ce95204161a2280f0c3a5868e1294b90306c60d2e78814524860b4e44815344471a2e40f2c1c30488 0 (by decide +kernel) 95
private theorem h113 : ¬Fits 95 0x7affffffffffffffffffffc0 0xdd8000000000000000000000 0xa50000000000000000000000 0x8000000000000000000000a0 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h111
  · intro e0 bit; exact h112
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h114 : ¬Fits 95 0x7effffffffffffffffffffc0 0xdd8000000000000000000000 0xa50000000000000000000000 0x800000000000000000000080 := by
  apply split (p:=90) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h113
private theorem h115 : ¬Fits 95 0x7fffffffffffffffffffffc0 0xdd8000000000000000000000 0xa50000000000000000000000 0x800000000000000000000000 := by
  apply split (p:=88) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h114
private theorem h116 : ¬Fits 95 0x7bfffffffffffffffffffec0 0xdddd80000000000000000000 0xa00000000000000000000028 0x840000000000000000000000 := by
  exact walk_sound 88 _ _ _ _ 0x179f20b0f13148071434646120e64e8a207061b58407091ea4f152218c190e30d191c409950c28f1d3a1ccae26307983028eae2a18699365cc9434ad52758616ab5cbcb0b 0 (by decide +kernel) 95
private theorem h117 : ¬Fits 95 0x7b7ffffffffffffffffffe40 0xddbb00000000000000000000 0xa0a000000000000000000028 0x840000000000000000000108 := by
  exact walk_sound 86 _ _ _ _ 0xf2a5e7471a3078789226cb1b5c5078c464899f30344a0242d7091e90b96265088f22b8d9d5c6060a 0 (by decide +kernel) 95
private theorem h118 : ¬Fits 95 0x7b7ffffffffffffffffffe40 0xdd8000000000000000000000 0xa1e140000000000000000028 0x840000000000000000000108 := by
  exact walk_sound 86 _ _ _ _ 0x15182270c91162471b1e589aa22ac48e1868c0f40a480d3aa092958a8f10267848e465899a323470c423c91b1a70d1c36384984438bae1e4460a 0 (by decide +kernel) 95
private theorem h119 : ¬Fits 95 0x7b7ffffffffffffffffffe40 0xdd8000000000000000000000 0xa0a000000000000000000028 0x85080000000000000000010a := by
  exact walk_sound 86 _ _ _ _ 0x565cf1c3e2ca2b382cd171a3941c2060c8e18294142060f101e5cc8b304088f149478b1c9c7184e7058a3aa498c0c98e8d363ce9b26a4a0f1460a8e326150f1418d2a3c645af28488a7242cd2e1c1862d302ce2a163ce1d5460609 0 (by decide +kernel) 95
private theorem h120 : ¬Fits 95 0x7b7ffffffffffffffffffec0 0xdd8000000000000000000000 0xa0a000000000000000000028 0x840000000000000000000108 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h117
  · intro e0 bit; exact h118
  · intro e0 e1 bit; exact h119
private theorem h121 : ¬Fits 95 0x7bfffffffffffffffffffec0 0xdd8000000000000000000000 0xa0a000000000000000000028 0x840000000000000000000000 := by
  apply split (p:=87) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h120
private theorem h122 : ¬Fits 95 0x7bfffffffffffffffffffec0 0xdd8000000000000000000000 0xa00000000000000000000028 0x848400000000000000000000 := by
  exact walk_sound 88 _ _ _ _ 0x488cc182ea8f12346048d5e647191e454181abcb9118b0d0e3668490149cd8f365c80a3ab098c0e94c11366880a3e5d1932230595585469b1a7038e4e687965c40889425489d4a4899e4ab86253234586 0 (by decide +kernel) 95
private theorem h123 : ¬Fits 95 0x7bffffffffffffffffffffc0 0xdd8000000000000000000000 0xa00000000000000000000028 0x840000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h116
  · intro e0 bit; exact h121
  · intro e0 e1 bit; exact h122
private theorem h124 : ¬Fits 95 0x7fffffffffffffffffffffc0 0xdd8000000000000000000000 0xa00000000000000000000000 0x840000000000000000000000 := by
  apply split (p:=90) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h123
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h125 : ¬Fits 95 0x7fffffffffffffffffffffe0 0xdd8000000000000000000000 0xa00000000000000000000000 0x800000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h110
  · intro e0 bit; exact h115
  · intro e0 e1 bit; exact h124
private theorem h126 : ¬Fits 95 0x75ffffffffffffffffffff20 0xdbf6c0000000000000000000 0xaa0000000000000000000000 0x800000000000000000000050 := by
  exact walk_sound 87 _ _ _ _ 0x16141e748173234d112e30508326041e186ce2e183849e2a4ca9b14656122058c11348481d32284285a4c485383131e1c6c9971a9d39c4ca041f4c386912ea4d2542706114a6928e2064d9c36b8b0d4a68aa6468090b 0 (by decide +kernel) 95
private theorem h127 : ¬Fits 95 0x75ffffffffffffffffffff20 0xdb6000000000000000000000 0xab5400000000000000000000 0x800000000000000000000050 := by
  exact walk_sound 87 _ _ _ _ 0x139826b4e8f2a5058b5c3c6263648a9b2230bae363cf2e1e302882870919563c61e3a8132f2c4cc902e4d69f227069f2c3c58a4e5879a343c9af32b062f1620c91384c80f3a60faa1628689 0 (by decide +kernel) 95
private theorem h128 : ¬Fits 95 0x74ffffffffffffffffffff00 0xdffb00000000000000000000 0xaa00000000000000000000aa 0x810000000000000000000050 := by
  exact walk_sound 85 _ _ _ _ 0x5ea4b1c1234d924a4060f2c8069d54bc60a367072a5e3448b56b54171e29711306ce0b1230f9d26b468b2eb86ad143070b2e587a15e4c61b165ce8a3a5578f1634d1b5c80808 0 (by decide +kernel) 95
private theorem h129 : ¬Fits 95 0x74ffffffffffffffffffff00 0xdb6000000000000000000000 0xaa00000000000000000000aa 0x850800000000000000000052 := by
  exact walk_sound 85 _ _ _ _ 0x2b586c61d28ace0d28b890f5a747995c4858a586861c5c6458e4e4c9113238da15e3858a586c899364451d3828c212438589506469c16649111e60826263ca27209c60b129891414acf903a3cc9912617101a2d69816411921e68e2d3630508 0 (by decide +kernel) 95
private theorem h130 : ¬Fits 95 0x74ffffffffffffffffffff20 0xdb6000000000000000000000 0xaa00000000000000000000aa 0x810000000000000000000050 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h128
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h129
private theorem h131 : ¬Fits 95 0x75ffffffffffffffffffff20 0xdb6000000000000000000000 0xaa0000000000000000000000 0x810000000000000000000050 := by
  apply split (p:=88) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h130
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h132 : ¬Fits 95 0x75ffffffffffffffffffffa0 0xdb6000000000000000000000 0xaa0000000000000000000000 0x800000000000000000000050 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h126
  · intro e0 bit; exact h127
  · intro e0 e1 bit; exact h131
private theorem h133 : ¬Fits 95 0x77ffffffffffffffffffffa0 0xdb6000000000000000000000 0xaa0000000000000000000000 0x800000000000000000000010 := by
  apply split (p:=89) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h132
private theorem h134 : ¬Fits 95 0x77fffffffffffffffffffea0 0xd8d800000000000000000000 0xaaa800000000000000000000 0x800000000000000000000010 := by
  exact walk_sound 88 _ _ _ _ 0x9169b2a7578d1614393505129b3068717303c5a1382d5a93a80a153c5d7941424d9c1a55412167968e14a4dae1a1491a5038f18528428a0e70c1a1e688a22a3459540a0b221e4cda52e2848c 0 (by decide +kernel) 95
private theorem h135 : ¬Fits 95 0x77fffffffffffffffffffea0 0xd80000000000000000000000 0xaaaaa8000000000000000000 0x800000000000000000000010 := by
  exact walk_sound 88 _ _ _ _ 0x14284d315282cc9c1a24c191ea4f2d1e3461254584945a68fa3124d48f5abd0993e88f2d0a5ce0b0e7cb133e74e095c24a974c44a10 0 (by decide +kernel) 95
private theorem h136 : ¬Fits 95 0x77fffffffffffffffffffea0 0xd80000000000000000000000 0xaaa800000000000000000000 0x808000000000000000000010 := by
  exact walk_sound 88 _ _ _ _ 0x58ad79d1c2c91c1a54c1216310932470d8b1480f1b5a4458e12bd6192060f0b38645891460e8b3ab058930545aa5a2450c0e910902a707252844c2c20384ad387ce8a20a08ad1638628404cbac2830e2c3681293284cb921278a8e28bc9891640385 0 (by decide +kernel) 95
private theorem h137 : ¬Fits 95 0x77ffffffffffffffffffffa0 0xd80000000000000000000000 0xaaa800000000000000000000 0x800000000000000000000010 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h134
  · intro e0 bit; exact h135
  · intro e0 e1 bit; exact h136
private theorem h138 : ¬Fits 95 0x75ffffffffffffffffffff00 0xd9b00000000000000000006c 0xaf5000000000000000000000 0x820000000000000000000010 := by
  exact walk_sound 86 _ _ _ _ 0x1291267c90d18686972224d17187551110816983ca4a0d38247ad343c9912820e933e4470c149c714323159b269c90a1ab4d0d1e8cb103c7851b5e3c608369cd8a44a08883c4d210187ce2c323448b 0 (by decide +kernel) 95
private theorem h139 : ¬Fits 95 0x75ffffffffffffffffffff00 0xd8000000000000000000006c 0xaf5ea0000000000000000000 0x820000000000000000000010 := by
  exact walk_sound 86 _ _ _ _ 0x19525c79e229c80b1a808953e28fac22384173628e2f123cf2d3e7169c22b8593343c40d5e7c823284cbab24344af2e44d2e1c24f2b242050c 0 (by decide +kernel) 95
private theorem h140 : ¬Fits 95 0x75ffffffffffffffffffff00 0xd8000000000000000000006c 0xaf5000000000000000000000 0x830400000000000000000010 := by
  exact walk_sound 86 _ _ _ _ 0x2c3e4ce0b2a88a92347460d306080a3e64918382c71c3a2c79f2a385083a5c8913438e93504058a3c49290146518f5a2868c5098d8f1a58526306081d5e4451e269c78c2a753971a20589 0 (by decide +kernel) 95
private theorem h141 : ¬Fits 95 0x75ffffffffffffffffffff80 0xd8000000000000000000006c 0xaf5000000000000000000000 0x820000000000000000000010 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h138
  · intro e0 bit; exact h139
  · intro e0 e1 bit; exact h140
private theorem h142 : ¬Fits 95 0x75ffffffffffffffffffff00 0xd9b00000000000000000006c 0xaa0000000000000000000000 0x861000000000000000000010 := by
  exact walk_sound 86 _ _ _ _ 0x5698910564490a525c78d545879c1aacb13347460d1088994346060d3678518544860816b0d123834dae1e38e1a1a557123eb840a5e44589 0 (by decide +kernel) 95
private theorem h143 : ¬Fits 95 0x75ffffffffffffffffffff00 0xd8000000000000000000006c 0xab5400000000000000000000 0x861000000000000000000010 := by
  exact walk_sound 86 _ _ _ _ 0xe295c6070d3e44a1a1e31191246481e584860a4a64818324461a423092028344ac3a511921a656203a2c508 0 (by decide +kernel) 95
private theorem h144 : ¬Fits 95 0x75ffffffffffffffffffff00 0xd8000000000000000000006c 0xaa0000000000000000000000 0x871c20000000000000000010 := by
  exact walk_sound 86 _ _ _ _ 0x2c3e7960e24617981e6cc8a2ebc88816aca105a4ca0e3a2ca9a364840c3cb0f0f5854817585070850589144a4481d3e8888f10296ab343c6ac2c3ca2622405ab2a4cc2e1c3cd1a185d7922028409 0 (by decide +kernel) 95
private theorem h145 : ¬Fits 95 0x75ffffffffffffffffffff80 0xd8000000000000000000006c 0xaa0000000000000000000000 0x861000000000000000000010 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h142
  · intro e0 bit; exact h143
  · intro e0 e1 bit; exact h144
private theorem h146 : ¬Fits 95 0x75ffffffffffffffffffffa0 0xd8000000000000000000006c 0xaa0000000000000000000000 0x820000000000000000000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h141
  · intro e0 e1 bit; exact h145
private theorem h147 : ¬Fits 95 0x77ffffffffffffffffffffa0 0xd80000000000000000000000 0xaa0000000000000000000000 0x820000000000000000000010 := by
  apply split (p:=89) (by decide)
  · intro bit; exact h146
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h148 : ¬Fits 95 0x77ffffffffffffffffffffe0 0xd80000000000000000000000 0xaa0000000000000000000000 0x800000000000000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h133
  · intro e0 bit; exact h137
  · intro e0 e1 bit; exact h147
private theorem h149 : ¬Fits 95 0x7fffffffffffffffffffffe0 0xd80000000000000000000000 0xaa0000000000000000000000 0x800000000000000000000000 := by
  apply split (p:=91) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h148
private theorem h150 : ¬Fits 95 0x77ffffffffffffffffffff80 0xdffb00000000000000000000 0xa00000000000000000000014 0x880000000000000000000000 := by
  exact walk_sound 88 _ _ _ _ 0x1922b96af364cd2138407192668a96308cd2028406113eb50a31c490904c60a153a58a96205519140b870c1034b192ab179d4c6058f4ea4fa5284842f3a61190545090e3ab96aa347d49044507153890c1b247139610310984634c102c7541f2c489a34a9440c2c551252440a99442cc1c3a80a0a 0 (by decide +kernel) 95
private theorem h151 : ¬Fits 95 0x757ffffffffffffffffffe80 0xdedec0000000000000000000 0xa28000000000000000000014 0x880000000000000000000154 := by
  exact walk_sound 85 _ _ _ _ 0xa8a91306878d2e5c915585050e52789195840619283942f1a2c39c546489c3a3d0941c305983454caa223439f54b53902874e282828e9630a880c36b96ab4e68a0d3e68aab20287963c44a183670709 0 (by decide +kernel) 95
private theorem h152 : ¬Fits 95 0x757ffffffffffffffffffe80 0xdec000000000000000000000 0xa2a280000000000000000014 0x880000000000000000000154 := by
  exact walk_sound 85 _ _ _ _ 0x151920b4d1416b0a925868398224061b506c38e5c345894e5069934385995c38ca81e2c48e2058d915cb4ca0308562f2e909154870d14186570b4e8570e5a8d29a24551162464c23183880a 0 (by decide +kernel) 95
private theorem h153 : ¬Fits 95 0x757fffffffffffffffffff80 0xdec000000000000000000000 0xa28000000000000000000014 0x880000000000000000000154 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h151
  · intro e0 bit; exact h152
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h154 : ¬Fits 95 0x777fffffffffffffffffff80 0xdec000000000000000000000 0xa28000000000000000000014 0x880000000000000000000110 := by
  apply split (p:=89) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h153
private theorem h155 : ¬Fits 95 0x77ffffffffffffffffffff80 0xdec000000000000000000000 0xa28000000000000000000014 0x880000000000000000000000 := by
  apply split (p:=87) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h154
private theorem h156 : ¬Fits 95 0x75fffffffffffffffffffd80 0xdeef60000000000000000000 0xa00000000000000000000054 0x8a2000000000000000000000 := by
  exact walk_sound 86 _ _ _ _ 0x1f1e954954848b9e52706153cace19448c90c20353ab2a48c1f34a090c2e58c2f2270a164e68508 0 (by decide +kernel) 95
private theorem h157 : ¬Fits 95 0x75fffffffffffffffffffd80 0xdec000000000000000000000 0xa05000000000000000000054 0x8a2000000000000000000000 := by
  exact walk_sound 86 _ _ _ _ 0x272a60da736443a73634d1c1a3d39b26ac78d16a8e0d38ac80f327469d58385871e6579016296991678c8b1e5d10f14b888d5068e8d36b570b185c627282d628306458f141d79e227879c1634d971e655921828caf1c81512345561f142c388 0 (by decide +kernel) 95
private theorem h158 : ¬Fits 95 0x75fffffffffffffffffffd80 0xdec000000000000000000000 0xa00000000000000000000054 0x8a6510000000000000000000 := by
  exact walk_sound 86 _ _ _ _ 0xfac1cb4f0d2c64812569c9111454d9018a491438bc70f1094d122cac90e16787ac3834d99202d0932c84b121480eac222c407 0 (by decide +kernel) 95
private theorem h159 : ¬Fits 95 0x75ffffffffffffffffffff80 0xdec000000000000000000000 0xa00000000000000000000054 0x8a2000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h156
  · intro e0 bit; exact h157
  · intro e0 e1 bit; exact h158
private theorem h160 : ¬Fits 95 0x77ffffffffffffffffffff80 0xdec000000000000000000000 0xa00000000000000000000014 0x8a2000000000000000000000 := by
  apply split (p:=89) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h159
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h161 : ¬Fits 95 0x77ffffffffffffffffffffc0 0xdec000000000000000000000 0xa00000000000000000000014 0x880000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h150
  · intro e0 bit; exact h155
  · intro e0 e1 bit; exact h160
private theorem h162 : ¬Fits 95 0x76ffffffffffffffffffff00 0xdbf6c0000000000000000000 0xa50000000000000000000014 0x880000000000000000000088 := by
  exact walk_sound 86 _ _ _ _ 0x2e2e38c9b142ce141c556131630c201889613146cd0a52b868b10b8e0e3c708a228345af2654d171a2cdac203051a486841b4e40796383caa52638e1d5a84909 0 (by decide +kernel) 95
private theorem h163 : ¬Fits 95 0x76ffffffffffffffffffff00 0xd9b000000000000000000000 0xa79400000000000000000014 0x880000000000000000000088 := by
  exact walk_sound 86 _ _ _ _ 0xb194670c1f2848e0e1494a913c7c61c267ca8f142d79e266108e26b0789186d32b1a24f9d248098e34504aa1a28588 0 (by decide +kernel) 95
private theorem h164 : ¬Fits 95 0x76ffffffffffffffffffff00 0xd9b000000000000000000000 0xa50000000000000000000014 0x8a200000000000000000008a := by
  exact walk_sound 86 _ _ _ _ 0x148c2e6859b32308962c4d51b1c70e0d1624a1b1e5d7901874c0c32b880b122951a2264b8c1a5cc8d3ea478b1264cae1840e1b1c7970e125ccab3c3c508 0 (by decide +kernel) 95
private theorem h165 : ¬Fits 95 0x76ffffffffffffffffffff40 0xd9b000000000000000000000 0xa50000000000000000000014 0x880000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h162
  · intro e0 bit; exact h163
  · intro e0 e1 bit; exact h164
private theorem h166 : ¬Fits 95 0x77ffffffffffffffffffff40 0xd9b000000000000000000000 0xa50000000000000000000014 0x880000000000000000000000 := by
  apply split (p:=88) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h165
private theorem h167 : ¬Fits 95 0x77ffffffffffffffffffff40 0xd80000000000000000000000 0xa54a00000000000000000014 0x880000000000000000000000 := by
  exact walk_sound 88 _ _ _ _ 0x5a7072f364cc2a20286a2304cc9a202ca971c5569216283173244e9a3c4870a30688a02e34cac407460b1278b933638ca016657901418b9c1c7168b0c49094562860d3860d9826b552e486101820515a3283c518362c6172e48d285e4030d126529e2a5cf8f1668c1d1a60a911630a2c4438d9934286af3ab489d4c2d70a1c30488 0 (by decide +kernel) 95
private theorem h168 : ¬Fits 95 0x77ffffffffffffffffffff40 0xd80000000000000000000000 0xa50000000000000000000014 0x891000000000000000000000 := by
  exact walk_sound 88 _ _ _ _ 0x1e386902b2c44d171a315ad3230c971849213122c82a32416172845292182d215244d194206cc0e26b080c10255ad566088b5450998544048e526481a5e386253cbc889102962b2a6869818b4b8c587468b50508985a487162840c9f243848a3c40a1d1e58f8c344880d1250e95584471c585ce991628406 0 (by decide +kernel) 95
private theorem h169 : ¬Fits 95 0x77ffffffffffffffffffffc0 0xd80000000000000000000000 0xa50000000000000000000014 0x880000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h166
  · intro e0 bit; exact h167
  · intro e0 e1 bit; exact h168
private theorem h170 : ¬Fits 95 0x77fffffffffffffffffffdc0 0xd86c00000000000000000000 0xa00000000000000000000014 0x8c4000000000000000000000 := by
  exact walk_sound 88 _ _ _ _ 0xbce1816b0b911abcf0f306068b10789943e7089d5c4482e1c30521284cbab243ca99205970f142d5981eacf8e368471b563c68b3668d8c3ca480b345c61730357140c2951a20512921a6cb863430d86167088b22b860a38a8b993c3c407 0 (by decide +kernel) 95
private theorem h171 : ¬Fits 95 0x77fffffffffffffffffffdc0 0xd80000000000000000000000 0xa05000000000000000000014 0x8c4000000000000000000000 := by
  exact walk_sound 88 _ _ _ _ 0x58b0b910e7c6153a405ac3844d10425868f14bcd12365cf921c35696287061d5e3c70710a8e903c3d0921c3499e1c74b8b1864e0e28b480b141d7932c60c871874c2b202c91a22a8d183830a295aa8c9016b4e1222b890d1c28406 0 (by decide +kernel) 95
private theorem h172 : ¬Fits 95 0x77fffffffffffffffffffdc0 0xd80000000000000000000000 0xa00000000000000000000014 0x8c4620000000000000000000 := by
  exact walk_sound 88 _ _ _ _ 0x10525d697307d20d3868d974c6c79c34306ad303cc1e242911b1ab958d14305af3e40f90223cd1b1a74b2a164060e 0 (by decide +kernel) 95
private theorem h173 : ¬Fits 95 0x77ffffffffffffffffffffc0 0xd80000000000000000000000 0xa00000000000000000000014 0x8c4000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h170
  · intro e0 bit; exact h171
  · intro e0 e1 bit; exact h172
private theorem h174 : ¬Fits 95 0x77ffffffffffffffffffffe0 0xd80000000000000000000000 0xa00000000000000000000014 0x880000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h161
  · intro e0 bit; exact h169
  · intro e0 e1 bit; exact h173
private theorem h175 : ¬Fits 95 0x7fffffffffffffffffffffe0 0xd80000000000000000000000 0xa00000000000000000000000 0x880000000000000000000000 := by
  apply split (p:=91) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h174
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h176 : ¬Fits 95 0x7ffffffffffffffffffffff0 0xd80000000000000000000000 0xa00000000000000000000000 0x800000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h125
  · intro e0 bit; exact h149
  · intro e0 e1 bit; exact h175
private theorem h177 : ¬Fits 95 0x7bffffffffffffffffffff10 0xc79e30000000000000000000 0xb40000000000000000000000 0x800000000000000000000020 := by
  exact walk_sound 88 _ _ _ _ 0x36415a63c4cc9c12b488e3084898585091f507939912213191a6c994584911c4c8468e3a716152860b8a54b06092c588204c4098f22b0b1e466c70b 0 (by decide +kernel) 95
private theorem h178 : ¬Fits 95 0x7bffffffffffffffffffff10 0xc71800000000000000000000 0xb56800000000000000000000 0x800000000000000000000020 := by
  exact walk_sound 88 _ _ _ _ 0x175c4121a5834aa43c842242c38e8d16212271e90d964e78b8b5280a1e56545094cb8c8e2490a0f10112142668d8e1a70a29262ce0f36586a14c4d0a6302848c 0 (by decide +kernel) 95
private theorem h179 : ¬Fits 95 0x7bffffffffffffffffffff10 0xc71800000000000000000000 0xb40000000000000000000000 0x810000000000000000000020 := by
  exact walk_sound 88 _ _ _ _ 0xbd6922e3c62f284cd2e1c345232a48aad2034a9824757101a284ac3240ea15c3879b3a308a32634d215a7058910a8d8e2a6470c3c38a945038888323cd0e366568e1a2d71e3a347a72444d17144041b244880f2480e2f1c2c626284091d146d78c38b488a16989902cb47113a5889a5a485883e94ead3434484 0 (by decide +kernel) 95
private theorem h180 : ¬Fits 95 0x7bffffffffffffffffffff90 0xc71800000000000000000000 0xb40000000000000000000000 0x800000000000000000000020 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h177
  · intro e0 bit; exact h178
  · intro e0 e1 bit; exact h179
private theorem h181 : ¬Fits 95 0x79fffffffffffffffffffe90 0xc6c600000000000000000000 0xb6d000000000000000000000 0x800000000000000000000060 := by
  exact walk_sound 87 _ _ _ _ 0xb822e36345175a48d0d327488b36587954c3ca0e2448a1e22307962848ca818343a8283cd151c30b2f241c5173c3cda82634da65a30d291a1cc2d2270d1b4cb8ea55e3c589 0 (by decide +kernel) 95
private theorem h182 : ¬Fits 95 0x79fffffffffffffffffffe90 0xc60000000000000000000000 0xb6f6d0000000000000000000 0x800000000000000000000060 := by
  exact walk_sound 87 _ _ _ _ 0x161d245cf8f1c90b971461513161cb1d206d60e1e796233a5c38c3e60e171668da62030e22503932b5ca0c17226cc2e28b511c1c60e2c563898d 0 (by decide +kernel) 95
private theorem h183 : ¬Fits 95 0x79fffffffffffffffffffe90 0xc60000000000000000000000 0xb6d000000000000000000000 0x808000000000000000000060 := by
  exact walk_sound 87 _ _ _ _ 0x142b5ca969e182d51a1e64c8d1c11514266859930a870c1aad416263149e22705983638d2c1a2c60412a89943c70918342cbae183821a3834b241e384a424a09af1a2c52d282d0af1e44d171674d0d086970d1230b1b1c6c7ae509552f4c64a9a22517141e7ce8d2070d191a8570f182c507 0 (by decide +kernel) 95
private theorem h184 : ¬Fits 95 0x79ffffffffffffffffffff90 0xc60000000000000000000000 0xb6d000000000000000000000 0x800000000000000000000060 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h181
  · intro e0 bit; exact h182
  · intro e0 e1 bit; exact h183
private theorem h185 : ¬Fits 95 0x7bffffffffffffffffffff90 0xc60000000000000000000000 0xb6d000000000000000000000 0x800000000000000000000020 := by
  apply split (p:=89) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h184
private theorem h186 : ¬Fits 95 0x79ffffffffffffffffffff00 0xcffcc0000000000000000000 0xb4000000000000000000005a 0x820000000000000000000020 := by
  exact walk_sound 86 _ _ _ _ 0x165a6c89b3240e981a24517323ce961e24d2b1e2062d3a40c181e3579426413921e80eac20205184a54b143428dae1838e1b388490b 0 (by decide +kernel) 95
private theorem h187 : ¬Fits 95 0x79ffffffffffffffffffff00 0xce6000000000000000000000 0xb5680000000000000000005a 0x820000000000000000000020 := by
  exact walk_sound 86 _ _ _ _ 0xc9a167d4911a7969c30746963e3c620284d79e1854f8f349080b1a250902880e8c1a6ce9134b078d10a8b903a6459a5e2c413563d02e283048a 0 (by decide +kernel) 95
private theorem h188 : ¬Fits 95 0x79ffffffffffffffffffff00 0xce6000000000000000000000 0xb4000000000000000000005a 0x830400000000000000000020 := by
  exact walk_sound 86 _ _ _ _ 0x2c5e705a226447ac3844cae32304a9342ce8c1a9ce0f2e7488b4c30bac343ce99504460b12bcb91325848b32784975a4858c14986963430dae1838a0a5474a26202cca81a3131528284ad3e3961c1e70b0c36bc789146cc8e36b070c34a87af1a28588 0 (by decide +kernel) 95
private theorem h189 : ¬Fits 95 0x79ffffffffffffffffffff80 0xce6000000000000000000000 0xb4000000000000000000005a 0x820000000000000000000020 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h186
  · intro e0 bit; exact h187
  · intro e0 e1 bit; exact h188
private theorem h190 : ¬Fits 95 0x79ffffffffffffffffffff80 0xc60000000000000000000000 0xb4000000000000000000005a 0x8a2000000000000000000022 := by
  exact walk_sound 87 _ _ _ _ 0x254274e2b3a44e8f587881d1e3542024b0b12107caa9221ce9b5c2048d266481c5e4459b3a1cbaf243c48e56b8a1018690923ab86081c909923440e17584c70c0eacc11307c587345d2111a20d2f4270bad322d69e205cb0b20ac90f10384ac127071c3238c2f202460d2c7459d5a3862c3cbc789108c89330bc80e2c7481f58406892c68798326482c282038a 0 (by decide +kernel) 95
private theorem h191 : ¬Fits 95 0x79ffffffffffffffffffff90 0xc60000000000000000000000 0xb4000000000000000000005a 0x820000000000000000000020 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h189
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h190
private theorem h192 : ¬Fits 95 0x7bffffffffffffffffffff90 0xc60000000000000000000000 0xb40000000000000000000000 0x820000000000000000000020 := by
  apply split (p:=89) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h191
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h193 : ¬Fits 95 0x7bffffffffffffffffffffd0 0xc60000000000000000000000 0xb40000000000000000000000 0x800000000000000000000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h180
  · intro e0 bit; exact h185
  · intro e0 e1 bit; exact h192
private theorem h194 : ¬Fits 95 0x7fffffffffffffffffffffd0 0xc60000000000000000000000 0xb40000000000000000000000 0x800000000000000000000000 := by
  apply split (p:=90) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h193
private theorem h195 : ¬Fits 95 0x7e7ffffffffffffffffffe50 0xc1c180000000000000000000 0xb5a000000000000000000000 0x800000000000000000000180 := by
  exact walk_sound 87 _ _ _ _ 0x149a1870c8c1aacf0d326d38c163821e342cca918345282e48c1d1c2ce964e5058c3a30b8f2eb872e16345162e44cac282c79c3aacb0a08196981eacc0f568098c4e68c973e5d0ae44bc890506491b2c9c791346469d50387ac586d0a45644509 0 (by decide +kernel) 95
private theorem h196 : ¬Fits 95 0x7e7ffffffffffffffffffe50 0xc18000000000000000000000 0xb5b5a0000000000000000000 0x800000000000000000000180 := by
  exact walk_sound 87 _ _ _ _ 0x17191c50f920858f8f1670e942c905921858dab344d01e3c757191c58e061e444992c3cf8b327d4ad1a309175084c9e2c848a85e2d48b20a139c2894ca642a4e9516bd09a56b0a243e2c90a 0 (by decide +kernel) 95
private theorem h197 : ¬Fits 95 0x7e7fffffffffffffffffff50 0xc18000000000000000000000 0xb5a000000000000000000000 0x800000000000000000000180 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h195
  · intro e0 bit; exact h196
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h198 : ¬Fits 95 0x7f7fffffffffffffffffff50 0xc18000000000000000000000 0xb5a000000000000000000000 0x800000000000000000000100 := by
  apply split (p:=88) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h197
private theorem h199 : ¬Fits 95 0x7fffffffffffffffffffff50 0xc18000000000000000000000 0xb5a000000000000000000000 0x800000000000000000000000 := by
  apply split (p:=87) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h198
private theorem h200 : ¬Fits 95 0x7fffffffffffffffffffbf50 0xc00300000000000000000000 0xb5eb40000000000000000000 0x800000000000000000000000 := by
  exact walk_sound 89 _ _ _ _ 0x2d02c20b5390322842a3630d0b0c84a2b48b05214064c262e60c9728284aa0c1040954b89984690f1f5e4480f 0 (by decide +kernel) 95
private theorem h201 : ¬Fits 95 0x7fffffffffffffffffffbf50 0xc00000000000000000000000 0xb5ebd7ad0000000000000000 0x800000000000000000000000 := by
  exact walk_sound 89 _ _ _ _ 0x9110f12ac69a54314163c4971b229152e58412275cad19558b120d14bd69448ad31e5494e9c 0 (by decide +kernel) 95
private theorem h202 : ¬Fits 95 0x7fffffffffffffffffffbf50 0xc00000000000000000000000 0xb5eb40000000000000000000 0x800200000000000000000000 := by
  exact walk_sound 89 _ _ _ _ 0x2f267d69e34b8d98164cf89566ccaa36a0d041858d23447921d1e58e9e3ea4a122680c9c4c7c9930c50a16084480d 0 (by decide +kernel) 95
private theorem h203 : ¬Fits 95 0x7fffffffffffffffffffff50 0xc00000000000000000000000 0xb5eb40000000000000000000 0x800000000000000000000000 := by
  apply split (p:=14) (by decide)
  · intro bit; exact h200
  · intro e0 bit; exact h201
  · intro e0 e1 bit; exact h202
private theorem h204 : ¬Fits 95 0x7effffffffffffffffffff10 0xc000000000000000000000c0 0xb7f680000000000000000000 0x810000000000000000000000 := by
  exact walk_sound 88 _ _ _ _ 0x1a5e7c81d2280b8e1e906972090a8e3e616901e207963240ba03044e9e2e4cc9f4c989973c6c20b4844b99324c68c2468c8d2a605843e9170b18655153860c102e685911c84f94284480c307c8954c5070d464c81d344569c322d60e1a10509 0 (by decide +kernel) 95
private theorem h205 : ¬Fits 95 0x7effffffffffffffffffff10 0xc000000000000000000000c0 0xb5a000000000000000000000 0x830400000000000000000000 := by
  exact walk_sound 88 _ _ _ _ 0x466d3982e60c0e5a60811305c9081e5949c20656901e2492c3040e97302c8935a48ea41c7572e12346251a6139c1078a9024a08881268c895a34626284069d563442d1eb0409182d5161a70d151ca0d0d266480936a898c16a472b1ea09102a5870c38313951c24d925040495269ce8d162020a 0 (by decide +kernel) 95
private theorem h206 : ¬Fits 95 0x7effffffffffffffffffff50 0xc000000000000000000000c0 0xb5a000000000000000000000 0x810000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h204
  · intro e0 e1 bit; exact h205
private theorem h207 : ¬Fits 95 0x7fffffffffffffffffffff50 0xc00000000000000000000000 0xb5a000000000000000000000 0x810000000000000000000000 := by
  apply split (p:=88) (by decide)
  · intro bit; exact h206
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h208 : ¬Fits 95 0x7fffffffffffffffffffffd0 0xc00000000000000000000000 0xb5a000000000000000000000 0x800000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h199
  · intro e0 bit; exact h203
  · intro e0 e1 bit; exact h207
private theorem h209 : ¬Fits 95 0x7bffffffffffffffffffff80 0xc30000000000000000000030 0xbf4000000000000000000000 0x840000000000000000000000 := by
  exact walk_sound 88 _ _ _ _ 0x5a58d8a1658c0a2ca478b1864c8c34b078a344c62c1c2069e328061c5e3869c5868f204444f8a4260c8d163d41e1e6cd8c2090992367069a524060b12a8c0c565c80d3834d0a3cac98b1cb0a952034b9c205171314395972270d11167ce905a48508503c9a9362cd94524458c327061e563c688465091a2c2060e5c60ba326205973c814101c84c8c288c988287971a1a28487 0 (by decide +kernel) 95
private theorem h210 : ¬Fits 95 0x7bffffffffffffffffffff80 0xc00000000000000000000030 0xbffd00000000000000000000 0x840000000000000000000000 := by
  exact walk_sound 88 _ _ _ _ 0x175a6471e1668f8718687143430d1324344242c44d982434f1b583c7094c5c917426099e323521b3e9cb151e95315205128e2e6c49d1e9488c0e7cf0e269488c107961b3460d923e608081ab0d91384930f1a1ce2e381c99e24394081a3058a 0 (by decide +kernel) 95
private theorem h211 : ¬Fits 95 0x79fffffffffffffffffffd80 0xc06000000000000000000070 0xbf4000000000000000000000 0x861000000000000000000000 := by
  exact walk_sound 86 _ _ _ _ 0x2f328051834308282e4cb19222951c1a70b111c2cd1e1e6949118a4b92325870c306470c30a478a1620c1f106148d1e8151b2c2d5191478d8a1a8c9193638b2e22345ad3830b9a188158f1ab8a0d3830e2d1c74628302952c1e2c407 0 (by decide +kernel) 95
private theorem h212 : ¬Fits 95 0x79fffffffffffffffffffd80 0xc00000000000000000000070 0xbf5fa0000000000000000000 0x861000000000000000000000 := by
  exact walk_sound 86 _ _ _ _ 0x1195224ce8d303d6941c6900e2094a8f4488b0e307058a 0 (by decide +kernel) 95
private theorem h213 : ¬Fits 95 0x79fffffffffffffffffffd80 0xc00000000000000000000070 0xbf4000000000000000000000 0x865308000000000000000000 := by
  exact walk_sound 86 _ _ _ _ 0x38b911034a4e12229ce902c5880c506059a302c72d3040c2c203c38d448081b40286173248c262828688 0 (by decide +kernel) 95
private theorem h214 : ¬Fits 95 0x79ffffffffffffffffffff80 0xc00000000000000000000070 0xbf4000000000000000000000 0x861000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h211
  · intro e0 bit; exact h212
  · intro e0 e1 bit; exact h213
private theorem h215 : ¬Fits 95 0x7bffffffffffffffffffff80 0xc00000000000000000000030 0xbf4000000000000000000000 0x861000000000000000000000 := by
  apply split (p:=89) (by decide)
  · intro bit; exact h214
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h216 : ¬Fits 95 0x7bffffffffffffffffffffc0 0xc00000000000000000000030 0xbf4000000000000000000000 0x840000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h209
  · intro e0 bit; exact h210
  · intro e0 e1 bit; exact h215
private theorem h217 : ¬Fits 95 0x7bfffffffffffffffffffdc0 0xc06000000000000000000030 0xb40000000000000000000000 0x8c4000000000000000000000 := by
  exact walk_sound 88 _ _ _ _ 0xb0f9b34b4e8e587878858b4e0e347069a5e3440b0eb4c1138bd6901cb4b0d409c68f365c62f1a1c40a5e7cf0e2e547175c4450c32606105e4869c20b070a1680914387480b36bc78a5c6861d2e305993028caa24304173438f21582c52a2234386 0 (by decide +kernel) 95
private theorem h218 : ¬Fits 95 0x7bfffffffffffffffffffdc0 0xc00000000000000000000030 0xb45a00000000000000000000 0x8c4000000000000000000000 := by
  exact walk_sound 88 _ _ _ _ 0x203961730446a32248b2a2438524204ce8f267112a2030591384cf18445461042785ac525881d1854eab40609972438c1e2678c8b0c5d08f18a4b0b0e28688 0 (by decide +kernel) 95
private theorem h219 : ¬Fits 95 0x7bfffffffffffffffffffdc0 0xc00000000000000000000030 0xb40000000000000000000000 0x8c4620000000000000000000 := by
  exact walk_sound 88 _ _ _ _ 0xe0f547d19e32bd7953490f8e405080f5e78aa0244462c3838f112880c871658d1518847143628f161e2cc96227578f161c40d 0 (by decide +kernel) 95
private theorem h220 : ¬Fits 95 0x7bffffffffffffffffffffc0 0xc00000000000000000000030 0xb40000000000000000000000 0x8c4000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h217
  · intro e0 bit; exact h218
  · intro e0 e1 bit; exact h219
private theorem h221 : ¬Fits 95 0x7bffffffffffffffffffffd0 0xc00000000000000000000030 0xb40000000000000000000000 0x840000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h216
  · intro e0 e1 bit; exact h220
private theorem h222 : ¬Fits 95 0x7fffffffffffffffffffffd0 0xc00000000000000000000000 0xb40000000000000000000000 0x840000000000000000000000 := by
  apply split (p:=90) (by decide)
  · intro bit; exact h221
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h223 : ¬Fits 95 0x7ffffffffffffffffffffff0 0xc00000000000000000000000 0xb40000000000000000000000 0x800000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h194
  · intro e0 bit; exact h208
  · intro e0 e1 bit; exact h222
private theorem h224 : ¬Fits 95 0x7fffffffffffffffffffff80 0xcf7980000000000000000000 0xa00000000000000000000000 0x900000000000000000000000 := by
  exact walk_sound 89 _ _ _ _ 0x171d2064c8e1a60b8f3ebc88e1078814363cb9822553941620a1a1e70b0d54892a01828390587069e38492951a30bae3e410af20383ab303cd1b201cd26584450f34912921868faf282c4142a5092138b0711325c3923a28f2f1e34f1d5e80809 0 (by decide +kernel) 95
private theorem h225 : ¬Fits 95 0x7dffffffffffffffffffff00 0xcffcc0000000000000000000 0xa28000000000000000000000 0x900000000000000000000048 := by
  exact walk_sound 87 _ _ _ _ 0x425c727264449d367460a3e74a2f2428dac202c6a93648b161824b9b12b470b3e40b113c24e133e4850c2ab4d9d5868688 0 (by decide +kernel) 95
private theorem h226 : ¬Fits 95 0x7dffffffffffffffffffff00 0xce6000000000000000000000 0xa3c500000000000000000000 0x900000000000000000000048 := by
  exact walk_sound 87 _ _ _ _ 0x525c99b504471c3ea06903ea56ad3640922324491528316922855293182052f3840e1e26b878a16707af2838c2c1e28609 0 (by decide +kernel) 95
private theorem h227 : ¬Fits 95 0x7dffffffffffffffffffff00 0xce6000000000000000000000 0xa28000000000000000000000 0x912000000000000000000048 := by
  exact walk_sound 87 _ _ _ _ 0x15983234e94567491b324c4a65a6c69b2a4048b526489e2c38698302cb2f203448a566c7a12e248193224dad1e305973a2cd291c34c9a1a7d68d128102a3030508 0 (by decide +kernel) 95
private theorem h228 : ¬Fits 95 0x7dffffffffffffffffffff80 0xce6000000000000000000000 0xa28000000000000000000000 0x900000000000000000000048 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h225
  · intro e0 bit; exact h226
  · intro e0 e1 bit; exact h227
private theorem h229 : ¬Fits 95 0x7fffffffffffffffffffff80 0xce6000000000000000000000 0xa28000000000000000000000 0x900000000000000000000000 := by
  apply split (p:=89) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h228
private theorem h230 : ¬Fits 95 0x7fffffffffffffffffffff80 0xce6000000000000000000000 0xa00000000000000000000000 0x924000000000000000000000 := by
  exact walk_sound 89 _ _ _ _ 0x13922e64da12c449132830519586c81e248c98c162579d2078c0c1e60c0c289480e1620caa3438b9c1c7168e102cd1d16756901a29193245158e2270d12383cd9b103d78c14791234040487 0 (by decide +kernel) 95
private theorem h231 : ¬Fits 95 0x7fffffffffffffffffffffc0 0xce6000000000000000000000 0xa00000000000000000000000 0x900000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h224
  · intro e0 bit; exact h229
  · intro e0 e1 bit; exact h230
private theorem h232 : ¬Fits 95 0x7bffffffffffffffffffff40 0xcd9800000000000000000000 0xa50000000000000000000000 0x900000000000000000000024 := by
  exact walk_sound 88 _ _ _ _ 0x15aa5e6080b2cb0c13146cc1a1c796121a316152470d8c1c74c0d2ab078c1454d8d2caca0c3a7959a161848d5eb0e144c6cc0e0c2c6924860d975c7068b20b4f0e306080b1260d093634c891c60c8e329468f1430819226ce0c1279791168071528ac7112e6462e562c7090c3ca2a3a40e963c506113840e141c5d6125e4c688 0 (by decide +kernel) 95
private theorem h233 : ¬Fits 95 0x7bffffffffffffffffffff40 0xcc0000000000000000000000 0xa54a00000000000000000000 0x900000000000000000000024 := by
  exact walk_sound 88 _ _ _ _ 0x5070715304042a28388ab24406993444e971a28b191a8158d1e1879e20a088a34b4c1f18205902868797225c60d3a6558f0c5568e1a28c11286862c2eb0c16467c81d34286a92444f1d1a70e904450786102cd8d5c6cf0c1c8c9113e30b1620617910c2052730488942c20e2c2228b98247178e1818589 0 (by decide +kernel) 95
private theorem h234 : ¬Fits 95 0x7bffffffffffffffffffff40 0xcc0000000000000000000000 0xa50000000000000000000000 0x912000000000000000000024 := by
  exact walk_sound 88 _ _ _ _ 0x1618284951828595982274c8a18b0c0c2c8ca0e10a8e0d346460e5068697323888816b899e1ea0c122c9498d14b4d9232ac80c365488a5a3c5885a54b101cb4a13386c78c56589123e5889e1abc80816256992c386ac3238aaf262462d3444f8b34757101821110286cd0d1c6900f30ac90e106cf0f569cc0d3a2ca0956688192894709187160f38553991634506 0 (by decide +kernel) 95
private theorem h235 : ¬Fits 95 0x7bffffffffffffffffffffc0 0xcc0000000000000000000000 0xa50000000000000000000000 0x900000000000000000000024 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h232
  · intro e0 bit; exact h233
  · intro e0 e1 bit; exact h234
private theorem h236 : ¬Fits 95 0x7fffffffffffffffffffffc0 0xcc0000000000000000000000 0xa50000000000000000000000 0x900000000000000000000000 := by
  apply split (p:=90) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h235
private theorem h237 : ¬Fits 95 0x7bfffffffffffffffffffec0 0xcccc00000000000000000000 0xa00000000000000000000028 0x948000000000000000000000 := by
  exact walk_sound 88 _ _ _ _ 0x16a724445af263cf1c1634a181e6950e2028f2d32449102e512101a28b991e6cd2f1838487467881d34247954044d2024405a83240c1c1e3579a286558e201cb161e8171016648a9202cc1a547c6071260d15183c80c5e4d62d5c50506 0 (by decide +kernel) 95
private theorem h238 : ¬Fits 95 0x7bfffffffffffffffffffec0 0xcc0000000000000000000000 0xa0a000000000000000000028 0x948000000000000000000000 := by
  exact walk_sound 88 _ _ _ _ 0xacc1d36acc0f2e7c90d0cacb92425c60e1a58d0c32ac80b0c2569a2684e89349c8861a6cb8f36b488e3830b8d30ac7090c2c510546471c229c80b1850d0e385070634ac88b12b8d8c2e9880e1c6d612302c9a92c44e131a48d8e12307a83a3cb191a68d090c2cd13564859242557091c30507 0 (by decide +kernel) 95
private theorem h239 : ¬Fits 95 0x7bfffffffffffffffffffec0 0xcc0000000000000000000000 0xa00000000000000000000028 0x949480000000000000000000 := by
  exact walk_sound 88 _ _ _ _ 0x1d189d52e4e3ca0d50388993650b2c584c70d565099f363c38c4a6099c58388894460819324c89936647175e38aab1e2848c0c3d72f3c38c201a5c88f1829193246958f1874c2c203848b 0 (by decide +kernel) 95
private theorem h240 : ¬Fits 95 0x7bffffffffffffffffffffc0 0xcc0000000000000000000000 0xa00000000000000000000028 0x948000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h237
  · intro e0 bit; exact h238
  · intro e0 e1 bit; exact h239
private theorem h241 : ¬Fits 95 0x7fffffffffffffffffffffc0 0xcc0000000000000000000000 0xa00000000000000000000000 0x948000000000000000000000 := by
  apply split (p:=90) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h240
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h242 : ¬Fits 95 0x7fffffffffffffffffffffe0 0xcc0000000000000000000000 0xa00000000000000000000000 0x900000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h231
  · intro e0 bit; exact h236
  · intro e0 e1 bit; exact h241
private theorem h243 : ¬Fits 95 0x7dffffffffffffffffffff20 0xc38600000000000000000000 0xaa0000000000000000000000 0x900000000000000000000048 := by
  exact walk_sound 88 _ _ _ _ 0x2e30353951e54b111230c201864b8c1280e9458447851498c0d286488e2e6079b5c4869d3428f2d1c30e953ab0b85122d69b1c7869536385282438d9c1e84a935c4048b465881d1e78e11404880a34706af2440b971abc70b1214f9526b8c8b3a5089a563828c38605112eb858e1294a92326c48b3e6859c5e4060a3e6449e523c52358457aa5840688 0 (by decide +kernel) 95
private theorem h244 : ¬Fits 95 0x7dffffffffffffffffffff20 0xc30000000000000000000000 0xab5400000000000000000000 0x900000000000000000000048 := by
  exact walk_sound 88 _ _ _ _ 0x4c646ac2e545ab2a60e2e1a3c62a2648f89326510f1834f15264948f186549e341458a506c81a286848c5468d092ea480d1450c9858b08942c98b913e7c48b3c5492e20307232a3cb1d1e2ca9e2071491143149c30746991c70a8a1850e0e2e6862f1a2c488 0 (by decide +kernel) 95
private theorem h245 : ¬Fits 95 0x7dffffffffffffffffffff20 0xc30000000000000000000000 0xaa0000000000000000000000 0x912000000000000000000048 := by
  exact walk_sound 88 _ _ _ _ 0x2d546469c163cc981c4971b3e2c61b58587293234d201a30c1d1a591931c2c4a93438b95243551520654911c24499304881a563c70b566c69832406173830c27282c5283050c2a2230d2e1cbc68b122172634485242a50bab1c3c62c3248c9d1630f0a5a40689349c82b14b4b0e169cc1f1c3131b2268b0e165cd8c38bc78b129cd1136a0a10365938d1c74e89269c90e306561e1e28405 0 (by decide +kernel) 95
private theorem h246 : ¬Fits 95 0x7dffffffffffffffffffffa0 0xc30000000000000000000000 0xaa0000000000000000000000 0x900000000000000000000048 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h243
  · intro e0 bit; exact h244
  · intro e0 e1 bit; exact h245
private theorem h247 : ¬Fits 95 0x7fffffffffffffffffffffa0 0xc30000000000000000000000 0xaa0000000000000000000000 0x900000000000000000000000 := by
  apply split (p:=89) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h246
private theorem h248 : ¬Fits 95 0x7fffffffffffffffffffff20 0xc18000000000000000000000 0xaaa800000000000000000000 0x900000000000000000000000 := by
  exact walk_sound 89 _ _ _ _ 0x52509175a385953cb478c267169b3498a92382979d1c80b09163561f206ce9b3a286943644b181c24d21563850c10a52141e30c991e34d8f287469b544070a54709211e8488d16749a1222cba222b55881430485 0 (by decide +kernel) 95
private theorem h249 : ¬Fits 95 0x7fffffffffffffffffffff20 0xc00000000000000000000000 0xabfd50000000000000000000 0x900000000000000000000000 := by
  exact walk_sound 89 _ _ _ _ 0x80e922c64590348d38d146d40f16393172e688a55ab17172c60fa7588cb961a7c812344c4aa364cfaf2024d9b0a6978e202050c 0 (by decide +kernel) 95
private theorem h250 : ¬Fits 95 0x7fffffffffffffffffffff20 0xc00000000000000000000000 0xaaa800000000000000000000 0x912000000000000000000000 := by
  exact walk_sound 89 _ _ _ _ 0x1f5690d111494c8d226878c40649153c38d18464878c167cc123838e153a4c80c38453951c7509238793941868c881ab4e0d347c5880a3c509 0 (by decide +kernel) 95
private theorem h251 : ¬Fits 95 0x7fffffffffffffffffffffa0 0xc00000000000000000000000 0xaaa800000000000000000000 0x900000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h248
  · intro e0 bit; exact h249
  · intro e0 e1 bit; exact h250
private theorem h252 : ¬Fits 95 0x7dffffffffffffffffffff80 0xc00000000000000000000060 0xaf5000000000000000000000 0x924000000000000000000000 := by
  exact walk_sound 88 _ _ _ _ 0x8ce8e2679417262d39d2254a111824f1128787913a396901a28cab3a40c191a28c9f1a653911c2cb1926a912442815971e68c8f1644488 0 (by decide +kernel) 95
private theorem h253 : ¬Fits 95 0x7dffffffffffffffffffff80 0xc00000000000000000000060 0xaa0000000000000000000000 0x96d200000000000000000000 := by
  exact walk_sound 88 _ _ _ _ 0x2579f5a60a9a1eb4f90343ce9524314ab2a485992c4c62b2e48e1b222cb201659612141c48d18b910f242cb9d2034a9e20654911c24cae4040d092e44619326c6182eb070d141d597348099b1a84e8a16aca0d343882b3838e8f387079b444470c12ace8d2c6c68a2a64717503480b2e7461a5a3c52938bc6162eb518a1624388 0 (by decide +kernel) 95
private theorem h254 : ¬Fits 95 0x7dffffffffffffffffffffa0 0xc00000000000000000000060 0xaa0000000000000000000000 0x924000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h252
  · intro e0 e1 bit; exact h253
private theorem h255 : ¬Fits 95 0x7fffffffffffffffffffffa0 0xc00000000000000000000000 0xaa0000000000000000000000 0x924000000000000000000000 := by
  apply split (p:=89) (by decide)
  · intro bit; exact h254
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h256 : ¬Fits 95 0x7fffffffffffffffffffffe0 0xc00000000000000000000000 0xaa0000000000000000000000 0x900000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h247
  · intro e0 bit; exact h251
  · intro e0 e1 bit; exact h255
private theorem h257 : ¬Fits 95 0x7effffffffffffffffffff00 0xc79e30000000000000000000 0xa000000000000000000000a0 0x990000000000000000000000 := by
  exact walk_sound 87 _ _ _ _ 0x233844d2e1c40c9818796101a255a11c84e8e1e4cc8c268490f1454d8a2ea87902eb470f2eac68a1220d972838c0f544889e10b0b0b 0 (by decide +kernel) 95
private theorem h258 : ¬Fits 95 0x7effffffffffffffffffff00 0xc78c00000000000000000000 0xa280000000000000000000a2 0x990000000000000000000000 := by
  exact walk_sound 87 _ _ _ _ 0x16aa36595231658e8d14b4d8f34ac90a18a8a92385c90c326c51b544058d12b8b923a6c60a3e595121e2d7ac3848f2d2430e96226951114754af1e74fac3430688 0 (by decide +kernel) 95
private theorem h259 : ¬Fits 95 0x7effffffffffffffffffff00 0xc78c00000000000000000000 0xa000000000000000000000a0 0x9b6400000000000000000000 := by
  exact walk_sound 87 _ _ _ _ 0x2d325c61d3c3ca1c1028c9d146549018351122a5150f1c6c71a2a3121d24749af102868b 0 (by decide +kernel) 95
private theorem h260 : ¬Fits 95 0x7effffffffffffffffffff40 0xc78c00000000000000000000 0xa000000000000000000000a0 0x990000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h257
  · intro e0 bit; exact h258
  · intro e0 e1 bit; exact h259
private theorem h261 : ¬Fits 95 0x7effffffffffffffffffff40 0xc18000000000000000000000 0xa000000000000000000000a0 0x9dc800000000000000000000 := by
  exact walk_sound 88 _ _ _ _ 0x427ce1e56b88103e38b972064c8e142521a28854921a3d71a18b8c121c74716343cd9e5e3848b0c94f0e5e58a903a70e89305d790163561b266cf2f1e2ce0e3a586aa3648b252428ca4207958a1824308 0 (by decide +kernel) 95
private theorem h262 : ¬Fits 95 0x7effffffffffffffffffff60 0xc18000000000000000000000 0xa000000000000000000000a0 0x990000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h260
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h261
private theorem h263 : ¬Fits 95 0x7fffffffffffffffffffff60 0xc18000000000000000000000 0xa00000000000000000000000 0x990000000000000000000000 := by
  apply split (p:=88) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h262
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h264 : ¬Fits 95 0x7effffffffffffffffffff20 0xc000000000000000000000c0 0xa3c500000000000000000000 0x990000000000000000000000 := by
  exact walk_sound 88 _ _ _ _ 0x755991854a101e74d15306148c1e38b202861312204d51a22bd22c2a40a292264512346848b366c4993624299544050c1c6862e286959638acd8b346088c1ca8f0f387060e327479d464470b1251522367458d3c3c99b186978e162559c2061610186cc093ca878c1628288 0 (by decide +kernel) 95
private theorem h265 : ¬Fits 95 0x7effffffffffffffffffff20 0xc000000000000000000000c0 0xa14000000000000000000000 0x9b6400000000000000000000 := by
  exact walk_sound 88 _ _ _ _ 0x48a10a032609283c3c99928288a33644f141c3d71c1e5509420284a73c40a9f2238d1d165d2911c295991c553121e5c71c282cd26346d79e1828488 0 (by decide +kernel) 95
private theorem h266 : ¬Fits 95 0x7effffffffffffffffffff60 0xc000000000000000000000c0 0xa14000000000000000000000 0x990000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h264
  · intro e0 e1 bit; exact h265
private theorem h267 : ¬Fits 95 0x7fffffffffffffffffffff60 0xc00000000000000000000000 0xa14000000000000000000000 0x990000000000000000000000 := by
  apply split (p:=88) (by decide)
  · intro bit; exact h266
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h268 : ¬Fits 95 0x7fffffffffffffffffffff60 0xc00000000000000000000000 0xa00000000000000000000000 0x993200000000000000000000 := by
  exact walk_sound 90 _ _ _ _ 0x172e84a9e202cd224674fa93058a8e10894251c7cd2146549a73ea8aa54c4c9144660a97326471730346293e58b952c3c70c1684b953eaca943e751131874d9040acd8e3e8170e1a185894248e9d388491426688894080a153e4ca1d38bc889168ce933640da45e485a82e4491d2e40d9622b89920cb168c162440a 0 (by decide +kernel) 95
private theorem h269 : ¬Fits 95 0x7fffffffffffffffffffffe0 0xc00000000000000000000000 0xa00000000000000000000000 0x990000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h263
  · intro e0 bit; exact h267
  · intro e0 e1 bit; exact h268
private theorem h270 : ¬Fits 95 0x7ffffffffffffffffffffff0 0xc00000000000000000000000 0xa00000000000000000000000 0x900000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h242
  · intro e0 bit; exact h256
  · intro e0 e1 bit; exact h269
private theorem h271 : ¬Fits 95 0x7ffffffffffffffffffffff8 0xc00000000000000000000000 0xa00000000000000000000000 0x800000000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h176
  · intro e0 bit; exact h223
  · intro e0 e1 bit; exact h270
private theorem h272 : ¬Fits 95 0x7ffffffffffffffffffffffc 0xc00000000000000000000000 0x800000000000000000000000 0x800000000000000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h106
  · intro e0 bit; exact h271
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h273 : ¬Fits 95 0x7ffffffffffffffffffffffe 0x800000000000000000000000 0x800000000000000000000000 0x800000000000000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h272
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬TargetSums.Avoidable 95 3 := initial h273
end KG95At95

namespace KB95
theorem forced_95 : ¬TargetSums.Avoidable 95 3 := KG95At95.result
end KB95


theorem TargetSums.composite_95 : TargetSums.composite_95.Statement := KB95.forced_95
