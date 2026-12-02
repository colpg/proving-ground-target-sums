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

namespace KardashevGuided101
open KardashevSum
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 101 0x1fffffffffffffffffffffefb0 0x3fffffe0000000000000000000 0x20000000000000000000000000 0x20000000000000000000000000 := by
  exact walk_sound 96 _ _ _ _ 0x494244aa912350851115a5480f0e8442f647d1ae5c856b24049394524cb2036b11256439294449541d3e6d787226492f5854f923ec4f2d38947af22bc8a45234c8534a90091634f2146b95082a80b170a58d19627d40d4e505134a8178e34983a71c5112c4a4559c605cf18 0 (by decide +kernel) 101
private theorem h1 : ¬Fits 101 0x1ffdffffffffffffffffffe3b0 0x3ffffffff00000000000000000 0x20020000000000000000000000 0x20000000000000000000001000 := by
  exact walk_sound 93 _ _ _ _ 0x142c8c3b25ab0a1e20813b2246489f3a452a340c5594126c39d4ac4d17267578e463d2a442489a312391b1287491e544c91e0ac5795 0 (by decide +kernel) 101
private theorem h2 : ¬Fits 101 0x1ffdffffffffffffffffffe3b0 0x3fffffc0000000000000000000 0x200a0080000000000000000000 0x20000000000000000000001000 := by
  exact walk_sound 93 _ _ _ _ 0x19403d00f441c81a465cd9d64a148d328d11138987300e5d69b28a8896 0 (by decide +kernel) 101
private theorem h3 : ¬Fits 101 0x1ffdffffffffffffffffffe3b0 0x3fffffc0000000000000000000 0x20020000000000000000000000 0x20080000000000000000001004 := by
  exact walk_sound 93 _ _ _ _ 0x193a607982a4d81a22b100d32b49101054fa928819131284a192c682133474e10364ce1346708173869694106cf974e84907 0 (by decide +kernel) 101
private theorem h4 : ¬Fits 101 0x1ffdffffffffffffffffffe7b0 0x3fffffc0000000000000000000 0x20020000000000000000000000 0x20000000000000000000001000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h1
  · intro e0 bit; exact h2
  · intro e0 e1 bit; exact h3
private theorem h5 : ¬Fits 101 0x1ffdffffffffffffffffffe7b0 0x3ffe0000000000000000000000 0x20060040000000000000000000 0x20000000000000000000001000 := by
  exact walk_sound 94 _ _ _ _ 0x19181ead0161c856152ab088f1ab112e425850a1a54eaa524149e50c872b588d0a23260c8f3c7d3a11ab56a15694faf1010f08624c517 0 (by decide +kernel) 101
private theorem h6 : ¬Fits 101 0x1ffdffffffffffffffffffe7b0 0x3ffe0000000000000000000000 0x20020000000000000000000000 0x20040000000000000000001002 := by
  exact walk_sound 94 _ _ _ _ 0xb0c193660b1e2644f053690f080e4969b22b0c171ead0973c9878e1ab0a12304c2323c4c3a546c039b5840a894e4ce145480a9f3678ca1465d02144886ad42c8b9664108953224d2d1e382a526550a21c591131e1549e4499913081d39628618922a8091d22799141270e9b3884e913464f043e50a235e4c39b3e80b26424840a 0 (by decide +kernel) 101
private theorem h7 : ¬Fits 101 0x1ffdffffffffffffffffffefb0 0x3ffe0000000000000000000000 0x20020000000000000000000000 0x20000000000000000000001000 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h4
  · intro e0 bit; exact h5
  · intro e0 e1 bit; exact h6
private theorem h8 : ¬Fits 101 0x1fffffffffffffffffffffefb0 0x3ffe0000000000000000000000 0x20020000000000000000000000 0x20000000000000000000000000 := by
  apply split (p:=89) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h7
private theorem h9 : ¬Fits 101 0x1fffffffffffffffffffffffb0 0x3ffe0000000000000000000000 0x20000000000000000000000000 0x20000000000000000000000000 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h8
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h10 : ¬Fits 101 0x1f7ffffffffffffffffffffd80 0x3fffffe0000000000000000000 0x20800000000000000000000000 0x20000000000000000000000040 := by
  exact walk_sound 93 _ _ _ _ 0x20305d598225071a3e352943c649a230343a038405191a751a960bc3915460596405ce8b4068e9446c0bb2165d18f165cf30223081534b871332bc50d2e748a9364cb9e2ca488a207cea52e60b9128ad79a1a64faa4ca1012 0 (by decide +kernel) 101
private theorem h11 : ¬Fits 101 0x1f7ffffffffffffffffffffd80 0x3fffc000000000000000000000 0x20904000000000000000000000 0x20000000000000000000000040 := by
  exact walk_sound 93 _ _ _ _ 0x68bac1a3888b1a4d8a656b188a5278da450c9890648d20a4e78a9d3aa080d206d69c64584173a5102c1a34f22567070f 0 (by decide +kernel) 101
private theorem h12 : ¬Fits 101 0x1f6ffffffffffffffffffffc80 0x3fffffc0000000000000000000 0x20800000000000000000000208 0x20100000000000000000000040 := by
  exact walk_sound 91 _ _ _ _ 0x3844b9e16b0f14485c70a2c74c8a468cb100e947953a38e1e26c4a0e0e6502e624c50e2c8c51e4c90d1c4c8d0b130c4d8d 0 (by decide +kernel) 101
private theorem h13 : ¬Fits 101 0x1f6ffffffffffffffffffffc80 0x3fffc000000000000000000000 0x20a0800000000000000000020a 0x20100000000000000000000040 := by
  exact walk_sound 91 _ _ _ _ 0x132c28d2d2a3cead1ebcd93307c51e584c58d386869e382c3a26048caf241c5173a2cd312830f9b587878e 0 (by decide +kernel) 101
private theorem h14 : ¬Fits 101 0x1f6ffffffffffffffffffffc80 0x3fffc000000000000000000000 0x20800000000000000000000208 0x20301000000000000000000040 := by
  exact walk_sound 91 _ _ _ _ 0x1b58c96ae3c40f11388c7215c4858f525c8a15c38797186071a6030531166500a32b070f3a9990c32a488a163571b2c7cf1c1c34b1928a8fa64244587 0 (by decide +kernel) 101
private theorem h15 : ¬Fits 101 0x1f6ffffffffffffffffffffd80 0x3fffc000000000000000000000 0x20800000000000000000000208 0x20100000000000000000000040 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h12
  · intro e0 bit; exact h13
  · intro e0 e1 bit; exact h14
private theorem h16 : ¬Fits 101 0x1f7ffffffffffffffffffffd80 0x3fffc000000000000000000000 0x20800000000000000000000000 0x20100000000000000000000040 := by
  apply split (p:=92) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h15
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h17 : ¬Fits 101 0x1f7fffffffffffffffffffff80 0x3fffc000000000000000000000 0x20800000000000000000000000 0x20000000000000000000000040 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h10
  · intro e0 bit; exact h11
  · intro e0 e1 bit; exact h16
private theorem h18 : ¬Fits 101 0x1d77fffffffffffffffffffb80 0x3fffff00000000000000000000 0x22880000000000000000000000 0x20000000000000000000000450 := by
  exact walk_sound 91 _ _ _ _ 0x2d2454f8e34708185c407093a8079c3cc460e1070f8e32b0c0d5e5479b5e3081e36a51110e649ac3c5522258547952e70c1f3c209a338a88121a4cf1c346d28f4cbcb0b 0 (by decide +kernel) 101
private theorem h19 : ¬Fits 101 0x1d77fffffffffffffffffffb80 0x3ffc0000000000000000000000 0x2288a200000000000000000000 0x20000000000000000000000450 := by
  exact walk_sound 91 _ _ _ _ 0x2a2a48b151e3961c1a7549522216a21c5cd8d1080b8e1ec041062504af2a410a212489942c6d7921065794123839e323509a1824c1c18714131220d301e6d49312694135c2440742507a64460e8f3264a0e3a256b15e4d0163a58f0e3270c0e585080b 0 (by decide +kernel) 101
private theorem h20 : ¬Fits 101 0x1d77ffffffffffffffffffff80 0x3ffc0000000000000000000000 0x22880000000000000000000000 0x20000000000000000000000450 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h18
  · intro e0 bit; exact h19
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h21 : ¬Fits 101 0x1f77ffffffffffffffffffff80 0x3ffc0000000000000000000000 0x22880000000000000000000000 0x20000000000000000000000440 := by
  apply split (p:=97) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h20
private theorem h22 : ¬Fits 101 0x1f7fffffffffffffffffffff80 0x3ffc0000000000000000000000 0x22880000000000000000000000 0x20000000000000000000000040 := by
  apply split (p:=91) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h21
private theorem h23 : ¬Fits 101 0x1d7fffffffffffffffffffff00 0x3ffff800000000000000000000 0x20800000000000000000000010 0x22000000000000000000000044 := by
  exact walk_sound 92 _ _ _ _ 0x2564b4ba2205d12538490ae625c91a46b471a205042360bce132c80719427cd9014253b242c882f2e850123ac97af388cc312c4051f64bcb983454e981a8080a2e58d2b24384193a68ab12c64d1b3c5cb1a28256ac5abcc0c 0 (by decide +kernel) 101
private theorem h24 : ¬Fits 101 0x1d7fffffffffffffffffffff00 0x3ffc0000000000000000000000 0x20c10000000000000000000010 0x22000000000000000000000044 := by
  exact walk_sound 92 _ _ _ _ 0xc17ac2e3c632363ce9f20385ab2a5179f1e6d1132ea098f162941b26c0e911e50c0e36a8b0c1470b9038bc88c3cb07af1828588545c91d324061b4238f2d22345302e50cae1a30e1c1cb878a1064f0a36b878d62651962eacb8d42308252e58d9b2220f9b624860b4e5ca222470b0f208118830ac90b2e6c82c6250689 0 (by decide +kernel) 101
private theorem h25 : ¬Fits 101 0x1d7fffffffffffffffffffff00 0x3ffc0000000000000000000000 0x20800000000000000000000010 0x22440000000000000000000044 := by
  exact walk_sound 92 _ _ _ _ 0x170e3260ba82e5089e14bcb912cc0a8a1064f0c387c60a203d82c3c446aa3248c9e263442a2e44e9c1c20d9d1c6d79110305223250f181434b9f2e80b1018256a02c64e9012690093e90a8f10a8b9638847083e7069b5a44409327469d5a3841f38ac8091864c95347c41a5a3c4a7645050b 0 (by decide +kernel) 101
private theorem h26 : ¬Fits 101 0x1d7fffffffffffffffffffff80 0x3ffc0000000000000000000000 0x20800000000000000000000010 0x22000000000000000000000044 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h23
  · intro e0 bit; exact h24
  · intro e0 e1 bit; exact h25
private theorem h27 : ¬Fits 101 0x1f7fffffffffffffffffffff80 0x3ffc0000000000000000000000 0x20800000000000000000000000 0x22000000000000000000000044 := by
  apply split (p:=97) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h26
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h28 : ¬Fits 101 0x1f7fffffffffffffffffffff90 0x3ffc0000000000000000000000 0x20800000000000000000000000 0x20000000000000000000000040 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h17
  · intro e0 bit; exact h22
  · intro e0 e1 bit; exact h27
private theorem h29 : ¬Fits 101 0x1e7bfffffffffffffffffff780 0x3fffff00000000000000000000 0x21840000000000000000000000 0x20000000000000000000000860 := by
  exact walk_sound 91 _ _ _ _ 0x2a265591e18bce925e5070d5c7081b623c4aa3ec468c0eb8c942e6881760486072c6c91e524c7093a7061b2e443b03a758131c70f1a444842036218ac3c54da520b4a8f3a5ce922c716a24abc7093c34d19389cb225ac8a0a 0 (by decide +kernel) 101
private theorem h30 : ¬Fits 101 0x1e7bfffffffffffffffffff780 0x3f87f000000000000000000000 0x239c4000000000000000000000 0x20000000000000000000000860 := by
  exact walk_sound 91 _ _ _ _ 0xc0f904654c1e3c346073ab90911464f0d3c70f0a1220e1c127568e147588d1a74c2e122839d2478b9132a4a123a6102e122840f 0 (by decide +kernel) 101
private theorem h31 : ¬Fits 101 0x1e7bfffffffffffffffffff780 0x3f87f000000000000000000000 0x21840000000000000000000000 0x220000000000000000000008e6 := by
  exact walk_sound 91 _ _ _ _ 0xc0d0f3870d912068e90365888a3a6451d464870812a86183c4108f465080a366d78a1c6551118211143084b9014490124c507092264c1f5e68687 0 (by decide +kernel) 101
private theorem h32 : ¬Fits 101 0x1e7bfffffffffffffffffff790 0x3f87f000000000000000000000 0x21840000000000000000000000 0x20000000000000000000000860 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h29
  · intro e0 bit; exact h30
  · intro e0 e1 bit; exact h31
private theorem h33 : ¬Fits 101 0x1e7ffffffffffffffffffff790 0x3f87f000000000000000000000 0x21840000000000000000000000 0x20000000000000000000000060 := by
  apply split (p:=90) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h32
private theorem h34 : ¬Fits 101 0x1e7ffffffffffffffffffff790 0x3f800000000000000000000000 0x21843080000000000000000000 0x20000000000000000000000060 := by
  exact walk_sound 93 _ _ _ _ 0xb8d0a303889c382861e3a7451d603c70d32588aa3454a9246907293ca872f4a5d01b36b4f134c44e125044b10 0 (by decide +kernel) 101
private theorem h35 : ¬Fits 101 0x1e7ffffffffffffffffffff790 0x3f800000000000000000000000 0x21840000000000000000000000 0x20040000000000000000000060 := by
  exact walk_sound 93 _ _ _ _ 0x608121e30c0d133e385195a8491e38a870d1825718247cd8e1a6500d385068c1270d913cc088c14218181c60c8c1e48b8e44b478d1480a18325880a2ea890f1020c9b1e6d7912068f0c46b890d3eb8da21028487 0 (by decide +kernel) 101
private theorem h36 : ¬Fits 101 0x1e7fffffffffffffffffffff90 0x3f800000000000000000000000 0x21840000000000000000000000 0x20000000000000000000000060 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h33
  · intro e0 bit; exact h34
  · intro e0 e1 bit; exact h35
private theorem h37 : ¬Fits 101 0x1f7fffffffffffffffffffff90 0x3f800000000000000000000000 0x21840000000000000000000000 0x20000000000000000000000040 := by
  apply split (p:=96) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h36
private theorem h38 : ¬Fits 101 0x1e7ffffffffffffffffffffb80 0x3ffffe00000000000000000000 0x20800000000000000000000020 0x21000000000000000000000042 := by
  exact walk_sound 92 _ _ _ _ 0x98f135880fa00e30f9a1274a900e816131034d2b343cb1d2450b1d208d7141e24aa93650c2e2ebce0e 0 (by decide +kernel) 101
private theorem h39 : ¬Fits 101 0x1e7ffffffffffffffffffffb80 0x3ff80000000000000000000000 0x20882000000000000000000020 0x21000000000000000000000042 := by
  exact walk_sound 92 _ _ _ _ 0x16b2363c69c3a3c72a3a4ce0d44b090f10a8c9632bc80f1e50e0d3ea488c44bc62d1c2ce18286539218384155058e8d64307201cc591016203a92450f9c0e2d22b2638f0e604d7ad34685903c40b8e3e30e95485070b1ea0e13327438d1a5d816185d0115474ca03c40589 0 (by decide +kernel) 101
private theorem h40 : ¬Fits 101 0x1e7ffffffffffffffffffffb80 0x3ff80000000000000000000000 0x20800000000000000000000020 0x21084000000000000000000042 := by
  exact walk_sound 92 _ _ _ _ 0x1693343cc212ea4b932c786313245132242c42a2a4159f167cd2d202c4074450c20361c5b240596121a2072d5a5488c346c80e5a5c99f1880b2c283868856c0e103264596564c60e326859d5838697223568e18203aa2c48f251c2ce171c30c9d10716131c1cb152881910165d5906234ca024445a6341c789 0 (by decide +kernel) 101
private theorem h41 : ¬Fits 101 0x1e7fffffffffffffffffffff80 0x3ff80000000000000000000000 0x20800000000000000000000020 0x21000000000000000000000042 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h38
  · intro e0 bit; exact h39
  · intro e0 e1 bit; exact h40
private theorem h42 : ¬Fits 101 0x1c7ffffffffffffffffffffb80 0x3f8fe000000000000000000000 0x22880000000000000000000022 0x21000000000000000000000052 := by
  exact walk_sound 91 _ _ _ _ 0x161d1e74e9f124179c22858111c216902c6900d12bce974c4c68842808b2203039c608cc901260d8c1c6508d3eac80c1eaca123a1c9ac244140f2474b8c2064c1d647088b 0 (by decide +kernel) 101
private theorem h43 : ¬Fits 101 0x1c7ffffffffffffffffffffb80 0x3f800000000000000000000000 0x2288a200000000000000000022 0x21000000000000000000000052 := by
  exact walk_sound 91 _ _ _ _ 0x5c6c59d382461c343d1ae242069d24c09b0327909c36bce0d348868b1eb4c94348439d5a4840b4274ba62c30f321e2c48e 0 (by decide +kernel) 101
private theorem h44 : ¬Fits 101 0x1c7ffffffffffffffffffffb80 0x3f800000000000000000000000 0x22880000000000000000000022 0x21084000000000000000000052 := by
  exact walk_sound 91 _ _ _ _ 0x17192648ca11a5579a206cf13161d79e2268d921abcd905e7461e2cb490c161c42e4849798245c8901820e1646509995a4c7b01820709 0 (by decide +kernel) 101
private theorem h45 : ¬Fits 101 0x1c7fffffffffffffffffffff80 0x3f800000000000000000000000 0x22880000000000000000000022 0x21000000000000000000000052 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h42
  · intro e0 bit; exact h43
  · intro e0 e1 bit; exact h44
private theorem h46 : ¬Fits 101 0x1e7fffffffffffffffffffff80 0x3f800000000000000000000000 0x22880000000000000000000022 0x21000000000000000000000042 := by
  apply split (p:=97) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h45
private theorem h47 : ¬Fits 101 0x1c7ffffffffffffffffffffd80 0x3f9fc000000000000000000000 0x20800000000000000000000030 0x23100000000000000000000046 := by
  exact walk_sound 91 _ _ _ _ 0x32346458f6074a18644058d5c6c81c382c39b5c4c6885eb571726394172479794182d60f2c7c72f3e756121c3042c2658d9d1c2100d584c70b44453921a8161016303922c64e2d1c4d01626787993a7d6121834fa15c8080a 0 (by decide +kernel) 101
private theorem h48 : ¬Fits 101 0x1c7ffffffffffffffffffffd80 0x3f800000000000000000000000 0x20904000000000000000000030 0x23100000000000000000000046 := by
  exact walk_sound 91 _ _ _ _ 0x2d3630d1a2235697207051e225868b424ca9f18749a2282c69a3638ba72230e311c2d70a10c0d0e3e5d7101630d1e16659111e28d20166d78e24857a33c6169b2080c8b2230407 0 (by decide +kernel) 101
private theorem h49 : ¬Fits 101 0x1c7ffffffffffffffffffffd80 0x3f800000000000000000000000 0x20800000000000000000000030 0x23118800000000000000000046 := by
  exact walk_sound 91 _ _ _ _ 0x5ab569a54649185c7c71e384c7ac3e45699201cca51e74c8f0e2859b5850c903a6478e2e687a0564c41d205c79a5e3c4071a88f123a605105e6499e643c5084e7cca04cc878b5c80732242038c 0 (by decide +kernel) 101
private theorem h50 : ¬Fits 101 0x1c7fffffffffffffffffffff80 0x3f800000000000000000000000 0x20800000000000000000000030 0x23100000000000000000000046 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h47
  · intro e0 bit; exact h48
  · intro e0 e1 bit; exact h49
private theorem h51 : ¬Fits 101 0x1e7fffffffffffffffffffff80 0x3f800000000000000000000000 0x20800000000000000000000020 0x23100000000000000000000046 := by
  apply split (p:=97) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h50
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h52 : ¬Fits 101 0x1e7fffffffffffffffffffff90 0x3f800000000000000000000000 0x20800000000000000000000020 0x21000000000000000000000042 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h41
  · intro e0 bit; exact h46
  · intro e0 e1 bit; exact h51
private theorem h53 : ¬Fits 101 0x1f7fffffffffffffffffffff90 0x3f800000000000000000000000 0x20800000000000000000000000 0x21000000000000000000000042 := by
  apply split (p:=96) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h52
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h54 : ¬Fits 101 0x1f7fffffffffffffffffffffb0 0x3f800000000000000000000000 0x20800000000000000000000000 0x20000000000000000000000040 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h28
  · intro e0 bit; exact h37
  · intro e0 e1 bit; exact h53
private theorem h55 : ¬Fits 101 0x1fffffffffffffffffffffffb0 0x3f800000000000000000000000 0x20800000000000000000000000 0x20000000000000000000000000 := by
  apply split (p:=95) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h54
private theorem h56 : ¬Fits 101 0x1ffffffffffffffffffffffff0 0x3f800000000000000000000000 0x20000000000000000000000000 0x20000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h9
  · intro e0 bit; exact h55
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h57 : ¬Fits 101 0x1bfffffffffffffffffffff760 0x3ffffff0000000000000000000 0x24000000000000000000000000 0x20000000000000000000000008 := by
  exact walk_sound 94 _ _ _ _ 0x4a602b0649111c40352262048e9b446139526988061c6071e225cd2d60a8f94601509b32348aa4c71490506d2984474f96 0 (by decide +kernel) 101
private theorem h58 : ¬Fits 101 0x1bfffffffffffffffffffff760 0x3fff8000000000000000000000 0x24048000000000000000000000 0x20000000000000000000000008 := by
  exact walk_sound 94 _ _ _ _ 0x79b60306884c3d80852695244ebce1432a8e1146697900c510134c5060920c8c2f289d23212999154c991850c2949b504d4a53640c173ac479d606868e 0 (by decide +kernel) 101
private theorem h59 : ¬Fits 101 0x1bfffffffffffffffffffff760 0x3fff8000000000000000000000 0x24000000000000000000000000 0x20040000000000000000000008 := by
  exact walk_sound 94 _ _ _ _ 0x273030f973838d9f1834f1030807a5265468a5ac0a8d5a809a93c75813201551a2a64e0f405c70c386471f54508863c48b15443ce8f3814b22303452224bc78a30a080d3ab089a38a0d851864f91345cb8f349cb8c3aa0e276450488 0 (by decide +kernel) 101
private theorem h60 : ¬Fits 101 0x1bffffffffffffffffffffff60 0x3fff8000000000000000000000 0x24000000000000000000000000 0x20000000000000000000000008 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h57
  · intro e0 bit; exact h58
  · intro e0 e1 bit; exact h59
private theorem h61 : ¬Fits 101 0x1bbfffffffffffffffffffff20 0x3fff0000000000000000000000 0x24480000000000000000000000 0x20000000000000000000000088 := by
  exact walk_sound 93 _ _ _ _ 0x4c84818423089748c98a734605a73450f1a224041b226cb9e5a44a0d5438b2f3a34c9d2014c9724796120a2ce1c167d5111c6cba06064289265571e244d4961e8c91354816163880a90586460a 0 (by decide +kernel) 101
private theorem h62 : ¬Fits 101 0x1bbfffffffffffffffffffff20 0x3fc00000000000000000000000 0x24d92000000000000000000000 0x20000000000000000000000088 := by
  exact walk_sound 93 _ _ _ _ 0x2d3c40f1c36287a93058d24602880b585099e2278b2c243459b3434a2c2430b2c1ec468b14215231e70c8b1c70c0c3eb080e4c34d9c1e7168f186d799446c698442cd972c288880ab8e11325880b3c6170e1620d1b1e657901014d16244d614107d69016697912eb09af102c28a4a54796263d8a23678c14627c99e26c8792187971f2e645312e44d213a2869334588a726a0f2e1434809 0 (by decide +kernel) 101
private theorem h63 : ¬Fits 101 0x1b3fffffffffffffffffffff00 0x3ffe0000000000000000000000 0x24480000000000000000000048 0x2080000000000000000000008a := by
  exact walk_sound 91 _ _ _ _ 0x2b3848f961a68c0f1230d9a2078b0d105d8895a74a09306881d3e3c40c566c8153e3c41b5a5070b5644b2a4034e18205d6101624e1c1a718901244f2d1e2c41f26549a01c7d33220349b22e658925a6060a 0 (by decide +kernel) 101
private theorem h64 : ¬Fits 101 0x1b3fffffffffffffffffffff00 0x3fc00000000000000000000000 0x256a400000000000000000004a 0x2080000000000000000000008a := by
  exact walk_sound 91 _ _ _ _ 0x2a5ac479638305993e289a52a3d28d327081f36305175c4178c1a556905ab460f1c9cf93366458e365c61a5c3078d4059695227d81f365910c426448b2090e902ac8b916278918644470914c0e8e346858f4e60c9d5e4868a4e70c1d346c68b386c7321e30488 0 (by decide +kernel) 101
private theorem h65 : ¬Fits 101 0x1b3fffffffffffffffffffff00 0x3fc00000000000000000000000 0x24480000000000000000000048 0x2184000000000000000000008e := by
  exact walk_sound 91 _ _ _ _ 0xc981728b4b8c422c92f2e4d11c183d71b1e68c90222959f22c4d8f1c7c58a3668a1b5a4880c5434d1c2075790182562222848241e68c2028486ad387461b584c6963c3ca2d2a34dac2e88589149c4a42054baa243d62328a860f122d5122a68b0c1ac8f98544c7893a54f2a322c508 0 (by decide +kernel) 101
private theorem h66 : ¬Fits 101 0x1b3fffffffffffffffffffff20 0x3fc00000000000000000000000 0x24480000000000000000000048 0x2080000000000000000000008a := by
  apply split (p:=5) (by decide)
  · intro bit; exact h63
  · intro e0 bit; exact h64
  · intro e0 e1 bit; exact h65
private theorem h67 : ¬Fits 101 0x1bbfffffffffffffffffffff20 0x3fc00000000000000000000000 0x24480000000000000000000000 0x2080000000000000000000008a := by
  apply split (p:=95) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h66
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h68 : ¬Fits 101 0x1bbfffffffffffffffffffff60 0x3fc00000000000000000000000 0x24480000000000000000000000 0x20000000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h61
  · intro e0 bit; exact h62
  · intro e0 e1 bit; exact h67
private theorem h69 : ¬Fits 101 0x1bffffffffffffffffffffff60 0x3fc00000000000000000000000 0x24480000000000000000000000 0x20000000000000000000000008 := by
  apply split (p:=94) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h68
private theorem h70 : ¬Fits 101 0x1bbfffffffffffffffffffff00 0x3ffff800000000000000000000 0x24000000000000000000000090 0x20400000000000000000000008 := by
  exact walk_sound 92 _ _ _ _ 0x2c3c48d1f2224c1b1a6911720317a1124cf0c48b490f10656b13844c1c2a28a9a18653141a70f0c3c795222038d97345cd13323cc8e50a079228b09a756c8b0b 0 (by decide +kernel) 101
private theorem h71 : ¬Fits 101 0x1bbfffffffffffffffffffff00 0x3fff0000000000000000000000 0x25200000000000000000000094 0x20400000000000000000000008 := by
  exact walk_sound 92 _ _ _ _ 0x3068531586088c607879a206870916a089a3a5890a3a6062c644048d586891d322472032a890944a888a184cb153c58c8f142cca018592151c24dad324d7165868688 0 (by decide +kernel) 101
private theorem h72 : ¬Fits 101 0x1bbfffffffffffffffffffff00 0x3fff0000000000000000000000 0x24000000000000000000000090 0x21420000000000000000000008 := by
  exact walk_sound 92 _ _ _ _ 0x182f64b52952428c181e8c9163c5490b1a84918285098a30b490d186981c1a789222a3881a604cda032b890a5e58609 0 (by decide +kernel) 101
private theorem h73 : ¬Fits 101 0x1bbfffffffffffffffffffff20 0x3fff0000000000000000000000 0x24000000000000000000000090 0x20400000000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h70
  · intro e0 bit; exact h71
  · intro e0 e1 bit; exact h72
private theorem h74 : ¬Fits 101 0x1b3fffffffffffffffffffff00 0x3ffe0000000000000000000000 0x24900000000000000000000092 0x20400000000000000000000048 := by
  exact walk_sound 91 _ _ _ _ 0x58c0d3a6080a384cc0a56c8f141a5d79f206c79e1c205ad325ce0e484c68a4078a311a28f2b242c40c586891d32287212cac70b38b880a1ab0d153870e8d147869d345c68a349d90e16209ab324d7175c60609 0 (by decide +kernel) 101
private theorem h75 : ¬Fits 101 0x1b3fffffffffffffffffffff00 0x3fc00000000000000000000000 0x25b48000000000000000000096 0x20400000000000000000000048 := by
  exact walk_sound 91 _ _ _ _ 0x64a8c8e36356102a7861a44345ac2c44f0e5874c2c24345a55c345185e7481c3cb070c1a70f2d1630eac1c34532149cd9814c860e162452d343cd142430d1d1444caf1638696323d12f2248fac3e6959d2860c95143589e38307142460f2c1e308096260e0a1c54a1738c880a1ec0d17366ce0d146979236993231638488 0 (by decide +kernel) 101
private theorem h76 : ¬Fits 101 0x1b3fffffffffffffffffffff00 0x3fc00000000000000000000000 0x24900000000000000000000092 0x2142000000000000000000004a := by
  exact walk_sound 91 _ _ _ _ 0x5838e183434a9734391181a2d5902c8059d3c7458a1ebce8f3a6878d2a70a1d16bc78c142179b2278e911ab0b903a350105a5878a10bcc9338b470d4060795584d68818285ae3234d181a3d6191c8500b44415951e205183238d951e299182245494245ccae4040609 0 (by decide +kernel) 101
private theorem h77 : ¬Fits 101 0x1b3fffffffffffffffffffff20 0x3fc00000000000000000000000 0x24900000000000000000000092 0x20400000000000000000000048 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h74
  · intro e0 bit; exact h75
  · intro e0 e1 bit; exact h76
private theorem h78 : ¬Fits 101 0x1bbfffffffffffffffffffff20 0x3fc00000000000000000000000 0x24900000000000000000000092 0x20400000000000000000000008 := by
  apply split (p:=95) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h77
private theorem h79 : ¬Fits 101 0x1bbfffffffffffffffffffff20 0x3fc00000000000000000000000 0x24000000000000000000000090 0x20c10000000000000000000008 := by
  exact walk_sound 93 _ _ _ _ 0x1e3ac18ac3638f91546cb905a74794364459e3650d945c3c5911c7179e226d122284470d64b0a151a9cd902c7890e18b0f1432b499016b911138556161e3979e2888a8e32b47af1a30588546c79a545c8883a68b903078a1d2e7c7853cb0a0b3248c24384468a 0 (by decide +kernel) 101
private theorem h80 : ¬Fits 101 0x1bbfffffffffffffffffffff60 0x3fc00000000000000000000000 0x24000000000000000000000090 0x20400000000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h73
  · intro e0 bit; exact h78
  · intro e0 e1 bit; exact h79
private theorem h81 : ¬Fits 101 0x1bffffffffffffffffffffff60 0x3fc00000000000000000000000 0x24000000000000000000000000 0x20400000000000000000000008 := by
  apply split (p:=94) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h80
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h82 : ¬Fits 101 0x1bffffffffffffffffffffffe0 0x3fc00000000000000000000000 0x24000000000000000000000000 0x20000000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h60
  · intro e0 bit; exact h69
  · intro e0 e1 bit; exact h81
private theorem h83 : ¬Fits 101 0x1bbfffffffffffffffffffff00 0x3dffef00000000000000000000 0x26400000000000000000000000 0x20000000000000000000000088 := by
  exact walk_sound 92 _ _ _ _ 0x2a3c40e9a1a38e9914817122220c1e1461710228cc214c68409364d7314650f8f5e4c8104848a285e54f9e36b4e1e14bcc0c 0 (by decide +kernel) 101
private theorem h84 : ¬Fits 101 0x1bbfffffffffffffffffffff00 0x3dfbc000000000000000000000 0x26d90000000000000000000000 0x20000000000000000000000088 := by
  exact walk_sound 92 _ _ _ _ 0x6989a1c70e121eb8f9434b098d1494998329cb113c417911e654a74028689 0 (by decide +kernel) 101
private theorem h85 : ¬Fits 101 0x1bbfffffffffffffffffffff00 0x3dfbc000000000000000000000 0x26400000000000000000000000 0x2080000000000000000000008a := by
  exact walk_sound 92 _ _ _ _ 0xbce8f646481e1630d0c328459d5e3480a64bd11042390961a3100d5a5071e5a3c60b10c4c961c3d8982078c8a1630b972084822282c41b2c39790143569d2280d9d1628b9c1c7d791162189f22757b0203509f5a78789 0 (by decide +kernel) 101
private theorem h86 : ¬Fits 101 0x1bbfffffffffffffffffffff40 0x3dfbc000000000000000000000 0x26400000000000000000000000 0x20000000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h83
  · intro e0 bit; exact h84
  · intro e0 e1 bit; exact h85
private theorem h87 : ¬Fits 101 0x1bbfffffffffffffffffffff40 0x3c780000000000000000000000 0x27720000000000000000000000 0x20000000000000000000000088 := by
  exact walk_sound 93 _ _ _ _ 0xd981468e86166580a60347245a5529e2e848192268a121e7571f20748af2a4842a364cd9b1a2d49526592132820c1f24712941e796912e80f2d2820609 0 (by decide +kernel) 101
private theorem h88 : ¬Fits 101 0x1bbffffffffffffffffffffb40 0x3c7f1e00000000000000000000 0x26400000000000000000000000 0x2100000000000000000000008c := by
  exact walk_sound 92 _ _ _ _ 0x7cb94386848e408441c5a3c48c266879c2a386192e3cc2b1e245864258a12285472c3454bb0262c31c3e30a972618f865e3c58834604924a5461c22a0a8e5ec898d 0 (by decide +kernel) 101
private theorem h89 : ¬Fits 101 0x1bbffffffffffffffffffffb40 0x3c780000000000000000000000 0x26499000000000000000000000 0x2100000000000000000000008c := by
  exact walk_sound 92 _ _ _ _ 0x5c8082e3240e1c1834429388061b5c4468b206908b36786882c75711185d5136278a963448a142a59591102c7313e34e1c3a2c71d2688a10267c6b02220609 0 (by decide +kernel) 101
private theorem h90 : ¬Fits 101 0x1bbffffffffffffffffffffb40 0x3c780000000000000000000000 0x26400000000000000000000000 0x2108400000000000000000008c := by
  exact walk_sound 92 _ _ _ _ 0xb94922a68d8e1224c1f183d4a2225ca121aacc9134c4a0c12a4d103a6060f16b96191c3191d1e6d81118353981e80e1118816131c2569f2470c8e167111c127d68e1a3042a3c41912287900c16808143630d3120384ad3844f905a4c48d3e410941a6d68f182c406 0 (by decide +kernel) 101
private theorem h91 : ¬Fits 101 0x1bbfffffffffffffffffffff40 0x3c780000000000000000000000 0x26400000000000000000000000 0x2100000000000000000000008c := by
  apply split (p:=10) (by decide)
  · intro bit; exact h88
  · intro e0 bit; exact h89
  · intro e0 e1 bit; exact h90
private theorem h92 : ¬Fits 101 0x1bbfffffffffffffffffffff60 0x3c780000000000000000000000 0x26400000000000000000000000 0x20000000000000000000000088 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h86
  · intro e0 bit; exact h87
  · intro e0 e1 bit; exact h91
private theorem h93 : ¬Fits 101 0x1bffffffffffffffffffffff60 0x3c780000000000000000000000 0x26400000000000000000000000 0x20000000000000000000000008 := by
  apply split (p:=94) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h92
private theorem h94 : ¬Fits 101 0x1bfffffffffffffffffffff760 0x3c078000000000000000000000 0x264c8000000000000000000000 0x20000000000000000000000008 := by
  exact walk_sound 94 _ _ _ _ 0x128d18bc82f305c30d1220f1b3495918306c6a65455219302991b329888a1eb8c306428405366c79d4c4c8104c157061460c112c90ba5643460e 0 (by decide +kernel) 101
private theorem h95 : ¬Fits 101 0x1bfffffffffffffffffffff760 0x3c000000000000000000000000 0x264cc990000000000000000000 0x20000000000000000000000008 := by
  exact walk_sound 94 _ _ _ _ 0x846ab5a80a1930988a9285139324a442a283522a3ca0c982cb508918b12251a404ae4c78f894264b15 0 (by decide +kernel) 101
private theorem h96 : ¬Fits 101 0x1bfffffffffffffffffffff760 0x3c000000000000000000000000 0x264c8000000000000000000000 0x20040000000000000000000008 := by
  exact walk_sound 94 _ _ _ _ 0x19191a70e101c90c9136c08121098d1032b0a12386ca255c4c90812b501542b880f32909254844988328c819604091a5cb4f13362048a 0 (by decide +kernel) 101
private theorem h97 : ¬Fits 101 0x1bffffffffffffffffffffff60 0x3c000000000000000000000000 0x264c8000000000000000000000 0x20000000000000000000000008 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h94
  · intro e0 bit; exact h95
  · intro e0 e1 bit; exact h96
private theorem h98 : ¬Fits 101 0x1bbfffffffffffffffffffff00 0x3c0000000000000000000000f0 0x27ffc800000000000000000000 0x20400000000000000000000008 := by
  exact walk_sound 92 _ _ _ _ 0x4e5881e1c6ce0e38bc7091a809183e310af203c418344d7ac60c98132264c8e245982824406303a5101720206b02c4cd162420f2e1e3470b 0 (by decide +kernel) 101
private theorem h99 : ¬Fits 101 0x1bbfffffffffffffffffffff00 0x3c0000000000000000000000f0 0x27720000000000000000000000 0x20c10000000000000000000008 := by
  exact walk_sound 92 _ _ _ _ 0x304454a0a607488b4e5899c302c6ae545c98f5e58795544880a1878c143e48d1f228d60e182c41a5e84a183a40db01c3c5193838c312228a3024c068c16b4e942c7480a347c69f563c417584180d3e2978b4038c191ea4f9654485102c84795565071e583d70d1420609 0 (by decide +kernel) 101
private theorem h100 : ¬Fits 101 0x1bbfffffffffffffffffffff40 0x3c0000000000000000000000f0 0x27720000000000000000000000 0x20400000000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h98
  · intro e0 e1 bit; exact h99
private theorem h101 : ¬Fits 101 0x1bbfffffffffffffffffffff40 0x3c0000000000000000000000f0 0x26400000000000000000000000 0x21420000000000000000000008 := by
  exact walk_sound 93 _ _ _ _ 0xc171522a509028908163094b145a7492f3654519325048f64848972e4cd2e26206a82c4d11a1c20d3124404ae323579a263989d1e65791202581d207590e1e7ce9c1c7968f142440b1ac14222021099248079f148ca934034f98203d78b5060a1e362459d3424c30262c4223838ca12834dab1cc45891468d1032ac78b38a49311434606 0 (by decide +kernel) 101
private theorem h102 : ¬Fits 101 0x1bbfffffffffffffffffffff60 0x3c0000000000000000000000f0 0x26400000000000000000000000 0x20400000000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h100
  · intro e0 e1 bit; exact h101
private theorem h103 : ¬Fits 101 0x1bffffffffffffffffffffff60 0x3c000000000000000000000000 0x26400000000000000000000000 0x20400000000000000000000008 := by
  apply split (p:=94) (by decide)
  · intro bit; exact h102
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h104 : ¬Fits 101 0x1bffffffffffffffffffffffe0 0x3c000000000000000000000000 0x26400000000000000000000000 0x20000000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h93
  · intro e0 bit; exact h97
  · intro e0 e1 bit; exact h103
private theorem h105 : ¬Fits 101 0x1bfffffffffffffffffffffec0 0x3dfde000000000000000000000 0x24000000000000000000000000 0x22000000000000000000000008 := by
  exact walk_sound 94 _ _ _ _ 0x343d81e361c81a404cd32241c616483cfa42a48e96323d624508470716c4d906244b982a4470b6234c1a60385a25cc8789187c9164444f184a4878c366491c5c4c610326d09f1a2431b3464b936048b25205d4a72250e9f4280a8a 0 (by decide +kernel) 101
private theorem h106 : ¬Fits 101 0x1bdffffffffffffffffffffe40 0x3dfbc000000000000000000000 0x24240000000000000000000000 0x22000000000000000000000118 := by
  exact walk_sound 92 _ _ _ _ 0x17163248789585ca1d5a4861a3a30fa9223448b5840a9a5a4869b2c34dac243049f40b4c8b1490d8e307458f5468a1a64446094e5ca1c623c6103eb888d146559e2258c11126510e38a090f1458e0d3e6470a2e70a2d6454586 0 (by decide +kernel) 101
private theorem h107 : ¬Fits 101 0x1bdffffffffffffffffffffe40 0x3de00000000000000000000000 0x246c4800000000000000000000 0x22000000000000000000000118 := by
  exact walk_sound 92 _ _ _ _ 0x151b207ce0c1cb0617424508f565880b601990f2a7c71c18c078b3244c9026b08b11834fb21a184993e40e1c1c18aa012bc78b3e6072f3458814404ca931e585993230d15201848d4e5c915265c7312c5cc9828304a52a4c7b2283502e243830a 0 (by decide +kernel) 101
private theorem h108 : ¬Fits 101 0x1bdffffffffffffffffffffe40 0x3de00000000000000000000000 0x24240000000000000000000000 0x2244000000000000000000011a := by
  exact walk_sound 92 _ _ _ _ 0x161b40696932ab8f8d16c0e12306c90c12b8e1144c488e3e7071b5e3460b14ace0d6060a105674e8d38bc809182cba0227d8121c64d8d2aaca0c2eacd1e1624506 0 (by decide +kernel) 101
private theorem h109 : ¬Fits 101 0x1bdffffffffffffffffffffec0 0x3de00000000000000000000000 0x24240000000000000000000000 0x22000000000000000000000118 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h106
  · intro e0 bit; exact h107
  · intro e0 e1 bit; exact h108
private theorem h110 : ¬Fits 101 0x1bfffffffffffffffffffffec0 0x3de00000000000000000000000 0x24240000000000000000000000 0x22000000000000000000000008 := by
  apply split (p:=93) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h109
private theorem h111 : ¬Fits 101 0x1bdffffffffffffffffffffe40 0x3dfbc000000000000000000000 0x24000000000000000000000120 0x22220000000000000000000008 := by
  exact walk_sound 92 _ _ _ _ 0x42b4b17223d09d2494a101ca8e11326080b3a7c59b4c4870a0c785983c28d302234fa2489890b605c609 0 (by decide +kernel) 101
private theorem h112 : ¬Fits 101 0x1bdffffffffffffffffffffe40 0x3de00000000000000000000000 0x24480000000000000000000122 0x22220000000000000000000008 := by
  exact walk_sound 92 _ _ _ _ 0x2f34706ae282cf8d22b4d0f3c6c80e14b8d90406478e3a6c61c5c4478b12ad61b1678e0a1ca8a9134b880b3ec470a1894b913a39095565078b3ec4894564d70c162970e325d69216716901a256ac245459a384072c284cd2e24395a02aa890e162969e26a8a8e608591032615201430486 0 (by decide +kernel) 101
private theorem h113 : ¬Fits 101 0x1bdffffffffffffffffffffe40 0x3de00000000000000000000000 0x24000000000000000000000120 0x22664400000000000000000008 := by
  exact walk_sound 92 _ _ _ _ 0x2546750283a4cd99163d59c1c715951a4159d1c4cdad382c6ac2648e8e3a40b12162972f3e38f1b1a2ceac383912e24245063e38a222074a28243851b3e34f25264048c 0 (by decide +kernel) 101
private theorem h114 : ¬Fits 101 0x1bdffffffffffffffffffffec0 0x3de00000000000000000000000 0x24000000000000000000000120 0x22220000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h111
  · intro e0 bit; exact h112
  · intro e0 e1 bit; exact h113
private theorem h115 : ¬Fits 101 0x1bfffffffffffffffffffffec0 0x3de00000000000000000000000 0x24000000000000000000000000 0x22220000000000000000000008 := by
  apply split (p:=93) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h114
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h116 : ¬Fits 101 0x1bffffffffffffffffffffffc0 0x3de00000000000000000000000 0x24000000000000000000000000 0x22000000000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h105
  · intro e0 bit; exact h110
  · intro e0 e1 bit; exact h115
private theorem h117 : ¬Fits 101 0x1bdffffffffffffffffffffe80 0x3cfcf000000000000000000000 0x25200000000000000000000000 0x22000000000000000000000118 := by
  exact walk_sound 92 _ _ _ _ 0x161a22b4a16345880918a4a121e7c6183050b2c2430487328489c1e88a0d126d9125e3c60a62648213e288a03a3d1162284d9d125990f141c61a3c30d321c28fb21c24f1b3e24bad2435123647888b 0 (by decide +kernel) 101
private theorem h118 : ¬Fits 101 0x1bdffffffffffffffffffffe80 0x3c3c0000000000000000000000 0x25b48000000000000000000000 0x22000000000000000000000118 := by
  exact walk_sound 92 _ _ _ _ 0xbd8325c686895c7878d287070a5c70931345cbab24286073a40b1d1e7d9111cc8a172cb088c36c86b21c2838b 0 (by decide +kernel) 101
private theorem h119 : ¬Fits 101 0x1bdffffffffffffffffffffe80 0x3c3c0000000000000000000000 0x25200000000000000000000000 0x2288000000000000000000011c := by
  exact walk_sound 92 _ _ _ _ 0x5ca99282c50e1e1e2571f223591a1c7ce0c1e2979c208ce1b183cf1b186568e1a285ac3248f1b1a30d9b187d78f1a2d5182c657121868d0d3c80d2c20245a026bc92c2c3c507 0 (by decide +kernel) 101
private theorem h120 : ¬Fits 101 0x1bdffffffffffffffffffffec0 0x3c3c0000000000000000000000 0x25200000000000000000000000 0x22000000000000000000000118 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h117
  · intro e0 bit; exact h118
  · intro e0 e1 bit; exact h119
private theorem h121 : ¬Fits 101 0x1bfffffffffffffffffffffec0 0x3c3c0000000000000000000000 0x25200000000000000000000000 0x22000000000000000000000008 := by
  apply split (p:=93) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h120
private theorem h122 : ¬Fits 101 0x1bfffffffffffffffffffffec0 0x3c000000000000000000000000 0x25252000000000000000000000 0x22000000000000000000000008 := by
  exact walk_sound 94 _ _ _ _ 0x7159e1e58a9a307458a1c6cd13309ca9034a0b1c644050b186cb322a5d7305a6489a286191a20c4a94228038b6464996385431b644838a463c99e3a48a9528513931c18b322665590181c48d 0 (by decide +kernel) 101
private theorem h123 : ¬Fits 101 0x1bfffffffffffffffffffffec0 0x3c000000000000000000000000 0x25200000000000000000000000 0x22220000000000000000000008 := by
  exact walk_sound 94 _ _ _ _ 0x305cbcb93607081e1e51822226cd0b1868e8b2490b1012b9716202ca9b223579f2059394223050b5e68e891a949133a6849018a8d1138c090e327871b604868914187b1625c98d387090e4058a1d402481b303909c5e3848a0c60f163ebc80f327c81d5e4049b64486a12cc06091418587 0 (by decide +kernel) 101
private theorem h124 : ¬Fits 101 0x1bffffffffffffffffffffffc0 0x3c000000000000000000000000 0x25200000000000000000000000 0x22000000000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h121
  · intro e0 bit; exact h122
  · intro e0 e1 bit; exact h123
private theorem h125 : ¬Fits 101 0x1beffffffffffffffffffffd80 0x3cfe7800000000000000000000 0x24000000000000000000000240 0x23100000000000000000000008 := by
  exact walk_sound 92 _ _ _ _ 0x225c7091946289a42a386a62650ba82a38f203cb880d10c4e923468e101a4ce8d30c870b3ec878c106cd8e36c870b306c71c642c6a13cb0c0c149ca943c68688469191016888943e30f1e584060a405491d5830688424571a4670707 0 (by decide +kernel) 101
private theorem h126 : ¬Fits 101 0x1beffffffffffffffffffffd80 0x3cf00000000000000000000000 0x24000000000000000000000240 0x23118800000000000000000008 := by
  exact walk_sound 92 _ _ _ _ 0x192a4444f995c547b03c38f0718a88143a30d9b1c1c4135a688932468dac222050d5cac8141a4ce0d327068818a8814345898f36687955c4c60814c0f9336588a1563c50c5674897564069a3a316af1e2840746588943a5482064410a3243878b 0 (by decide +kernel) 101
private theorem h127 : ¬Fits 101 0x1befffffffffffffffffffff80 0x3cf00000000000000000000000 0x24000000000000000000000240 0x23100000000000000000000008 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h125
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h126
private theorem h128 : ¬Fits 101 0x1bffffffffffffffffffffff80 0x3cf00000000000000000000000 0x24000000000000000000000000 0x23100000000000000000000008 := by
  apply split (p:=92) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h127
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h129 : ¬Fits 101 0x1bffffffffffffffffffffff80 0x3c000000000000000000000000 0x24900000000000000000000000 0x23100000000000000000000008 := by
  exact walk_sound 94 _ _ _ _ 0x5cc989b34497201a70b0a1c4d8222274f0d1660e9140b580e16284a05e787993a3100b2e3848d585ca202e3c61a3a3ceb01e3848a10c0e8f367460e4a64a96624878a326499b342849e40b880c16a0b94365488c3070619624478b3c649305ec4d8f3c7088c2a24407 0 (by decide +kernel) 101
private theorem h130 : ¬Fits 101 0x1bfffffffffffffffffffffe80 0x3c3c0000000000000000000000 0x24000000000000000000000000 0x239c4000000000000000000008 := by
  exact walk_sound 93 _ _ _ _ 0x1938c98b23a384a73640f1924385a2265481e1a79217404c70f148591e24948972098a0e169c81732b070d3e78f2e1e2c607 0 (by decide +kernel) 101
private theorem h131 : ¬Fits 101 0x1bfffffffffffffffffffffe80 0x3c000000000000000000000000 0x24240000000000000000000000 0x239c4000000000000000000008 := by
  exact walk_sound 93 _ _ _ _ 0x60688993894c9242305a22c50e113088898504460b1490e12447068f346c816485078a2a78696505071a62545311a30389 0 (by decide +kernel) 101
private theorem h132 : ¬Fits 101 0x1bfffffffffffffffffffffe80 0x3c000000000000000000000000 0x24000000000000000000000000 0x23bfdc40000000000000000008 := by
  exact walk_sound 93 _ _ _ _ 0xc0b9c34c8d1530b4b1b1a74a1c143961a1a805244e5478b5ec0e8f62889992e4c38a564c918564c7a33e5d114201c48c 0 (by decide +kernel) 101
private theorem h133 : ¬Fits 101 0x1bffffffffffffffffffffff80 0x3c000000000000000000000000 0x24000000000000000000000000 0x239c4000000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h130
  · intro e0 bit; exact h131
  · intro e0 e1 bit; exact h132
private theorem h134 : ¬Fits 101 0x1bffffffffffffffffffffffc0 0x3c000000000000000000000000 0x24000000000000000000000000 0x23100000000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h128
  · intro e0 bit; exact h129
  · intro e0 e1 bit; exact h133
private theorem h135 : ¬Fits 101 0x1bffffffffffffffffffffffe0 0x3c000000000000000000000000 0x24000000000000000000000000 0x22000000000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h116
  · intro e0 bit; exact h124
  · intro e0 e1 bit; exact h134
private theorem h136 : ¬Fits 101 0x1bfffffffffffffffffffffff0 0x3c000000000000000000000000 0x24000000000000000000000000 0x20000000000000000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h82
  · intro e0 bit; exact h104
  · intro e0 e1 bit; exact h135
private theorem h137 : ¬Fits 101 0x1ffffffffffffffffffffffff0 0x3c000000000000000000000000 0x24000000000000000000000000 0x20000000000000000000000000 := by
  apply split (p:=98) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h136
private theorem h138 : ¬Fits 101 0x1ffffffffffffffffffffffff8 0x3c000000000000000000000000 0x20000000000000000000000000 0x20000000000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h56
  · intro e0 bit; exact h137
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h139 : ¬Fits 101 0x1ffffffffffffffffffffffbc0 0x37fffec0000000000000000000 0x28000000000000000000000000 0x20000000000000000000000000 := by
  exact walk_sound 95 _ _ _ _ 0x959315e847a01c6d2103a6c386404cfb12e70427189cf0924b8c0d42606992a70d17302d71962c109d348d70b2cc46ab3e7062a32953a8407cf14 0 (by decide +kernel) 101
private theorem h140 : ¬Fits 101 0x1ffffffffffffffffffffffbc0 0x37fb0000000000000000000000 0x280a0000000000000000000000 0x20000000000000000000000000 := by
  exact walk_sound 95 _ _ _ _ 0xc0907603579d1a6c3311a244161624e2e12208a5429101b50c582f3e696b15ebce102e6d89f34352302c6072b325cb1e2024c211c7590f122082126ac9092a515211a2d89f2c6c4191c2cc9c1abd8921268e882ac080d387ce0d3c712a12419195285d4152484f985044989367091860444a93a74a911a98ea9644c38c 0 (by decide +kernel) 101
private theorem h141 : ¬Fits 101 0x1ffffffffffffffffffffffbc0 0x37fb0000000000000000000000 0x28000000000000000000000000 0x20080000000000000000000000 := by
  exact walk_sound 95 _ _ _ _ 0x273e7cd0d5ea4b8d324cf25384092e361ccab1e34fb26294d165a8ca182c3862140356ab3260719385ca161c48d9654609a32a798122018c2d364cd9e241cd9e227521526251972470e8e0e6091a203d0311e6d9146460f2b361c69f3a6d0153c513993894e0c4248d17603072156353316058588 0 (by decide +kernel) 101
private theorem h142 : ¬Fits 101 0x1fffffffffffffffffffffffc0 0x37fb0000000000000000000000 0x28000000000000000000000000 0x20000000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h139
  · intro e0 bit; exact h140
  · intro e0 e1 bit; exact h141
private theorem h143 : ¬Fits 101 0x1ebfffffffffffffffffffff40 0x376ec000000000000000000000 0x29400000000000000000000000 0x200000000000000000000000a0 := by
  exact walk_sound 93 _ _ _ _ 0x2c383d11c3c286a72648f8b3a517901a286143248eb2203cc8f464869c368518e18251192a5918e1274c8c42c898b20a8d123e74e201624f1464584a1545050c2c60993245171a1a194161c6cc8e1ec0c0d2498a1118a0a122eacc8d34b0a212a899301a3c5273250d9f1824eaf2238e2122517161285027362c32c42590955e48a292290b29308d08f5c68688 0 (by decide +kernel) 101
private theorem h144 : ¬Fits 101 0x1ebffffffffffffffffffffe40 0x37776000000000000000000000 0x29528000000000000000000000 0x200000000000000000000000a0 := by
  exact walk_sound 92 _ _ _ _ 0x2b3a40d201834c232078b92182d79720756911c64d103a98ca56438609 0 (by decide +kernel) 101
private theorem h145 : ¬Fits 101 0x1ebffffffffffffffffffffe40 0x37600000000000000000000000 0x297bd280000000000000000000 0x200000000000000000000000a0 := by
  exact walk_sound 92 _ _ _ _ 0x153c4cca31c7d60c1434c9a1c55592187ceb11c2859a3630a2b2c4cf2b40718201a84e9c1630706326c71c5e347aa36992203844b9a2a41494207c89b4244a232c34709 0 (by decide +kernel) 101
private theorem h146 : ¬Fits 101 0x1ebffffffffffffffffffffe40 0x37600000000000000000000000 0x29528000000000000000000000 0x202000000000000000000000a0 := by
  exact walk_sound 92 _ _ _ _ 0x162e2c445ad2e44d1620306ad225100b38b491014acb963434db0223d01b583c8215a3160d16284af3634d99187450e607489e623c68b5044b9c643479e1e8490d36692221838486 0 (by decide +kernel) 101
private theorem h147 : ¬Fits 101 0x1ebfffffffffffffffffffff40 0x37600000000000000000000000 0x29528000000000000000000000 0x200000000000000000000000a0 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h144
  · intro e0 bit; exact h145
  · intro e0 e1 bit; exact h146
private theorem h148 : ¬Fits 101 0x1ebfffffffffffffffffffffc0 0x37600000000000000000000000 0x29400000000000000000000000 0x200000000000000000000000a0 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h143
  · intro e0 bit; exact h147
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h149 : ¬Fits 101 0x1fbfffffffffffffffffffffc0 0x37600000000000000000000000 0x29400000000000000000000000 0x20000000000000000000000080 := by
  apply split (p:=96) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h148
private theorem h150 : ¬Fits 101 0x1fffffffffffffffffffffffc0 0x37600000000000000000000000 0x29400000000000000000000000 0x20000000000000000000000000 := by
  apply split (p:=94) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h149
private theorem h151 : ¬Fits 101 0x1efffffffffffffffffffffec0 0x37776000000000000000000000 0x28000000000000000000000028 0x21000000000000000000000000 := by
  exact walk_sound 94 _ _ _ _ 0x6d81e2068f131499114465c6120e34c9d1485811184cf31203848f5e90e910c60e89367c30718887952080720625430a326c821643c39b584c6223e6d593146d1312a186a43648da13250c9b52689ac2260ea1467cb0b 0 (by decide +kernel) 101
private theorem h152 : ¬Fits 101 0x1edffffffffffffffffffffe40 0x376ec000000000000000000000 0x28280000000000000000000028 0x21000000000000000000000108 := by
  exact walk_sound 92 _ _ _ _ 0x1f5c64f061c90b9224807893684b19585078c5c60999403449d642ceaf22247aa3a58cb1223cab13655713606060a 0 (by decide +kernel) 101
private theorem h153 : ¬Fits 101 0x1edffffffffffffffffffffe40 0x37600000000000000000000000 0x28785000000000000000000028 0x21000000000000000000000108 := by
  exact walk_sound 92 _ _ _ _ 0xc171a2260b133e34c0b1238c1d2c615911ec448e18c48943c3ce115e406a2584971b12b193048509b23e24732444ce1c363470c445491a3a2c6a52254cb120384973238f311e4460a 0 (by decide +kernel) 101
private theorem h154 : ¬Fits 101 0x1edffffffffffffffffffffe40 0x37600000000000000000000000 0x28280000000000000000000028 0x2142000000000000000000010a := by
  exact walk_sound 92 _ _ _ _ 0xb0d212270f0b28acc93567459e3a6c68e5c8082b3c518131c3052e3040c17203d68c2a7059f564478a564858e5448c1c383458a3ec498c0c9cf0d423d6972c657141e28fac3838d9a1c5568f1418f2d40645993e48baa242d0212ca498e0c30d19166180b1e74a9d5a60609 0 (by decide +kernel) 101
private theorem h155 : ¬Fits 101 0x1edffffffffffffffffffffec0 0x37600000000000000000000000 0x28280000000000000000000028 0x21000000000000000000000108 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h152
  · intro e0 bit; exact h153
  · intro e0 e1 bit; exact h154
private theorem h156 : ¬Fits 101 0x1efffffffffffffffffffffec0 0x37600000000000000000000000 0x28280000000000000000000028 0x21000000000000000000000000 := by
  apply split (p:=93) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h155
private theorem h157 : ¬Fits 101 0x1efffffffffffffffffffffec0 0x37600000000000000000000000 0x28000000000000000000000028 0x21210000000000000000000000 := by
  exact walk_sound 94 _ _ _ _ 0x12934c40f975c7891b3a1d01e12353122e40f171e4542c24446b038446163a3979c329888920299211e607182028fa1564898c0ec1111326480a34746974c4c88c166d8a03634c1a1880a120e3969e1e74b10222539822554122678d9050586313234586 0 (by decide +kernel) 101
private theorem h158 : ¬Fits 101 0x1effffffffffffffffffffffc0 0x37600000000000000000000000 0x28000000000000000000000028 0x21000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h151
  · intro e0 bit; exact h156
  · intro e0 e1 bit; exact h157
private theorem h159 : ¬Fits 101 0x1fffffffffffffffffffffffc0 0x37600000000000000000000000 0x28000000000000000000000000 0x21000000000000000000000000 := by
  apply split (p:=96) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h158
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h160 : ¬Fits 101 0x1fffffffffffffffffffffffe0 0x37600000000000000000000000 0x28000000000000000000000000 0x20000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h142
  · intro e0 bit; exact h150
  · intro e0 e1 bit; exact h159
private theorem h161 : ¬Fits 101 0x1d7fffffffffffffffffffff20 0x36fdb000000000000000000000 0x2a800000000000000000000000 0x20000000000000000000000050 := by
  exact walk_sound 93 _ _ _ _ 0x16971e68d8a2084994383481e1c84a8c1420c9c108190d1888e08623070948709993630519604881c3444b1d2074ba61c2841c2e951131214d0c32b8e0e5878b8d56b4e2e6220e975c386912254e211c20b1d307862528695ae1c40c9b385cf2b30596a938754263a8090b 0 (by decide +kernel) 101
private theorem h162 : ¬Fits 101 0x1d7fffffffffffffffffffff20 0x36d80000000000000000000000 0x2ad50000000000000000000000 0x20000000000000000000000050 := by
  exact walk_sound 93 _ _ _ _ 0x5a6c99b3c3479e322ca29223c62e4048d9c36446202050f0f3e4d1161e302883258c122c6d60f18b0ca54280b1c324119b28848983e40c212c3c58a2ebd10f40687933ca481d623190b10588942e88990248cc194c793b11628689 0 (by decide +kernel) 101
private theorem h163 : ¬Fits 101 0x1d3fffffffffffffffffffff00 0x37fec000000000000000000000 0x2a8000000000000000000000aa 0x20400000000000000000000050 := by
  exact walk_sound 91 _ _ _ _ 0x305e70f891a70d8930bc80c1e787183c34e95425060a4470718623c68916b8b8f5c7478a505cc1f1e685891874d8d32c068b3ac06b2143071f2650f8f42c898c423cb9c4630520427d88f163509b6280808 0 (by decide +kernel) 101
private theorem h164 : ¬Fits 101 0x1d3fffffffffffffffffffff00 0x36d80000000000000000000000 0x2a8000000000000000000000aa 0x21420000000000000000000052 := by
  exact walk_sound 91 _ _ _ _ 0x2f1a6108c3084794627069e34487ae403cd18242c52d5c7458c5a7079a624058e566091c5a4472138a498e16299202274c911478d8a3cc490e162581b1a7859c5a4479e2ca898f34a482d182c4a930505302c40f1a123ce9f12818901a2ce1e16599121e70fb23630508 0 (by decide +kernel) 101
private theorem h165 : ¬Fits 101 0x1d3fffffffffffffffffffff20 0x36d80000000000000000000000 0x2a8000000000000000000000aa 0x20400000000000000000000050 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h163
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h164
private theorem h166 : ¬Fits 101 0x1d7fffffffffffffffffffff20 0x36d80000000000000000000000 0x2a800000000000000000000000 0x20400000000000000000000050 := by
  apply split (p:=94) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h165
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h167 : ¬Fits 101 0x1d7fffffffffffffffffffffa0 0x36d80000000000000000000000 0x2a800000000000000000000000 0x20000000000000000000000050 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h161
  · intro e0 bit; exact h162
  · intro e0 e1 bit; exact h166
private theorem h168 : ¬Fits 101 0x1dffffffffffffffffffffffa0 0x36d80000000000000000000000 0x2a800000000000000000000000 0x20000000000000000000000010 := by
  apply split (p:=95) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h167
private theorem h169 : ¬Fits 101 0x1dfffffffffffffffffffffea0 0x36360000000000000000000000 0x2aaa0000000000000000000000 0x20000000000000000000000010 := by
  exact walk_sound 94 _ _ _ _ 0x4e611953e6578f1a2c28720aca2742613942e50b961e2cea90ac49a424bc5a5405089b3c7cb2c3050509367469d564859d603d80e14b4f9b5e2c68538c86b11c78c2f42145074250bad3c3caa22e90a8d166502e3450b28604cda72e2848c 0 (by decide +kernel) 101
private theorem h170 : ¬Fits 101 0x1dfffffffffffffffffffffea0 0x36000000000000000000000000 0x2aaaaa00000000000000000000 0x20000000000000000000000010 := by
  exact walk_sound 94 _ _ _ _ 0x88c933890a0b32645a15e606893a7121a1e6d78f1a31917626179a2a4528b32acaaf36852a23cc0f0b0a68c8b0ea53134674d1f50304b00a24da51290daa2444a10 0 (by decide +kernel) 101
private theorem h171 : ¬Fits 101 0x1dfffffffffffffffffffffea0 0x36000000000000000000000000 0x2aaa0000000000000000000000 0x20200000000000000000000010 := by
  exact walk_sound 94 _ _ _ _ 0x171760c571b1c2d81b1a6ce92163139a247508b1470c8a36bc88b1c258141c7c81b3a8459b2080b0b1228f1c362d09140585893651195163ccaf1a2450c0ebcd10348058e566889e5e4070936804993a2c5165e4578b1c3162e404ccaf283122f428179828c0b92126cf8e32b89891640385 0 (by decide +kernel) 101
private theorem h172 : ¬Fits 101 0x1dffffffffffffffffffffffa0 0x36000000000000000000000000 0x2aaa0000000000000000000000 0x20000000000000000000000010 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h169
  · intro e0 bit; exact h170
  · intro e0 e1 bit; exact h171
private theorem h173 : ¬Fits 101 0x1d7fffffffffffffffffffff00 0x366c000000000000000000006c 0x2bd40000000000000000000000 0x20800000000000000000000010 := by
  exact walk_sound 92 _ _ _ _ 0x159a2660e8d18b0f1d543c889366481d188189110918183c68d0d40787091ec4f0f2e60a084280da6223860a5454a19382861a3e30caa24286b14034d292c40f1e147180f1820c1c1c7588c1475691106cf8832b880c1c64faf343448b 0 (by decide +kernel) 101
private theorem h174 : ¬Fits 101 0x1d7fffffffffffffffffffff00 0x3600000000000000000000006c 0x2bd7a800000000000000000000 0x20800000000000000000000010 := by
  exact walk_sound 92 _ _ _ _ 0xc0c11403ce1b145d69016353172a89010147d8111c20f1b362903116c18891e7d8163471921229489332ac90f103581c342c829324ce9624344993e44f8f3e54709267cfb1242050c 0 (by decide +kernel) 101
private theorem h175 : ¬Fits 101 0x1d7fffffffffffffffffffff00 0x3600000000000000000000006c 0x2bd40000000000000000000000 0x20c10000000000000000000010 := by
  exact walk_sound 92 _ _ _ _ 0x60755162070595266c91c36306ab2e4cc9c184052f3048e191638e2016598151c284312a44d141e38f2110657101628d231e5d810147d48f5c2868c5cb100f1a6852b2a44f1f20bceb222296a032b478c38815171a20589 0 (by decide +kernel) 101
private theorem h176 : ¬Fits 101 0x1d7fffffffffffffffffffff80 0x3600000000000000000000006c 0x2bd40000000000000000000000 0x20800000000000000000000010 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h173
  · intro e0 bit; exact h174
  · intro e0 e1 bit; exact h175
private theorem h177 : ¬Fits 101 0x1d7fffffffffffffffffffff00 0x366c000000000000000000006c 0x2a800000000000000000000000 0x21840000000000000000000010 := by
  exact walk_sound 92 _ _ _ _ 0xb9631526882c304852f3a3c6aa363cbb0243559c2668d8c1a2171b2880e0c1a74f1e148161218205af2848ca21434c211a590941e3979e2ac878d287c91d2aa89081470baa4444589 0 (by decide +kernel) 101
private theorem h178 : ¬Fits 101 0x1d7fffffffffffffffffffff00 0x3600000000000000000000006c 0x2ad50000000000000000000000 0x21840000000000000000000010 := by
  exact walk_sound 92 _ _ _ _ 0x64bca9d1c35298285d8111e312152480e0920785b224305304040c1e2230e2118617941a24e9d12697921a697a03a2c508 0 (by decide +kernel) 101
private theorem h179 : ¬Fits 101 0x1d7fffffffffffffffffffff00 0x3600000000000000000000006c 0x2a800000000000000000000000 0x21c70800000000000000000010 := by
  exact walk_sound 92 _ _ _ _ 0x2f646cab23648c08608079b3e28d1b22205af3840e1728394942a61591242062f3038d9e183d59c20696141c2181c2469591206d00b30bc88f10297af343c51a363c6ac3a3ce1222405ae344cf1a1c3cd9e18898122028409 0 (by decide +kernel) 101
private theorem h180 : ¬Fits 101 0x1d7fffffffffffffffffffff80 0x3600000000000000000000006c 0x2a800000000000000000000000 0x21840000000000000000000010 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h177
  · intro e0 bit; exact h178
  · intro e0 e1 bit; exact h179
private theorem h181 : ¬Fits 101 0x1d7fffffffffffffffffffffa0 0x3600000000000000000000006c 0x2a800000000000000000000000 0x20800000000000000000000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h176
  · intro e0 e1 bit; exact h180
private theorem h182 : ¬Fits 101 0x1dffffffffffffffffffffffa0 0x36000000000000000000000000 0x2a800000000000000000000000 0x20800000000000000000000010 := by
  apply split (p:=95) (by decide)
  · intro bit; exact h181
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h183 : ¬Fits 101 0x1dffffffffffffffffffffffe0 0x36000000000000000000000000 0x2a800000000000000000000000 0x20000000000000000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h168
  · intro e0 bit; exact h172
  · intro e0 e1 bit; exact h182
private theorem h184 : ¬Fits 101 0x1fffffffffffffffffffffffe0 0x36000000000000000000000000 0x2a800000000000000000000000 0x20000000000000000000000000 := by
  apply split (p:=97) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h183
private theorem h185 : ¬Fits 101 0x1dfffffffffffffffffffffb80 0x37ffffb0000000000000000000 0x28000000000000000000000014 0x22000000000000000000000000 := by
  exact walk_sound 93 _ _ _ _ 0x554a52e6081626a1396248cc2b527c6202c6d12e2440fa34e793a9387d014 0 (by decide +kernel) 101
private theorem h186 : ¬Fits 101 0x1dfffffffffffffffffffffb80 0x37fec000000000000000000000 0x280a0000000000000000000014 0x22000000000000000000000000 := by
  exact walk_sound 93 _ _ _ _ 0x1b1a84aa7524d318426cb2d3e809083654e192060fab20a8a121c54b292650d1f4a614941c5ce2f306ce22585840c 0 (by decide +kernel) 101
private theorem h187 : ¬Fits 101 0x1dfffffffffffffffffffffb80 0x37fec000000000000000000000 0x28000000000000000000000014 0x22088000000000000000000000 := by
  exact walk_sound 93 _ _ _ _ 0x253ea480f3688d1f3670da7384072164c4b963084d26284061548354af367092320c4c144e8cb172c40aa05250d194438608 0 (by decide +kernel) 101
private theorem h188 : ¬Fits 101 0x1dffffffffffffffffffffff80 0x37fec000000000000000000000 0x28000000000000000000000014 0x22000000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h185
  · intro e0 bit; exact h186
  · intro e0 e1 bit; exact h187
private theorem h189 : ¬Fits 101 0x1d5ffffffffffffffffffffe80 0x37b7b000000000000000000000 0x28a00000000000000000000014 0x22000000000000000000000154 := by
  exact walk_sound 91 _ _ _ _ 0x293e44e161e34c9a246589414386983648ca4624061a1e84a0e3a691231a2c39e1cc0c9d1444e1b14593141c30e0f3078a953c3d7911a1cf9a527d690285ce2d2828d96447c9322030fb0626d49c2864c1c4280f1620288963c750a04270709 0 (by decide +kernel) 101
private theorem h190 : ¬Fits 101 0x1d5ffffffffffffffffffffe80 0x37b00000000000000000000000 0x28a8a000000000000000000014 0x22000000000000000000000154 := by
  exact walk_sound 91 _ _ _ _ 0xb0f901860c1416acd923264a07361d9101884b2c281d0ad1eb438d162569a1a7ce0e164ceab3438db11e2c48e2058f9164bcda1406109e1ab559d4448da85c68a0c32953994038ba4566891b444cc1232a8c2b183880a 0 (by decide +kernel) 101
private theorem h191 : ¬Fits 101 0x1d5fffffffffffffffffffff80 0x37b00000000000000000000000 0x28a00000000000000000000014 0x22000000000000000000000154 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h189
  · intro e0 bit; exact h190
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h192 : ¬Fits 101 0x1ddfffffffffffffffffffff80 0x37b00000000000000000000000 0x28a00000000000000000000014 0x22000000000000000000000110 := by
  apply split (p:=95) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h191
private theorem h193 : ¬Fits 101 0x1dffffffffffffffffffffff80 0x37b00000000000000000000000 0x28a00000000000000000000014 0x22000000000000000000000000 := by
  apply split (p:=93) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h192
private theorem h194 : ¬Fits 101 0x1d7ffffffffffffffffffffd80 0x37bbd800000000000000000000 0x28000000000000000000000054 0x22880000000000000000000000 := by
  exact walk_sound 92 _ _ _ _ 0x9a556752122a5cf2f3830ca05a711a2524861042c98a73c614a53471712184c8984464b9c2660b0b5668508 0 (by decide +kernel) 101
private theorem h195 : ¬Fits 101 0x1d7ffffffffffffffffffffd80 0x37b00000000000000000000000 0x28140000000000000000000054 0x22880000000000000000000000 := by
  exact walk_sound 92 _ _ _ _ 0x5470f1b627888722c518d3a7068f545cb19623c68b16c0f0d446480f305871534406ab3e4980e161d49e604058a5a6859a342c79e303ccab16446b1342cc9c1634f1c1a71513163101154505a95cc90902ab0f0b1e283ab3a44c9b1e5971416357112674f0f3abc90c146ce113abc80e56798123a6579f142c388 0 (by decide +kernel) 101
private theorem h196 : ¬Fits 101 0x1d7ffffffffffffffffffffd80 0x37b00000000000000000000000 0x28000000000000000000000054 0x22994400000000000000000000 := by
  exact walk_sound 92 _ _ _ _ 0xe255ca8e13348469a464092d545c88a543c9ad34406323a51010323878832bcf92346890e169ce8f307480d4c4cc11426480b4e64b1438485153c5d313222c407 0 (by decide +kernel) 101
private theorem h197 : ¬Fits 101 0x1d7fffffffffffffffffffff80 0x37b00000000000000000000000 0x28000000000000000000000054 0x22880000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h194
  · intro e0 bit; exact h195
  · intro e0 e1 bit; exact h196
private theorem h198 : ¬Fits 101 0x1dffffffffffffffffffffff80 0x37b00000000000000000000000 0x28000000000000000000000014 0x22880000000000000000000000 := by
  apply split (p:=95) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h197
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h199 : ¬Fits 101 0x1dffffffffffffffffffffffc0 0x37b00000000000000000000000 0x28000000000000000000000014 0x22000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h188
  · intro e0 bit; exact h193
  · intro e0 e1 bit; exact h198
private theorem h200 : ¬Fits 101 0x1dbfffffffffffffffffffff00 0x36fdb000000000000000000000 0x29400000000000000000000014 0x22000000000000000000000088 := by
  exact walk_sound 92 _ _ _ _ 0x159d1cac98f386c70a1674d0e36c098b18b89945c88620644c51d1ea4a0a3e655211a2c4232c44c9f18398952e654941a2d4992a68b0d16797901828f11347c41d64407af3c3ccb02638f1d6084909 0 (by decide +kernel) 101
private theorem h201 : ¬Fits 101 0x1dbfffffffffffffffffffff00 0x366c0000000000000000000000 0x29e50000000000000000000014 0x22000000000000000000000088 := by
  exact walk_sound 92 _ _ _ _ 0x22b89313c61298247d0091c2949b2284d111858c103088a8f142d0b0364cf9d1c7570f1230d2c62344962e44c262638d0e3c584b01a28588 0 (by decide +kernel) 101
private theorem h202 : ¬Fits 101 0x1dbfffffffffffffffffffff00 0x366c0000000000000000000000 0x29400000000000000000000014 0x2288000000000000000000008a := by
  exact walk_sound 92 _ _ _ _ 0x62bd4932450e8b306c611526ce135cc0e8e3a5588f1a2c4b15e7479c166480c4478aaf203112c202c48a607489f387460d566471f1a7d80f1624c191a7580c2078e1b1c8988e1264dae3c3c508 0 (by decide +kernel) 101
private theorem h203 : ¬Fits 101 0x1dbfffffffffffffffffffff40 0x366c0000000000000000000000 0x29400000000000000000000014 0x22000000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h200
  · intro e0 bit; exact h201
  · intro e0 e1 bit; exact h202
private theorem h204 : ¬Fits 101 0x1dffffffffffffffffffffff40 0x366c0000000000000000000000 0x29400000000000000000000014 0x22000000000000000000000000 := by
  apply split (p:=94) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h203
private theorem h205 : ¬Fits 101 0x1dfffffffffffffffffffffe40 0x36360000000000000000000000 0x29528000000000000000000014 0x22000000000000000000000000 := by
  exact walk_sound 93 _ _ _ _ 0x122720b90154a6081f1e2d0902e7869f42c488b189181e1c44f954a5050d625cd1146ac5ad1438609 0 (by decide +kernel) 101
private theorem h206 : ¬Fits 101 0x1dfffffffffffffffffffffe40 0x36000000000000000000000000 0x297bd280000000000000000014 0x22000000000000000000000000 := by
  exact walk_sound 93 _ _ _ _ 0x48d933c6460e34685992e40506327c721322c317445183114306a42e59227224cb175eb58b06494e18407c79028b939a1e29315227c58c6444a8e445c9203e711922018689 0 (by decide +kernel) 101
private theorem h207 : ¬Fits 101 0x1dfffffffffffffffffffffe40 0x36000000000000000000000000 0x29528000000000000000000014 0x22220000000000000000000000 := by
  exact walk_sound 93 _ _ _ _ 0x2d5e48d8f1cb4f933c5480a1ac0e933a6080b387471b604858a0ca0c8f3a457a036bc90e1468f0a2684b8d34c16983a30589 0 (by decide +kernel) 101
private theorem h208 : ¬Fits 101 0x1dffffffffffffffffffffff40 0x36000000000000000000000000 0x29528000000000000000000014 0x22000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h205
  · intro e0 bit; exact h206
  · intro e0 e1 bit; exact h207
private theorem h209 : ¬Fits 101 0x1dffffffffffffffffffffff40 0x36000000000000000000000000 0x29400000000000000000000014 0x22440000000000000000000000 := by
  exact walk_sound 94 _ _ _ _ 0x3c74ea062748a1363461f2c50a9f1870e0c32a898916407b0488082b2e50c1424305aa3848ca72840d991c6979018204ad323169e222cc1d267d8101238b2f3a40f11464870c328871b5430889102969660c47174234e0c5e7c61e303068b547089836487173a40db0243848a4858a2234487993a30eac20344993a30e272238fad2c607191628406 0 (by decide +kernel) 101
private theorem h210 : ¬Fits 101 0x1dffffffffffffffffffffffc0 0x36000000000000000000000000 0x29400000000000000000000014 0x22000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h204
  · intro e0 bit; exact h208
  · intro e0 e1 bit; exact h209
private theorem h211 : ¬Fits 101 0x1dfffffffffffffffffffffdc0 0x361b0000000000000000000000 0x28000000000000000000000014 0x23100000000000000000000000 := by
  exact walk_sound 94 _ _ _ _ 0xc9414242cd2222350122a8479e2490a0d162141b2868e0f225d8913c9480e18293992688a921e786a12a40e0d623c50b5280799363c71f32391ae1e345ad3244c2c24307a05e4059c3030c9c1ac0a0614c109048b890d56547162e503203e556120c2ce902e2c717582c60a384cd263c3c407 0 (by decide +kernel) 101
private theorem h212 : ¬Fits 101 0x1dfffffffffffffffffffffdc0 0x36000000000000000000000000 0x28140000000000000000000014 0x23100000000000000000000000 := by
  exact walk_sound 94 _ _ _ _ 0xc583260688873e44a9b343c80b5c708a0289cb0d1e29820246108c3a9490e1aa0d9432c088c38c461f5c3c70710c0f1f1440b1918593921c3581f1c74ba6202c61e3238e2e202c5074a68b1b3c1c6183434b30244059d6245630526079e18518181ab8f9016b4e922ea890d1c28406 0 (by decide +kernel) 101
private theorem h213 : ¬Fits 101 0x1dfffffffffffffffffffffdc0 0x36000000000000000000000000 0x28000000000000000000000014 0x23118800000000000000000000 := by
  exact walk_sound 94 _ _ _ _ 0x2a3452f5ea8bb03080f8d2e6582d346d61c1e60c8a366850c1ac8b0f2c5c90a38c469b2ec468a182cc2d3840e1e223ce9d1a6cfac164060e 0 (by decide +kernel) 101
private theorem h214 : ¬Fits 101 0x1dffffffffffffffffffffffc0 0x36000000000000000000000000 0x28000000000000000000000014 0x23100000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h211
  · intro e0 bit; exact h212
  · intro e0 e1 bit; exact h213
private theorem h215 : ¬Fits 101 0x1dffffffffffffffffffffffe0 0x36000000000000000000000000 0x28000000000000000000000014 0x22000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h199
  · intro e0 bit; exact h210
  · intro e0 e1 bit; exact h214
private theorem h216 : ¬Fits 101 0x1fffffffffffffffffffffffe0 0x36000000000000000000000000 0x28000000000000000000000000 0x22000000000000000000000000 := by
  apply split (p:=97) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h215
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h217 : ¬Fits 101 0x1ffffffffffffffffffffffff0 0x36000000000000000000000000 0x28000000000000000000000000 0x20000000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h160
  · intro e0 bit; exact h184
  · intro e0 e1 bit; exact h216
private theorem h218 : ¬Fits 101 0x1effffffffffffffffffffff10 0x31e78c00000000000000000000 0x2d000000000000000000000000 0x20000000000000000000000020 := by
  exact walk_sound 94 _ _ _ _ 0x2d3c30f13267c8214c4c88e5c908a35e5091f2cb89b23224419586c69a363499a6448a0428b849b505868e4c74d922a50a1a24bcb8a5ab990c127931046a48132e64d214a7070b 0 (by decide +kernel) 101
private theorem h219 : ¬Fits 101 0x1effffffffffffffffffffff10 0x31c60000000000000000000000 0x2d5a0000000000000000000000 0x20000000000000000000000020 := by
  exact walk_sound 94 _ _ _ _ 0x16206240d2c1cbc69f3a61084629471e1a2c41134a87aa38596962e2d1962a7ca1a1c7cc1514253b03e38e2a283c404545c9a1403481c34bc98b2a849944458691504d128302848c 0 (by decide +kernel) 101
private theorem h220 : ¬Fits 101 0x1effffffffffffffffffffff10 0x31c60000000000000000000000 0x2d000000000000000000000000 0x20400000000000000000000020 := by
  exact walk_sound 94 _ _ _ _ 0x2f3e40a0b30c0f8f18a4d13467070d1450d92326480d3e7491f644068a1284a913e40920428c88e1e70f0c32c098d368581c162442f3a38da11c312142a70a0e222109632697121c61813603868b5270d0b368068f586089f3a685101070b9036bc80f3070c8a603858c28688143e3c51a323113022285aa2840d131c450982275612162129f32c0b303434484 0 (by decide +kernel) 101
private theorem h221 : ¬Fits 101 0x1effffffffffffffffffffff90 0x31c60000000000000000000000 0x2d000000000000000000000000 0x20000000000000000000000020 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h218
  · intro e0 bit; exact h219
  · intro e0 e1 bit; exact h220
private theorem h222 : ¬Fits 101 0x1e7ffffffffffffffffffffe90 0x31b18000000000000000000000 0x2db40000000000000000000000 0x20000000000000000000000060 := by
  exact walk_sound 93 _ _ _ _ 0x3e94a0458c090f1a28fae4e6c98d4c40a1c222cd9c1e5560f28396982884e0c1e68b123ebc60d0ec0f0f306470c3e7461f2c4838a4044b1e1e78eae2634f985250622283178d0e60c112c794a9403c589 0 (by decide +kernel) 101
private theorem h223 : ¬Fits 101 0x1e7ffffffffffffffffffffe90 0x31800000000000000000000000 0x2dbdb400000000000000000000 0x20000000000000000000000060 := by
  exact walk_sound 93 _ _ _ _ 0x94d12386478e464ca1e1469793161cb1b206d78e1e797983228b871860e965a5c58f36a480c349cda7427091660c0c17228d026627100e288490f2c858a2643898d 0 (by decide +kernel) 101
private theorem h224 : ¬Fits 101 0x1e7ffffffffffffffffffffe90 0x31800000000000000000000000 0x2db40000000000000000000000 0x20200000000000000000000060 := by
  exact walk_sound 93 _ _ _ _ 0x1699387cf112a7460b5e7879c3a34704426899c403059e304102a1c306a9363d71926315a42270d101674e8e40c868b18104b02e50f321c48e0c307059d1e84b8c1c10e98227ce8d2c7550f1c25498544d88d162892b382cd991e44e9d3e2cf175040684427d7311a2460d3848daf2e3d12f3c8179a186521622518991e6cd8d209ca132ca8a0d3a8580f182c507 0 (by decide +kernel) 101
private theorem h225 : ¬Fits 101 0x1e7fffffffffffffffffffff90 0x31800000000000000000000000 0x2db40000000000000000000000 0x20000000000000000000000060 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h222
  · intro e0 bit; exact h223
  · intro e0 e1 bit; exact h224
private theorem h226 : ¬Fits 101 0x1effffffffffffffffffffff90 0x31800000000000000000000000 0x2db40000000000000000000000 0x20000000000000000000000020 := by
  apply split (p:=95) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h225
private theorem h227 : ¬Fits 101 0x1e7fffffffffffffffffffff00 0x33ff3000000000000000000000 0x2d00000000000000000000005a 0x20800000000000000000000020 := by
  exact walk_sound 92 _ _ _ _ 0x325a8489a4240e9a1a2451b403cd171e24f1b203990f10317213a4101e289c88f1ac0c932cbc90f3a74628644040a2e709b22a58e9b40290af1839024647c90b 0 (by decide +kernel) 101
private theorem h228 : ¬Fits 101 0x1e7fffffffffffffffffffff00 0x33980000000000000000000000 0x2d5a000000000000000000005a 0x20800000000000000000000020 := by
  exact walk_sound 92 _ _ _ _ 0x3e50f0b3eac88d3ac09b03a610942c4cb141e3119d266508b187cf0f365080b1a2581c2870d8c1a70f913ac878d1064d903e7501d16809a3242c41c643d031283048a 0 (by decide +kernel) 101
private theorem h229 : ¬Fits 101 0x1e7fffffffffffffffffffff00 0x33980000000000000000000000 0x2d00000000000000000000005a 0x20c10000000000000000000020 := by
  exact walk_sound 92 _ _ _ _ 0xc171d16a0d111eb0d91526089e2e506092ebcd8b407c58c1ab4d991c3d49328ace9116a869722acb0f34848164e4460b12a0e913a78d3220245a03a24eb2242c60a5644b19322c6213aac88c1c685174638d2f202cc3120b868c5668a0a12b4d0e346098f4470c1a1c30ead643c48a3a6471b643861d303d6b21a28588 0 (by decide +kernel) 101
private theorem h230 : ¬Fits 101 0x1e7fffffffffffffffffffff80 0x33980000000000000000000000 0x2d00000000000000000000005a 0x20800000000000000000000020 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h227
  · intro e0 bit; exact h228
  · intro e0 e1 bit; exact h229
private theorem h231 : ¬Fits 101 0x1e7ffffffffffffffffffffb80 0x318c6000000000000000000000 0x2d00000000000000000000005a 0x22880000000000000000000022 := by
  exact walk_sound 92 _ _ _ _ 0x2f2c34c9f2238c9c1c7cb901230f8e2a8859f1670b8e185cf1030bc70f12216972670a901c64f903ebc80d1278a991e5d00c32bc7106450407 0 (by decide +kernel) 101
private theorem h232 : ¬Fits 101 0x1e7ffffffffffffffffffffb80 0x31800000000000000000000000 0x2d0b400000000000000000005a 0x22880000000000000000000022 := by
  exact walk_sound 92 _ _ _ _ 0xb4e0f626880c386891a1a7ca8c103921924718912074d883abc98e181ca9c226d00b0e80d0c3aa488d10816963834bad3c2cf1d0e40e1c16594121e20709 0 (by decide +kernel) 101
private theorem h233 : ¬Fits 101 0x1e7ffffffffffffffffffffb80 0x31800000000000000000000000 0x2d00000000000000000000005a 0x2288a200000000000000000022 := by
  exact walk_sound 92 _ _ _ _ 0x408109c5a8089b362c7a43040d9b123c6b03a48d1d2420e1e106d7910e68e073890988123569f206cd911668e0c3e1ce28243c48e 0 (by decide +kernel) 101
private theorem h234 : ¬Fits 101 0x1e7fffffffffffffffffffff80 0x31800000000000000000000000 0x2d00000000000000000000005a 0x22880000000000000000000022 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h231
  · intro e0 bit; exact h232
  · intro e0 e1 bit; exact h233
private theorem h235 : ¬Fits 101 0x1e7fffffffffffffffffffff90 0x31800000000000000000000000 0x2d00000000000000000000005a 0x20800000000000000000000020 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h230
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h234
private theorem h236 : ¬Fits 101 0x1effffffffffffffffffffff90 0x31800000000000000000000000 0x2d000000000000000000000000 0x20800000000000000000000020 := by
  apply split (p:=95) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h235
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h237 : ¬Fits 101 0x1effffffffffffffffffffffd0 0x31800000000000000000000000 0x2d000000000000000000000000 0x20000000000000000000000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h221
  · intro e0 bit; exact h226
  · intro e0 e1 bit; exact h236
private theorem h238 : ¬Fits 101 0x1fffffffffffffffffffffffd0 0x31800000000000000000000000 0x2d000000000000000000000000 0x20000000000000000000000000 := by
  apply split (p:=96) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h237
private theorem h239 : ¬Fits 101 0x1f9ffffffffffffffffffffe50 0x30706000000000000000000000 0x2d680000000000000000000000 0x20000000000000000000000180 := by
  exact walk_sound 93 _ _ _ _ 0xbd7192230b9b1659892183551522ace8d2c6469c583058e0874f0c365060b3ebc5af183452e3448d1a1c2cc9b2465514163179e2484a8f3aa872d163451f1858e1136c8a0b3a6071a403589614103313e3ccaa2e3d7a3263179a325171f36a46112030c18246cf92583c8992a7869c5c38799286c7a1325522c625d12c6444509 0 (by decide +kernel) 101
private theorem h240 : ¬Fits 101 0x1f9ffffffffffffffffffffe50 0x30600000000000000000000000 0x2d6d6800000000000000000000 0x20000000000000000000000180 := by
  exact walk_sound 93 _ _ _ _ 0xa4c0e26749044a6c925283c59c4850f2d164861a3a30cae204cfae36758201cc90980c3c889565c79f1a4c59f4c64fb1263462a1cacb2b3e78c303a7caae38518af22695961cb8f9516c0e9a4e112af262c90a 0 (by decide +kernel) 101
private theorem h241 : ¬Fits 101 0x1f9fffffffffffffffffffff50 0x30600000000000000000000000 0x2d680000000000000000000000 0x20000000000000000000000180 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h239
  · intro e0 bit; exact h240
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h242 : ¬Fits 101 0x1fdfffffffffffffffffffff50 0x30600000000000000000000000 0x2d680000000000000000000000 0x20000000000000000000000100 := by
  apply split (p:=94) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h241
private theorem h243 : ¬Fits 101 0x1fffffffffffffffffffffff50 0x30600000000000000000000000 0x2d680000000000000000000000 0x20000000000000000000000000 := by
  apply split (p:=93) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h242
private theorem h244 : ¬Fits 101 0x1fffffffffffffffffffffbf50 0x3000c000000000000000000000 0x2d7ad000000000000000000000 0x20000000000000000000000000 := by
  exact walk_sound 95 _ _ _ _ 0x4d02f20912125ea8f1014216303630f8b0c84b242e2852e32613173060c94142570b0c104915e20c273e7959d44613944c4480f 0 (by decide +kernel) 101
private theorem h245 : ¬Fits 101 0x1fffffffffffffffffffffbf50 0x30000000000000000000000000 0x2d7af5eb400000000000000000 0x20000000000000000000000000 := by
  exact walk_sound 95 _ _ _ _ 0xab04284cb25ec5822343caa14420a2e2430f2512b562b36c489252acaaa183d30b58116ac54106ab4840a9334a96123cace9c 0 (by decide +kernel) 101
private theorem h246 : ¬Fits 101 0x1fffffffffffffffffffffbf50 0x30000000000000000000000000 0x2d7ad000000000000000000000 0x20008000000000000000000000 := by
  exact walk_sound 95 _ _ _ _ 0xa09526851962605a52889788366d0ae341061d5478e8f4c7d2a130489a00cb8e2864bcc9a18259180c50b8a084480d 0 (by decide +kernel) 101
private theorem h247 : ¬Fits 101 0x1fffffffffffffffffffffff50 0x30000000000000000000000000 0x2d7ad000000000000000000000 0x20000000000000000000000000 := by
  apply split (p:=14) (by decide)
  · intro bit; exact h244
  · intro e0 bit; exact h245
  · intro e0 e1 bit; exact h246
private theorem h248 : ¬Fits 101 0x1fbfffffffffffffffffffff10 0x300000000000000000000000c0 0x2dfda000000000000000000000 0x20400000000000000000000000 := by
  exact walk_sound 94 _ _ _ _ 0x8571e2070e0d2c9cb8e1ebca973cbca8e30b8b22604078830591902ea8c1148792ac3464fa93e4d09e1e7820b3078b994c4c68c2468d8d62748a01610fa1525058c466969e38a8f102e685911c90e94406c80c3468899465070d4e588175a3c89c2c3190e1a10509 0 (by decide +kernel) 101
private theorem h249 : ¬Fits 101 0x1fbfffffffffffffffffffff10 0x300000000000000000000000c0 0x2d680000000000000000000000 0x20c10000000000000000000000 := by
  exact walk_sound 94 _ _ _ _ 0x12985c747175c5c991566072d287482b2a44a2b224840f40bce103845396203c49e24acc103270ba0302c899266491c583981748c4c292a8848d18a4b983650888346c8175a444092088a2b24251282e8c68c526480d626c7a7623442c2ac8409182d81c1a70e951cb8f8d34648093cb498c16c148e2e3d7182064d8e18a901354547093270719544049832a8e8d162020a 0 (by decide +kernel) 101
private theorem h250 : ¬Fits 101 0x1fbfffffffffffffffffffff50 0x300000000000000000000000c0 0x2d680000000000000000000000 0x20400000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h248
  · intro e0 e1 bit; exact h249
private theorem h251 : ¬Fits 101 0x1fffffffffffffffffffffff50 0x30000000000000000000000000 0x2d680000000000000000000000 0x20400000000000000000000000 := by
  apply split (p:=94) (by decide)
  · intro bit; exact h250
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h252 : ¬Fits 101 0x1fffffffffffffffffffffffd0 0x30000000000000000000000000 0x2d680000000000000000000000 0x20000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h243
  · intro e0 bit; exact h247
  · intro e0 e1 bit; exact h251
private theorem h253 : ¬Fits 101 0x1e3fffffffffffffffffffff00 0x30e18000000000000000000030 0x2fd00000000000000000000000 0x210000000000000000000000c6 := by
  exact walk_sound 91 _ _ _ _ 0x2d485880c327480d5e508152c4851e584c58e54c981e2034a9c2069693143969e2260c911658f8b2c8c81214216152660c1016b501a584458c5878b2c1c30e311e344173448e1c1030a2b3075893102cf1916716101c68d0c325098824651b13434509 0 (by decide +kernel) 101
private theorem h254 : ¬Fits 101 0x1e3fffffffffffffffffffff00 0x30c00000000000000000000030 0x2fdfa000000000000000000000 0x210000000000000000000000c6 := by
  exact walk_sound 91 _ _ _ _ 0x5c74819442859a3e28e151e2c61c3e30e2f1e28d1b185d2ac643840d4e6c8ac40310af62386a13abd01e5e58896443053242593111a2c7ae3c3cb11244d891184151824595921a78f2e2030589 0 (by decide +kernel) 101
private theorem h255 : ¬Fits 101 0x1e3fffffffffffffffffffff80 0x30c00000000000000000000030 0x2fd00000000000000000000000 0x210000000000000000000000c6 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h253
  · intro e0 bit; exact h254
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h256 : ¬Fits 101 0x1ebfffffffffffffffffffff80 0x30c00000000000000000000030 0x2fd00000000000000000000000 0x21000000000000000000000084 := by
  apply split (p:=95) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h255
private theorem h257 : ¬Fits 101 0x1effffffffffffffffffffff80 0x30c00000000000000000000030 0x2fd00000000000000000000000 0x21000000000000000000000000 := by
  apply split (p:=94) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h256
private theorem h258 : ¬Fits 101 0x1effffffffffffffffffffff80 0x30000000000000000000000030 0x2fff4000000000000000000000 0x21000000000000000000000000 := by
  exact walk_sound 94 _ _ _ _ 0x7b0383920e3484f900e310152848f8c386090d10a8d91424c90d44b09974c8580f1c253a62471498268d21d2e710075e787a0405961520514962e8cc111284a2c223039b3a38b282230413507979b3480e93364900e3a608081a90d102c748b23838c2c1e3439c3420a1c1e1ce2424857081a3058a 0 (by decide +kernel) 101
private theorem h259 : ¬Fits 101 0x1e7ffffffffffffffffffffd80 0x30180000000000000000000070 0x2fd00000000000000000000000 0x21840000000000000000000000 := by
  exact walk_sound 92 _ _ _ _ 0x182f2c30f0a5a3891d184171d2670b2920445303c351b122385b12060e8f36c088c607891e24a878e186cb0d28c898e307460e5e3c50b10b4819267841962347a940c102018585b05c8860a56689165c3c50d504cd9d1c796111a2d5142270e8e18b110a567861b20c078d60686a4383461f2eb860e2e6071054605321e2c407 0 (by decide +kernel) 101
private theorem h260 : ¬Fits 101 0x1e7ffffffffffffffffffffd80 0x30000000000000000000000070 0x2fd7e800000000000000000000 0x21840000000000000000000000 := by
  exact walk_sound 92 _ _ _ _ 0x294444f1c2034e1d36a0a941c6900e28a0a8f4095593307058a 0 (by decide +kernel) 101
private theorem h261 : ¬Fits 101 0x1e7ffffffffffffffffffffd80 0x30000000000000000000000070 0x2fd00000000000000000000000 0x2194c200000000000000000000 := by
  exact walk_sound 92 _ _ _ _ 0x1a14c111034c0e92227191f2068d9018b968f262ca9b646c58e607881e62407871a6189a2088ea01430d172468aac2828688 0 (by decide +kernel) 101
private theorem h262 : ¬Fits 101 0x1e7fffffffffffffffffffff80 0x30000000000000000000000070 0x2fd00000000000000000000000 0x21840000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h259
  · intro e0 bit; exact h260
  · intro e0 e1 bit; exact h261
private theorem h263 : ¬Fits 101 0x1effffffffffffffffffffff80 0x30000000000000000000000030 0x2fd00000000000000000000000 0x21840000000000000000000000 := by
  apply split (p:=95) (by decide)
  · intro bit; exact h262
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h264 : ¬Fits 101 0x1effffffffffffffffffffffc0 0x30000000000000000000000030 0x2fd00000000000000000000000 0x21000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h257
  · intro e0 bit; exact h258
  · intro e0 e1 bit; exact h263
private theorem h265 : ¬Fits 101 0x1efffffffffffffffffffffdc0 0x30180000000000000000000030 0x2d000000000000000000000000 0x23100000000000000000000000 := by
  exact walk_sound 94 _ _ _ _ 0x2f3e78f1a5e7c71c322c7886078894444c71b3634d954644688161d7a02278b1f2a407173434e1a5a347a23830baf1e3438814818183c487184238eaf222861b3c30b2b2434e1a1ac870a16bcc142c7080b3e551141e29617267c61d28b088c16bcf175e4c51f62486083c590931c70d8b42b058a646d7b12234386 0 (by decide +kernel) 101
private theorem h266 : ¬Fits 101 0x1efffffffffffffffffffffdc0 0x30000000000000000000000030 0x2d168000000000000000000000 0x23100000000000000000000000 := by
  exact walk_sound 94 _ _ _ _ 0x29363991b22354962470e121c29516266d6931e94c113290890182d61d2674c262a308143260c0b58bd71c2044892185502e3a60b9c2438b9c26bc915286070b0c6ce0f30b0b0b0e28688 0 (by decide +kernel) 101
private theorem h267 : ¬Fits 101 0x1efffffffffffffffffffffdc0 0x30000000000000000000000030 0x2d000000000000000000000000 0x23118800000000000000000000 := by
  exact walk_sound 94 _ _ _ _ 0xc981b1ea962a3c8081f32649112c54d1b5e6c720547880f34509154e4888c5e64c0e5258a1c2a3c38b4050b1f4c44a8c5e48a1c401851f2c8898f1668d113e7170f161c40d 0 (by decide +kernel) 101
private theorem h268 : ¬Fits 101 0x1effffffffffffffffffffffc0 0x30000000000000000000000030 0x2d000000000000000000000000 0x23100000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h265
  · intro e0 bit; exact h266
  · intro e0 e1 bit; exact h267
private theorem h269 : ¬Fits 101 0x1effffffffffffffffffffffd0 0x30000000000000000000000030 0x2d000000000000000000000000 0x21000000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h264
  · intro e0 e1 bit; exact h268
private theorem h270 : ¬Fits 101 0x1fffffffffffffffffffffffd0 0x30000000000000000000000000 0x2d000000000000000000000000 0x21000000000000000000000000 := by
  apply split (p:=96) (by decide)
  · intro bit; exact h269
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h271 : ¬Fits 101 0x1ffffffffffffffffffffffff0 0x30000000000000000000000000 0x2d000000000000000000000000 0x20000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h238
  · intro e0 bit; exact h252
  · intro e0 e1 bit; exact h270
private theorem h272 : ¬Fits 101 0x1fffffffffffffffffffffff80 0x33de6000000000000000000000 0x28000000000000000000000000 0x24000000000000000000000000 := by
  exact walk_sound 95 _ _ _ _ 0x1eb4e906458a934a5870d4044a903c3ceb222384242c50d1b203cda1226d3941620aa016511161a851284030507447082f36406b13250c272a346202e5109022789b020383973c3cd17201cd1e4cc888a405c7275448615604d7941620f8e5e7c91c64388a42c4581c0e7879c1828e9e3eac90f1a8cf226480809 0 (by decide +kernel) 101
private theorem h273 : ¬Fits 101 0x1f7fffffffffffffffffffff00 0x33ff3000000000000000000000 0x28a00000000000000000000000 0x24000000000000000000000048 := by
  exact walk_sound 93 _ _ _ _ 0x3034396992225215306d6921828d9b1c69912148191016346163e4971c1cb490c1288f0940b480e169499638785093a7c49c4a4850c2660da05e68688 0 (by decide +kernel) 101
private theorem h274 : ¬Fits 101 0x1f7fffffffffffffffffffff00 0x33980000000000000000000000 0x28f14000000000000000000000 0x24000000000000000000000048 := by
  exact walk_sound 93 _ _ _ _ 0x1a611133ac088e428568d2080cb13888812507089a305061c3e50d2b263040a3abce102e74919643c50b5a40b914a507143048f321e28609 0 (by decide +kernel) 101
private theorem h275 : ¬Fits 101 0x1f7fffffffffffffffffffff00 0x33980000000000000000000000 0x28a00000000000000000000000 0x24480000000000000000000048 := by
  exact walk_sound 93 _ _ _ _ 0x189536358991a5171b2470e9b2625618243cf0d366ce10122d621226ce1b1c355182278f8b3eac80d122989f1e70e092060b122ec890938c878c1670d8b3cbc70d644ca1b5a4069f30a888d128102d3030508 0 (by decide +kernel) 101
private theorem h276 : ¬Fits 101 0x1f7fffffffffffffffffffff80 0x33980000000000000000000000 0x28a00000000000000000000000 0x24000000000000000000000048 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h273
  · intro e0 bit; exact h274
  · intro e0 e1 bit; exact h275
private theorem h277 : ¬Fits 101 0x1fffffffffffffffffffffff80 0x33980000000000000000000000 0x28a00000000000000000000000 0x24000000000000000000000000 := by
  apply split (p:=95) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h276
private theorem h278 : ¬Fits 101 0x1fffffffffffffffffffffff80 0x33980000000000000000000000 0x28000000000000000000000000 0x24900000000000000000000000 := by
  exact walk_sound 95 _ _ _ _ 0x255244e1d369ce112c64a0c1488c934074510645cb18504c60b126d89a207492526307a51e58c162630eaf20385883e508941a707173e38e991c205a32860d141c2d032203450f3448fac1c452142c7578d1e90f0832ac78c14791264040487 0 (by decide +kernel) 101
private theorem h279 : ¬Fits 101 0x1fffffffffffffffffffffffc0 0x33980000000000000000000000 0x28000000000000000000000000 0x24000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h272
  · intro e0 bit; exact h277
  · intro e0 e1 bit; exact h278
private theorem h280 : ¬Fits 101 0x1ebffffffffffffffffffffe40 0x33776600000000000000000000 0x29400000000000000000000000 0x240000000000000000000000b4 := by
  exact walk_sound 92 _ _ _ _ 0x5a7089b3c3049e3424ba228445a62854d2c1c44e9e186570b1c2432f607482440610941844f1f1ea95941c64d1260bd6325ac498d 0 (by decide +kernel) 101
private theorem h281 : ¬Fits 101 0x1ebffffffffffffffffffffe40 0x33660000000000000000000000 0x29694000000000000000000000 0x240000000000000000000000b4 := by
  exact walk_sound 92 _ _ _ _ 0x9ce8e34c8c94366c9164e4870616acf243271295287468b2e4989c1c6cd1b202c4a0265491d127c7a02c2471b2e38caf1a3c50c 0 (by decide +kernel) 101
private theorem h282 : ¬Fits 101 0x1ebffffffffffffffffffffe40 0x33660000000000000000000000 0x29400000000000000000000000 0x242400000000000000000000b4 := by
  exact walk_sound 92 _ _ _ _ 0x62c159d202d6912c80e931498a133c38d2e243462d3648e8b405860e3870e8d36c878c1478d9d1a7171418810ae342c309 0 (by decide +kernel) 101
private theorem h283 : ¬Fits 101 0x1ebfffffffffffffffffffff40 0x33660000000000000000000000 0x29400000000000000000000000 0x240000000000000000000000b4 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h280
  · intro e0 bit; exact h281
  · intro e0 e1 bit; exact h282
private theorem h284 : ¬Fits 101 0x1effffffffffffffffffffff40 0x33660000000000000000000000 0x29400000000000000000000000 0x24000000000000000000000024 := by
  apply split (p:=94) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h283
private theorem h285 : ¬Fits 101 0x1efffffffffffffffffffffd40 0x33198000000000000000000000 0x29528000000000000000000000 0x24000000000000000000000024 := by
  exact walk_sound 93 _ _ _ _ 0x6070d0d4c5482018394982284d121874c103cc8886102969f2460c16107cba6284451e2284b9234686b21c3030b 0 (by decide +kernel) 101
private theorem h286 : ¬Fits 101 0x1efffffffffffffffffffffd40 0x33000000000000000000000000 0x2956a940000000000000000000 0x24000000000000000000000024 := by
  exact walk_sound 93 _ _ _ _ 0xc581a1e80bae283069c2e30f941e18b1b5c3868a1054b98286583236c8c165c7482a3448c1c1e286ac3044c2d2634a9b1c592141e1840b 0 (by decide +kernel) 101
private theorem h287 : ¬Fits 101 0x1efffffffffffffffffffffd40 0x33000000000000000000000000 0x29528000000000000000000000 0x24120000000000000000000024 := by
  exact walk_sound 93 _ _ _ _ 0x2e646078e628c8083468716504880d1864f113a5d2901a28fa31a6988d1e18e9d1c59591146d8213e3040b 0 (by decide +kernel) 101
private theorem h288 : ¬Fits 101 0x1effffffffffffffffffffff40 0x33000000000000000000000000 0x29528000000000000000000000 0x24000000000000000000000024 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h285
  · intro e0 bit; exact h286
  · intro e0 e1 bit; exact h287
private theorem h289 : ¬Fits 101 0x1ebfffffffffffffffffffff00 0x330000000000000000000000cc 0x29e50000000000000000000000 0x24480000000000000000000024 := by
  exact walk_sound 92 _ _ _ _ 0x62c179c1c34e8b308871c604c48c287889c36385ae4069313203042f2c5108b343471c383cd30243841a363d6b13278698364859412c4c90406958e1230fb21e84daa322c68a 0 (by decide +kernel) 101
private theorem h290 : ¬Fits 101 0x1ebfffffffffffffffffffff00 0x330000000000000000000000cc 0x29400000000000000000000000 0x24d92000000000000000000024 := by
  exact walk_sound 92 _ _ _ _ 0x189b3248d99285979c227900a1828d2118695941c2179c1a68e0c1cb8e0d38bc711102d7991a74e0c1ec4f123c6098d14b1092365c80c307089b5c4078b10358193840732344cba9263c62d3648ba92c44e1e1c5970e2020589 0 (by decide +kernel) 101
private theorem h291 : ¬Fits 101 0x1ebfffffffffffffffffffff40 0x330000000000000000000000cc 0x29400000000000000000000000 0x24480000000000000000000024 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h289
  · intro e0 e1 bit; exact h290
private theorem h292 : ¬Fits 101 0x1effffffffffffffffffffff40 0x33000000000000000000000000 0x29400000000000000000000000 0x24480000000000000000000024 := by
  apply split (p:=94) (by decide)
  · intro bit; exact h291
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h293 : ¬Fits 101 0x1effffffffffffffffffffffc0 0x33000000000000000000000000 0x29400000000000000000000000 0x24000000000000000000000024 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h284
  · intro e0 bit; exact h288
  · intro e0 e1 bit; exact h292
private theorem h294 : ¬Fits 101 0x1fffffffffffffffffffffffc0 0x33000000000000000000000000 0x29400000000000000000000000 0x24000000000000000000000000 := by
  apply split (p:=96) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h293
private theorem h295 : ¬Fits 101 0x1efffffffffffffffffffffec0 0x33330000000000000000000000 0x28000000000000000000000028 0x25200000000000000000000000 := by
  exact walk_sound 94 _ _ _ _ 0x10ae505c88b646878e4c6858d44c4f0f367980e2028f96287c895265cd2a20345203a6170c1e5151042c860e121cdb13840f1e3a2479b3e4512624405ac3a40d1c1e3571c287970e201cf1c3c3d02e202d01a584059a32b4f8c0e24e9a2a54b152089491267d02c4250506 0 (by decide +kernel) 101
private theorem h296 : ¬Fits 101 0x1efffffffffffffffffffffec0 0x33000000000000000000000000 0x28280000000000000000000028 0x25200000000000000000000000 := by
  exact walk_sound 94 _ _ _ _ 0x5c7d01b60787b13c486865e7491a32307232248f0c3e6480b0c2571e2670f8932bc8861a6918f2ec888e3638e171a7578e121858a1ac111f1cbce1030b480b18806143c3901c1c18e8c5e445896240b1f18757101c51912609c615402c9af364501b1a6190e12307ad5c6cb911eb0a13363561f30b48090c2d7162879712166161532b08891c30507 0 (by decide +kernel) 101
private theorem h297 : ¬Fits 101 0x1efffffffffffffffffffffec0 0x33000000000000000000000000 0x28000000000000000000000028 0x25252000000000000000000000 := by
  exact walk_sound 94 _ _ _ _ 0x6ae4e6cc182e6540f285d1a7123889a36554993650b2d625c70d5e64997383c38c60789933ac580e222581c2060d932288f945c4871d6238c2e1e2848c0cc0c0d388080e32806a32e3c60a525091b2c3c61b3045132203848b 0 (by decide +kernel) 101
private theorem h298 : ¬Fits 101 0x1effffffffffffffffffffffc0 0x33000000000000000000000000 0x28000000000000000000000028 0x25200000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h295
  · intro e0 bit; exact h296
  · intro e0 e1 bit; exact h297
private theorem h299 : ¬Fits 101 0x1fffffffffffffffffffffffc0 0x33000000000000000000000000 0x28000000000000000000000000 0x25200000000000000000000000 := by
  apply split (p:=96) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h298
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h300 : ¬Fits 101 0x1fffffffffffffffffffffffe0 0x33000000000000000000000000 0x28000000000000000000000000 0x24000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h279
  · intro e0 bit; exact h294
  · intro e0 e1 bit; exact h299
private theorem h301 : ¬Fits 101 0x1f7ffffffffffffffffffffe20 0x30f1e180000000000000000000 0x2a800000000000000000000000 0x24000000000000000000000048 := by
  exact walk_sound 93 _ _ _ _ 0x4a6c99a461459a6444e171c1461f3c6588b1460a925c2c7092a6c91d3640c2c202459c362d1b2203051f2ec47893ac878a407c7b122c880d 0 (by decide +kernel) 101
private theorem h302 : ¬Fits 101 0x1f7ffffffffffffffffffffe20 0x30e18000000000000000000000 0x2aaa8000000000000000000000 0x24000000000000000000000048 := by
  exact walk_sound 93 _ _ _ _ 0x305ec4d121c909153a6860e14b8c0e2ca4a0f2250b9b4c4c8091695010386888f2c64a194c4880a52549934e4881d32345301c2c485 0 (by decide +kernel) 101
private theorem h303 : ¬Fits 101 0x1f7ffffffffffffffffffffe20 0x30e18000000000000000000000 0x2a800000000000000000000000 0x24240000000000000000000048 := by
  exact walk_sound 93 _ _ _ _ 0x5ec0a911a4cd8f3ac4889188c8954830b0e2a6580f1824b1e1a698111e14530607848d368088e5e7870e3a3d12e2434f94605451a5e3861f30bc82f2e1448b 0 (by decide +kernel) 101
private theorem h304 : ¬Fits 101 0x1f7fffffffffffffffffffff20 0x30e18000000000000000000000 0x2a800000000000000000000000 0x24000000000000000000000048 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h301
  · intro e0 bit; exact h302
  · intro e0 e1 bit; exact h303
private theorem h305 : ¬Fits 101 0x1f7fffffffffffffffffffff20 0x30c00000000000000000000000 0x2ad50000000000000000000000 0x24000000000000000000000048 := by
  exact walk_sound 94 _ _ _ _ 0x1f5844d8e1a44b982a2d4a3308580d1e31799247110c1284f2c1e3069a604cf2c1e30e2f426828b14b8c9040614921230e9a1e6cd0f12697901a28caa30c0c9a285981d2270e891678f8a368c910183981e1e74717363c59b3841114604450c1c5d01528746972a4c8a22a286203638e975038615464990a1a2c488 0 (by decide +kernel) 101
private theorem h306 : ¬Fits 101 0x1f3fffffffffffffffffffff00 0x31c60000000000000000000000 0x2a8000000000000000000000aa 0x24480000000000000000000048 := by
  exact walk_sound 92 _ _ _ _ 0x648491316b0d9214b8e143a5470f18c0e12366858c408851a5e3880d12813905a2971c1c2d8181e7870c588489b3a385a03a7c6205c3c5895a8089e5a5081c3c24e321a38da1126d6121c6122f3c3c508 0 (by decide +kernel) 101
private theorem h307 : ¬Fits 101 0x1f3fffffffffffffffffffff00 0x30c00000000000000000000000 0x2a8000000000000000000000aa 0x256a400000000000000000004a := by
  exact walk_sound 92 _ _ _ _ 0x5a6ce222a746a33e285ae3240f0e24b51132428da11630d985844b0e546869a40346183a34db02638589586873030486ad3640eaf22384a01e58f9d247cb895e3c70b546c6983a406201c58b171a30dad282c5183c50e3122310191c5d78f1a2c488 0 (by decide +kernel) 101
private theorem h308 : ¬Fits 101 0x1f3fffffffffffffffffffff20 0x30c00000000000000000000000 0x2a8000000000000000000000aa 0x24480000000000000000000048 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h306
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h307
private theorem h309 : ¬Fits 101 0x1f7fffffffffffffffffffff20 0x30c00000000000000000000000 0x2a800000000000000000000000 0x24480000000000000000000048 := by
  apply split (p:=94) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h308
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h310 : ¬Fits 101 0x1f7fffffffffffffffffffffa0 0x30c00000000000000000000000 0x2a800000000000000000000000 0x24000000000000000000000048 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h304
  · intro e0 bit; exact h305
  · intro e0 e1 bit; exact h309
private theorem h311 : ¬Fits 101 0x1fffffffffffffffffffffffa0 0x30c00000000000000000000000 0x2a800000000000000000000000 0x24000000000000000000000000 := by
  apply split (p:=95) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h310
private theorem h312 : ¬Fits 101 0x1fffffffffffffffffffffff20 0x30600000000000000000000000 0x2aaa0000000000000000000000 0x24000000000000000000000000 := by
  exact walk_sound 95 _ _ _ _ 0x2c4648f0f363859b3e24cae123c61350718213494f923c8478a2c587944c5848b1ac10102c74590486850d288489c2e3849d3234991623850c10816aa363c6272c40f9d1e35095287c69b3ec080e148981f24509982e9c88d1654b96329c88b3ac88b05ec98881430485 0 (by decide +kernel) 101
private theorem h313 : ¬Fits 101 0x1fffffffffffffffffffffff20 0x30000000000000000000000000 0x2aff5400000000000000000000 0x24000000000000000000000000 := by
  exact walk_sound 95 _ _ _ _ 0x1ea4d12626ce8b2080d1a1a28f1b603c58e38c8d2f26994ac5eb93922a7cd093874c9630c581a4cc8ca22c351962468e91262571e267519b2024f1f0a5d90e202050c 0 (by decide +kernel) 101
private theorem h314 : ¬Fits 101 0x1fffffffffffffffffffffff20 0x30000000000000000000000000 0x2aaa0000000000000000000000 0x24480000000000000000000000 := by
  exact walk_sound 95 _ _ _ _ 0x652b1287888a567c69e2c2878c4c7091d36287154238f23243c60b5074919302c720349c990186d18d2c8ca8e3a909183cb08181870e081ab58a11ac0a913c7c5880a3c509 0 (by decide +kernel) 101
private theorem h315 : ¬Fits 101 0x1fffffffffffffffffffffffa0 0x30000000000000000000000000 0x2aaa0000000000000000000000 0x24000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h312
  · intro e0 bit; exact h313
  · intro e0 e1 bit; exact h314
private theorem h316 : ¬Fits 101 0x1f7fffffffffffffffffffff80 0x30000000000000000000000060 0x2bd40000000000000000000000 0x24900000000000000000000000 := by
  exact walk_sound 94 _ _ _ _ 0x253a4cb9e3cb8e93167569e22785a028446094860a1d3a2479a263ce26224068a3eb8e904c50a975a4068a34686a230b488e167ce145a4099f3454ba04ebcb9e1e58d0e36c838f1644488 0 (by decide +kernel) 101
private theorem h317 : ¬Fits 101 0x1f7ffffffffffffffffffffe80 0x30300000000000000000000060 0x2a800000000000000000000000 0x25b48000000000000000000000 := by
  exact walk_sound 93 _ _ _ _ 0xb8d9a40bcf0d3a70f0a164cd8d42c860e20b8f8e347458f2a7079a624470c12b0e0d60646223834530363912d1a405ae343489e187471c2e3c52f48592911858d2b1a4560c142c487 0 (by decide +kernel) 101
private theorem h318 : ¬Fits 101 0x1f7ffffffffffffffffffffe80 0x30000000000000000000000060 0x2aaa8000000000000000000000 0x25b48000000000000000000000 := by
  exact walk_sound 93 _ _ _ _ 0x215ea0a921694792387880d3e34b1e207502f22384a0628481b207ca111888f9352446114c546311c34507 0 (by decide +kernel) 101
private theorem h319 : ¬Fits 101 0x1f7ffffffffffffffffffffe80 0x30000000000000000000000060 0x2a800000000000000000000000 0x25b5b480000000000000000000 := by
  exact walk_sound 93 _ _ _ _ 0x24c4f203a64c232454d213c488982a4081f307ca92181d7ae3448599324c6303a49032222cf1c1671612141c48d 0 (by decide +kernel) 101
private theorem h320 : ¬Fits 101 0x1f7fffffffffffffffffffff80 0x30000000000000000000000060 0x2a800000000000000000000000 0x25b48000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h317
  · intro e0 bit; exact h318
  · intro e0 e1 bit; exact h319
private theorem h321 : ¬Fits 101 0x1f7fffffffffffffffffffffa0 0x30000000000000000000000060 0x2a800000000000000000000000 0x24900000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h316
  · intro e0 e1 bit; exact h320
private theorem h322 : ¬Fits 101 0x1fffffffffffffffffffffffa0 0x30000000000000000000000000 0x2a800000000000000000000000 0x24900000000000000000000000 := by
  apply split (p:=95) (by decide)
  · intro bit; exact h321
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h323 : ¬Fits 101 0x1fffffffffffffffffffffffe0 0x30000000000000000000000000 0x2a800000000000000000000000 0x24000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h311
  · intro e0 bit; exact h315
  · intro e0 e1 bit; exact h322
private theorem h324 : ¬Fits 101 0x1fbfffffffffffffffffffff00 0x31e78c00000000000000000000 0x280000000000000000000000a0 0x26400000000000000000000000 := by
  exact walk_sound 93 _ _ _ _ 0x30b11114064710505491b303c61e6440689528471a32387983e30e2f243c51a4028fab1e40f935a5071b563178d142441b36506154c409a924457ad60c4b0b 0 (by decide +kernel) 101
private theorem h325 : ¬Fits 101 0x1fbfffffffffffffffffffff00 0x31e30000000000000000000000 0x28a000000000000000000000a2 0x26400000000000000000000000 := by
  exact walk_sound 93 _ _ _ _ 0x2718c0d975eb8b101a809133e34530303908f3ac090a18a8d923a6090c4045892148169016344aa4448e1b1828f9f12759121e2d193227891e644861c324502d2228f1e16759111e8502f3430688 0 (by decide +kernel) 101
private theorem h326 : ¬Fits 101 0x1fbfffffffffffffffffffff00 0x31e30000000000000000000000 0x280000000000000000000000a0 0x26d90000000000000000000000 := by
  exact walk_sound 93 _ _ _ _ 0x303098a1018752152878f8c1029916207451f604060d5060a9a2c3c71e207ca8c3454718484d0af102868b 0 (by decide +kernel) 101
private theorem h327 : ¬Fits 101 0x1fbfffffffffffffffffffff40 0x31e30000000000000000000000 0x280000000000000000000000a0 0x26400000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h324
  · intro e0 bit; exact h325
  · intro e0 e1 bit; exact h326
private theorem h328 : ¬Fits 101 0x1fbfffffffffffffffffffff40 0x30600000000000000000000000 0x280000000000000000000000a0 0x27720000000000000000000000 := by
  exact walk_sound 94 _ _ _ _ 0x182f2e78e1d5c7881c3a287173c4120c3238509605ca1c5e4868f604c910186cc121c8c9962c6098f3e7851c4648709161979c1c58c9520c8e92365c6093675710163500e2c7099042611131e2cfa116511961a78f1238c090a32a882f64c580a1824308 0 (by decide +kernel) 101
private theorem h329 : ¬Fits 101 0x1fbfffffffffffffffffffff60 0x30600000000000000000000000 0x280000000000000000000000a0 0x26400000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h327
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h328
private theorem h330 : ¬Fits 101 0x1fffffffffffffffffffffff60 0x30600000000000000000000000 0x28000000000000000000000000 0x26400000000000000000000000 := by
  apply split (p:=94) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h329
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h331 : ¬Fits 101 0x1fbfffffffffffffffffffff20 0x300000000000000000000000c0 0x28f14000000000000000000000 0x26400000000000000000000000 := by
  exact walk_sound 94 _ _ _ _ 0x10b0585088c3a7480f3a78a964c4d0af183c7162e78a183cb89103ab8d0d14b969f22788145ab491614b8b933e245ad2650e89366c4853ca9890143071a3430c2c2a5112e40716b1422d01d223072e403ce9a1838d1d1e694911c2c4945ab471516b89903a2c6ae244cf8c42490941c2c4af3c4118d2e4061f26b488930b478c1628288 0 (by decide +kernel) 101
private theorem h332 : ¬Fits 101 0x1fbfffffffffffffffffffff20 0x300000000000000000000000c0 0x28500000000000000000000000 0x26d90000000000000000000000 := by
  exact walk_sound 94 _ _ _ _ 0x193eb4ba0524c81836497163c3ce1928288ac404509f1c3d8a11e6d3942028496608481c324471e367059d564470a2e7c71e544879d2290a0b2088a9b5e5c69b1828488 0 (by decide +kernel) 101
private theorem h333 : ¬Fits 101 0x1fbfffffffffffffffffffff60 0x300000000000000000000000c0 0x28500000000000000000000000 0x26400000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h331
  · intro e0 e1 bit; exact h332
private theorem h334 : ¬Fits 101 0x1fffffffffffffffffffffff60 0x30000000000000000000000000 0x28500000000000000000000000 0x26400000000000000000000000 := by
  apply split (p:=94) (by decide)
  · intro bit; exact h333
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h335 : ¬Fits 101 0x1fffffffffffffffffffffff60 0x30000000000000000000000000 0x28000000000000000000000000 0x264c8000000000000000000000 := by
  exact walk_sound 96 _ _ _ _ 0x2d29d488501236313a83a7d4211a90b153ca0ea92a4c716524caa72a94d185455593245141b1e5c7194654b9b2c5468c2a88b204a9478e182c7ad3a553a72a50f9d10654131870b902e9869d1c7cf9036b070d0c2c4a92274d1c4678a2534408895248a1f267cd923294811122d21a26808323c69211242d7a522611172055691409d90c162440a 0 (by decide +kernel) 101
private theorem h336 : ¬Fits 101 0x1fffffffffffffffffffffffe0 0x30000000000000000000000000 0x28000000000000000000000000 0x26400000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h330
  · intro e0 bit; exact h334
  · intro e0 e1 bit; exact h335
private theorem h337 : ¬Fits 101 0x1ffffffffffffffffffffffff0 0x30000000000000000000000000 0x28000000000000000000000000 0x24000000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h300
  · intro e0 bit; exact h323
  · intro e0 e1 bit; exact h336
private theorem h338 : ¬Fits 101 0x1ffffffffffffffffffffffff8 0x30000000000000000000000000 0x28000000000000000000000000 0x20000000000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h217
  · intro e0 bit; exact h271
  · intro e0 e1 bit; exact h337
private theorem h339 : ¬Fits 101 0x1ffffffffffffffffffffffffc 0x30000000000000000000000000 0x20000000000000000000000000 0x20000000000000000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h138
  · intro e0 bit; exact h338
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h340 : ¬Fits 101 0x1ffffffffffffffffffffffffe 0x20000000000000000000000000 0x20000000000000000000000000 0x20000000000000000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h339
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : TargetSums.lower101.Statement := initial h340
end KardashevGuided101

theorem TargetSums.lower101 : TargetSums.lower101.Statement := KardashevGuided101.result
