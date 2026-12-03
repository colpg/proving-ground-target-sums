import TargetSums.Statements

namespace KS82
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
end KS82

namespace KS82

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

end KS82

namespace KS82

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
end KS82

namespace KG82At82
open KS82
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 82 0x3ffffffffffffffffefb0 0x7fffffc00000000000000 0x400000000000000000000 0x400000000000000000000 := by
  exact walk_sound 77 _ _ _ _ 0x483a8269c7211e54da524702203a3c914501c71f483838b4a6ca262c7d3214880a992c7920d2440d154a78d9632404134e2859b488518d3c1c41024a13163c40a912a992972c2091f3254a894e10a880a44e891a40f052a646953235425488c71d0a68519123471d0a3491e085458d4aa12234e99118 0 (by decide +kernel) 82
private theorem h1 : ¬Fits 82 0x3ffbfffffffffffffe7b0 0x7fffff800000000000000 0x400400000000000000000 0x400000000000000001000 := by
  exact walk_sound 75 _ _ _ _ 0x79c36654112654e102098989349881a2821426241c91038a131b1e34ba14a588080878e1b4048c8e367089726a0496223c8870a40e252084f261c70a8a 0 (by decide +kernel) 82
private theorem h2 : ¬Fits 82 0x3ffbfffffffffffffe7b0 0x7ffc00000000000000000 0x400c00800000000000000 0x400000000000000001000 := by
  exact walk_sound 75 _ _ _ _ 0x10403ca161c7871f223c6a7407c988345108e1a54d9334951191c652a4225040a363d3a4128869e3c64c17 0 (by decide +kernel) 82
private theorem h3 : ¬Fits 82 0x3ffbfffffffffffffe7b0 0x7ffc00000000000000000 0x400400000000000000000 0x400800000000000001002 := by
  exact walk_sound 75 _ _ _ _ 0x20911163854392228cb8f2c8870d3c8140e38a0a89286ca9c1e9c89c42391a61a60821445cb2422489931c151152c8478524809840e80a122a44f941240e1c504499a261cda1444840a 0 (by decide +kernel) 82
private theorem h4 : ¬Fits 82 0x3ffbfffffffffffffefb0 0x7ffc00000000000000000 0x400400000000000000000 0x400000000000000001000 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h1
  · intro e0 bit; exact h2
  · intro e0 e1 bit; exact h3
private theorem h5 : ¬Fits 82 0x3ffffffffffffffffefb0 0x7ffc00000000000000000 0x400400000000000000000 0x400000000000000000000 := by
  apply split (p:=70) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h4
private theorem h6 : ¬Fits 82 0x3ffffffffffffffffffb0 0x7ffc00000000000000000 0x400000000000000000000 0x400000000000000000000 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h5
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h7 : ¬Fits 82 0x3effffffffffffffffd80 0x7fffffc00000000000000 0x410000000000000000000 0x400000000000000000040 := by
  exact walk_sound 74 _ _ _ _ 0x20c101c209a8206051c3a40e243a88ba5464461a1450e1e106d41a44744224c90c1436290881c88b0e386081e1a91412 0 (by decide +kernel) 82
private theorem h8 : ¬Fits 82 0x3effffffffffffffffd80 0x7fff80000000000000000 0x412080000000000000000 0x400000000000000000040 := by
  exact walk_sound 74 _ _ _ _ 0x987171a20c0b5038525141cf9a327cf182a5108d2850e882650b88206d08d389c70f 0 (by decide +kernel) 82
private theorem h9 : ¬Fits 82 0x3effffffffffffffffd80 0x7fff80000000000000000 0x410000000000000000000 0x402000000000000000040 := by
  exact walk_sound 74 _ _ _ _ 0x101a4268c0b1e7491a1484e8c249c79b482858d1c54d961a51291161cb971e7d0225240e0b1a4c9100e28d171888f271e38a14144cea4201d4173c74399444c5291464c152c4cc98386c688 0 (by decide +kernel) 82
private theorem h10 : ¬Fits 82 0x3efffffffffffffffff80 0x7fff80000000000000000 0x410000000000000000000 0x400000000000000000040 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h7
  · intro e0 bit; exact h8
  · intro e0 e1 bit; exact h9
private theorem h11 : ¬Fits 82 0x3efffffffffffffffff80 0x7ff800000000000000000 0x451000000000000000000 0x400000000000000000040 := by
  exact walk_sound 75 _ _ _ _ 0x2126389a52220b97186120d1080909445090c2e4cb9412383943024ba21220e2312904073650f291e94a9b28390141c68e94202d0931c7530e124ca944430708303090d28548223a948873264aa4365479a1c8491a445858a 0 (by decide +kernel) 82
private theorem h12 : ¬Fits 82 0x3efffffffffffffffff80 0x7ff800000000000000000 0x410000000000000000000 0x440000000000000000044 := by
  exact walk_sound 75 _ _ _ _ 0xaa94660a97106082438347981a206912c207a510305233634aa820304a82c5c4952a3c4253220c092ca042950246183a34789445050b406462930385a3243cd211e2c5233644a971828b26185d10c142c4253230c8f1a28b16185508f14210a41aa0d102c5c40f1a4860b383c9922c409281658f941a248162459414107141014a0812284880a2468d1a2438410245901a5060607 0 (by decide +kernel) 82
private theorem h13 : ¬Fits 82 0x3efffffffffffffffff90 0x7ff800000000000000000 0x410000000000000000000 0x400000000000000000040 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h10
  · intro e0 bit; exact h11
  · intro e0 e1 bit; exact h12
private theorem h14 : ¬Fits 82 0x3cffffffffffffffff790 0x7f0fe0000000000000000 0x430800000000000000000 0x400000000000000000060 := by
  exact walk_sound 74 _ _ _ _ 0x78a0f2c40c1a146910e1025117288480a30986082e5851446384982c74d0d0e9889030786073648893302441c24289a8141c98d225530a103ca94185cc8d2a6049140346073644a1c28303994c384992c1cc232420c902a7cf951e60e271c24c964250504 0 (by decide +kernel) 82
private theorem h15 : ¬Fits 82 0x3cffffffffffffffff790 0x7f0000000000000000000 0x430861000000000000000 0x400000000000000000060 := by
  exact walk_sound 74 _ _ _ _ 0xd961c646184c386a03e5c4184c448a0368d3212298b10 0 (by decide +kernel) 82
private theorem h16 : ¬Fits 82 0x3cffffffffffffffff790 0x7f0000000000000000000 0x430800000000000000000 0x400800000000000000060 := by
  exact walk_sound 74 _ _ _ _ 0x1a4aa0a8e144081230304a02e34d092474893484460a107480f3428a993848788266091034806a51028487 0 (by decide +kernel) 82
private theorem h17 : ¬Fits 82 0x3cfffffffffffffffff90 0x7f0000000000000000000 0x430800000000000000000 0x400000000000000000060 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h14
  · intro e0 bit; exact h15
  · intro e0 e1 bit; exact h16
private theorem h18 : ¬Fits 82 0x3efffffffffffffffff90 0x7f0000000000000000000 0x430800000000000000000 0x400000000000000000040 := by
  apply split (p:=77) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h17
private theorem h19 : ¬Fits 82 0x3cfffffffffffffffff80 0x7ff000000000000000000 0x410000000000000000020 0x420000000000000000042 := by
  exact walk_sound 74 _ _ _ _ 0x1f3058ba73030b1d1620d13482c4072e5c5961e3440e1a98b952039193184d00e1a211122074b8e386469440386080e3091b164cc181c1ca9016a0b1a44511a90e3c4a11e34b8e2c310921e209161a8880f285c614403859850307084e3489242405880e9488b2a8498e4a749a33450815269070b1e78c0d2a98b0c2ca080b124d3121884da0324c40d1e84c14307538f1258c17327070a 0 (by decide +kernel) 82
private theorem h20 : ¬Fits 82 0x3cfffffffffffffffff80 0x7f0000000000000000000 0x451000000000000000022 0x420000000000000000042 := by
  exact walk_sound 74 _ _ _ _ 0x90c2148508292e2c38b4c646962c2c3884a3491a303041a164cb2518207094498f8c32592921035112269c815382c79a2050c0b1e5881f1e2c48e506c8162e414911c21417206041b42406072290a0e364d40c1e589102c588214c4458a 0 (by decide +kernel) 82
private theorem h21 : ¬Fits 82 0x3cfffffffffffffffff80 0x7f0000000000000000000 0x410000000000000000020 0x462000000000000000046 := by
  exact walk_sound 74 _ _ _ _ 0xa183c8d2a920952981ea0b07226450b24a4d0e2e4c414482038d425081532284142a2cd28242038c445069430345973028a1546287081e54c8c2c5118f14654124a9d4232c446080e6ca8f385458d285838f364c6884288c8e44645952438a221c304152c2cb271630392504cc9630586974074b235240509 0 (by decide +kernel) 82
private theorem h22 : ¬Fits 82 0x3cfffffffffffffffff90 0x7f0000000000000000000 0x410000000000000000020 0x420000000000000000042 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h19
  · intro e0 bit; exact h20
  · intro e0 e1 bit; exact h21
private theorem h23 : ¬Fits 82 0x3efffffffffffffffff90 0x7f0000000000000000000 0x410000000000000000000 0x420000000000000000042 := by
  apply split (p:=77) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h22
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h24 : ¬Fits 82 0x3efffffffffffffffffb0 0x7f0000000000000000000 0x410000000000000000000 0x400000000000000000040 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h13
  · intro e0 bit; exact h18
  · intro e0 e1 bit; exact h23
private theorem h25 : ¬Fits 82 0x3ffffffffffffffffffb0 0x7f0000000000000000000 0x410000000000000000000 0x400000000000000000000 := by
  apply split (p:=76) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h24
private theorem h26 : ¬Fits 82 0x3fffffffffffffffffff0 0x7f0000000000000000000 0x400000000000000000000 0x400000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h6
  · intro e0 bit; exact h25
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h27 : ¬Fits 82 0x37ffffffffffffffff760 0x7fffffe00000000000000 0x480000000000000000000 0x400000000000000000008 := by
  exact walk_sound 75 _ _ _ _ 0x142a68e2632685192498821523c915229c9922a68e0f308d220103109936212a3182539b1499216 0 (by decide +kernel) 82
private theorem h28 : ¬Fits 82 0x37ffffffffffffffff760 0x7fff00000000000000000 0x480900000000000000000 0x400000000000000000008 := by
  exact walk_sound 75 _ _ _ _ 0x42144901a807940a60e284294f1d2e68e11248cb894a7d21438a030a2c4cd904640e963424c9b3ca468e 0 (by decide +kernel) 82
private theorem h29 : ¬Fits 82 0x37ffffffffffffffff760 0x7fff00000000000000000 0x480000000000000000000 0x400800000000000000008 := by
  exact walk_sound 75 _ _ _ _ 0x8a73aa11932e34c151a2879c4e90a932a60e932014b8f2a44b8c28948862a5c79c4a345184634b2622489a33614612345ce1b2e4138c4a50488 0 (by decide +kernel) 82
private theorem h30 : ¬Fits 82 0x37fffffffffffffffff60 0x7fff00000000000000000 0x480000000000000000000 0x400000000000000000008 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h27
  · intro e0 bit; exact h28
  · intro e0 e1 bit; exact h29
private theorem h31 : ¬Fits 82 0x377ffffffffffffffff20 0x7ffe00000000000000000 0x489000000000000000000 0x400000000000000000088 := by
  exact walk_sound 74 _ _ _ _ 0x101a2284a0b425c8082e94a0d425d2170a58b94344828b2e907122870c851278b134a587933c5899c486460a 0 (by decide +kernel) 82
private theorem h32 : ¬Fits 82 0x377ffffffffffffffff20 0x7f8000000000000000000 0x49b240000000000000000 0x400000000000000000088 := by
  exact walk_sound 74 _ _ _ _ 0x4e687944e40598185c5974a2c5081e44c0e2e9c60d2a6462726605111014c9710588a42020298482c914482c28a1e5911930407a72c4861e2c292961a5ca0a4a34809 0 (by decide +kernel) 82
private theorem h33 : ¬Fits 82 0x377ffffffffffffffff20 0x7f8000000000000000000 0x489000000000000000000 0x41000000000000000008a := by
  exact walk_sound 74 _ _ _ _ 0x8ca13243899a1e94e11148c6913028ba32030c9246406094a4c8195048696208c98d2c9c6a5162450f3044792423c48b2c58693483c4922690c8b142081a44a4d0d366851646306993c3c58e285471a4c3c6944a452142a2c8242a44d171c24521303ca151a28a141664f8f1824411305848c2238888269539328206153020a9d28385a22434c8e162479a2e8078b108478e267c80d204cd1d2e30505 0 (by decide +kernel) 82
private theorem h34 : ¬Fits 82 0x377ffffffffffffffff60 0x7f8000000000000000000 0x489000000000000000000 0x400000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h31
  · intro e0 bit; exact h32
  · intro e0 e1 bit; exact h33
private theorem h35 : ¬Fits 82 0x37fffffffffffffffff60 0x7f8000000000000000000 0x489000000000000000000 0x400000000000000000008 := by
  apply split (p:=75) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h34
private theorem h36 : ¬Fits 82 0x377ffffffffffffffff20 0x7ffe00000000000000000 0x480000000000000000090 0x408000000000000000008 := by
  exact walk_sound 74 _ _ _ _ 0x6921734352191c6c90d184ca8e2a4099b502939618252234250c091654b0a3a9c8091a90b0e369c50c1450c8b289c709325939a1a2119112689901868c9c243c41e2844c122a288941a80a222038a1734653924a58585 0 (by decide +kernel) 82
private theorem h37 : ¬Fits 82 0x377ffffffffffffffff20 0x7f8000000000000000000 0x492000000000000000092 0x408000000000000000008 := by
  exact walk_sound 74 _ _ _ _ 0x454a62c585952c2878c4c5c696209078c14205263a34c12523c5082a586944a3050b50747a8324518f1028b99145131250406094a5cd8b3030b8b2028a951a6920d147c5183e3070b1258d0c308470d2684926302ca1a14350951c58b0c202521a1c60594143ca14144d40b1c2440d263880a20391245254b8816586971458ca716206242c38b261434b0d2a58515247470b1058ba33030485 0 (by decide +kernel) 82
private theorem h38 : ¬Fits 82 0x377ffffffffffffffff20 0x7f8000000000000000000 0x480000000000000000090 0x418200000000000000008 := by
  exact walk_sound 74 _ _ _ _ 0xc482ce91265c7102a88a8b2a7040b2238e1222611111c346a6304870c2e24b93202cd8d226071f48386a9182c4244e9541a205c7953e7ca0b4a4468a 0 (by decide +kernel) 82
private theorem h39 : ¬Fits 82 0x377ffffffffffffffff60 0x7f8000000000000000000 0x480000000000000000090 0x408000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h36
  · intro e0 bit; exact h37
  · intro e0 e1 bit; exact h38
private theorem h40 : ¬Fits 82 0x37fffffffffffffffff60 0x7f8000000000000000000 0x480000000000000000000 0x408000000000000000008 := by
  apply split (p:=75) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h39
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h41 : ¬Fits 82 0x37fffffffffffffffffe0 0x7f8000000000000000000 0x480000000000000000000 0x400000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h30
  · intro e0 bit; exact h35
  · intro e0 e1 bit; exact h40
private theorem h42 : ¬Fits 82 0x377ffffffffffffffff40 0x7bf780000000000000000 0x4c8000000000000000000 0x400000000000000000088 := by
  exact walk_sound 74 _ _ _ _ 0x99299185cb901454717185d28c1620e981e44d0c2a5c4163c4050d304c5152e545883c408913e4069d3064f0f12513191e58c161a28b172264b9c46286891a54d0e249888828508a23a90d08126c794347c9902290a9b4060606 0 (by decide +kernel) 82
private theorem h43 : ¬Fits 82 0x377ffffffffffffffff40 0x78f000000000000000000 0x4ee400000000000000000 0x400000000000000000088 := by
  exact walk_sound 74 _ _ _ _ 0x347938e2c54a9f529d323204879f2240c9c2a484134e5c58f4a50417483cba13e20609 0 (by decide +kernel) 82
private theorem h44 : ¬Fits 82 0x377ffffffffffffffff40 0x78f000000000000000000 0x4c8000000000000000000 0x42000000000000000008c := by
  exact walk_sound 74 _ _ _ _ 0x90b2048546952a304a6303c5a02630b131834b8c404c7094c645992a3460848508171660b8e125cb0d288c60b10190132058b0d10587a322345a63259391186d0a02a5458e4e647152840a9a22206094c607182a246142a30b24122c32622389991618d943e3c5881ea061a504c68a 0 (by decide +kernel) 82
private theorem h45 : ¬Fits 82 0x377ffffffffffffffff60 0x78f000000000000000000 0x4c8000000000000000000 0x400000000000000000088 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h42
  · intro e0 bit; exact h43
  · intro e0 e1 bit; exact h44
private theorem h46 : ¬Fits 82 0x37fffffffffffffffff60 0x78f000000000000000000 0x4c8000000000000000000 0x400000000000000000008 := by
  apply split (p:=75) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h45
private theorem h47 : ¬Fits 82 0x37fffffffffffffffff60 0x780000000000000000000 0x4c9900000000000000000 0x400000000000000000008 := by
  exact walk_sound 76 _ _ _ _ 0x27223911b242119a24692921024b1a1e4491310609922a50f244ca4409146c78628207942234c1324390234e90e8522984a73834c962a8089c24a12891088d8d4490c0a4c3520a4a805080a3cd101a70ca83a3070b 0 (by decide +kernel) 82
private theorem h48 : ¬Fits 82 0x37fffffffffffffffff60 0x780000000000000000000 0x4c8000000000000000000 0x408000000000000000008 := by
  exact walk_sound 76 _ _ _ _ 0x183e989952888a0a2248a091e787913234aa7202531c1c54b901258c0f305538f142440b3294a131e445162e3cf0b3058597202c4194c34d261228b28169468c0c94b0b2e5c6a1323cc14202861f2c48a95182c41c2a50e271e29399349c68c1660b8a28404281c28f8b2c5870a205920e502840c1274e8e1e646972c7480f10693a72048b22506c69a2c6878d1c2c305 0 (by decide +kernel) 82
private theorem h49 : ¬Fits 82 0x37fffffffffffffffffe0 0x780000000000000000000 0x4c8000000000000000000 0x400000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h46
  · intro e0 bit; exact h47
  · intro e0 e1 bit; exact h48
private theorem h50 : ¬Fits 82 0x37ffffffffffffffffec0 0x7bfbc0000000000000000 0x480000000000000000000 0x440000000000000000008 := by
  exact walk_sound 75 _ _ _ _ 0x13962058c871864a9230947071660990486459c2c2c8901e2461f3644a211e30996186930d12189172458c1128a0a8a 0 (by decide +kernel) 82
private theorem h51 : ¬Fits 82 0x37ffffffffffffffffec0 0x7bc000000000000000000 0x484800000000000000000 0x440000000000000000008 := by
  exact walk_sound 75 _ _ _ _ 0x11a828345a41c4882824304892a6071c12a460b14a0a904a60aa2202461a188890e2e8862616245064450696222c3170c4858c304128f165d20d2e1849a2c9c78b30953294a5c58e30246913238c941824a951a44e121c185212a3c49a3430b241a245992834a291824912446458a50607942e304952c30a1b223450c286449d4c3c51c2428ea42a2c307 0 (by decide +kernel) 82
private theorem h52 : ¬Fits 82 0x37ffffffffffffffffec0 0x7bc000000000000000000 0x480000000000000000000 0x444400000000000000008 := by
  exact walk_sound 75 _ _ _ _ 0x4a9c4932e3cb941a411161a60a8b148c90e2a2cb8f444848a0c708903228ca5202462228508a3203ca8e149cb0e32a528f16253971c5498b209070a18608221e2c928229058a32a06894a607152e38a241c2c5154c38a1f209850c1218f191e448901c54c0b344470a0c60a8d3440a9f2c30487 0 (by decide +kernel) 82
private theorem h53 : ¬Fits 82 0x37fffffffffffffffffc0 0x7bc000000000000000000 0x480000000000000000000 0x440000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h50
  · intro e0 bit; exact h51
  · intro e0 e1 bit; exact h52
private theorem h54 : ¬Fits 82 0x37ffffffffffffffffec0 0x787800000000000000000 0x4a4000000000000000000 0x440000000000000000008 := by
  exact walk_sound 75 _ _ _ _ 0x9919412606a7383c515263cb261a285a73030c281a2cb12185889716a078a0e94d911a249171c28d91246498a181d4121e40e911c68a8c2c7870a0e2d3a638313982c9c6090e58a09249478c145d297226499128985071858b0a209c70932506a44c44586 0 (by decide +kernel) 82
private theorem h55 : ¬Fits 82 0x37ffffffffffffffffec0 0x780000000000000000000 0x4a4a40000000000000000 0x440000000000000000008 := by
  exact walk_sound 75 _ _ _ _ 0x14272c6071a344450b1848a9a2e9d2282c94d182890a0b2c543133e4838a26409164e3830b323c827181c48d 0 (by decide +kernel) 82
private theorem h56 : ¬Fits 82 0x37ffffffffffffffffec0 0x780000000000000000000 0x4a4000000000000000000 0x444400000000000000008 := by
  exact walk_sound 75 _ _ _ _ 0x9cda6403ca243230da720253161a5141118293951a4cb101850b8e2e90689141942734390982058b091418d17246480f3430a09184d3891418587 0 (by decide +kernel) 82
private theorem h57 : ¬Fits 82 0x37fffffffffffffffffc0 0x780000000000000000000 0x4a4000000000000000000 0x440000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h54
  · intro e0 bit; exact h55
  · intro e0 e1 bit; exact h56
private theorem h58 : ¬Fits 82 0x37fffffffffffffffff80 0x79e000000000000000000 0x480000000000000000000 0x462000000000000000008 := by
  exact walk_sound 75 _ _ _ _ 0x154e610a84a68613305838850408981435418189c90f2aa46081494c933030a131a4918f14203a12840da11c3c59b2048a931c34a131c58f101a2110e245c6a6324d20f1820d944638593104c6a6488860a2e44a101658619145920d1088b9d3838389 0 (by decide +kernel) 82
private theorem h59 : ¬Fits 82 0x37fffffffffffffffff80 0x780000000000000000000 0x492000000000000000000 0x462000000000000000008 := by
  exact walk_sound 75 _ _ _ _ 0x111850407132e94d8b2c4c58a129ca8f2e6048d2a48618463848a1078c8e286878a2874494364060b28706184e3c59b4e9498c2a24407 0 (by decide +kernel) 82
private theorem h60 : ¬Fits 82 0x37fffffffffffffffff80 0x780000000000000000000 0x480000000000000000000 0x473880000000000000008 := by
  exact walk_sound 75 _ _ _ _ 0x139b34613991c60a8f1688c8f2e5438a2c6c7954640389189d3a5524c60b4848895523058a285c7964a3c5182c38b271a303894a4c4952c385a420349a01c3c51e1c48d131c2cb941a6ce8f1630388 0 (by decide +kernel) 82
private theorem h61 : ¬Fits 82 0x37fffffffffffffffffc0 0x780000000000000000000 0x480000000000000000000 0x462000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h58
  · intro e0 bit; exact h59
  · intro e0 e1 bit; exact h60
private theorem h62 : ¬Fits 82 0x37fffffffffffffffffe0 0x780000000000000000000 0x480000000000000000000 0x440000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h53
  · intro e0 bit; exact h57
  · intro e0 e1 bit; exact h61
private theorem h63 : ¬Fits 82 0x37ffffffffffffffffff0 0x780000000000000000000 0x480000000000000000000 0x400000000000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h41
  · intro e0 bit; exact h49
  · intro e0 e1 bit; exact h62
private theorem h64 : ¬Fits 82 0x3fffffffffffffffffff0 0x780000000000000000000 0x480000000000000000000 0x400000000000000000000 := by
  apply split (p:=79) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h63
private theorem h65 : ¬Fits 82 0x3fffffffffffffffffff8 0x780000000000000000000 0x400000000000000000000 0x400000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h26
  · intro e0 bit; exact h64
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h66 : ¬Fits 82 0x3fffffffffffffffffbc0 0x6ffffd800000000000000 0x500000000000000000000 0x400000000000000000000 := by
  exact walk_sound 76 _ _ _ _ 0x38e1c48410193a5d0154440b8c4ea491a1c3121026a07184c892182238ba54c5882044913153a546210c3d2a81c8110f48313292a6c99352a1394 0 (by decide +kernel) 82
private theorem h67 : ¬Fits 82 0x3fffffffffffffffffbc0 0x6ff600000000000000000 0x501400000000000000000 0x400000000000000000000 := by
  exact walk_sound 76 _ _ _ _ 0x8072e5140d1220b241098b102c88c0e4064b0f202441a4c345932a2ca222424a191a551120c90a923a8c9893460e1112a0a94484c38c 0 (by decide +kernel) 82
private theorem h68 : ¬Fits 82 0x3fffffffffffffffffbc0 0x6ff600000000000000000 0x500000000000000000000 0x401000000000000000000 := by
  exact walk_sound 76 _ _ _ _ 0x3e78d162e854181a50b0e1838f1624610122018d0f26712120e44ba226248a2301c7181e5110f2494a172c7c89e521c694443060e4458588 0 (by decide +kernel) 82
private theorem h69 : ¬Fits 82 0x3ffffffffffffffffffc0 0x6ff600000000000000000 0x500000000000000000000 0x400000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h66
  · intro e0 bit; exact h67
  · intro e0 e1 bit; exact h68
private theorem h70 : ¬Fits 82 0x3ffffffffffffffffffc0 0x6ec000000000000000000 0x528000000000000000000 0x400000000000000000000 := by
  exact walk_sound 77 _ _ _ _ 0x12181a58b90145ca0f326080d4c2c5094e54716145c68b284c790309860e1218b1a1a607a31c285954a4d1282e54b0c1c18c21483cda34e4ca903a508952234709388ce8d2e48b8c165cc151c6920e18244282c34c90423450c2e6879546386094844495462c80a2a6449e3aa050c305d19a1a191971e5cc911848a0d2e8068f145cb09208c88e2844e961250825362c3192c7cb1228451982084fa13434407 0 (by decide +kernel) 82
private theorem h71 : ¬Fits 82 0x3dffffffffffffffffec0 0x6eeec0000000000000000 0x500000000000000000028 0x420000000000000000000 := by
  exact walk_sound 75 _ _ _ _ 0x1d26409991454b920e5c98c328880e123d2171860d1334185181c8898c40608252a1869e32253142644c0e4698b0b 0 (by decide +kernel) 82
private theorem h72 : ¬Fits 82 0x3dffffffffffffffffec0 0x6ec000000000000000000 0x505000000000000000028 0x420000000000000000000 := by
  exact walk_sound 75 _ _ _ _ 0x11962251199166ca8e403c819182921a1e2ca8c283c51d164cb0b143901318190931e4c90f14607160ca0595222c9231c18618303c99546606094e5c8972424719309448e1850d8f289080d208c9242a38e8f2634b0e189ca8d28447092a9888c148cc0e2e507892844c941e3099312552091e50a0f2a6caa03030507 0 (by decide +kernel) 82
private theorem h73 : ¬Fits 82 0x3dffffffffffffffffec0 0x6ec000000000000000000 0x500000000000000000028 0x424200000000000000000 := by
  exact walk_sound 75 _ _ _ _ 0xb8c0e8d4231848b8d4a5c7914e6061524405251c3cb0a2c8498c0e606912e28b904e4460b36351981c3498d30444a5304cb204234586 0 (by decide +kernel) 82
private theorem h74 : ¬Fits 82 0x3dfffffffffffffffffc0 0x6ec000000000000000000 0x500000000000000000028 0x420000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h71
  · intro e0 bit; exact h72
  · intro e0 e1 bit; exact h73
private theorem h75 : ¬Fits 82 0x3ffffffffffffffffffc0 0x6ec000000000000000000 0x500000000000000000000 0x420000000000000000000 := by
  apply split (p:=77) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h74
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h76 : ¬Fits 82 0x3ffffffffffffffffffe0 0x6ec000000000000000000 0x500000000000000000000 0x400000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h69
  · intro e0 bit; exact h70
  · intro e0 e1 bit; exact h75
private theorem h77 : ¬Fits 82 0x3afffffffffffffffff20 0x6dfb60000000000000000 0x550000000000000000000 0x400000000000000000050 := by
  exact walk_sound 74 _ _ _ _ 0x84c10325c508286861c4830709485451544488182874c88424c48536685264a8cb8d305530d226910c18988282858c094a9090b 0 (by decide +kernel) 82
private theorem h78 : ¬Fits 82 0x3afffffffffffffffff20 0x6db000000000000000000 0x55aa00000000000000000 0x400000000000000000050 := by
  exact walk_sound 74 _ _ _ _ 0x4a58799503c61b1c4869022311901e4100f1814412323530c368889920809112aa078b14587a5344d1124a2c41618409211628689 0 (by decide +kernel) 82
private theorem h79 : ¬Fits 82 0x3afffffffffffffffff20 0x6db000000000000000000 0x550000000000000000000 0x408000000000000000050 := by
  exact walk_sound 74 _ _ _ _ 0x90ea11698b0f3640796162862630392961c5110e162920d225851a24385892c411111e4910f4c2c4a41488b8f2e3090d166138f2e5121b18284232634c9a183cc8d2c28c251a245a62428d151230e90164900a18385931e552131850a0a245858d3468ea54040405 0 (by decide +kernel) 82
private theorem h80 : ¬Fits 82 0x3afffffffffffffffffa0 0x6db000000000000000000 0x550000000000000000000 0x400000000000000000050 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h77
  · intro e0 bit; exact h78
  · intro e0 e1 bit; exact h79
private theorem h81 : ¬Fits 82 0x3bfffffffffffffffffa0 0x6db000000000000000000 0x550000000000000000000 0x400000000000000000010 := by
  apply split (p:=76) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h80
private theorem h82 : ¬Fits 82 0x3bfffffffffffffffffa0 0x6c0000000000000000000 0x555400000000000000000 0x400000000000000000010 := by
  exact walk_sound 76 _ _ _ _ 0x271450596302c6143028d1116384912840d181228d96125938914303a03238b9b1c24ca84e3861f2e4d394188ce1b36813191250989164038526505991660689367478f2a9468c4a24c1e3664b162480e1e385d09f186089c2840b97302c29a4e98a181e2ce1228709141424998164d08e143908d0a6910e48145072a687962234594285879b22650a71424608 0 (by decide +kernel) 82
private theorem h83 : ¬Fits 82 0x3afffffffffffffffff80 0x6c000000000000000006c 0x57a800000000000000000 0x410000000000000000010 := by
  exact walk_sound 74 _ _ _ _ 0xe143e2c91d1a90e101444c0e385870a1034c0e2c6058a4e6538d188498d1c294922055191147d30c4a3440b127090f3234899327488e106c98f52a13a21e4491c1e206a2264091a1a24b151250f9210286253430ba6222481618808884aa0c8f50644141a3860a44606172a286953040d0e323c6081c648212220aa7184d1a91a24587 0 (by decide +kernel) 82
private theorem h84 : ¬Fits 82 0x3afffffffffffffffff80 0x6c000000000000000006c 0x550000000000000000000 0x430800000000000000010 := by
  exact walk_sound 74 _ _ _ _ 0x4e64d1850507a8342d4971c60b1210312181e54c0e104ca902c887881494b8d266880b164cc0f328c80a10253991a54b0f188cb90267490c1454c0c30486892e586a2502c5084a5d02628353161a20b1a1a5c699243040b4260694443c71a324c526222c487 0 (by decide +kernel) 82
private theorem h85 : ¬Fits 82 0x3afffffffffffffffffa0 0x6c000000000000000006c 0x550000000000000000000 0x410000000000000000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h83
  · intro e0 e1 bit; exact h84
private theorem h86 : ¬Fits 82 0x3bfffffffffffffffffa0 0x6c0000000000000000000 0x550000000000000000000 0x410000000000000000010 := by
  apply split (p:=76) (by decide)
  · intro bit; exact h85
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h87 : ¬Fits 82 0x3bfffffffffffffffffe0 0x6c0000000000000000000 0x550000000000000000000 0x400000000000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h81
  · intro e0 bit; exact h82
  · intro e0 e1 bit; exact h86
private theorem h88 : ¬Fits 82 0x3ffffffffffffffffffe0 0x6c0000000000000000000 0x550000000000000000000 0x400000000000000000000 := by
  apply split (p:=78) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h87
private theorem h89 : ¬Fits 82 0x3bfffffffffffffffff80 0x6ffd80000000000000000 0x500000000000000000014 0x440000000000000000000 := by
  exact walk_sound 75 _ _ _ _ 0x134c58714244060e5050b1444386083490c1610412121c588162838d14405840c3038b124058b18244072048350244aa0a0a 0 (by decide +kernel) 82
private theorem h90 : ¬Fits 82 0x3bfffffffffffffffff80 0x6f6000000000000000000 0x514000000000000000014 0x440000000000000000000 := by
  exact walk_sound 75 _ _ _ _ 0x111420a4794165cc8c268c68b124c98b30905893880a184858a0c4068916483880a46646951688a0a1c58916186910d161ce92223d40e18a07952c7488d0e78d14484061834494101460c283838488 0 (by decide +kernel) 82
private theorem h91 : ¬Fits 82 0x3bfffffffffffffffff80 0x6f6000000000000000000 0x500000000000000000014 0x451000000000000000000 := by
  exact walk_sound 75 _ _ _ _ 0x1f1e5c6932490b8c1850a0f1070612343859f2c34993202cb96145cf9116203a44438887224479922345a22a5479338348a41c2c392424058a4a6479542446a5326108b18553a3242c78a0e849112e7058d2660790424860a2a8871044494a6142c388485861648308181c8090c4030b223428409 0 (by decide +kernel) 82
private theorem h92 : ¬Fits 82 0x3bfffffffffffffffffc0 0x6f6000000000000000000 0x500000000000000000014 0x440000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h89
  · intro e0 bit; exact h90
  · intro e0 e1 bit; exact h91
private theorem h93 : ¬Fits 82 0x3bfffffffffffffffff40 0x6cd800000000000000000 0x528000000000000000014 0x440000000000000000000 := by
  exact walk_sound 75 _ _ _ _ 0x46512a9448cb133a4871a162530e1e5c6182c6480b122900e22606a62e40e8f16248a520648a11c254224c3c50826790284c6070a2a586161c3c50b3a48998242460f44344972638c281a285885298c0b3428b931630b92464c51a4834588206071b2a34590342cc9c20305262c5879432392244c48486 0 (by decide +kernel) 82
private theorem h94 : ¬Fits 82 0x3bfffffffffffffffff40 0x6c0000000000000000000 0x52a500000000000000014 0x440000000000000000000 := by
  exact walk_sound 75 _ _ _ _ 0xa088e305850d3234994166c61416283282a44d121c28c971a44ea9182c4a82c38a951418b251834897269d1952050b232c30b1024591100c344914aa52162e3c598203481e222c61d2438b0d345cba31c30488 0 (by decide +kernel) 82
private theorem h95 : ¬Fits 82 0x3bfffffffffffffffff40 0x6c0000000000000000000 0x528000000000000000014 0x448800000000000000000 := by
  exact walk_sound 75 _ _ _ _ 0x509ca961880a0c526459050508162c305995040b9648304094e6059728247251a40d0c2c8c8891028f923a58c8d164ca8e2a9070914a4b0f362ca0d1260a8e4648ea81628406 0 (by decide +kernel) 82
private theorem h96 : ¬Fits 82 0x3bfffffffffffffffffc0 0x6c0000000000000000000 0x528000000000000000014 0x440000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h93
  · intro e0 bit; exact h94
  · intro e0 e1 bit; exact h95
private theorem h97 : ¬Fits 82 0x3bfffffffffffffffffc0 0x6c0000000000000000000 0x500000000000000000014 0x462000000000000000000 := by
  exact walk_sound 76 _ _ _ _ 0x3a68ca53470e991e7468f3428b0f462860b3c48811383cd94322c80c1ca1327304059b20449a11a3c51d2648a161c34c961850e8f1c1c4282c40b261c34b181864a2516283953230a9e202cc274660a26242ca111a385080c594191a7888f2a9468b1054b91344928e182899a1e64b9b1e285a52c38d261a2c90f1849110165cc22281851a2834a15166118c1458fa81e20389 0 (by decide +kernel) 82
private theorem h98 : ¬Fits 82 0x3bfffffffffffffffffe0 0x6c0000000000000000000 0x500000000000000000014 0x440000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h92
  · intro e0 bit; exact h96
  · intro e0 e1 bit; exact h97
private theorem h99 : ¬Fits 82 0x3ffffffffffffffffffe0 0x6c0000000000000000000 0x500000000000000000000 0x440000000000000000000 := by
  apply split (p:=78) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h98
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h100 : ¬Fits 82 0x3fffffffffffffffffff0 0x6c0000000000000000000 0x500000000000000000000 0x400000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h76
  · intro e0 bit; exact h88
  · intro e0 e1 bit; exact h99
private theorem h101 : ¬Fits 82 0x3dfffffffffffffffff10 0x63cf18000000000000000 0x5a0000000000000000000 0x400000000000000000020 := by
  exact walk_sound 75 _ _ _ _ 0x1e2e4cd2622388a52450da5322441b46649a534304a6489468e3480a102a9460930409953884e1f489870b 0 (by decide +kernel) 82
private theorem h102 : ¬Fits 82 0x3dfffffffffffffffff10 0x638c00000000000000000 0x5ab400000000000000000 0x400000000000000000020 := by
  exact walk_sound 75 _ _ _ _ 0x34808224e9480d1620c942010c9f5098b1c2e2cf1528a12151424f972a3c4042e50692384c5914a34d9940a0d1f4e2848c 0 (by decide +kernel) 82
private theorem h103 : ¬Fits 82 0x3dfffffffffffffffff10 0x638c00000000000000000 0x5a0000000000000000000 0x408000000000000000020 := by
  exact walk_sound 75 _ _ _ _ 0xa0a0c184cd0d142c9961a5930d1424f92205108e1e705131a652a0162441746586152c444112438ca61c345a1323d4182020d971e6938e1630b1c146528a1664811346d38b1054b253434484 0 (by decide +kernel) 82
private theorem h104 : ¬Fits 82 0x3dfffffffffffffffff90 0x638c00000000000000000 0x5a0000000000000000000 0x400000000000000000020 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h101
  · intro e0 bit; exact h102
  · intro e0 e1 bit; exact h103
private theorem h105 : ¬Fits 82 0x3dfffffffffffffffff90 0x630000000000000000000 0x5b6800000000000000000 0x400000000000000000020 := by
  exact walk_sound 76 _ _ _ _ 0x85496165d1171c1109716646a224311161658a0b18104a82e48b981c10e181a98709328468b145d1962268d043c806891844d8f503471128a089620a0d95383c60b141c9242638b19161ca261e453182e1c618429860b4c6cc17228cd8e423d21f1c4c69f089851a2e9d293222cb114650714343ca271a1cb1618388920e292911e70d931a5530c3484687385cb211e2c488 0 (by decide +kernel) 82
private theorem h106 : ¬Fits 82 0x3cfffffffffffffffff80 0x673000000000000000000 0x5a000000000000000005a 0x410000000000000000020 := by
  exact walk_sound 74 _ _ _ _ 0x274c849912c58609285060d42607972644597263cba6182c492362c92716305242e5108c1c405174e2c6a91898509426c79630245192e30d281a28588322140d4a9d3941e31296185c98b1a24e283034a982a344173058412464cea918245202444a171228c97126128f1030e95205ca8f1a5890f2e9080814512962e3088e5048587 0 (by decide +kernel) 82
private theorem h107 : ¬Fits 82 0x3cfffffffffffffffff80 0x630000000000000000000 0x5a000000000000000005a 0x451000000000000000022 := by
  exact walk_sound 74 _ _ _ _ 0x27469cb8f425078d2e2c9161060b2310246a71a40916166938f12392961868a081c8c990349470c0e50b872c9c6882a88e974850812243c40e1298b8e2e5048c2e5061c443c4882e607184a344952a90825282038a 0 (by decide +kernel) 82
private theorem h108 : ¬Fits 82 0x3cfffffffffffffffff90 0x630000000000000000000 0x5a000000000000000005a 0x410000000000000000020 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h106
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h107
private theorem h109 : ¬Fits 82 0x3dfffffffffffffffff90 0x630000000000000000000 0x5a0000000000000000000 0x410000000000000000020 := by
  apply split (p:=76) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h108
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h110 : ¬Fits 82 0x3dfffffffffffffffffd0 0x630000000000000000000 0x5a0000000000000000000 0x400000000000000000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h104
  · intro e0 bit; exact h105
  · intro e0 e1 bit; exact h109
private theorem h111 : ¬Fits 82 0x3ffffffffffffffffffd0 0x630000000000000000000 0x5a0000000000000000000 0x400000000000000000000 := by
  apply split (p:=77) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h110
private theorem h112 : ¬Fits 82 0x3ffffffffffffffffff50 0x60c000000000000000000 0x5ad000000000000000000 0x400000000000000000000 := by
  exact walk_sound 77 _ _ _ _ 0x9242c108a81e2cd252430da426814244ca0c0f2224b99166538d186d1a42c9c81b38509a53a2cd11462c90a40706181a90a0d323821c322d38d1490a8b2e9458c1e6128d1494d0c345059a2898b0a08193921e7929b1864f282241398428c791288c6a01e6cda52228488 0 (by decide +kernel) 82
private theorem h113 : ¬Fits 82 0x3ffffffffffffffffff50 0x600000000000000000000 0x5af5a0000000000000000 0x400000000000000000000 := by
  exact walk_sound 77 _ _ _ _ 0x3e6c52026605912660b9a3875429106c20c2e792a73a212923298c282a50b0422406a5484901f3c4cb843a110a83068c8f2e48f9b5018f86321928a2480f9e225420c4078c9d38450904a9841128485863e94b962a4461b34a4c18142538410251962e7850d2688fa2224078e 0 (by decide +kernel) 82
private theorem h114 : ¬Fits 82 0x3ffffffffffffffffff50 0x600000000000000000000 0x5ad000000000000000000 0x408000000000000000000 := by
  exact walk_sound 77 _ _ _ _ 0x54f9450a51913284b904c449081e70a10328080f126091042648934048d994a346273088c89328c68c463ca1f1a20f88182d2151c5c7a5263059f1e31297185148e126920d162020a1c312222a40b101c3cb971c60e901e20c192240ea436853884e5c59732346123064ca31630ca43e70c132238a141844a0e1a4cd112a8c70d0828486 0 (by decide +kernel) 82
private theorem h115 : ¬Fits 82 0x3ffffffffffffffffffd0 0x600000000000000000000 0x5ad000000000000000000 0x400000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h112
  · intro e0 bit; exact h113
  · intro e0 e1 bit; exact h114
private theorem h116 : ¬Fits 82 0x3dfffffffffffffffff80 0x618000000000000000030 0x5fa000000000000000000 0x420000000000000000000 := by
  exact walk_sound 75 _ _ _ _ 0x8098b2e4458c34585174a3840d30546134a386974a64f2734288911a2c7a7365c8162834a1b20305895264699209498b1c9ca0d2e5050e1a54d0b348090a1090c8b2a5c58c309c6214c344113630a8c364c40b389071928211a51a28487 0 (by decide +kernel) 82
private theorem h117 : ¬Fits 82 0x3dfffffffffffffffff80 0x600000000000000000030 0x5ffe80000000000000000 0x420000000000000000000 := by
  exact walk_sound 75 _ _ _ _ 0x10131c686162c606882e4c69d3e3c7092470c133681325163d49a2c548144e64d07289c6082884d9a4e60d1810353982248a0d0e60b231a3058a 0 (by decide +kernel) 82
private theorem h118 : ¬Fits 82 0x3dfffffffffffffffff80 0x600000000000000000030 0x5fa000000000000000000 0x430800000000000000000 := by
  exact walk_sound 75 _ _ _ _ 0xd232c9d429285462638385952e3c38d224129a185c5982828688205c6903c50714223cc9b422c5242a50821204cb23222918f1a5470b42649222231111246061a209478a1620a161e7121b2c2d115145c6a82e510911a2d216188cb0c46586a82e30c184a2940f1620389 0 (by decide +kernel) 82
private theorem h119 : ¬Fits 82 0x3dfffffffffffffffffc0 0x600000000000000000030 0x5fa000000000000000000 0x420000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h116
  · intro e0 bit; exact h117
  · intro e0 e1 bit; exact h118
private theorem h120 : ¬Fits 82 0x3dfffffffffffffffffc0 0x600000000000000000030 0x5a0000000000000000000 0x462000000000000000000 := by
  exact walk_sound 76 _ _ _ _ 0xe90328ca9f306890e4a78e8f24391911894b8b2c8ca8c1c54518322cc144e3c58710349273434c1b1c2899c1e5ce90182cc8c266118c2074e232c30aa34858b8e30603152c2c38a1a212962a693941e208961c70a88161d292223d0101c611a81e60ba31a1c40a3a4c71a2c286132a34da51c285a72a2c8a31e28b9716651271820d171c293111a1c309 0 (by decide +kernel) 82
private theorem h121 : ¬Fits 82 0x3dfffffffffffffffffd0 0x600000000000000000030 0x5a0000000000000000000 0x420000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h119
  · intro e0 e1 bit; exact h120
private theorem h122 : ¬Fits 82 0x3ffffffffffffffffffd0 0x600000000000000000000 0x5a0000000000000000000 0x420000000000000000000 := by
  apply split (p:=77) (by decide)
  · intro bit; exact h121
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h123 : ¬Fits 82 0x3fffffffffffffffffff0 0x600000000000000000000 0x5a0000000000000000000 0x400000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h111
  · intro e0 bit; exact h115
  · intro e0 e1 bit; exact h122
private theorem h124 : ¬Fits 82 0x3ffffffffffffffffff80 0x67bcc0000000000000000 0x500000000000000000000 0x480000000000000000000 := by
  exact walk_sound 76 _ _ _ _ 0xe93207498e1a9498f287c88e1094b0f3c30b0b105920d329460a0ea0b0d2c4068c42608164240707285c39628445172e30b24282c41f3e48f1f1c44c9a144908f1a44fa24a513124a5141a4ea4809 0 (by decide +kernel) 82
private theorem h125 : ¬Fits 82 0x3ffffffffffffffffff80 0x673000000000000000000 0x514000000000000000000 0x480000000000000000000 := by
  exact walk_sound 76 _ _ _ _ 0xb9b448881246949894e4869b224048b44308961a68c22203448a4c7081d228878c16687141a48d0d2494689389110c1420c10444471e4441416249890c2c486081470890346c50b2a947183e3c50c1288a892a6860a3a54517344058d2c544964838598325878a1874b9e3434407 0 (by decide +kernel) 82
private theorem h126 : ¬Fits 82 0x3ffffffffffffffffff80 0x673000000000000000000 0x500000000000000000000 0x492000000000000000000 := by
  exact walk_sound 76 _ _ _ _ 0x50a9f529c8971828f92205cb0c1624f9320587902e6938e1620e931c685932e2c88f20345131c4491a1e6118c146d09a40953a95040487 0 (by decide +kernel) 82
private theorem h127 : ¬Fits 82 0x3ffffffffffffffffffc0 0x673000000000000000000 0x500000000000000000000 0x480000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h124
  · intro e0 bit; exact h125
  · intro e0 e1 bit; exact h126
private theorem h128 : ¬Fits 82 0x3dfffffffffffffffff40 0x66cc00000000000000000 0x528000000000000000000 0x480000000000000000024 := by
  exact walk_sound 75 _ _ _ _ 0x4a505a73a4c51526389a7243460b2a58725309c60a3439194185d1a216184a24a34a172a3830b508478d1678a0e302c4942838b124c3c50c463089412593911650711329c7090c7479028986111e5071a4c4c688 0 (by decide +kernel) 82
private theorem h129 : ¬Fits 82 0x3dfffffffffffffffff40 0x660000000000000000000 0x52a500000000000000000 0x480000000000000000024 := by
  exact walk_sound 75 _ _ _ _ 0x6c80e3c488082a5080d2c545174c3c3152e294251820597325c6942e1930d1449414506cb142098d0d50546964c3c30816a0c8e2a6861c2c1840a2a604103c445192048da71818589 0 (by decide +kernel) 82
private theorem h130 : ¬Fits 82 0x3dfffffffffffffffff40 0x660000000000000000000 0x528000000000000000000 0x489000000000000000024 := by
  exact walk_sound 75 _ _ _ _ 0x98e992c412991860c0e1098d0e3058888169cc8f345c68a2868618503c5884670717283c6182a44ba620205894a546993624615322cba620304162c38b251c20d262c485941284b981830c241634506 0 (by decide +kernel) 82
private theorem h131 : ¬Fits 82 0x3dfffffffffffffffffc0 0x660000000000000000000 0x528000000000000000000 0x480000000000000000024 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h128
  · intro e0 bit; exact h129
  · intro e0 e1 bit; exact h130
private theorem h132 : ¬Fits 82 0x3ffffffffffffffffffc0 0x660000000000000000000 0x528000000000000000000 0x480000000000000000000 := by
  apply split (p:=77) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h131
private theorem h133 : ¬Fits 82 0x3dffffffffffffffffec0 0x666600000000000000000 0x500000000000000000028 0x4a4000000000000000000 := by
  exact walk_sound 75 _ _ _ _ 0x3298d0d2c44e8e2029013225480d1468ca71c243934c6c7984a405992240c8d2e548073239390165cc27181c49a2a589994a50506 0 (by decide +kernel) 82
private theorem h134 : ¬Fits 82 0x3dffffffffffffffffec0 0x660000000000000000000 0x505000000000000000028 0x4a4000000000000000000 := by
  exact walk_sound 75 _ _ _ _ 0x98b20466868624607152a2c309363099a2e34b251c54aa4121858a4e5871a1864c06209888b124cb8e506881130307a3263cc980c2cd1516552891c30507 0 (by decide +kernel) 82
private theorem h135 : ¬Fits 82 0x3dffffffffffffffffec0 0x660000000000000000000 0x500000000000000000028 0x4a4a40000000000000000 := by
  exact walk_sound 75 _ _ _ _ 0x351264c5c89b3c6ca16149cb180e309152c444a53644a991c6940a123031348447152830519283099b203848b 0 (by decide +kernel) 82
private theorem h136 : ¬Fits 82 0x3dfffffffffffffffffc0 0x660000000000000000000 0x500000000000000000028 0x4a4000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h133
  · intro e0 bit; exact h134
  · intro e0 e1 bit; exact h135
private theorem h137 : ¬Fits 82 0x3ffffffffffffffffffc0 0x660000000000000000000 0x500000000000000000000 0x4a4000000000000000000 := by
  apply split (p:=77) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h136
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h138 : ¬Fits 82 0x3ffffffffffffffffffe0 0x660000000000000000000 0x500000000000000000000 0x480000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h127
  · intro e0 bit; exact h132
  · intro e0 e1 bit; exact h137
private theorem h139 : ¬Fits 82 0x3efffffffffffffffff20 0x61c300000000000000000 0x550000000000000000000 0x480000000000000000048 := by
  exact walk_sound 75 _ _ _ _ 0x4a586922e246162c24b101e145243038c904a4869a483099a485c2891680d8e286070a4e68795424048b44507994c4051b2a40d1e1c2c48544605991860fa51c24c0c246c59c3a9860a363128a403c8994c40688 0 (by decide +kernel) 82
private theorem h140 : ¬Fits 82 0x3efffffffffffffffff20 0x618000000000000000000 0x55aa00000000000000000 0x480000000000000000048 := by
  exact walk_sound 75 _ _ _ _ 0x4a5469c2454596229068f185cc892ca460d2aa06242e8828b146c9102e30d2550345133094c965064597424060e329cb0b2e3ce111430f963028c0c2e60aa81a2c488 0 (by decide +kernel) 82
private theorem h141 : ¬Fits 82 0x3efffffffffffffffff20 0x618000000000000000000 0x550000000000000000000 0x489000000000000000048 := by
  exact walk_sound 75 _ _ _ _ 0x254e705a4324931918350961c9521b1864b8e162529b1a4cc8e1244892309078e16952151860b0b1450a0c308c68b12212161450a8f183891a18552901a25425168c90e18647112c2cd11483c58942348952060a8e34447251e28405 0 (by decide +kernel) 82
private theorem h142 : ¬Fits 82 0x3efffffffffffffffffa0 0x618000000000000000000 0x550000000000000000000 0x480000000000000000048 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h139
  · intro e0 bit; exact h140
  · intro e0 e1 bit; exact h141
private theorem h143 : ¬Fits 82 0x3ffffffffffffffffffa0 0x618000000000000000000 0x550000000000000000000 0x480000000000000000000 := by
  apply split (p:=76) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h142
private theorem h144 : ¬Fits 82 0x3ffffffffffffffffffa0 0x600000000000000000000 0x555400000000000000000 0x480000000000000000000 := by
  exact walk_sound 77 _ _ _ _ 0x84a8a4a4078c1e54718443c60b1e6471442406182a38da55098c8d484c696101478a124c9192034d1c502c71a3a9c9963094b8d4834989505c997125c8901028612362cba31e30e9f3e693151468c8b1a9541a1a70909307870a182142832351101a44e901c28e8e245920d1650b0b247840a1824287 0 (by decide +kernel) 82
private theorem h145 : ¬Fits 82 0x3ffffffffffffffffffa0 0x600000000000000000000 0x550000000000000000000 0x492000000000000000000 := by
  exact walk_sound 77 _ _ _ _ 0x94e8f286901620690921890b0b2668617262cd8c28283891a7d38b3a6869f224061c223849e22409202230d1a50345074858d0b1a547104a607971e4470c12a1317144cb901664b8a3c58925142c487106531b204c59a1c44c1a18248161e5d1101a28d91203ce8a326540e1648b9328753a32e3cc8b2224405 0 (by decide +kernel) 82
private theorem h146 : ¬Fits 82 0x3ffffffffffffffffffe0 0x600000000000000000000 0x550000000000000000000 0x480000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h143
  · intro e0 bit; exact h144
  · intro e0 e1 bit; exact h145
private theorem h147 : ¬Fits 82 0x3ffffffffffffffffff60 0x60c000000000000000000 0x500000000000000000000 0x4c8000000000000000000 := by
  exact walk_sound 77 _ _ _ _ 0x144a8d39a44a53171c60a0a125ca971a3cc25323899b1e5510e122c3184c588123a54d101635117264510f165530d2e4450b287850c12184212c80b941834a921c64fa11a2d2282e910162e286163430c2516344892a50513503c5a52a488242430da7145140f4830688329cc103444f101a253171e5488f1444a10485d20a1220e9824444252c2c305 0 (by decide +kernel) 82
private theorem h148 : ¬Fits 82 0x3ffffffffffffffffff60 0x600000000000000000000 0x50a000000000000000000 0x4c8000000000000000000 := by
  exact walk_sound 77 _ _ _ _ 0x349131026490981e68c8a229090f342ca10142501620707132a385182e3d01542284884a68ca750a5311284079a369878e2e54d922068f9f1840a242a2c8982c5c50c1c59314508d38a265c60e4a50716529c70b128ca8d485cc8b1260b8c289060b1414406 0 (by decide +kernel) 82
private theorem h149 : ¬Fits 82 0x3ffffffffffffffffff60 0x600000000000000000000 0x500000000000000000000 0x4c9900000000000000000 := by
  exact walk_sound 77 _ _ _ _ 0x48e4084c9d44153a81a6441a42154272a2462750a53282a3cb094e549932a5431a4260c9324511184888c0c465cb17423860b3ca0a94244d30c44550121e486861624d932e8142426444a72c4ca9222245a32e40b22242c897205900c162440a 0 (by decide +kernel) 82
private theorem h150 : ¬Fits 82 0x3ffffffffffffffffffe0 0x600000000000000000000 0x500000000000000000000 0x4c8000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h147
  · intro e0 bit; exact h148
  · intro e0 e1 bit; exact h149
private theorem h151 : ¬Fits 82 0x3fffffffffffffffffff0 0x600000000000000000000 0x500000000000000000000 0x480000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h138
  · intro e0 bit; exact h146
  · intro e0 e1 bit; exact h150
private theorem h152 : ¬Fits 82 0x3fffffffffffffffffff8 0x600000000000000000000 0x500000000000000000000 0x400000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h100
  · intro e0 bit; exact h123
  · intro e0 e1 bit; exact h151
private theorem h153 : ¬Fits 82 0x3fffffffffffffffffffc 0x600000000000000000000 0x400000000000000000000 0x400000000000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h65
  · intro e0 bit; exact h152
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h154 : ¬Fits 82 0x3fffffffffffffffffffe 0x400000000000000000000 0x400000000000000000000 0x400000000000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h153
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬TargetSums.Avoidable 82 3 := initial h154
end KG82At82

namespace KB82
theorem forced_82 : ¬TargetSums.Avoidable 82 3 := KG82At82.result
end KB82


theorem TargetSums.composite_82 : TargetSums.composite_82.Statement := KB82.forced_82
