import TargetSums.Statements

namespace KS123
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
end KS123

namespace KS123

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

end KS123

namespace KS123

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
end KS123

namespace KG123At123
open KS123
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 123 0x7fffffffffffffffffffffffeffefb0 0xffffffffffff8000000000000000000 0x8000000000000000000000000000000 0x8000000000000000000000000000000 := by
  exact walk_sound 117 _ _ _ _ 0xb389d91a464891b58a8f8d50a4cbd24ed7305e98c9b3a70f9d4271e97368ca97347503d744498f3e2c72a70109a110110156ac569e 0 (by decide +kernel) 123
private theorem h1 : ¬Fits 123 0x7fffffffffffffffffffffffeffefb0 0xffffff8000000000000000000000000 0x8000008000000000000000000000000 0x8000000000000000000000000000000 := by
  exact walk_sound 117 _ _ _ _ 0x4ef1e2a78e532258dd42d2a39292204090f3a383a754282057294a264ea9eba0888a2b509c9261e7d3ae224cf8d4a9de924ea13bd28692947a4cb25626991a60cd8b43a9979964a4f2542e16a042e1b0f4c4dc8f10a5d0a2ab149240590ac4670f277a3d49d3e1c5a356846b63ca0fa04e747b76ad971d46895a9742912974d8b17 0 (by decide +kernel) 123
private theorem h2 : ¬Fits 123 0x7ffffffffffffffffffffffffffefb0 0xffffff8000000000000000000000000 0x8000000000000000000000000000000 0x8000000000000000000000000000000 := by
  apply split (p:=24) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h1
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h3 : ¬Fits 123 0x7ff7fffffffffffffffffffffffe3b0 0xffffffffc0000000000000000000000 0x8008000000000000000000000000000 0x8000000000000000000000000001000 := by
  exact walk_sound 115 _ _ _ _ 0x429079b607891d523d3363a20e2b50ed92058814b450f4a094e6d50f3099d3926957296ae90b62270fa80a954b128694ad46bd4ac50e9015 0 (by decide +kernel) 123
private theorem h4 : ¬Fits 123 0x7ff7fffffffffffffffffffffffe3b0 0xffffff0000000000000000000000000 0x8028020000000000000000000000000 0x8000000000000000000000000001000 := by
  exact walk_sound 115 _ _ _ _ 0x4a24da5103cca25e80787108093278dd01d2eb5bb96c888bd1eec7122e712a30e70eb3369589550f4896 0 (by decide +kernel) 123
private theorem h5 : ¬Fits 123 0x7ff7fffffffffffffffffffffffe3b0 0xffffff0000000000000000000000000 0x8008000000000000000000000000000 0x8020000000000000000000000001004 := by
  exact walk_sound 115 _ _ _ _ 0x212c714a21a80c161e8533b42ece115688ba34a3c6b94e6d59c24410191a993152075a914ae080d64f071312850265265011446ca201c10da034dce1056e1c996e38f1f34cce101e8d32b409cf14109ce953e78ca35684907 0 (by decide +kernel) 123
private theorem h6 : ¬Fits 123 0x7ff7fffffffffffffffffffffffe7b0 0xffffff0000000000000000000000000 0x8008000000000000000000000000000 0x8000000000000000000000000001000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h3
  · intro e0 bit; exact h4
  · intro e0 e1 bit; exact h5
private theorem h7 : ¬Fits 123 0x7ff7fffffffffffffffffffffffe7b0 0xfff8000000000000000000000000000 0x8018010000000000000000000000000 0x8000000000000000000000000001000 := by
  exact walk_sound 116 _ _ _ _ 0x1b1032458a0303dca02a452161c88fa22255137223c6a25c7dc201e8448a28886956c756312094d9268894906cd5e224664a292298c0e1e81b104aa442668f490d4cd168e78e56185ae56b74215d2c789dcbb1c152ad50ec38808c9d9f4e71229764c517 0 (by decide +kernel) 123
private theorem h8 : ¬Fits 123 0x7fe7fffffffffffffffffffffffe3b0 0xfffffe0000000000000000000000000 0x8008000000000000000000000000800 0x8010000000000000000000000001002 := by
  exact walk_sound 114 _ _ _ _ 0x48dca915880f244470c941a250222a8959a1e382ba784c7a02079d961c85d92764c7853a78721363c9204ad5093081deaa284d19a4a749151e78e9240dca9146f49a17a358b920504a10e9dc210e10dad444029b38f4e91469471e383cdb8343821e4a9571e261cf1f40e0ba26284908 0 (by decide +kernel) 123
private theorem h9 : ¬Fits 123 0x7fe7fffffffffffffffffffffffe3b0 0xfff8000000000000000000000000000 0x8028020000000000000000000000802 0x8010000000000000000000000001002 := by
  exact walk_sound 114 _ _ _ _ 0x268189740513bc4055e1d607ce1a36d47bb7a5d61540944994a3921970606905a890a57a39a235860b96 0 (by decide +kernel) 123
private theorem h10 : ¬Fits 123 0x7fe7fffffffffffffffffffffffe3b0 0xfff8000000000000000000000000000 0x8008000000000000000000000000800 0x8030040000000000000000000001006 := by
  exact walk_sound 114 _ _ _ _ 0x1c729129b3a8caa10a78e88081c9a6305911158647840a5cb9a429880534790bc262039268749254844f237258b8f4280ba5685d0b6243c70d709c91e3c209845a78e147a789875270c1a1c108a346ec90758f58317a114bd0e40a89 0 (by decide +kernel) 123
private theorem h11 : ¬Fits 123 0x7fe7fffffffffffffffffffffffe7b0 0xfff8000000000000000000000000000 0x8008000000000000000000000000800 0x8010000000000000000000000001002 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h8
  · intro e0 bit; exact h9
  · intro e0 e1 bit; exact h10
private theorem h12 : ¬Fits 123 0x7ff7fffffffffffffffffffffffe7b0 0xfff8000000000000000000000000000 0x8008000000000000000000000000000 0x8010000000000000000000000001002 := by
  apply split (p:=112) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h11
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h13 : ¬Fits 123 0x7ff7fffffffffffffffffffffffefb0 0xfff8000000000000000000000000000 0x8008000000000000000000000000000 0x8000000000000000000000000001000 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h6
  · intro e0 bit; exact h7
  · intro e0 e1 bit; exact h12
private theorem h14 : ¬Fits 123 0x7ffffffffffffffffffffffffffefb0 0xfff8000000000000000000000000000 0x8008000000000000000000000000000 0x8000000000000000000000000000000 := by
  apply split (p:=111) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h13
private theorem h15 : ¬Fits 123 0x7ffffffffffffffffffffffffffffb0 0xfff8000000000000000000000000000 0x8000000000000000000000000000000 0x8000000000000000000000000000000 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h2
  · intro e0 bit; exact h14
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h16 : ¬Fits 123 0x7dffffffffffffffffffffffffffd80 0xffffff8000000000000000000000000 0x8200000000000000000000000000000 0x8000000000000000000000000000040 := by
  exact walk_sound 115 _ _ _ _ 0x1f6a78b9d466089e22290a510286a6229471f327de981a1d3bc726d21e369119e302c81b46591af3a2ce22285940b36c91212e9cb1c4680596209d111181c38f36cc7ad42c0f2d42591072a91d913a752a2765cc23383472d4ed0a1348a51b734713ac3ae149744d58af4ecd3151e846bb16c5012 0 (by decide +kernel) 123
private theorem h17 : ¬Fits 123 0x7dffffffffffffffffffffffffffd80 0xffff000000000000000000000000000 0x8241000000000000000000000000000 0x8000000000000000000000000000040 := by
  exact walk_sound 115 _ _ _ _ 0x488510a3ee060c742068e2cd8c1e6690da1489d8183c54ea31489b14186de9274406a04c8dd0d209489c2e89233465842234d941d4cd8e9430814a00ea56161a953b6667070f 0 (by decide +kernel) 123
private theorem h18 : ¬Fits 123 0x7dbfffffffffffffffffffffffffc80 0xffffff0000000000000000000000000 0x8200000000000000000000000000208 0x8040000000000000000000000000040 := by
  exact walk_sound 113 _ _ _ _ 0x789cb9c3e48e9a303859e48453b52e385374250ebc2e291bc2c403ba48550a41e8dc1516391943c947a26af4a0e0edd39442f0b90489de212628f1e2a790bc246079572f0d8d 0 (by decide +kernel) 123
private theorem h19 : ¬Fits 123 0x7dbfffffffffffffffffffffffffc80 0xffff000000000000000000000000000 0x828200000000000000000000000020a 0x8040000000000000000000000000040 := by
  exact walk_sound 113 _ _ _ _ 0xd11912c68b8a486d99c2a3d2a1765879c6a8d01d463131b16289a5207138f3c7c80a769ccad384c58d667c923522c6a444312924c6868b0e7500c30a4c9248b9e920e2869d5240ca9222d11c5074a0c36dd0a36e7878e 0 (by decide +kernel) 123
private theorem h20 : ¬Fits 123 0x7dbfffffffffffffffffffffffffc80 0xffff000000000000000000000000000 0x8200000000000000000000000000208 0x80c0400000000000000000000000040 := by
  exact walk_sound 113 _ _ _ _ 0x1bb63c3509474d8e8e146921948288204a3941f142c8ac407919f4634722463142a304858f6a7c525229500a448863a14387a43c3c99f18e478e4a68e133ec87371e3052368485b532711251c2932a1481b961c3d19f20a5a15189c79c18e488a16357a72a81e922c78f9046d0b0e1abd71632d499458ad3a84244587 0 (by decide +kernel) 123
private theorem h21 : ¬Fits 123 0x7dbfffffffffffffffffffffffffd80 0xffff000000000000000000000000000 0x8200000000000000000000000000208 0x8040000000000000000000000000040 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h18
  · intro e0 bit; exact h19
  · intro e0 e1 bit; exact h20
private theorem h22 : ¬Fits 123 0x7dffffffffffffffffffffffffffd80 0xffff000000000000000000000000000 0x8200000000000000000000000000000 0x8040000000000000000000000000040 := by
  apply split (p:=114) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h21
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h23 : ¬Fits 123 0x7dfffffffffffffffffffffffffff80 0xffff000000000000000000000000000 0x8200000000000000000000000000000 0x8000000000000000000000000000040 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h16
  · intro e0 bit; exact h17
  · intro e0 e1 bit; exact h22
private theorem h24 : ¬Fits 123 0x75dfffffffffffffffffffffffffb80 0xfffffc0000000000000000000000000 0x8a20000000000000000000000000000 0x8000000000000000000000000000450 := by
  exact walk_sound 113 _ _ _ _ 0x3d48551222071d151a39b99288120d204931e725880e12d891d38908092aa0e3a26307a524acd0d3481d1218384333070f963e247294ae8c0d5a54d251e9d0982ab8d8c20a4fa676888873ae53134c9089538908a22edc8951ea5d3b5238a18228d0271c788085250c334430dab0ee88123279bbd3a7901754c501a26c8ea75a84b0b 0 (by decide +kernel) 123
private theorem h25 : ¬Fits 123 0x75dfffffffffffffffffffffffff380 0xfffffe0000000000000000000000000 0x8a22880000000000000000000000000 0x8000000000000000000000000000450 := by
  exact walk_sound 112 _ _ _ _ 0x2948459b726a501622851212c90a0e3e7121d34887233cc0e1f6e38a10 0 (by decide +kernel) 123
private theorem h26 : ¬Fits 123 0x75dfffffffffffffffffffffffff380 0xfff0000000000000000000000000000 0x8a33cc5100000000000000000000000 0x8000000000000000000000000000450 := by
  exact walk_sound 112 _ _ _ _ 0x1b24248d00c1a7d11044d098c128118f4cdc88c1895c1312210a01895b101e551b926252ba26899986e344880e651a50ea1c121e8563a36e91185e7cca73664a0e 0 (by decide +kernel) 123
private theorem h27 : ¬Fits 123 0x75dfffffffffffffffffffffffff380 0xfff0000000000000000000000000000 0x8a22880000000000000000000000000 0x8010000000000000000000000000450 := by
  exact walk_sound 112 _ _ _ _ 0x381a909213c351231a3c7342c5d11f1c3520c7254888684cda2424491c40512342038620483909d183d1bd20e088d78219bc283449872dce1a3e24828489442926acb8d124922042595261a94e92107940d1e79d902824707 0 (by decide +kernel) 123
private theorem h28 : ¬Fits 123 0x75dfffffffffffffffffffffffffb80 0xfff0000000000000000000000000000 0x8a22880000000000000000000000000 0x8000000000000000000000000000450 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h25
  · intro e0 bit; exact h26
  · intro e0 e1 bit; exact h27
private theorem h29 : ¬Fits 123 0x75dffffffffffffffffffffffffff80 0xfff0000000000000000000000000000 0x8a20000000000000000000000000000 0x8000000000000000000000000000450 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h24
  · intro e0 bit; exact h28
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h30 : ¬Fits 123 0x7ddffffffffffffffffffffffffff80 0xfff0000000000000000000000000000 0x8a20000000000000000000000000000 0x8000000000000000000000000000440 := by
  apply split (p:=119) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h29
private theorem h31 : ¬Fits 123 0x7dfffffffffffffffffffffffffff80 0xfff0000000000000000000000000000 0x8a20000000000000000000000000000 0x8000000000000000000000000000040 := by
  apply split (p:=113) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h30
private theorem h32 : ¬Fits 123 0x75fffffffffffffffffffffffffef00 0xfffffffe00000000000000000000000 0x8200000000000000000000000000010 0x8800000000000000000000000000044 := by
  exact walk_sound 113 _ _ _ _ 0x4d7b35638a1a4a40e3824597973ccd29034590922cbcd142e6549f4e9d098 0 (by decide +kernel) 123
private theorem h33 : ¬Fits 123 0x75fffffffffffffffffffffffffef00 0xffffe00000000000000000000000000 0x8208200000000000000000000000010 0x8800000000000000000000000000044 := by
  exact walk_sound 113 _ _ _ _ 0x855ba7a8d0376e8881f3290ea034495bc768d8a0387d5a03e89c962028da53e88c373a8901a3e6d23134606ad3050b10148539c36710141e84fad4648708 0 (by decide +kernel) 123
private theorem h34 : ¬Fits 123 0x75fffffffffffffffffffffffffef00 0xffffe00000000000000000000000000 0x8200000000000000000000000000010 0x8808800000000000000000000000044 := by
  exact walk_sound 113 _ _ _ _ 0x4ee9db74281ab94440f9b446511c247541166dc5b13868f98488cc253440a0856e9da948591a1485ce161c951283a5488b686c80a 0 (by decide +kernel) 123
private theorem h35 : ¬Fits 123 0x75fffffffffffffffffffffffffff00 0xffffe00000000000000000000000000 0x8200000000000000000000000000010 0x8800000000000000000000000000044 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h32
  · intro e0 bit; exact h33
  · intro e0 e1 bit; exact h34
private theorem h36 : ¬Fits 123 0x74ffffffffffffffffffffffffffd00 0xfffff80000000000000000000000000 0x8304000000000000000000000000010 0x88000000000000000000000000000cc := by
  exact walk_sound 112 _ _ _ _ 0xc0d13365c9143c8d48b4ae4b0f20d8e904a28f0e464441954a5b11242d0a61869a16205d0245888a0d 0 (by decide +kernel) 123
private theorem h37 : ¬Fits 123 0x74ffffffffffffffffffffffffffd00 0xfff0000000000000000000000000000 0x8345820000000000000000000000010 0x88000000000000000000000000000cc := by
  exact walk_sound 112 _ _ _ _ 0x332c5511f1c49ca2227da94203079d46312a22438e1f2465a162234533364d2144680921685868c428869f724871e6e35e8e1e2843a463901b242111d1c71b12102912210959911e3521868686b9387c9974c4cd984c3562630bcb8e18416252a5cb992ca8d9e4a8871110c8e1350391bb2c4860b 0 (by decide +kernel) 123
private theorem h38 : ¬Fits 123 0x74ffffffffffffffffffffffffffd00 0xfff0000000000000000000000000000 0x8304000000000000000000000000010 0x88440000000000000000000000000cc := by
  exact walk_sound 112 _ _ _ _ 0x386a78c0d667cc22384478c6868aa444307a34c30eb8284070b7088a234230fb524387a6448898e44dc98f1629aa02680e1448c8b0d22d5214408890e44e8b0c14e518f46dca103c7479a6a5488c487c72166587a16c55c0d1828588 0 (by decide +kernel) 123
private theorem h39 : ¬Fits 123 0x74fffffffffffffffffffffffffff00 0xfff0000000000000000000000000000 0x8304000000000000000000000000010 0x88000000000000000000000000000cc := by
  apply split (p:=9) (by decide)
  · intro bit; exact h36
  · intro e0 bit; exact h37
  · intro e0 e1 bit; exact h38
private theorem h40 : ¬Fits 123 0x75fffffffffffffffffffffffffff00 0xfff0000000000000000000000000000 0x8304000000000000000000000000010 0x8800000000000000000000000000044 := by
  apply split (p:=116) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h39
private theorem h41 : ¬Fits 123 0x74efffffffffffffffffffffffff700 0xfffffe0000000000000000000000000 0x82000000000000000000000000008b2 0x8910000000000000000000000000044 := by
  exact walk_sound 111 _ _ _ _ 0xa8c15486cc965e60fa16e5c8094430f22248d1a41a24ca4745478878e11966a6ce1f4a447086c7cf23483c6b74e65b1822204a03e510382834ea32285b151c210936c647a132d1210123189a2c75c122a9469b4a415272ed890d1080e0d4ad8b0f129cb217088a0a 0 (by decide +kernel) 123
private theorem h42 : ¬Fits 123 0x74efffffffffffffffffffffffff700 0xfff0000000000000000000000000000 0x82000000000000000000000000008b2 0x8911220000000000000000000000044 := by
  exact walk_sound 111 _ _ _ _ 0xe48ba4a4902b225db2128e11133e7c90d14d4f93484469f46cc9951421595368d48818850113ce0a8c1441c3a46307343e5511f18446b334592925090a352e4c6886888ba7228510d4a8888e1084e91423ce8d1c7909030d0a91103053c5050f1a289079e22286b83e4ce2222291382c40609 0 (by decide +kernel) 123
private theorem h43 : ¬Fits 123 0x74effffffffffffffffffffffffff00 0xfff0000000000000000000000000000 0x82000000000000000000000000008b2 0x8910000000000000000000000000044 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h41
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h42
private theorem h44 : ¬Fits 123 0x75effffffffffffffffffffffffff00 0xfff0000000000000000000000000000 0x8200000000000000000000000000830 0x8910000000000000000000000000044 := by
  apply split (p:=116) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h43
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h45 : ¬Fits 123 0x75fffffffffffffffffffffffffff00 0xfff0000000000000000000000000000 0x8200000000000000000000000000010 0x8910000000000000000000000000044 := by
  apply split (p:=112) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h44
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h46 : ¬Fits 123 0x75fffffffffffffffffffffffffff80 0xfff0000000000000000000000000000 0x8200000000000000000000000000010 0x8800000000000000000000000000044 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h35
  · intro e0 bit; exact h40
  · intro e0 e1 bit; exact h45
private theorem h47 : ¬Fits 123 0x7dfffffffffffffffffffffffffff80 0xfff0000000000000000000000000000 0x8200000000000000000000000000000 0x8800000000000000000000000000044 := by
  apply split (p:=119) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h46
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h48 : ¬Fits 123 0x7dfffffffffffffffffffffffffff90 0xfff0000000000000000000000000000 0x8200000000000000000000000000000 0x8000000000000000000000000000040 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h23
  · intro e0 bit; exact h31
  · intro e0 e1 bit; exact h47
private theorem h49 : ¬Fits 123 0x79efffffffffffffffffffffffff780 0xfffffc0000000000000000000000000 0x8610000000000000000000000000000 0x8000000000000000000000000000860 := by
  exact walk_sound 113 _ _ _ _ 0x1a242a7528e3c6c9891889114488860946e0a0e1aa0a9c429c79040948216a4c789464da992265d116a4868c0ee91154074c944e44e14346082522a8e12181dc202085e0f24a930f68f498e128479d2c88717488918d1888f1044d4b110ea869d4a3d5347a4c71d429da2224219992878f902a7d01b4045c102a3cea02c95cbc1c48f2248e4e081e9d39e783c7094890fa45c7ccac22d4e276084a0a 0 (by decide +kernel) 123
private theorem h50 : ¬Fits 123 0x79efffffffffffffffffffffffff780 0xfe1fc00000000000000000000000000 0x8e71000000000000000000000000000 0x8000000000000000000000000000860 := by
  exact walk_sound 113 _ _ _ _ 0x1d322e608b6345d21e1c2483d42611251485e121a303a578d0b141cc8f97406890c22b8e19449c90d564cd241c9d63c26284884084b2376604966e70dae2c385224430dae32350bc309d03148245073c90a9f38e4b9162a0ea732510997260a36309d8a3122840f 0 (by decide +kernel) 123
private theorem h51 : ¬Fits 123 0x79efffffffffffffffffffffffff780 0xfe1fc00000000000000000000000000 0x8610000000000000000000000000000 0x88000000000000000000000000008e6 := by
  exact walk_sound 113 _ _ _ _ 0x78b0a151cc8e9640886081e60d173a6098838c8b9120b4c1a3870d903888820605888a6c78da4428088a3c74aba24384097084c21428c7904c8928e4ad4a1014848204a3d03a2869c18143939a6a4c51e3ac52111821ea63080f1136e0b90147928c3e7480a50e8a0e12b099958bcc983680b3a7a68687 0 (by decide +kernel) 123
private theorem h52 : ¬Fits 123 0x79efffffffffffffffffffffffff790 0xfe1fc00000000000000000000000000 0x8610000000000000000000000000000 0x8000000000000000000000000000860 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h49
  · intro e0 bit; exact h50
  · intro e0 e1 bit; exact h51
private theorem h53 : ¬Fits 123 0x79ffffffffffffffffffffffffff790 0xfe1fc00000000000000000000000000 0x8610000000000000000000000000000 0x8000000000000000000000000000060 := by
  apply split (p:=112) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h52
private theorem h54 : ¬Fits 123 0x79ffffffffffffffffffffffffff790 0xfe00000000000000000000000000000 0x8610c20000000000000000000000000 0x8000000000000000000000000000060 := by
  exact walk_sound 115 _ _ _ _ 0xe9113789ca0a44a4c0e4074aa63ae0c8f14310222aa0eb9303c52a727183c763c70d4048a116464d155a9ca8d0e88537407d03a4021cba32f109b2ea0e384e85c29589c897667119864311323844b10 0 (by decide +kernel) 123
private theorem h55 : ¬Fits 123 0x79ffffffffffffffffffffffffff790 0xfe00000000000000000000000000000 0x8610000000000000000000000000000 0x8010000000000000000000000000060 := by
  exact walk_sound 115 _ _ _ _ 0x1eb95455d241ca079820dd1133a988a2403460e14e8f9046808925058ca1269909444ecb0e1a304906e9091948452211e386984c491201c350a61e85c981a3049c4859198723c691444118d3ee4811182842670f52911c61011429870c1ec5113408090e4060a9f624878d1471b2430b521e303080a4c84627724c90f1060f143c7ca0f38987a27048890428c724724461548f090d42e54221028487 0 (by decide +kernel) 123
private theorem h56 : ¬Fits 123 0x79fffffffffffffffffffffffffff90 0xfe00000000000000000000000000000 0x8610000000000000000000000000000 0x8000000000000000000000000000060 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h53
  · intro e0 bit; exact h54
  · intro e0 e1 bit; exact h55
private theorem h57 : ¬Fits 123 0x7dfffffffffffffffffffffffffff90 0xfe00000000000000000000000000000 0x8610000000000000000000000000000 0x8000000000000000000000000000040 := by
  apply split (p:=118) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h56
private theorem h58 : ¬Fits 123 0x79ffffffffffffffffffffffffffb80 0xfffff80000000000000000000000000 0x8200000000000000000000000000020 0x8400000000000000000000000000042 := by
  exact walk_sound 114 _ _ _ _ 0x36404932c164cfa220a110f10cd0a7405438c48310a516a8fa2202502524a1815201cfa624793997adc6131034f1d6cedc28243cc262ebcc122898a1d462d3363040d232ae5e941e25021285581636f10223cb0e974e25b371ef4e0e 0 (by decide +kernel) 123
private theorem h59 : ¬Fits 123 0x79dfffffffffffffffffffffffff980 0xfffff00000000000000000000000000 0x8220800000000000000000000000020 0x8400000000000000000000000000462 := by
  exact walk_sound 112 _ _ _ _ 0x85d2326947202e9c41e426038d6680ba05a6cb0c44e1012546ca91467471f6a7880b 0 (by decide +kernel) 123
private theorem h60 : ¬Fits 123 0x79dfffffffffffffffffffffffff980 0xffe0000000000000000000000000000 0x8261904000000000000000000000020 0x8400000000000000000000000000462 := by
  exact walk_sound 112 _ _ _ _ 0x30e9394468461b44484203c40db22c2038b428491a2861c882638a243c9439e381dc0826651b44a7971b348d10e1641ea12e9522648386204441135283858f 0 (by decide +kernel) 123
private theorem h61 : ¬Fits 123 0x79dfffffffffffffffffffffffff980 0xffe0000000000000000000000000000 0x8220800000000000000000000000020 0x8442000000000000000000000000462 := by
  exact walk_sound 112 _ _ _ _ 0x1cb83e487b7365928f1ae919548dcb8f1cdcf934074a21765460d4474c1e685090f10ed18e3454f164294ba5705080f6a84a1f44486a03c350342e446203e3d0372830e342ef468e16b09982cc8c14306ca3d243070846e8b2342351b22c3071d704871c6659d0e202c407 0 (by decide +kernel) 123
private theorem h62 : ¬Fits 123 0x79dfffffffffffffffffffffffffb80 0xffe0000000000000000000000000000 0x8220800000000000000000000000020 0x8400000000000000000000000000462 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h59
  · intro e0 bit; exact h60
  · intro e0 e1 bit; exact h61
private theorem h63 : ¬Fits 123 0x79ffffffffffffffffffffffffffb80 0xffe0000000000000000000000000000 0x8220800000000000000000000000020 0x8400000000000000000000000000042 := by
  apply split (p:=113) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h62
private theorem h64 : ¬Fits 123 0x79dfffffffffffffffffffffffff980 0xfffff00000000000000000000000000 0x8200000000000000000000000000430 0x8421000000000000000000000000042 := by
  exact walk_sound 112 _ _ _ _ 0x3c727d00e24c4d17406c80e1665394686073c4a4101742344184e5161826383bd2c4caaa365149b2875516202d09d1691b152084fb44834c3d327128c44dc88b7a6838f 0 (by decide +kernel) 123
private theorem h65 : ¬Fits 123 0x79dfffffffffffffffffffffffff980 0xffe0000000000000000000000000000 0x8241000000000000000000000000432 0x8421000000000000000000000000042 := by
  exact walk_sound 112 _ _ _ _ 0x3b685cd8f6a5cd232231d24269108c42d898b20387b92a8c9b73458e981c4062142491b528386887694a944a7d10c1640c24268869a202d0b82630735404d2a2202d1a51685a151c353a2704869f6855e0d1c30407 0 (by decide +kernel) 123
private theorem h66 : ¬Fits 123 0x79dfffffffffffffffffffffffff980 0xffe0000000000000000000000000000 0x8200000000000000000000000000430 0x8463108000000000000000000000042 := by
  exact walk_sound 112 _ _ _ _ 0x141d3480e1a3091113461c7ba36514bd1a44bb54a4da252684f901a31a1f2a908a336d46921621a9b309c82538d8a9016f5013425c90d4a99a17202c40740e12984274e231e9cd100e2d81a3e9cf900e9123c243440e 0 (by decide +kernel) 123
private theorem h67 : ¬Fits 123 0x79dfffffffffffffffffffffffffb80 0xffe0000000000000000000000000000 0x8200000000000000000000000000430 0x8421000000000000000000000000042 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h64
  · intro e0 bit; exact h65
  · intro e0 e1 bit; exact h66
private theorem h68 : ¬Fits 123 0x79ffffffffffffffffffffffffffb80 0xffe0000000000000000000000000000 0x8200000000000000000000000000020 0x8421000000000000000000000000042 := by
  apply split (p:=113) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h67
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h69 : ¬Fits 123 0x79fffffffffffffffffffffffffff80 0xffe0000000000000000000000000000 0x8200000000000000000000000000020 0x8400000000000000000000000000042 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h58
  · intro e0 bit; exact h63
  · intro e0 e1 bit; exact h68
private theorem h70 : ¬Fits 123 0x71ffffffffffffffffffffffffffb80 0xfe3f800000000000000000000000000 0x8a20000000000000000000000000022 0x8400000000000000000000000000052 := by
  exact walk_sound 113 _ _ _ _ 0x608461c1af51161e7d41744616162224838406111e1e452a42895d1322384384a59e1e2c69d951a25b1c267d28f1281e931a210a81aade8f227913846406077a8c91d1ae1ca2202469e3e48d3d283073d5250ebd2c34d202c6de9520307a4326139242807a3705c68748851083ecc692208cb9b4e493a20e89e961840d963a75c177a7088b 0 (by decide +kernel) 123
private theorem h71 : ¬Fits 123 0x71ffffffffffffffffffffffffffb80 0xfe00000000000000000000000000000 0x8a22880000000000000000000000022 0x8400000000000000000000000000052 := by
  exact walk_sound 113 _ _ _ _ 0x22ed9252425a252688e10102cc25165118f46908243444389187d21228844bb203d222187199124206a1425caa070489a04079c3a3c88e3c50557182e9c48d7494b2740d09891a2c7bc424cf9f1850da42a8cf9a0ea93175660908168c69d4a5113d2c30f3b30a1e941e2c48e 0 (by decide +kernel) 123
private theorem h72 : ¬Fits 123 0x71ffffffffffffffffffffffffffb80 0xfe00000000000000000000000000000 0x8a20000000000000000000000000022 0x8421000000000000000000000000052 := by
  exact walk_sound 113 _ _ _ _ 0x1c25528dca1208c90f76906204e4069574a4a971ee0f8f4e38831365d138284c587708481d42408ba4041015505c5921ab4f1848411202285d921a3179e3678f921a85c92182c38870908a4485c92a3a58f221a4909f246dc16203043a3e710bc284d21a566099e7255c8d1820709 0 (by decide +kernel) 123
private theorem h73 : ¬Fits 123 0x71fffffffffffffffffffffffffff80 0xfe00000000000000000000000000000 0x8a20000000000000000000000000022 0x8400000000000000000000000000052 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h70
  · intro e0 bit; exact h71
  · intro e0 e1 bit; exact h72
private theorem h74 : ¬Fits 123 0x79fffffffffffffffffffffffffff80 0xfe00000000000000000000000000000 0x8a20000000000000000000000000022 0x8400000000000000000000000000042 := by
  apply split (p:=119) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h73
private theorem h75 : ¬Fits 123 0x71bfffffffffffffffffffffffff980 0xfe7f9fc000000000000000000000000 0x8200000000000000000000000000238 0x8c40000000000000000000000000046 := by
  exact walk_sound 111 _ _ _ _ 0x1b27329508844f478e267db1d26791921e992124820a252ee49880e4d1b7243069f3c68d393add010 0 (by decide +kernel) 123
private theorem h76 : ¬Fits 123 0x71bfffffffffffffffffffffffff980 0xfe7f000000000000000000000000000 0x8220800000000000000000000000238 0x8c40000000000000000000000000046 := by
  exact walk_sound 111 _ _ _ _ 0x384635e372e587a21a710931c90b1a26989222eacb14182da252c912965e6078e40849a9724870c10d9016545ce1f4e3470848410144c351bc26385a8448c7a77a486a726b4b8d4e85524202c607 0 (by decide +kernel) 123
private theorem h77 : ¬Fits 123 0x71bfffffffffffffffffffffffff980 0xfe7f000000000000000000000000000 0x8200000000000000000000000000238 0x8c63100000000000000000000000046 := by
  exact walk_sound 111 _ _ _ _ 0x76a489b1cc8c96488c38b1e9479c4a98a224a1cbab364058d5a80b9b32688323479196605480b0e8109124c8b371c4c688 0 (by decide +kernel) 123
private theorem h78 : ¬Fits 123 0x71bfffffffffffffffffffffffffd80 0xfe7f000000000000000000000000000 0x8200000000000000000000000000238 0x8c40000000000000000000000000046 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h75
  · intro e0 bit; exact h76
  · intro e0 e1 bit; exact h77
private theorem h79 : ¬Fits 123 0x71ffffffffffffffffffffffffffd80 0xfe7f000000000000000000000000000 0x8200000000000000000000000000030 0x8c40000000000000000000000000046 := by
  apply split (p:=114) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h78
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h80 : ¬Fits 123 0x71ffffffffffffffffffffffffffd80 0xfe00000000000000000000000000000 0x8241000000000000000000000000030 0x8c40000000000000000000000000046 := by
  exact walk_sound 113 _ _ _ _ 0x38565cc0e769480c7694624463088d506cca42050e97427490c14851903ebcc161a2dc232a8d290188121246e0a0b1ac8b9424947222eb0c91188cba8303cbac2ae878e16999131421ca02ae8f932864e0b1c991222290fb82a4058c7684aa330a4d0d169100b1a71d0e223c5353a511211e2d19e1a7dc141c4921f24f5cb9404131130e13982a2c522462c838365928a48f098b2230407 0 (by decide +kernel) 123
private theorem h81 : ¬Fits 123 0x71ffffffffffffffffffffffffffd80 0xfe00000000000000000000000000000 0x8200000000000000000000000000030 0x8c46200000000000000000000000046 := by
  exact walk_sound 113 _ _ _ _ 0xdbb74e0f9a626c9a432389186ec09991a90a1a46407123a9c6a65a6c98f767121822ace983aa0a100e69192386cb0f3a8491e724c787142dd212269114202cfa2228489d203c73a424501f1c3d2a2168949826207224428f9a283d4a12279c911e2038d70c4e992474e973af4b8a20b0c193674b13487099c5e6478a1094d184894ca43c411b7283c5b42e4cfbd2a40cbd28dde8d242038c 0 (by decide +kernel) 123
private theorem h82 : ¬Fits 123 0x71fffffffffffffffffffffffffff80 0xfe00000000000000000000000000000 0x8200000000000000000000000000030 0x8c40000000000000000000000000046 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h79
  · intro e0 bit; exact h80
  · intro e0 e1 bit; exact h81
private theorem h83 : ¬Fits 123 0x79fffffffffffffffffffffffffff80 0xfe00000000000000000000000000000 0x8200000000000000000000000000020 0x8c40000000000000000000000000046 := by
  apply split (p:=119) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h82
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h84 : ¬Fits 123 0x79fffffffffffffffffffffffffff90 0xfe00000000000000000000000000000 0x8200000000000000000000000000020 0x8400000000000000000000000000042 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h69
  · intro e0 bit; exact h74
  · intro e0 e1 bit; exact h83
private theorem h85 : ¬Fits 123 0x7dfffffffffffffffffffffffffff90 0xfe00000000000000000000000000000 0x8200000000000000000000000000000 0x8400000000000000000000000000042 := by
  apply split (p:=118) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h84
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h86 : ¬Fits 123 0x7dfffffffffffffffffffffffffffb0 0xfe00000000000000000000000000000 0x8200000000000000000000000000000 0x8000000000000000000000000000040 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h48
  · intro e0 bit; exact h57
  · intro e0 e1 bit; exact h85
private theorem h87 : ¬Fits 123 0x7ffffffffffffffffffffffffffffb0 0xfe00000000000000000000000000000 0x8200000000000000000000000000000 0x8000000000000000000000000000000 := by
  apply split (p:=117) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h86
private theorem h88 : ¬Fits 123 0x7fffffffffffffffffffffffffffff0 0xfe00000000000000000000000000000 0x8000000000000000000000000000000 0x8000000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h15
  · intro e0 bit; exact h87
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h89 : ¬Fits 123 0x6fffffffffffffffffffffffffff760 0xffffffc000000000000000000000000 0x9000000000000000000000000000000 0x8000000000000000000000000000008 := by
  exact walk_sound 116 _ _ _ _ 0x1217505500a6aecea2403512540711b44c41ea86444d854ef4c0c56a9d1526451ab22796b048a969864713aa4cf4aa93c6d9ae6260c8e4e20c885c3989c58b143462b12b774759221e70a3134b8f96 0 (by decide +kernel) 123
private theorem h90 : ¬Fits 123 0x6fffffffffffffffffffffffffff760 0xfffe000000000000000000000000000 0x9012000000000000000000000000000 0x8000000000000000000000000000008 := by
  exact walk_sound 116 _ _ _ _ 0x4464fb9702460d10cda05681842840a10aa60f4c3a36497ba7088a27327d52e32708a0463121c625080626a11bd2620da074506093a607b8207d4102a89d1128c8c3526e478942d49ac44918a30a18530306d41352a9b9b20551a6207862828c0b8f4a81c9d52b0e2a746868e 0 (by decide +kernel) 123
private theorem h91 : ¬Fits 123 0x6fefffffffffffffffffffffffff660 0xfffffe0000000000000000000000000 0x9000000000000000000000000000900 0x8010000000000000000000000000008 := by
  exact walk_sound 114 _ _ _ _ 0x3d52515a61c55422443d4352e386354e713bc3239436389dc2674508867a88b1e4818e36283879d42391a34a382a76c6068a3c9071e3c38323309cd0f148100f5cf480d3e50f9244f07bc1c44cbd3494e1966f4d8518c95223291d9c22d91932ee0a8f2c8158a6ce4b8c5245d995284a09 0 (by decide +kernel) 123
private theorem h92 : ¬Fits 123 0x6fefffffffffffffffffffffffff660 0xfffe000000000000000000000000000 0x9000000000000000000000000000900 0x8090100000000000000000000000008 := by
  exact walk_sound 114 _ _ _ _ 0x286863a6ad50093238f1d285d924368511418357a030811171e6911746bcc151a2933860a0a8d36954332a3499d408cc1f42687b0444c805 0 (by decide +kernel) 123
private theorem h93 : ¬Fits 123 0x6fefffffffffffffffffffffffff760 0xfffe000000000000000000000000000 0x9000000000000000000000000000900 0x8010000000000000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h91
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h92
private theorem h94 : ¬Fits 123 0x6fffffffffffffffffffffffffff760 0xfffe000000000000000000000000000 0x9000000000000000000000000000000 0x8010000000000000000000000000008 := by
  apply split (p:=112) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h93
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h95 : ¬Fits 123 0x6ffffffffffffffffffffffffffff60 0xfffe000000000000000000000000000 0x9000000000000000000000000000000 0x8000000000000000000000000000008 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h89
  · intro e0 bit; exact h90
  · intro e0 e1 bit; exact h94
private theorem h96 : ¬Fits 123 0x6efffffffffffffffffffffffffff20 0xfffc000000000000000000000000000 0x9120000000000000000000000000000 0x8000000000000000000000000000088 := by
  exact walk_sound 115 _ _ _ _ 0x37787d08f208108b4a7878c2291b9712f121a4ce949816788b93c84a3c4a7559a2240425226941750ecf293aa9e912835e242c8909238f09881ad489c4e3d33d24402b4304d8a71079b9724953a37844423763890516909204e353914c7080b3c6cf8f6cc5e911c6d2963c8cb8864c5e990a2589c2c6911324650133abc9961e54da6124941348c0916468ce136469432426460a 0 (by decide +kernel) 123
private theorem h97 : ¬Fits 123 0x6cffffffffffffffffffffffffffd20 0xff7f800000000000000000000000000 0x9364800000000000000000000000000 0x80000000000000000000000000000c8 := by
  exact walk_sound 113 _ _ _ _ 0x648092972b8b191689e243229294369c8976e7450d6270b935474b242294d132298e3318ec4125a6d4b91628690 0 (by decide +kernel) 123
private theorem h98 : ¬Fits 123 0x6cffffffffffffffffffffffffffd20 0xff00000000000000000000000000000 0x936db24000000000000000000000000 0x80000000000000000000000000000c8 := by
  exact walk_sound 113 _ _ _ _ 0x373c5cc2422a521a744c80b7860b1e40347204634c2832385883a84c251a94e911e8918d4ee0a10101512224858bc2820fbb2481b8f202d1a41075c142291d1352dd324102c28a409c6a9665899f40913a13e88f18667081f48349a1443532f323c90c 0 (by decide +kernel) 123
private theorem h99 : ¬Fits 123 0x6cffffffffffffffffffffffffffd20 0xff00000000000000000000000000000 0x9364800000000000000000000000000 0x80400000000000000000000000000c8 := by
  exact walk_sound 113 _ _ _ _ 0x397628f251c4159828948a23e4850f72609a42c5071c30dca0c3ee0a0a202dca5269510d22a11a52091c921a2ce9c2c81c931a8c6bb24312184c647996e61d0e1a2c5086e748a0422c7a33a4920f4a7480b1cb4d19326880a484d51914310a118ec8341ce06ab346d2a1143d1251479c191e312ba4e89d23307909916c0d181e98e961444405 0 (by decide +kernel) 123
private theorem h100 : ¬Fits 123 0x6cfffffffffffffffffffffffffff20 0xff00000000000000000000000000000 0x9364800000000000000000000000000 0x80000000000000000000000000000c8 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h97
  · intro e0 bit; exact h98
  · intro e0 e1 bit; exact h99
private theorem h101 : ¬Fits 123 0x6efffffffffffffffffffffffffff20 0xff00000000000000000000000000000 0x9364800000000000000000000000000 0x8000000000000000000000000000088 := by
  apply split (p:=117) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h100
private theorem h102 : ¬Fits 123 0x6cdfffffffffffffffffffffffffb00 0xfffffe0000000000000000000000000 0x9120000000000000000000000000048 0x820000000000000000000000000049a := by
  exact walk_sound 111 _ _ _ _ 0xf5196448c597665880d505cf1f6e588273ed4b90162559b3a813101ab53966e68809525da941c6da9878e848f1621e232a8cb2c34447214c453362c406ac50697b5365da2a26717192458f9a7080c0c 0 (by decide +kernel) 123
private theorem h103 : ¬Fits 123 0x6cdfffffffffffffffffffffffffb00 0xfff8000000000000000000000000000 0x9124480000000000000000000000048 0x820000000000000000000000000049a := by
  exact walk_sound 111 _ _ _ _ 0xcd1934474812408471c6c6069e4440fb2303c48c729879e304c8213e391bd2234425428c6883ee079c646440978ccf0f4a38a2c386118d482481e4a411362c3c40c5484ba14e2481b4641038323c41f5054fb8225070b 0 (by decide +kernel) 123
private theorem h104 : ¬Fits 123 0x6cdffffffffffffffffffffffffff00 0xfff8000000000000000000000000000 0x9120000000000000000000000000048 0x820000000000000000000000000049a := by
  apply split (p:=10) (by decide)
  · intro bit; exact h102
  · intro e0 bit; exact h103
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h105 : ¬Fits 123 0x6cfffffffffffffffffffffffffff00 0xfff8000000000000000000000000000 0x9120000000000000000000000000048 0x820000000000000000000000000008a := by
  apply split (p:=113) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h104
private theorem h106 : ¬Fits 123 0x68ffffffffffffffffffffffffffe00 0xffff000000000000000000000000000 0x95a900000000000000000000000004a 0x82000000000000000000000000000aa := by
  exact walk_sound 111 _ _ _ _ 0x3c5a70e8e606cf1f785c58f4a6cc244a6521d227959824345263c5ce992c611221c91e921a2d2231a75b151c7dd103079524143c609 0 (by decide +kernel) 123
private theorem h107 : ¬Fits 123 0x68ffffffffffffffffffffffffffe00 0xff00000000000000000000000000000 0x95bda9000000000000000000000004a 0x82000000000000000000000000000aa := by
  exact walk_sound 111 _ _ _ _ 0x1b992c7d28c26b8b1c447c609464d29a182c7224a390ba2830dbb2ee1e0c1e35e212a8d28c1295d952265b967674c9536f50974c8d3091884d1840709891641dba6670b904a887a8345c8aa2a68a9a38490281689597223848a 0 (by decide +kernel) 123
private theorem h108 : ¬Fits 123 0x68ffffffffffffffffffffffffffe00 0xff00000000000000000000000000000 0x95a900000000000000000000000004a 0x82820000000000000000000000000aa := by
  exact walk_sound 111 _ _ _ _ 0x1baa34605b83c5cd9d202452b3454e9f224930c6074b22462c52576547b91ad10123878b10489049b6e6060a448449b6e64823705dd8a183521868548246a49c38143078e 0 (by decide +kernel) 123
private theorem h109 : ¬Fits 123 0x68fffffffffffffffffffffffffff00 0xff00000000000000000000000000000 0x95a900000000000000000000000004a 0x82000000000000000000000000000aa := by
  apply split (p:=8) (by decide)
  · intro bit; exact h106
  · intro e0 bit; exact h107
  · intro e0 e1 bit; exact h108
private theorem h110 : ¬Fits 123 0x6cfffffffffffffffffffffffffff00 0xff00000000000000000000000000000 0x95a900000000000000000000000004a 0x820000000000000000000000000008a := by
  apply split (p:=118) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h109
private theorem h111 : ¬Fits 123 0x68ffffffffffffffffffffffffffe00 0xffff000000000000000000000000000 0x912000000000000000000000000006c 0x861000000000000000000000000008e := by
  exact walk_sound 111 _ _ _ _ 0x66d84ba4055314506090f3c7c71a625c81d6a55e8c1e245b77484a9e3a4cf3724306a24430dbb26350b7263c49c385d0bd3499325446458a 0 (by decide +kernel) 123
private theorem h112 : ¬Fits 123 0x68ffffffffffffffffffffffffffe00 0xff00000000000000000000000000000 0x91b120000000000000000000000006c 0x861000000000000000000000000008e := by
  exact walk_sound 111 _ _ _ _ 0x1c1e48308a724752a22a40e213485c9424345bb444d119705480c46945a16e4898d4a69d141e95b951aa1ba8442c48a 0 (by decide +kernel) 123
private theorem h113 : ¬Fits 123 0x68ffffffffffffffffffffffffffe00 0xff00000000000000000000000000000 0x912000000000000000000000000006c 0x869610000000000000000000000008e := by
  exact walk_sound 111 _ _ _ _ 0x6e915235258c214030a353464c933430e9d342c9373c51125164d121208db95183dd29265871f4a487a14230f372a4088a6e7c92350905916e58b911a6c79c4448bad2c4058a72885a3723ca20463dd122031ba3348dd962090c32283d0b52640609 0 (by decide +kernel) 123
private theorem h114 : ¬Fits 123 0x68fffffffffffffffffffffffffff00 0xff00000000000000000000000000000 0x912000000000000000000000000006c 0x861000000000000000000000000008e := by
  apply split (p:=8) (by decide)
  · intro bit; exact h111
  · intro e0 bit; exact h112
  · intro e0 e1 bit; exact h113
private theorem h115 : ¬Fits 123 0x6cfffffffffffffffffffffffffff00 0xff00000000000000000000000000000 0x9120000000000000000000000000048 0x861000000000000000000000000008e := by
  apply split (p:=118) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h114
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h116 : ¬Fits 123 0x6cfffffffffffffffffffffffffff20 0xff00000000000000000000000000000 0x9120000000000000000000000000048 0x820000000000000000000000000008a := by
  apply split (p:=5) (by decide)
  · intro bit; exact h105
  · intro e0 bit; exact h110
  · intro e0 e1 bit; exact h115
private theorem h117 : ¬Fits 123 0x6efffffffffffffffffffffffffff20 0xff00000000000000000000000000000 0x9120000000000000000000000000000 0x820000000000000000000000000008a := by
  apply split (p:=117) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h116
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h118 : ¬Fits 123 0x6efffffffffffffffffffffffffff60 0xff00000000000000000000000000000 0x9120000000000000000000000000000 0x8000000000000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h96
  · intro e0 bit; exact h101
  · intro e0 e1 bit; exact h117
private theorem h119 : ¬Fits 123 0x6ffffffffffffffffffffffffffff60 0xff00000000000000000000000000000 0x9120000000000000000000000000000 0x8000000000000000000000000000008 := by
  apply split (p:=116) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h118
private theorem h120 : ¬Fits 123 0x6efffffffffffffffffffffffffff00 0xffffe00000000000000000000000000 0x9000000000000000000000000000090 0x8100000000000000000000000000008 := by
  exact walk_sound 114 _ _ _ _ 0xa5d1a483892e365909b20444ab286538d4eecb9018ace9a428ca093c48f17185dd1a5498db146487884ae969e2e34f183e508993870c2e7048a8a6644d94422931d1e30b2876506ae3068c9f2a253a71a6d91712314a5628880e68b4b9764689bc708c5281ca1431323c9294a6579d7084b0b 0 (by decide +kernel) 123
private theorem h121 : ¬Fits 123 0x6efffffffffffffffffffffffffff00 0xfffc000000000000000000000000000 0x9480000000000000000000000000094 0x8100000000000000000000000000008 := by
  exact walk_sound 114 _ _ _ _ 0x449872326f478a2ee8c3b467149b32850092231d9e3091226143d18f42a061f6ef488e122d296322d59c3478e1334b0c92148910a428088c40d4a377a2c8091ae11154c9c93d3444ba4164931962585891ce8f193a8090b34849a736484a2328849e6a3c88a18a4d9442785153e7ca2a28acb8f142daa02e74e14189de951c25012665ccbc44518132ca53a54468688 0 (by decide +kernel) 123
private theorem h122 : ¬Fits 123 0x6efffffffffffffffffffffffffff00 0xfffc000000000000000000000000000 0x9000000000000000000000000000090 0x8508000000000000000000000000008 := by
  exact walk_sound 114 _ _ _ _ 0xb8c21487d5bb4848537405123a243cfb94659191586490b1a79ba730a11945c6898a449c79c5c5490d18f50153894a0d1a98f1a242d33a2a3882f305d830344cf2b2080a1e222159e6a5090a4c6cfad4258609 0 (by decide +kernel) 123
private theorem h123 : ¬Fits 123 0x6efffffffffffffffffffffffffff20 0xfffc000000000000000000000000000 0x9000000000000000000000000000090 0x8100000000000000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h120
  · intro e0 bit; exact h121
  · intro e0 e1 bit; exact h122
private theorem h124 : ¬Fits 123 0x6cbfffffffffffffffffffffffffd00 0xfffffc0000000000000000000000000 0x9240000000000000000000000000092 0x810000000000000000000000000024c := by
  exact walk_sound 111 _ _ _ _ 0xe0d15269c92a469c5a528b4b8b14390a21c8128e1094a2734385a32280726724c80a1aace942c60d156888ea430a8b101a28c1a3aa939b744c68a549cf1c1a28f3d2a385882248d1f6c58caa2264d2f285d4ab6c88c0c 0 (by decide +kernel) 123
private theorem h125 : ¬Fits 123 0x6cbfffffffffffffffffffffffffd00 0xfff8000000000000000000000000000 0x9249200000000000000000000000092 0x810000000000000000000000000024c := by
  exact walk_sound 111 _ _ _ _ 0x191132987263e3869f3c38f34304051b3c392211c210bd1c6191a1028f3922e4e177a8c7261a51ea02e91226144118f3e986a65ef488e102d71c3078d952e7501a48e498d1478f164e617161a2901e1c79b0f242c40c 0 (by decide +kernel) 123
private theorem h126 : ¬Fits 123 0x6cbffffffffffffffffffffffffff00 0xfff8000000000000000000000000000 0x9240000000000000000000000000092 0x810000000000000000000000000024c := by
  apply split (p:=9) (by decide)
  · intro bit; exact h124
  · intro e0 bit; exact h125
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h127 : ¬Fits 123 0x6cfffffffffffffffffffffffffff00 0xfff8000000000000000000000000000 0x9240000000000000000000000000092 0x8100000000000000000000000000048 := by
  apply split (p:=114) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h126
private theorem h128 : ¬Fits 123 0x68ffffffffffffffffffffffffffe00 0xffff000000000000000000000000000 0x96d2000000000000000000000000096 0x8100000000000000000000000000068 := by
  exact walk_sound 111 _ _ _ _ 0xed616363171e3a8518d143928e3c4d61a2e5cc1a48b0b90143d31c309d317482d126188dc951a29024146951924950ac462c709 0 (by decide +kernel) 123
private theorem h129 : ¬Fits 123 0x68ffffffffffffffffffffffffffe00 0xff00000000000000000000000000000 0x96d6d20000000000000000000000096 0x8100000000000000000000000000068 := by
  exact walk_sound 111 _ _ _ _ 0x6e88aa046447a0484cfbc224861f4a492164e6078a40e4b1c5c51c0f16386ab326d025183d02320e48922ee0fbd3c8099a568499f482ca333650cb1305450d226c5ba706ca8d7268a9f383c60e4229021446121a2c5d5161e30809 0 (by decide +kernel) 123
private theorem h130 : ¬Fits 123 0x68ffffffffffffffffffffffffffe00 0xff00000000000000000000000000000 0x96d2000000000000000000000000096 0x8181000000000000000000000000068 := by
  exact walk_sound 111 _ _ _ _ 0xf1c1e2c80629345c6251ce10161ae11153658c1e6a5068c7a94b1e725468b729089d4440db22c347214249239243459e38491b12a3453842551a01c41122202d2a0506070c1ab8e1a3e8080b40847186e6458c1690aa73430d2632e060e1a28d9e684853d4094820645851d6259e8a1838589 0 (by decide +kernel) 123
private theorem h131 : ¬Fits 123 0x68fffffffffffffffffffffffffff00 0xff00000000000000000000000000000 0x96d2000000000000000000000000096 0x8100000000000000000000000000068 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h128
  · intro e0 bit; exact h129
  · intro e0 e1 bit; exact h130
private theorem h132 : ¬Fits 123 0x6cfffffffffffffffffffffffffff00 0xff00000000000000000000000000000 0x96d2000000000000000000000000096 0x8100000000000000000000000000048 := by
  apply split (p:=118) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h131
private theorem h133 : ¬Fits 123 0x68ffffffffffffffffffffffffffd00 0xff7f800000000000000000000000000 0x92400000000000000000000000000b6 0x850800000000000000000000000004a := by
  exact walk_sound 111 _ _ _ _ 0xe1d3d26e91901aa9ba3248cf90162970b3e888204a405254221e921a3db98346de941c7d28e2ce8c8f149499a504523928491a6728080c 0 (by decide +kernel) 123
private theorem h134 : ¬Fits 123 0x68ffffffffffffffffffffffffffd00 0xff00000000000000000000000000000 0x92492000000000000000000000000b6 0x850800000000000000000000000004a := by
  exact walk_sound 111 _ _ _ _ 0x1ba01c8910a22dd1143ee4c111a94d184640e2228759931c351a31c91c161e2843a384121d1c4d1222489c931c350232085c951e91c1340dd324103050b 0 (by decide +kernel) 123
private theorem h135 : ¬Fits 123 0x68ffffffffffffffffffffffffffd00 0xff00000000000000000000000000000 0x92400000000000000000000000000b6 0x854a84000000000000000000000004a := by
  exact walk_sound 111 _ _ _ _ 0x1d3a385118e767461f44286957088b244434722424103826345b84a58ea42e2cfa52e88a24344858a1edc5a1207d2101ea0b99463103c243c6af465d0a01a5109e2489b941e30508 0 (by decide +kernel) 123
private theorem h136 : ¬Fits 123 0x68fffffffffffffffffffffffffff00 0xff00000000000000000000000000000 0x92400000000000000000000000000b6 0x850800000000000000000000000004a := by
  apply split (p:=9) (by decide)
  · intro bit; exact h133
  · intro e0 bit; exact h134
  · intro e0 e1 bit; exact h135
private theorem h137 : ¬Fits 123 0x6cfffffffffffffffffffffffffff00 0xff00000000000000000000000000000 0x9240000000000000000000000000092 0x850800000000000000000000000004a := by
  apply split (p:=118) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h136
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h138 : ¬Fits 123 0x6cfffffffffffffffffffffffffff20 0xff00000000000000000000000000000 0x9240000000000000000000000000092 0x8100000000000000000000000000048 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h127
  · intro e0 bit; exact h132
  · intro e0 e1 bit; exact h137
private theorem h139 : ¬Fits 123 0x6efffffffffffffffffffffffffff20 0xff00000000000000000000000000000 0x9240000000000000000000000000092 0x8100000000000000000000000000008 := by
  apply split (p:=117) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h138
private theorem h140 : ¬Fits 123 0x6cffffffffffffffffffffffffffb20 0xff3fc00000000000000000000000000 0x90000000000000000000000000000d8 0x8304000000000000000000000000008 := by
  exact walk_sound 113 _ _ _ _ 0x2974f4e921ec0b154e315a32a9c888406cd1e6444b9056a0f237838a1f3e490242071b921e15028206ce371c505a64a49e8f647088d 0 (by decide +kernel) 123
private theorem h141 : ¬Fits 123 0x6cffffffffffffffffffffffffffb20 0xff00000000000000000000000000000 0x90240000000000000000000000000d8 0x8304000000000000000000000000008 := by
  exact walk_sound 113 _ _ _ _ 0x72dcc157274a0512e91951adce182c908252ab0b121c31c9e2e90bb32630a1e42590b7184c80b7a80a2040548b836411a20a3123b2c3c72f345119152e0a8e428081b72647a37255c891a30588 0 (by decide +kernel) 123
private theorem h142 : ¬Fits 123 0x6cffffffffffffffffffffffffffb20 0xff00000000000000000000000000000 0x90000000000000000000000000000d8 0x8324c10000000000000000000000008 := by
  exact walk_sound 113 _ _ _ _ 0x7a789974e90e9270f0f171c7120b348cc0e22c95943c7871720f52163030f22223db9d2869094222dc992e690944284a2144c878b22393373e50e1d2e78f92164511f3094bb7284470d 0 (by decide +kernel) 123
private theorem h143 : ¬Fits 123 0x6cfffffffffffffffffffffffffff20 0xff00000000000000000000000000000 0x90000000000000000000000000000d8 0x8304000000000000000000000000008 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h140
  · intro e0 bit; exact h141
  · intro e0 e1 bit; exact h142
private theorem h144 : ¬Fits 123 0x6efffffffffffffffffffffffffff20 0xff00000000000000000000000000000 0x9000000000000000000000000000090 0x8304000000000000000000000000008 := by
  apply split (p:=117) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h143
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h145 : ¬Fits 123 0x6efffffffffffffffffffffffffff60 0xff00000000000000000000000000000 0x9000000000000000000000000000090 0x8100000000000000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h123
  · intro e0 bit; exact h139
  · intro e0 e1 bit; exact h144
private theorem h146 : ¬Fits 123 0x6ffffffffffffffffffffffffffff60 0xff00000000000000000000000000000 0x9000000000000000000000000000000 0x8100000000000000000000000000008 := by
  apply split (p:=116) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h145
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h147 : ¬Fits 123 0x6ffffffffffffffffffffffffffffe0 0xff00000000000000000000000000000 0x9000000000000000000000000000000 0x8000000000000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h95
  · intro e0 bit; exact h119
  · intro e0 e1 bit; exact h146
private theorem h148 : ¬Fits 123 0x6efffffffffffffffffffffffffff00 0xf7ffbc0000000000000000000000000 0x9900000000000000000000000000000 0x8000000000000000000000000000088 := by
  exact walk_sound 114 _ _ _ _ 0x36384922214411221e91d921a399a4309910d149918e7648888463cf28482d2a11c294a11a51e90227131742659922ad9d9a10250344e4d313463ca3c4a8c79274590ba1e4c82d4a3549452dca15446cfa6447ce1662655275c80c0c 0 (by decide +kernel) 123
private theorem h149 : ¬Fits 123 0x6efffffffffffffffffffffffffff00 0xf7ef000000000000000000000000000 0x9b64000000000000000000000000000 0x8000000000000000000000000000088 := by
  exact walk_sound 114 _ _ _ _ 0x22768881c1ad10181cc8d173adca121eb8d194668894468c926625898d145de2b30a482734588a3424d2b32e4479364716b24028689 0 (by decide +kernel) 123
private theorem h150 : ¬Fits 123 0x6cffffffffffffffffffffffffffd00 0xf7fff78000000000000000000000000 0x990000000000000000000000000004c 0x820000000000000000000000000008a := by
  exact walk_sound 112 _ _ _ _ 0x159d308908c2285090424d29a202c51f5041312506468e4280523704888b10c8f181898dae34288a444210991c293382c4069d7480fa130e0f0f 0 (by decide +kernel) 123
private theorem h151 : ¬Fits 123 0x6cffffffffffffffffffffffffffd00 0xf7ef000000000000000000000000000 0x994c80000000000000000000000004c 0x820000000000000000000000000008a := by
  exact walk_sound 112 _ _ _ _ 0x2072a489d1cac81952387ab246d4a820a5317345442570f470a163169a386de19208d2964ae8a0b10951083af088e2aa4e3a184050d 0 (by decide +kernel) 123
private theorem h152 : ¬Fits 123 0x6cffffffffffffffffffffffffffd00 0xf7ef000000000000000000000000000 0x990000000000000000000000000004c 0x824100000000000000000000000008a := by
  exact walk_sound 112 _ _ _ _ 0x1ca6226471c445c7a4226c9a42070e142eb8d0d1631c9f32a9227182d1a2483103d283480a6a90b26443481c3e394271485c161a31614389852370507232490d8e42ad4241e30588 0 (by decide +kernel) 123
private theorem h153 : ¬Fits 123 0x6cfffffffffffffffffffffffffff00 0xf7ef000000000000000000000000000 0x990000000000000000000000000004c 0x820000000000000000000000000008a := by
  apply split (p:=9) (by decide)
  · intro bit; exact h150
  · intro e0 bit; exact h151
  · intro e0 e1 bit; exact h152
private theorem h154 : ¬Fits 123 0x6efffffffffffffffffffffffffff00 0xf7ef000000000000000000000000000 0x9900000000000000000000000000000 0x820000000000000000000000000008a := by
  apply split (p:=117) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h153
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h155 : ¬Fits 123 0x6efffffffffffffffffffffffffff40 0xf7ef000000000000000000000000000 0x9900000000000000000000000000000 0x8000000000000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h148
  · intro e0 bit; exact h149
  · intro e0 e1 bit; exact h154
private theorem h156 : ¬Fits 123 0x6efffffffffffffffffffffffffff40 0xf1e0000000000000000000000000000 0x9dc8000000000000000000000000000 0x8000000000000000000000000000088 := by
  exact walk_sound 115 _ _ _ _ 0x38266cea21a65306147520c3a8860a32d0d8a0c2d29e686451f7229b8c1a391b1745532e78e0f9a2e69e2132a08223a5090f42e919142908904470ea338e08952421722246d59626ed297484129c1e345a4306d1934841898265042e2c60d3c2c4929c5e44a0f2694d991a2d3206a3c8a4406cf343299a222820609 0 (by decide +kernel) 123
private theorem h157 : ¬Fits 123 0x6effffffffffffffffffffffffffb40 0xf1fc780000000000000000000000000 0x9900000000000000000000000000000 0x840000000000000000000000000008c := by
  exact walk_sound 114 _ _ _ _ 0xed2946474e1f384048e503cd222058c973ce080b10792113ae0a8f1231498348d0091e8939134e0b0e189118c34e0c0f523949818910381c3c48b0cdd1944a891a22a39296343cc1a2a6901238b0b931618c9c2a74e1918ccd1628c8b130c85e974ae0a0f162171b34910880c7d41050708081298a3b2a3189c327d28c128dc151c751a8708498d 0 (by decide +kernel) 123
private theorem h158 : ¬Fits 123 0x6effffffffffffffffffffffffffb40 0xf1e0000000000000000000000000000 0x9926400000000000000000000000000 0x840000000000000000000000000008c := by
  exact walk_sound 114 _ _ _ _ 0x709d1116a58a9e34607906a70c1d4230821364d2b7243068876889a040410ba22206214c4d0b726211b6244468b7a80c203e405a244552bc203441c3854ca1684088c4c75a18267da13789cb1a20b49195040aac3a611a018490a1445541958548881639e2426b8c1a56a040d3c7ca2148503252cf4a0b1ce51194289d942099218625879e6649c0d2220609 0 (by decide +kernel) 123
private theorem h159 : ¬Fits 123 0x6edfffffffffffffffffffffffffb00 0xf3e7800000000000000000000000000 0x99000000000000000000000000004c8 0x842100000000000000000000000008c := by
  exact walk_sound 112 _ _ _ _ 0x1ca624687a0385083b46512165e5480c16ed0943480a1e764058c4288619705080e12acf9846884913e7491c7458624744c48d4478a2050384a274506a47841c3d1e30588 0 (by decide +kernel) 123
private theorem h160 : ¬Fits 123 0x6edfffffffffffffffffffffffffb00 0xf1e0000000000000000000000000000 0x99000000000000000000000000004c8 0x863184000000000000000000000008e := by
  exact walk_sound 112 _ _ _ _ 0xe12265481aa52ae8f11468860e12d10933478c20305048c1ef1d9b2645a9a269090d6850d26228c93434506097464aa1423081c387523a223078b78d4e141cd4f123e6c88e18d0c172c58e8f5090c372e4460d6880b9a2e647a32eb0d11183d0904231035284c70978788a04e3893b445cf9c26385b8466109e28251a32291c121c34608 0 (by decide +kernel) 123
private theorem h161 : ¬Fits 123 0x6edfffffffffffffffffffffffffb40 0xf1e0000000000000000000000000000 0x99000000000000000000000000004c8 0x842100000000000000000000000008c := by
  apply split (p:=6) (by decide)
  · intro bit; exact h159
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h160
private theorem h162 : ¬Fits 123 0x6effffffffffffffffffffffffffb40 0xf1e0000000000000000000000000000 0x9900000000000000000000000000000 0x842100000000000000000000000008c := by
  apply split (p:=113) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h161
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h163 : ¬Fits 123 0x6efffffffffffffffffffffffffff40 0xf1e0000000000000000000000000000 0x9900000000000000000000000000000 0x840000000000000000000000000008c := by
  apply split (p:=10) (by decide)
  · intro bit; exact h157
  · intro e0 bit; exact h158
  · intro e0 e1 bit; exact h162
private theorem h164 : ¬Fits 123 0x6efffffffffffffffffffffffffff60 0xf1e0000000000000000000000000000 0x9900000000000000000000000000000 0x8000000000000000000000000000088 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h155
  · intro e0 bit; exact h156
  · intro e0 e1 bit; exact h163
private theorem h165 : ¬Fits 123 0x6ffffffffffffffffffffffffffff60 0xf1e0000000000000000000000000000 0x9900000000000000000000000000000 0x8000000000000000000000000000008 := by
  apply split (p:=116) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h164
private theorem h166 : ¬Fits 123 0x6fffffffffffffffffffffffffff760 0xf01e000000000000000000000000000 0x9932000000000000000000000000000 0x8000000000000000000000000000008 := by
  exact walk_sound 116 _ _ _ _ 0x3b1835e395e306b576a080c747c8a1485430d122142f283133c4a5debd32ad31b1aa89b26c88ab85cf4c981461896763501f20992bb2228fb93091c92426d9a412284055264e2836687b45269496264100670f42a562499bb1218517504132836453b620a1538343460e 0 (by decide +kernel) 123
private theorem h167 : ¬Fits 123 0x6fffffffffffffffffffffffffff760 0xf000000000000000000000000000000 0x9933264000000000000000000000000 0x8000000000000000000000000000008 := by
  exact walk_sound 116 _ _ _ _ 0x407af40519232094a11449132e4e98a297650992504de14463dab67219d3b6e98e190c717182c31c9e3a504b2345d21d1c35c225eb8d2620e9b386a64b15 0 (by decide +kernel) 123
private theorem h168 : ¬Fits 123 0x6fffffffffffffffffffffffffff760 0xf000000000000000000000000000000 0x9932000000000000000000000000000 0x8010000000000000000000000000008 := by
  exact walk_sound 116 _ _ _ _ 0x40d96972a30d1d243559934a930f2039e9d209889d3c50eaf36409082ee510e4a412134a70a125e948a628913bb26484095898ba43a4ca9c585ceb61c4079d386d3125e95d912621c221c89e11208cd0d22ec8124a70dbb42650163c2048a 0 (by decide +kernel) 123
private theorem h169 : ¬Fits 123 0x6ffffffffffffffffffffffffffff60 0xf000000000000000000000000000000 0x9932000000000000000000000000000 0x8000000000000000000000000000008 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h166
  · intro e0 bit; exact h167
  · intro e0 e1 bit; exact h168
private theorem h170 : ¬Fits 123 0x6efffffffffffffffffffffffffff00 0xf0000000000000000000000000000f0 0x9fff200000000000000000000000000 0x8100000000000000000000000000008 := by
  exact walk_sound 114 _ _ _ _ 0x49eaf305c82f406d22412287304068ebc2a38f2520818971c246a36c88c2040392201c2462228bca8e46ec8901e20e2e306dd9a269dd9a30750bb504541a52647122c9d69c44ad1134e4062c404d42428711112cb0e10103561a2a7900c26b4e1d20acd121054e9434b8e084681e121e3470b 0 (by decide +kernel) 123
private theorem h171 : ¬Fits 123 0x6effffffffffffffffffffffffffd00 0xf0780000000000000000000000000f0 0x9dc8000000000000000000000000000 0x8304000000000000000000000000008 := by
  exact walk_sound 113 _ _ _ _ 0xc8c163e687146884b9d665880a46849216e506a04838f322c3c42736c8c903ed4ea41aa1d961479d9216d50984a88f8b143d13d2c8db921441a1f327dc161e95c941c8128b3eccb8f4a91a211a2840c 0 (by decide +kernel) 123
private theorem h172 : ¬Fits 123 0x6effffffffffffffffffffffffffd00 0xf0000000000000000000000000000f0 0x9dcee40000000000000000000000000 0x8304000000000000000000000000008 := by
  exact walk_sound 113 _ _ _ _ 0x3c404d1254438a2b346492520812103aa4b0e1e2901f2c7de141c9d0a92e445233aa0c123cecab8143460b 0 (by decide +kernel) 123
private theorem h173 : ¬Fits 123 0x6effffffffffffffffffffffffffd00 0xf0000000000000000000000000000f0 0x9dc8000000000000000000000000000 0x8345820000000000000000000000008 := by
  exact walk_sound 113 _ _ _ _ 0xe9ebc7684a0a6068b1f463488b4e68b14504d01e2e91b941635b363450733245d422263da1b325128f4a7dc93244050c768ca1f3e4cfb6263092f366511f1c44e24266de141c30588 0 (by decide +kernel) 123
private theorem h174 : ¬Fits 123 0x6efffffffffffffffffffffffffff00 0xf0000000000000000000000000000f0 0x9dc8000000000000000000000000000 0x8304000000000000000000000000008 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h171
  · intro e0 bit; exact h172
  · intro e0 e1 bit; exact h173
private theorem h175 : ¬Fits 123 0x6efffffffffffffffffffffffffff40 0xf0000000000000000000000000000f0 0x9dc8000000000000000000000000000 0x8100000000000000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h170
  · intro e0 e1 bit; exact h174
private theorem h176 : ¬Fits 123 0x6efffffffffffffffffffffffffff00 0xf0000000000000000000000000000f0 0x9b64000000000000000000000000000 0x8508000000000000000000000000008 := by
  exact walk_sound 114 _ _ _ _ 0x3b72ed2151abce1446884901085ba42490d3328387a33c3c522727c9a03e4069f305123b2c407a464545a638612241250f9e388c723364048b5048e231a9cb2f283849e42344bc262c41e4044f9f263913b28352a51e995961c8dd96488458914d0c1938d0c905080720685478b3058d3d24a5134422868c 0 (by decide +kernel) 123
private theorem h177 : ¬Fits 123 0x6efffffffffffffffffffffffffff00 0xf0000000000000000000000000000f0 0x9900000000000000000000000000000 0x871c200000000000000000000000008 := by
  exact walk_sound 114 _ _ _ _ 0x1ebb525cd2322d908e42845102881ca32c851bb2c51ca44a2092c38512262a29ea42684ea92a38a091eed110727498a4a308af3458eb0324ce1b246961826206a838591933c8089f764c7084a3110a40f07922025c2a304c63948446b83454f3d244c739425cf1d223cf211e8d61722404b9365912218410232289b131c3d51330a128f4ae8a0e2a949ae30311ba22d870f142440b 0 (by decide +kernel) 123
private theorem h178 : ¬Fits 123 0x6efffffffffffffffffffffffffff40 0xf0000000000000000000000000000f0 0x9900000000000000000000000000000 0x8508000000000000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h176
  · intro e0 e1 bit; exact h177
private theorem h179 : ¬Fits 123 0x6efffffffffffffffffffffffffff60 0xf0000000000000000000000000000f0 0x9900000000000000000000000000000 0x8100000000000000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h175
  · intro e0 e1 bit; exact h178
private theorem h180 : ¬Fits 123 0x6ffffffffffffffffffffffffffff60 0xf000000000000000000000000000000 0x9900000000000000000000000000000 0x8100000000000000000000000000008 := by
  apply split (p:=116) (by decide)
  · intro bit; exact h179
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h181 : ¬Fits 123 0x6ffffffffffffffffffffffffffffe0 0xf000000000000000000000000000000 0x9900000000000000000000000000000 0x8000000000000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h165
  · intro e0 bit; exact h169
  · intro e0 e1 bit; exact h180
private theorem h182 : ¬Fits 123 0x6fffffffffffffffffffffffffffac0 0xf7fffde000000000000000000000000 0x9000000000000000000000000000000 0x8800000000000000000000000000008 := by
  exact walk_sound 115 _ _ _ _ 0x5e69a92585cca440e49164e4dc282ea54bd2250f223a84db93eed015 0 (by decide +kernel) 123
private theorem h183 : ¬Fits 123 0x6fffffffffffffffffffffffffffac0 0xf7f7800000000000000000000000000 0x9024000000000000000000000000000 0x8800000000000000000000000000008 := by
  exact walk_sound 115 _ _ _ _ 0x3c4c34d8f6c70a192e703903edd217483531b22385bc4060d982a657181c2d1a41a78f911699c931e2463c44592a40e79e941645e9e226dd141695c921e3140e3671e95247d3397a4c6152c814393e34486 0 (by decide +kernel) 123
private theorem h184 : ¬Fits 123 0x6fffffffffffffffffffffffffffac0 0xf7f7800000000000000000000000000 0x9000000000000000000000000000000 0x8822000000000000000000000000008 := by
  exact walk_sound 115 _ _ _ _ 0x15373e9868f4c4ce221a8d1863adca090e40c242881b16266d41342c4b120e3171a2e812131e9d23a2a497172ca062362647ab2c7502a423838b 0 (by decide +kernel) 123
private theorem h185 : ¬Fits 123 0x6fffffffffffffffffffffffffffec0 0xf7f7800000000000000000000000000 0x9000000000000000000000000000000 0x8800000000000000000000000000008 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h182
  · intro e0 bit; exact h183
  · intro e0 e1 bit; exact h184
private theorem h186 : ¬Fits 123 0x6f7fffffffffffffffffffffffffe00 0xf7ffbc0000000000000000000000000 0x9090000000000000000000000000000 0x8800000000000000000000000000118 := by
  exact walk_sound 113 _ _ _ _ 0x2c3c550a9204561c3c8dc942224fab1a68f191ca09bd243c51f4640dbc2434f231e917961c29a2d2671c1128611a54c88a8b 0 (by decide +kernel) 123
private theorem h187 : ¬Fits 123 0x6f7fffffffffffffffffffffffffe00 0xf7ef000000000000000000000000000 0x92d2400000000000000000000000000 0x8800000000000000000000000000118 := by
  exact walk_sound 113 _ _ _ _ 0x1cba5e60c8e728099d765c58f5070c153068a20444cd322e446094e60ca4287921134d0a0f187911526b0c371c4468a 0 (by decide +kernel) 123
private theorem h188 : ¬Fits 123 0x6f7fffffffffffffffffffffffffe00 0xf7ef000000000000000000000000000 0x9090000000000000000000000000000 0x8a2000000000000000000000000011c := by
  exact walk_sound 113 _ _ _ _ 0xd9a113a39411329090f12d0a9a4c5152622a4d121888f983ee890c3ae893a223448b1ce909548989a836486bd40490382a3543d243049d4660e212ea5234446458a 0 (by decide +kernel) 123
private theorem h189 : ¬Fits 123 0x6f7fffffffffffffffffffffffffe40 0xf7ef000000000000000000000000000 0x9090000000000000000000000000000 0x8800000000000000000000000000118 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h186
  · intro e0 bit; exact h187
  · intro e0 e1 bit; exact h188
private theorem h190 : ¬Fits 123 0x6e7fffffffffffffffffffffffffa40 0xf7bde00000000000000000000000000 0x91b1200000000000000000000000000 0x8800000000000000000000000000198 := by
  exact walk_sound 112 _ _ _ _ 0xe5d1a4a5492318807a73a5c725246cc31325cd9b267969828304bc768c9a22298e141a810912cbcab51e48706 0 (by decide +kernel) 123
private theorem h191 : ¬Fits 123 0x6e7fffffffffffffffffffffffffa40 0xf780000000000000000000000000000 0x91b56c4800000000000000000000000 0x8800000000000000000000000000198 := by
  exact walk_sound 112 _ _ _ _ 0x6909348887103c949a472487064a788242caca8e0c89c143ed88061e2d2221695b151c71e2842b4b185240a3d42551a042585b63868e3d2c311281c6d898201848d 0 (by decide +kernel) 123
private theorem h192 : ¬Fits 123 0x6e7fffffffffffffffffffffffffa40 0xf780000000000000000000000000000 0x91b1200000000000000000000000000 0x8822000000000000000000000000198 := by
  exact walk_sound 112 _ _ _ _ 0x393e450a51a41b9e288910b1a8ccb62c4860e7480b9f42488b1325d28c4ae0b1016cc9067294aa32aa0c121c9519242d898f16dcf923e6890b462dd8f2089e113adcc3c163069b2e68d352e34309 0 (by decide +kernel) 123
private theorem h193 : ¬Fits 123 0x6e7fffffffffffffffffffffffffe40 0xf780000000000000000000000000000 0x91b1200000000000000000000000000 0x8800000000000000000000000000198 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h190
  · intro e0 bit; exact h191
  · intro e0 e1 bit; exact h192
private theorem h194 : ¬Fits 123 0x6f7fffffffffffffffffffffffffe40 0xf780000000000000000000000000000 0x91b1200000000000000000000000000 0x8800000000000000000000000000118 := by
  apply split (p:=116) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h193
private theorem h195 : ¬Fits 123 0x6f7fffffffffffffffffffffffffe40 0xf780000000000000000000000000000 0x9090000000000000000000000000000 0x891000000000000000000000000011a := by
  exact walk_sound 114 _ _ _ _ 0x386e74a9c423cd3b4a551a01875c111e345b93c4d1211a49026208999624304b63a51122184509f2879e152238fa42290e941c98eb62a38eb82ee448d182c538227c79d44506b7483cfb91a508363c4d190483d19c2434f8f3e48fb8264048c7084a24423c8a042310b6264872248392b922350ba28312363688a9e1624506 0 (by decide +kernel) 123
private theorem h196 : ¬Fits 123 0x6f7fffffffffffffffffffffffffec0 0xf780000000000000000000000000000 0x9090000000000000000000000000000 0x8800000000000000000000000000118 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h189
  · intro e0 bit; exact h194
  · intro e0 e1 bit; exact h195
private theorem h197 : ¬Fits 123 0x6fffffffffffffffffffffffffffec0 0xf780000000000000000000000000000 0x9090000000000000000000000000000 0x8800000000000000000000000000008 := by
  apply split (p:=115) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h196
private theorem h198 : ¬Fits 123 0x6f7fffffffffffffffffffffffffe40 0xf7ef000000000000000000000000000 0x9000000000000000000000000000120 0x8888000000000000000000000000008 := by
  exact walk_sound 114 _ _ _ _ 0x28749c99c1aa091946447a1167509248eca101cbcf153c788116084e216e5080b3e8c8253e3c5a4463d43d243850642e10983e807a1424870a3e84725765488d3e80c222890325409430a58ec90b4650ead445c609 0 (by decide +kernel) 123
private theorem h199 : ¬Fits 123 0x6e7fffffffffffffffffffffffffe00 0xf7de000000000000000000000000000 0x9120000000000000000000000000122 0x8888000000000000000000000000088 := by
  exact walk_sound 112 _ _ _ _ 0x6cd8d171ae529516d921642eca101ce91934c4da962438d992661b942091c921c2c51f3a450a31a2d2b72a390201e7d20f1685c9420953b54028609 0 (by decide +kernel) 123
private theorem h200 : ¬Fits 123 0x6e7fffffffffffffffffffffffffe00 0xf780000000000000000000000000000 0x9364800000000000000000000000126 0x8888000000000000000000000000088 := by
  exact walk_sound 112 _ _ _ _ 0x6cd89171ed5197169cb963e4cf903e4c50e6e60ba422949b6304059c326113a202cfb7263850c18ed2914865b14203951538888216e5078b3c909216e588a2744d0b64e8c60b14e92194869a95242ca282edca8b3cd4b371440689 0 (by decide +kernel) 123
private theorem h201 : ¬Fits 123 0x6e7fffffffffffffffffffffffffe00 0xf780000000000000000000000000000 0x9120000000000000000000000000122 0x8aaa20000000000000000000000008a := by
  exact walk_sound 112 _ _ _ _ 0x6c99422769092444306b53064d1b2a2c6254c9458d22d9193407c80f4c8910c48f0a101c29b2024290a11840da02884dbb203c71e464d1a120312a2207db10223c589 0 (by decide +kernel) 123
private theorem h202 : ¬Fits 123 0x6e7fffffffffffffffffffffffffe40 0xf780000000000000000000000000000 0x9120000000000000000000000000122 0x8888000000000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h199
  · intro e0 bit; exact h200
  · intro e0 e1 bit; exact h201
private theorem h203 : ¬Fits 123 0x6f7fffffffffffffffffffffffffe40 0xf780000000000000000000000000000 0x9120000000000000000000000000122 0x8888000000000000000000000000008 := by
  apply split (p:=116) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h202
private theorem h204 : ¬Fits 123 0x6f7fffffffffffffffffffffffffe40 0xf780000000000000000000000000000 0x9000000000000000000000000000120 0x8999100000000000000000000000008 := by
  exact walk_sound 114 _ _ _ _ 0x53c7650c274029bba447c593746cb9e3c5913a1c1858f5274c1b2a5c72522a0e151a41b28306459b404c72b2c604a31c94f131635ba32478f921c852913ae4b121629b20268d1101cac91648413186c5c80d16f50912a68c8b48f090e4a7882272449091419d202890e99208c69a44511957a4870a1c75192428088d4c6ce3b264048c 0 (by decide +kernel) 123
private theorem h205 : ¬Fits 123 0x6f7fffffffffffffffffffffffffec0 0xf780000000000000000000000000000 0x9000000000000000000000000000120 0x8888000000000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h198
  · intro e0 bit; exact h203
  · intro e0 e1 bit; exact h204
private theorem h206 : ¬Fits 123 0x6fffffffffffffffffffffffffffec0 0xf780000000000000000000000000000 0x9000000000000000000000000000000 0x8888000000000000000000000000008 := by
  apply split (p:=115) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h205
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h207 : ¬Fits 123 0x6ffffffffffffffffffffffffffffc0 0xf780000000000000000000000000000 0x9000000000000000000000000000000 0x8800000000000000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h185
  · intro e0 bit; exact h197
  · intro e0 e1 bit; exact h206
private theorem h208 : ¬Fits 123 0x6f7fffffffffffffffffffffffffe80 0xf3f3c00000000000000000000000000 0x9480000000000000000000000000000 0x8800000000000000000000000000118 := by
  exact walk_sound 114 _ _ _ _ 0x393a40e9e28452123098b252edca101231c3b4648fa12481c121a312a14a511bd24304876070b1e7a488a24238da3241d33728344a64a514992491c1338a15a40e3c60a78ed02514418142a906a832b0b0d1445c9f2e95e962274d1f4cf48894a747215a4c78a0e31ba0289d2a50e30fa51e99e901c291a44640b226e487097098ba046404bd5089e952434e9e40e5e9e7a7c88b 0 (by decide +kernel) 123
private theorem h209 : ¬Fits 123 0x6f7fffffffffffffffffffffffffe80 0xf0f0000000000000000000000000000 0x96d2000000000000000000000000000 0x8800000000000000000000000000118 := by
  exact walk_sound 114 _ _ _ _ 0x32992a046f50947a64d0d12a50153690a0f44f4e0e14f11913a78a92503cca4465c4a844b8a9214303b94858f1f3a3d0a6208de9522395182c8d217408049e5c5088c3e7c61e685469f7a4de891c2838b 0 (by decide +kernel) 123
private theorem h210 : ¬Fits 123 0x6f5fffffffffffffffffffffffffe00 0xf1f1e00000000000000000000000000 0x94800000000000000000000000004a4 0x8a2000000000000000000000000011c := by
  exact walk_sound 112 _ _ _ _ 0x6e8c89f48349394858d9f2475b921234637425d10f506090c464d7961885c111e345a424712252c7d29042dcb1218a0c9644395a83ee8b091a7d20e46dc80d229de90122d41f7044727289cb92745878a 0 (by decide +kernel) 123
private theorem h211 : ¬Fits 123 0x6f5fffffffffffffffffffffffffe00 0xf0f0000000000000000000000000000 0x94800000000000000000000000004a4 0x8b3440000000000000000000000011e := by
  exact walk_sound 112 _ _ _ _ 0x1c1d3e4162534f0aa328ccb9a3278b0f12e8f183e789911ae9213448880e4280a24704c60f14e0d1640807104080c21704860f5448caa46392bd243129b585861d5851b8c1c3450b 0 (by decide +kernel) 123
private theorem h212 : ¬Fits 123 0x6f5fffffffffffffffffffffffffe80 0xf0f0000000000000000000000000000 0x94800000000000000000000000004a4 0x8a2000000000000000000000000011c := by
  apply split (p:=7) (by decide)
  · intro bit; exact h210
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h211
private theorem h213 : ¬Fits 123 0x6f7fffffffffffffffffffffffffe80 0xf0f0000000000000000000000000000 0x9480000000000000000000000000000 0x8a2000000000000000000000000011c := by
  apply split (p:=113) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h212
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h214 : ¬Fits 123 0x6f7fffffffffffffffffffffffffec0 0xf0f0000000000000000000000000000 0x9480000000000000000000000000000 0x8800000000000000000000000000118 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h208
  · intro e0 bit; exact h209
  · intro e0 e1 bit; exact h213
private theorem h215 : ¬Fits 123 0x6fffffffffffffffffffffffffffec0 0xf0f0000000000000000000000000000 0x9480000000000000000000000000000 0x8800000000000000000000000000008 := by
  apply split (p:=115) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h214
private theorem h216 : ¬Fits 123 0x6fffffffffffffffffffffffffffec0 0xf000000000000000000000000000000 0x9494800000000000000000000000000 0x8800000000000000000000000000008 := by
  exact walk_sound 116 _ _ _ _ 0x48f5a20224081f4a2530b1e2cf1d349d1094ad0b8b143971436a49a176f4a90487d4952ca8e0f78f480a1630cb12c598992e5d8191cd9c973658d153664b3a54f489430f0f8f7a949904a40d8e4651592383161c221c5ab286911d224d59436617972a18e9f2689e95241c5394a4d2954c648925030d234a513bd263833d4448f342a4d421403cd282edc590181c48d 0 (by decide +kernel) 123
private theorem h217 : ¬Fits 123 0x6f7fffffffffffffffffffffffffe40 0xf0000000000000000000000000001e0 0x95a9000000000000000000000000000 0x8888000000000000000000000000008 := by
  exact walk_sound 114 _ _ _ _ 0x3c5c6ca8f4c50da126359a43281c9624390ba48511a3187d0941241aa33090e121c84f1042ecb0e122832b3465131345939660546a0784480f6a84ba56e508224034ead2a404a3484102b28491bb2cf5e0c122830b 0 (by decide +kernel) 123
private theorem h218 : ¬Fits 123 0x6f7fffffffffffffffffffffffffe40 0xf0000000000000000000000000001e0 0x9480000000000000000000000000000 0x8999100000000000000000000000008 := by
  exact walk_sound 114 _ _ _ _ 0x3b5065221748c9246a689b272888214a2cf32342479476848204a2c8a7285d19038ecb8b18cd194326cd0b429dd162025ab7403c4b948405b93c48da12a446b736491231240aa47a5088c14e1dbb3e5473c4a512202a246a52a590934a946a1685049018a50173e7c6113668b9b5a5890e7a8cba06c587224441d921a24506 0 (by decide +kernel) 123
private theorem h219 : ¬Fits 123 0x6f7fffffffffffffffffffffffffec0 0xf0000000000000000000000000001e0 0x9480000000000000000000000000000 0x8888000000000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h217
  · intro e0 e1 bit; exact h218
private theorem h220 : ¬Fits 123 0x6fffffffffffffffffffffffffffec0 0xf000000000000000000000000000000 0x9480000000000000000000000000000 0x8888000000000000000000000000008 := by
  apply split (p:=115) (by decide)
  · intro bit; exact h219
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h221 : ¬Fits 123 0x6ffffffffffffffffffffffffffffc0 0xf000000000000000000000000000000 0x9480000000000000000000000000000 0x8800000000000000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h215
  · intro e0 bit; exact h216
  · intro e0 e1 bit; exact h220
private theorem h222 : ¬Fits 123 0x6fbfffffffffffffffffffffffffd00 0xf3fff3c000000000000000000000000 0x9000000000000000000000000000240 0x8c40000000000000000000000000008 := by
  exact walk_sound 113 _ _ _ _ 0x2930653147684aa87844688468c6a7765080b768ca1f405063734490bd20352b37a4060a3cb461872549227648a373028e372ce450c1a20d9d327cebd34e8e0e 0 (by decide +kernel) 123
private theorem h223 : ¬Fits 123 0x6fbfffffffffffffffffffffffffd00 0xf3f9e00000000000000000000000000 0x9120000000000000000000000000244 0x8c40000000000000000000000000008 := by
  exact walk_sound 113 _ _ _ _ 0x3646451261849e232681d932035c1f2a850101a88f9036dcb8e16891232091e8b724078c10ed1164a49a991a390a21e7cf8f107da921c2da9c2a9ca36242c7261ca0c913edc90b1aa93197a487272ce490f7a6060a 0 (by decide +kernel) 123
private theorem h224 : ¬Fits 123 0x6fbfffffffffffffffffffffffffd00 0xf3f9e00000000000000000000000000 0x9000000000000000000000000000240 0x8d58800000000000000000000000008 := by
  exact walk_sound 113 _ _ _ _ 0x748c8a244409313e68a9d3829211725470d4c54d2628905a33a5472326b4b112ab0cba1840688 0 (by decide +kernel) 123
private theorem h225 : ¬Fits 123 0x6fbfffffffffffffffffffffffffd80 0xf3f9e00000000000000000000000000 0x9000000000000000000000000000240 0x8c40000000000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h222
  · intro e0 bit; exact h223
  · intro e0 e1 bit; exact h224
private theorem h226 : ¬Fits 123 0x6fbfffffffffffffffffffffffff580 0xf3de780000000000000000000000000 0x9000000000000000000000000000240 0x8c46200000000000000000000000008 := by
  exact walk_sound 113 _ _ _ _ 0x257284e8e22911a12a41023227da14207dc14744870f 0 (by decide +kernel) 123
private theorem h227 : ¬Fits 123 0x6fbfffffffffffffffffffffffff580 0xf3c0000000000000000000000000000 0x9012000000000000000000000000240 0x8c46200000000000000000000000008 := by
  exact walk_sound 113 _ _ _ _ 0x3b6a64a88708ca0d6a68ca0424c6ba48550392c3440c7690a22404c7b646451a4223d33c263040a6c88a263c7c70a26e500d3ae4811387c81b724c78a18a4b9852908a526d4d901a8128d468088c1a89b911e28407 0 (by decide +kernel) 123
private theorem h228 : ¬Fits 123 0x6fbfffffffffffffffffffffffff580 0xf3c0000000000000000000000000000 0x9000000000000000000000000000240 0x8c57a8c400000000000000000000008 := by
  exact walk_sound 113 _ _ _ _ 0x52c5c3744493914284b9976d4b15481c7b52468ba51cc0f18509470718ed214468098c443cda52690923344470710c8f1642886113e94d164a4941a222050d 0 (by decide +kernel) 123
private theorem h229 : ¬Fits 123 0x6fbfffffffffffffffffffffffffd80 0xf3c0000000000000000000000000000 0x9000000000000000000000000000240 0x8c46200000000000000000000000008 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h226
  · intro e0 bit; exact h227
  · intro e0 e1 bit; exact h228
private theorem h230 : ¬Fits 123 0x6fbffffffffffffffffffffffffff80 0xf3c0000000000000000000000000000 0x9000000000000000000000000000240 0x8c40000000000000000000000000008 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h225
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h229
private theorem h231 : ¬Fits 123 0x6ffffffffffffffffffffffffffff80 0xf3c0000000000000000000000000000 0x9000000000000000000000000000000 0x8c40000000000000000000000000008 := by
  apply split (p:=114) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h230
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h232 : ¬Fits 123 0x6fbffffffffffffffffffffffffff00 0xf0000000000000000000000000003c0 0x9364800000000000000000000000000 0x8c40000000000000000000000000008 := by
  exact walk_sound 114 _ _ _ _ 0xa1e33365079d3e4cf9c30307277688aa436a8b121e29496329520a267cf1c44656161c2849b2a7119b1c28cb22aec790182d3a02e553143e60b9b625488c7664ba5384461a384dd911e2d0241e95e132499e1d4a89b96228920b1e6cf9028b4c911854488 0 (by decide +kernel) 123
private theorem h233 : ¬Fits 123 0x6fbffffffffffffffffffffffffff00 0xf0000000000000000000000000003c0 0x9240000000000000000000000000000 0x8d58800000000000000000000000008 := by
  exact walk_sound 114 _ _ _ _ 0xed51a48899a52a88c1424dcd0f469450d468120b42f490a1c4de20208150d229471b484103c2a345b33c510202a44d9d3885d971c2c509788520c20c4c13484079a4450f3b2c30f9e28897971c246ab345d01d2c5101e2e7d7171e30f25228c81d1a3d1bc1aedd0f1c24508 0 (by decide +kernel) 123
private theorem h234 : ¬Fits 123 0x6fbffffffffffffffffffffffffff80 0xf0000000000000000000000000003c0 0x9240000000000000000000000000000 0x8c40000000000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h232
  · intro e0 e1 bit; exact h233
private theorem h235 : ¬Fits 123 0x6ffffffffffffffffffffffffffff80 0xf000000000000000000000000000000 0x9240000000000000000000000000000 0x8c40000000000000000000000000008 := by
  apply split (p:=114) (by decide)
  · intro bit; exact h234
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h236 : ¬Fits 123 0x6fffffffffffffffffffffffffffe80 0xf0f0000000000000000000000000000 0x9000000000000000000000000000000 0x8e71000000000000000000000000008 := by
  exact walk_sound 115 _ _ _ _ 0x15af32893a07074a22444c7095c90b18465881a38449ad304870b7494aa918711a52234d9d2a4971c1a81036263878a7a808a8489130d247dd9e2e98b3d28385a52260f974a60b9d565c70d484529b24857964c25d0a1e2c607 0 (by decide +kernel) 123
private theorem h237 : ¬Fits 123 0x6fffffffffffffffffffffffffffe80 0xf000000000000000000000000000000 0x9090000000000000000000000000000 0x8e71000000000000000000000000008 := by
  exact walk_sound 115 _ _ _ _ 0x3b4c64e9f5444e3d769893c4255020243460b787ca2244408bb3650e1c2e451201c85397223058a28e952624750903cdca0d1eb0b1a44809904894aba283c52c346512416351994c60a0e1e8cb2436552b7203dc8e1a30389 0 (by decide +kernel) 123
private theorem h238 : ¬Fits 123 0x6fffffffffffffffffffffffffffe80 0xf000000000000000000000000000000 0x9000000000000000000000000000000 0x8eff710000000000000000000000008 := by
  exact walk_sound 115 _ _ _ _ 0x2722d11bb3c858312c54a9738698992cbd81b2a61eaa3e6051c485c6b642412251a94baf2a4050e5660ca51a80e133e8080714a110a40b48151e2deb0285c72722613a4243d6183298f9026b8c9a2ebcc930e2941e309092632a8b931e712194249c94201c48c 0 (by decide +kernel) 123
private theorem h239 : ¬Fits 123 0x6ffffffffffffffffffffffffffff80 0xf000000000000000000000000000000 0x9000000000000000000000000000000 0x8e71000000000000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h236
  · intro e0 bit; exact h237
  · intro e0 e1 bit; exact h238
private theorem h240 : ¬Fits 123 0x6ffffffffffffffffffffffffffffc0 0xf000000000000000000000000000000 0x9000000000000000000000000000000 0x8c40000000000000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h231
  · intro e0 bit; exact h235
  · intro e0 e1 bit; exact h239
private theorem h241 : ¬Fits 123 0x6ffffffffffffffffffffffffffffe0 0xf000000000000000000000000000000 0x9000000000000000000000000000000 0x8800000000000000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h207
  · intro e0 bit; exact h221
  · intro e0 e1 bit; exact h240
private theorem h242 : ¬Fits 123 0x6fffffffffffffffffffffffffffff0 0xf000000000000000000000000000000 0x9000000000000000000000000000000 0x8000000000000000000000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h147
  · intro e0 bit; exact h181
  · intro e0 e1 bit; exact h241
private theorem h243 : ¬Fits 123 0x7fffffffffffffffffffffffffffff0 0xf000000000000000000000000000000 0x9000000000000000000000000000000 0x8000000000000000000000000000000 := by
  apply split (p:=120) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h242
private theorem h244 : ¬Fits 123 0x7fffffffffffffffffffffffffffff8 0xf000000000000000000000000000000 0x8000000000000000000000000000000 0x8000000000000000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h88
  · intro e0 bit; exact h243
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h245 : ¬Fits 123 0x7fffffffffffffffffffffffffffbc0 0xdffffb0000000000000000000000000 0xa000000000000000000000000000000 0x8000000000000000000000000000000 := by
  exact walk_sound 117 _ _ _ _ 0xad30712edba54688621268920e463d133484101e606471d746c39e2eadc204e68e1d348089d7a31d9e124951a306150d6a7c7a11acce316a8581a1ae5618169d2a426b8e2146c508d3e69b8d46c508b2cc532420a0d8c72e0eb20e345b5388ddb96c84bb36ee0f94 0 (by decide +kernel) 123
private theorem h246 : ¬Fits 123 0x7fd7fffffffffffffffffffffffebc0 0xdfedfec000000000000000000000000 0xa028000000000000000000000000000 0x8000000000000000000000000001400 := by
  exact walk_sound 114 _ _ _ _ 0xccc19525ce212871b172025ca32685b171c80e0e44ecb0f122122024810921095e1212951b942345a630654a62c8508d3ee0a0e16d0d964640e8b1a5dd9670f059212a0a1c6a9449f48404224e7db172035a2022a8f1816a4bbb2a2c6a95ced1120c949964650f904a70a9252891a62291638224c4b94438d9a1e1963a2048d20443d43c288da9974348893a74bb25a7caa42e5cfa36284987 0 (by decide +kernel) 123
private theorem h247 : ¬Fits 123 0x7fd7fffffffffffffffffffffffebc0 0xdfec000000000000000000000000000 0xa02a028000000000000000000000000 0x8000000000000000000000000001400 := by
  exact walk_sound 114 _ _ _ _ 0xd4e114c1d3342435b9e2a88f0f1a7100f42192b12899913741838d1221095703439944f068638dc689104ce164e704bd16d5da94ea102176dd69634bd31c20ace0f76c53a634a520d7058c0e 0 (by decide +kernel) 123
private theorem h248 : ¬Fits 123 0x7fd7ffffffffffffffffffffffffbc0 0xdfec000000000000000000000000000 0xa028000000000000000000000000000 0x8000000000000000000000000001400 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h246
  · intro e0 bit; exact h247
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h249 : ¬Fits 123 0x7ff7ffffffffffffffffffffffffbc0 0xdfec000000000000000000000000000 0xa028000000000000000000000000000 0x8000000000000000000000000001000 := by
  apply split (p:=113) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h248
private theorem h250 : ¬Fits 123 0x7fffffffffffffffffffffffffffbc0 0xdfec000000000000000000000000000 0xa028000000000000000000000000000 0x8000000000000000000000000000000 := by
  apply split (p:=111) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h249
private theorem h251 : ¬Fits 123 0x7fdfffffffffffffffffffffffffac0 0xdfffec0000000000000000000000000 0xa000000000000000000000000000500 0x8020000000000000000000000000000 := by
  exact walk_sound 115 _ _ _ _ 0xcb738552231e4d925325112178449074c68e1b727089d40e8a9312e522724b4d19469c90e0e7108c46808863a99cbc1c407994a69b151c59a956c447b83c4530c48f4914468518e4c709b7361c6a740d4cab384909c6a78a2974dcd94384919a4c8ce260c3109e48694a4666060e525cb994e84b0b 0 (by decide +kernel) 123
private theorem h252 : ¬Fits 123 0x7fdfffffffffffffffffffffffffac0 0xdfec000000000000000000000000000 0xa000000000000000000000000000500 0x80a0200000000000000000000000000 := by
  exact walk_sound 115 _ _ _ _ 0x94e0f66e4a95428d522708c39b724c6a578f52a8386d63338409334c3cd8e70809096e90a073678a23625c78d3e9daa34460eac6e68b1d4499a9c4e60b0e184caad4a74e0c72347b1769d0161c74da44ebce0c12bca382c3892532811234470c27605deab2674fa30e48806 0 (by decide +kernel) 123
private theorem h253 : ¬Fits 123 0x7fdfffffffffffffffffffffffffbc0 0xdfec000000000000000000000000000 0xa000000000000000000000000000500 0x8020000000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h251
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h252
private theorem h254 : ¬Fits 123 0x7fffffffffffffffffffffffffffbc0 0xdfec000000000000000000000000000 0xa000000000000000000000000000000 0x8020000000000000000000000000000 := by
  apply split (p:=113) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h253
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h255 : ¬Fits 123 0x7ffffffffffffffffffffffffffffc0 0xdfec000000000000000000000000000 0xa000000000000000000000000000000 0x8000000000000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h245
  · intro e0 bit; exact h250
  · intro e0 e1 bit; exact h254
private theorem h256 : ¬Fits 123 0x7affffffffffffffffffffffffffe40 0xddffbb0000000000000000000000000 0xa500000000000000000000000000000 0x80000000000000000000000000000a0 := by
  exact walk_sound 114 _ _ _ _ 0x5860ba05030a2a2668aa5148c7a63244609729109f183cdb128f46111c8899b4a3129a264501f1e91c932c24e232c8899d2af4d8b0cacc9250595a4328db0f245099e52553912c849b32a61d9f4274ab268ec9326ef4d0d 0 (by decide +kernel) 123
private theorem h257 : ¬Fits 123 0x7affffffffffffffffffffffffffe40 0xddbb000000000000000000000000000 0xa5a5000000000000000000000000000 0x80000000000000000000000000000a0 := by
  exact walk_sound 114 _ _ _ _ 0x1e58f1db9688898e2479110485c98e1ea8a1a348898d4a3d49928446284258a262478e3c32354124870a2e6451435423478a 0 (by decide +kernel) 123
private theorem h258 : ¬Fits 123 0x7affffffffffffffffffffffffffe40 0xddbb000000000000000000000000000 0xa500000000000000000000000000000 0x80800000000000000000000000000a0 := by
  exact walk_sound 114 _ _ _ _ 0x1d25167472a2a5d18a1e8881a46492a2464050d4850ca324951a1282cfa52479e921689e901a286383258ea720491281675c98203d1292285c921a8553946386094ce0ca42a8079c4a30e2022384a148390b922311bc262c83a3c550a11449d292c7163c2c2c4ba3e713b4785849d4639b3c282862d3664c3d364d593365dc1228a14a54468686 0 (by decide +kernel) 123
private theorem h259 : ¬Fits 123 0x7afffffffffffffffffffffffffff40 0xddbb000000000000000000000000000 0xa500000000000000000000000000000 0x80000000000000000000000000000a0 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h256
  · intro e0 bit; exact h257
  · intro e0 e1 bit; exact h258
private theorem h260 : ¬Fits 123 0x7affffffffffffffffffffffffffe40 0xdddd800000000000000000000000000 0xa54a000000000000000000000000000 0x80000000000000000000000000000a0 := by
  exact walk_sound 114 _ _ _ _ 0x19223e3cfa21e4109034849224c8870c1ac8d18448491040a4722645c90c16c53124c988903888a985a6888e448c91c385c81b64812324438609 0 (by decide +kernel) 123
private theorem h261 : ¬Fits 123 0x7affffffffffffffffffffffffffe40 0xdd80000000000000000000000000000 0xa5ef4a0000000000000000000000000 0x80000000000000000000000000000a0 := by
  exact walk_sound 114 _ _ _ _ 0xece1548885136674b25483071e404cfb72e3050d746ca1f70507251cf090c3a7881a6c6061d6e5db0c1c285ab3268fa71e314362c4d1b942ed0a02671da32c6ce174c286b836507ae442913c2c2c60e0cdd2173a9458a4c61b1a1838c243cd8c0c32dcb3a163479730c8f8a769d018769cba53a5ca904aedd193040fa41890e141444f953071b16228d4ba2c34709 0 (by decide +kernel) 123
private theorem h262 : ¬Fits 123 0x7affffffffffffffffffffffffffe40 0xdd80000000000000000000000000000 0xa54a000000000000000000000000000 0x80800000000000000000000000000a0 := by
  exact walk_sound 114 _ _ _ _ 0x74d8e941cd8d984a445b63a552114651b9620306bd465169c3671014182d01d1a79b93244053944595244c306a04030fb82e447b8246510f44ec790448481b6e606196c61a0e1a2c5094ee8c206e74b0d4e48e284e31123444450e7884b2446905114290721785c78d16ed117448851d785068f483d38b46f490d5091e221838486 0 (by decide +kernel) 123
private theorem h263 : ¬Fits 123 0x7afffffffffffffffffffffffffff40 0xdd80000000000000000000000000000 0xa54a000000000000000000000000000 0x80000000000000000000000000000a0 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h260
  · intro e0 bit; exact h261
  · intro e0 e1 bit; exact h262
private theorem h264 : ¬Fits 123 0x7afffffffffffffffffffffffffffc0 0xdd80000000000000000000000000000 0xa500000000000000000000000000000 0x80000000000000000000000000000a0 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h259
  · intro e0 bit; exact h263
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h265 : ¬Fits 123 0x7efffffffffffffffffffffffffffc0 0xdd80000000000000000000000000000 0xa500000000000000000000000000000 0x8000000000000000000000000000080 := by
  apply split (p:=118) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h264
private theorem h266 : ¬Fits 123 0x7ffffffffffffffffffffffffffffc0 0xdd80000000000000000000000000000 0xa500000000000000000000000000000 0x8000000000000000000000000000000 := by
  apply split (p:=116) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h265
private theorem h267 : ¬Fits 123 0x7bffffffffffffffffffffffffff6c0 0xdddfbbb000000000000000000000000 0xa000000000000000000000000000028 0x8400000000000000000000000000000 := by
  exact walk_sound 115 _ _ _ _ 0x12ab2ae9412626db9928909926c99595608833c2260dbc3a84caf38f4f96 0 (by decide +kernel) 123
private theorem h268 : ¬Fits 123 0x7bffffffffffffffffffffffffff6c0 0xdddd800000000000000000000000000 0xa014000000000000000000000000028 0x8400000000000000000000000000000 := by
  exact walk_sound 115 _ _ _ _ 0x4ad561132418982c953110cc4e1644a47093694a233e4030718e10954695e0c2038fa42099b932a1852b22691241c40f1e2c758981e1ce1e203d0bc1c4c62c42852144c3de13148d00f4edc8126c7d637425430d 0 (by decide +kernel) 123
private theorem h269 : ¬Fits 123 0x7bffffffffffffffffffffffffff6c0 0xdddd800000000000000000000000000 0xa000000000000000000000000000028 0x8410800000000000000000000000000 := by
  exact walk_sound 115 _ _ _ _ 0xf510c3e3d7972a946906284ba51ca4c8c26298242a554942a9118a40c0b8c241dea72888f8f148510f2ea8e11186109946789a73ef09314440709 0 (by decide +kernel) 123
private theorem h270 : ¬Fits 123 0x7bffffffffffffffffffffffffffec0 0xdddd800000000000000000000000000 0xa000000000000000000000000000028 0x8400000000000000000000000000000 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h267
  · intro e0 bit; exact h268
  · intro e0 e1 bit; exact h269
private theorem h271 : ¬Fits 123 0x7b7fffffffffffffffffffffffffe40 0xddbb000000000000000000000000000 0xa0a0000000000000000000000000028 0x8400000000000000000000000000108 := by
  exact walk_sound 114 _ _ _ _ 0x2219cb840505b84a50f9f201873028612924671893223c4b03a4929e2258da122f5e0d283c6364054a2726890a6167cc931a252214a351ba242cebc26e48891ea8e9840e4c1646992894af0b111e81e1b445de1526692a9446060a 0 (by decide +kernel) 123
private theorem h272 : ¬Fits 123 0x7b7fffffffffffffffffffffffffe40 0xdd80000000000000000000000000000 0xa1e1400000000000000000000000028 0x8400000000000000000000000000108 := by
  exact walk_sound 114 _ _ _ _ 0x1ee1c9c2824e9e2c4551534699172684d134ae080b123981d3088e912c9528b42d8c1142d89b5782c48e18f5d212888a1d2c3d29e126db181c89c9120350a020951140c89c902450e97748131e54e1113563cca5202472d3c51121224d12120a1b161a386384c909353654d1c322c69234ed1154c6951820384b63a54e3a2a3921e26e5c3d1e4460a 0 (by decide +kernel) 123
private theorem h273 : ¬Fits 123 0x7a7fffffffffffffffffffffffffc40 0xddeec00000000000000000000000000 0xa0a00000000000000000000000000a8 0x850800000000000000000000000010a := by
  exact walk_sound 112 _ _ _ _ 0x7270ba43e485a446393382c2c7a220887273c75a1128f0c0c 0 (by decide +kernel) 123
private theorem h274 : ¬Fits 123 0x7a7fffffffffffffffffffffffffc40 0xdd80000000000000000000000000000 0xa0f05000000000000000000000000a8 0x850800000000000000000000000010a := by
  exact walk_sound 112 _ _ _ _ 0x6e8891a3e406a146488ac32507b63e351164845e941e2939332848173a54e2c2a3471b44590352638fa11c71b161e283274045c204040c8b6c6ca9c6a5892146351b4284859f4248fbb2435336263830c 0 (by decide +kernel) 123
private theorem h275 : ¬Fits 123 0x7a7fffffffffffffffffffffffffc40 0xdd80000000000000000000000000000 0xa0a00000000000000000000000000a8 0x854a84000000000000000000000010a := by
  exact walk_sound 112 _ _ _ _ 0x6c854a370789a248348a6187108e429118e1651ca026e0c16428060f16e8d133a7c88b42e890d1ce1012449c910422ce272a99e131c305374644d0d6c6c8a11a41b242c94b282e3480f6e9caaa4a8cf121a2ce9e2495b94223c534423510b1cdd29842909203e3c68b14a11a61a8d1371a4c606 0 (by decide +kernel) 123
private theorem h276 : ¬Fits 123 0x7a7fffffffffffffffffffffffffe40 0xdd80000000000000000000000000000 0xa0a00000000000000000000000000a8 0x850800000000000000000000000010a := by
  apply split (p:=9) (by decide)
  · intro bit; exact h273
  · intro e0 bit; exact h274
  · intro e0 e1 bit; exact h275
private theorem h277 : ¬Fits 123 0x7b7fffffffffffffffffffffffffe40 0xdd80000000000000000000000000000 0xa0a0000000000000000000000000028 0x850800000000000000000000000010a := by
  apply split (p:=116) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h276
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h278 : ¬Fits 123 0x7b7fffffffffffffffffffffffffec0 0xdd80000000000000000000000000000 0xa0a0000000000000000000000000028 0x8400000000000000000000000000108 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h271
  · intro e0 bit; exact h272
  · intro e0 e1 bit; exact h277
private theorem h279 : ¬Fits 123 0x7bffffffffffffffffffffffffffec0 0xdd80000000000000000000000000000 0xa0a0000000000000000000000000028 0x8400000000000000000000000000000 := by
  apply split (p:=115) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h278
private theorem h280 : ¬Fits 123 0x7b7fffffffffffffffffffffffffe80 0xdff6000000000000000000000000000 0xa000000000000000000000000000168 0x8484000000000000000000000000000 := by
  exact walk_sound 114 _ _ _ _ 0x1da528686217888a8d5c60ca4422861e3454bae304838e5c9caa5523479d50392302c408894c80b964a4529e5460913347cba04241296221cdb72c314af786468b 0 (by decide +kernel) 123
private theorem h281 : ¬Fits 123 0x7b7fffffffffffffffffffffffffe80 0xdd80000000000000000000000000000 0xa000000000000000000000000000168 0x8696100000000000000000000000000 := by
  exact walk_sound 114 _ _ _ _ 0x3c41b3b68989a820dce952ee1013447920924810103e90707484d8161881d920e2469978b4ba3785c79176d8c9512e90911ad91163cecb1118e0f16428890e44808a5744449014d9293428870f4a44ca21c85c15202959c3694e891e5cd946c4898c0ef52933484b8d4e248b5445d0124e607901458f15467078d3e984bd264460b 0 (by decide +kernel) 123
private theorem h282 : ¬Fits 123 0x7b7fffffffffffffffffffffffffec0 0xdd80000000000000000000000000000 0xa000000000000000000000000000168 0x8484000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h280
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h281
private theorem h283 : ¬Fits 123 0x7bffffffffffffffffffffffffffec0 0xdd80000000000000000000000000000 0xa000000000000000000000000000028 0x8484000000000000000000000000000 := by
  apply split (p:=115) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h282
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h284 : ¬Fits 123 0x7bfffffffffffffffffffffffffffc0 0xdd80000000000000000000000000000 0xa000000000000000000000000000028 0x8400000000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h270
  · intro e0 bit; exact h279
  · intro e0 e1 bit; exact h283
private theorem h285 : ¬Fits 123 0x7ffffffffffffffffffffffffffffc0 0xdd80000000000000000000000000000 0xa000000000000000000000000000000 0x8400000000000000000000000000000 := by
  apply split (p:=118) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h284
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h286 : ¬Fits 123 0x7ffffffffffffffffffffffffffffe0 0xdd80000000000000000000000000000 0xa000000000000000000000000000000 0x8000000000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h255
  · intro e0 bit; exact h266
  · intro e0 e1 bit; exact h285
private theorem h287 : ¬Fits 123 0x75ffffffffffffffffffffffffff720 0xdbfffed800000000000000000000000 0xaa00000000000000000000000000000 0x8000000000000000000000000000050 := by
  exact walk_sound 114 _ _ _ _ 0x9d39c6e9d6a02c7d2272c7042d2878e9e143861b52996943484f0a18a4c2538d1c8c1c411a222dd9a55c710a23c99d182c9d0ba7a68f2f4ea1ba62ee9012 0 (by decide +kernel) 123
private theorem h288 : ¬Fits 123 0x75ffffffffffffffffffffffffff720 0xdbf6c00000000000000000000000000 0xaa15400000000000000000000000000 0x8000000000000000000000000000050 := by
  exact walk_sound 114 _ _ _ _ 0x108818d0e906aacb8e644cd9e6254b8d30691184a78e321ee1a8f1090c94668093a1e38691 0 (by decide +kernel) 123
private theorem h289 : ¬Fits 123 0x75ffffffffffffffffffffffffff720 0xdbf6c00000000000000000000000000 0xaa00000000000000000000000000000 0x8010000000000000000000000000050 := by
  exact walk_sound 114 _ _ _ _ 0x3b3c8c60f3a8c92242485103cdd2143c8891f7a4860d447099f3c4c6a8745460a10e4f985458e9d4c3450848805246e4468c2c48d9a6858522724c4207659e8a18384ae4254b24269471e48210a02630525489861a664dd0e244192b34a5a3c1e4571b3885d922080623288cbb018385084e8d43a444c485 0 (by decide +kernel) 123
private theorem h290 : ¬Fits 123 0x75fffffffffffffffffffffffffff20 0xdbf6c00000000000000000000000000 0xaa00000000000000000000000000000 0x8000000000000000000000000000050 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h287
  · intro e0 bit; exact h288
  · intro e0 e1 bit; exact h289
private theorem h291 : ¬Fits 123 0x74bfffffffffffffffffffffffffd20 0xdb6db00000000000000000000000000 0xab54000000000000000000000000000 0x80000000000000000000000000002d0 := by
  exact walk_sound 112 _ _ _ _ 0x7485d272e605b84c587a23450e2c343c99f7455d9042f0c1d786062642f110b10a49974051517724c82750e4c1b72511ae422c50d 0 (by decide +kernel) 123
private theorem h292 : ¬Fits 123 0x74bfffffffffffffffffffffffffd20 0xdb60000000000000000000000000000 0xab55aa0000000000000000000000000 0x80000000000000000000000000002d0 := by
  exact walk_sound 112 _ _ _ _ 0xd4e153c885933870820745468f307cb231a8080b40d8a39223c63a3e451a12849ba53085b162231e2428891a2223d41040759971c95e961e30288407c723725892338dcc0d2cd0e391a3c6272ad4fb4488141b3470f1432410bb4450e23266d79a1a458152c85b9520850b72c3c58a 0 (by decide +kernel) 123
private theorem h293 : ¬Fits 123 0x74bffffffffffffffffffffffffff20 0xdb60000000000000000000000000000 0xab54000000000000000000000000000 0x80000000000000000000000000002d0 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h291
  · intro e0 bit; exact h292
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h294 : ¬Fits 123 0x75bffffffffffffffffffffffffff20 0xdb60000000000000000000000000000 0xab54000000000000000000000000000 0x8000000000000000000000000000250 := by
  apply split (p:=116) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h293
private theorem h295 : ¬Fits 123 0x75fffffffffffffffffffffffffff20 0xdb60000000000000000000000000000 0xab54000000000000000000000000000 0x8000000000000000000000000000050 := by
  apply split (p:=114) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h294
private theorem h296 : ¬Fits 123 0x74ffffffffffffffffffffffffffe00 0xdffffb0000000000000000000000000 0xaa000000000000000000000000000aa 0x8100000000000000000000000000050 := by
  exact walk_sound 112 _ _ _ _ 0x10b53c51121168908d143cfa81e71e152631ba32e9479e46252a2462460a46a44a376605214225b3d1e2c69b7468e3c3af1010 0 (by decide +kernel) 123
private theorem h297 : ¬Fits 123 0x74ffffffffffffffffffffffffffe00 0xdffb000000000000000000000000000 0xaaaa0000000000000000000000000aa 0x8100000000000000000000000000050 := by
  exact walk_sound 112 _ _ _ _ 0x1b70f1d384a447ab3665112502478a464cda3307cf9c4af478b12317993464e9c1a911894aec98d16952251279d911aa4fbb442860e 0 (by decide +kernel) 123
private theorem h298 : ¬Fits 123 0x74ffffffffffffffffffffffffffe00 0xdffb000000000000000000000000000 0xaa000000000000000000000000000aa 0x8181000000000000000000000000050 := by
  exact walk_sound 112 _ _ _ _ 0xe5b3c5e88b096078ca4423848d14792114a906893a9871e586080c1eed21848617971c3501e2474e921c95e94182969b349852778487227849bbc1e3448b 0 (by decide +kernel) 123
private theorem h299 : ¬Fits 123 0x74fffffffffffffffffffffffffff00 0xdffb000000000000000000000000000 0xaa000000000000000000000000000aa 0x8100000000000000000000000000050 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h296
  · intro e0 bit; exact h297
  · intro e0 e1 bit; exact h298
private theorem h300 : ¬Fits 123 0x74ffffffffffffffffffffffffffe00 0xdbfb600000000000000000000000000 0xaa000000000000000000000000000aa 0x8508000000000000000000000000052 := by
  exact walk_sound 112 _ _ _ _ 0x767110e207519448618931a247a41e6d2905494bb22a3849e42511bd284068b6470ba4209448b4c6d596243cd212a7de9c786c60a 0 (by decide +kernel) 123
private theorem h301 : ¬Fits 123 0x74ffffffffffffffffffffffffffe00 0xdb60000000000000000000000000000 0xaaaa0000000000000000000000000aa 0x8508000000000000000000000000052 := by
  exact walk_sound 112 _ _ _ _ 0x343e5cd973435b9e3481d921a2d3a34c2d13b28447b43a610a118391b8263cf1f1e89a172081a2048305897294a0a 0 (by decide +kernel) 123
private theorem h302 : ¬Fits 123 0x74ffffffffffffffffffffffffffe00 0xdb60000000000000000000000000000 0xaa000000000000000000000000000aa 0x858d080000000000000000000000052 := by
  exact walk_sound 112 _ _ _ _ 0x72a122378948a4423463540411211a3ca376e845906864b202435c232871b99243dc9f28c0c1748307b5445ce32324858a72d8e921ed4f943a7c98b18d0b962e70a0f1894ab8304058e685ca242499298685488e5290f3424451b6263858a748c99e42588b4405d2904c6471114e9295448890a44988bd2438589 0 (by decide +kernel) 123
private theorem h303 : ¬Fits 123 0x74fffffffffffffffffffffffffff00 0xdb60000000000000000000000000000 0xaa000000000000000000000000000aa 0x8508000000000000000000000000052 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h300
  · intro e0 bit; exact h301
  · intro e0 e1 bit; exact h302
private theorem h304 : ¬Fits 123 0x74fffffffffffffffffffffffffff20 0xdb60000000000000000000000000000 0xaa000000000000000000000000000aa 0x8100000000000000000000000000050 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h299
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h303
private theorem h305 : ¬Fits 123 0x75fffffffffffffffffffffffffff20 0xdb60000000000000000000000000000 0xaa00000000000000000000000000000 0x8100000000000000000000000000050 := by
  apply split (p:=116) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h304
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h306 : ¬Fits 123 0x75fffffffffffffffffffffffffffa0 0xdb60000000000000000000000000000 0xaa00000000000000000000000000000 0x8000000000000000000000000000050 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h290
  · intro e0 bit; exact h295
  · intro e0 e1 bit; exact h305
private theorem h307 : ¬Fits 123 0x77fffffffffffffffffffffffffffa0 0xdb60000000000000000000000000000 0xaa00000000000000000000000000000 0x8000000000000000000000000000010 := by
  apply split (p:=117) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h306
private theorem h308 : ¬Fits 123 0x7777fffffffffffffffffffffffeea0 0xd8dd8d8000000000000000000000000 0xaaa8000000000000000000000000000 0x8000000000000000000000000001110 := by
  exact walk_sound 113 _ _ _ _ 0x1ca02088e8f1a7908d3cd8c12168120b3cd8a0f34e0a3b20385321e656174279d981671d9838e8b0b1a151271679b161a891b54239223748428a0e55da62e90a27344c7a644851154245b951a2d09f40f55aa24ad31b7250b1e4c81c1526856a342b4785725c509 0 (by decide +kernel) 123
private theorem h309 : ¬Fits 123 0x7777fffffffffffffffffffffffeea0 0xd8d8000000000000000000000000000 0xaaaaaa8000000000000000000000000 0x8000000000000000000000000001110 := by
  exact walk_sound 113 _ _ _ _ 0x1bab3e60eb43454da33495e0f1a2c2874641d943eadd3b36e509844e91974684b0f169d3116eccfa6247d42576789144e983bb72a561652c15383050509 0 (by decide +kernel) 123
private theorem h310 : ¬Fits 123 0x7777ffffffffffffffffffffffffea0 0xd8d8000000000000000000000000000 0xaaa8000000000000000000000000000 0x8000000000000000000000000001110 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h308
  · intro e0 bit; exact h309
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h311 : ¬Fits 123 0x77f7ffffffffffffffffffffffffea0 0xd8d8000000000000000000000000000 0xaaa8000000000000000000000000000 0x8000000000000000000000000001010 := by
  apply split (p:=115) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h310
private theorem h312 : ¬Fits 123 0x77ffffffffffffffffffffffffffea0 0xd8d8000000000000000000000000000 0xaaa8000000000000000000000000000 0x8000000000000000000000000000010 := by
  apply split (p:=111) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h311
private theorem h313 : ¬Fits 123 0x77ffffffffffffffffffffffffffea0 0xd800000000000000000000000000000 0xaaaaa80000000000000000000000000 0x8000000000000000000000000000010 := by
  exact walk_sound 116 _ _ _ _ 0x14709899a42491a5282cb99288caa5142d01b72606896c68ca532707a93098e0e3cc53a6443c68c2248bb42c4929d746cd1526bc48b6e8d20f66ad312141cbbd724dda55425bbb22551ae1295d257088f3b6cf053138585b8747c7182c650a41a1458750ecb2726bc9b16e65a1a46a531f5ea050c12d87890aa15a5269daa466698b02444a10 0 (by decide +kernel) 123
private theorem h314 : ¬Fits 123 0x777fffffffffffffffffffffffffe80 0xd8000000000000000000000000001b0 0xaffd400000000000000000000000000 0x8080000000000000000000000000010 := by
  exact walk_sound 114 _ _ _ _ 0x14396078c904644e251a7ce921639418328530a2278f1238b4c101c258a2349518d127d21044ec98b145939c506489e7451d8f16386192a88ba8403c99c563cfba2e5061b7671d3a386d03b5051d9c2a90f8e2425d9f2c890951c7cd123aa0c13122c807 0 (by decide +kernel) 123
private theorem h315 : ¬Fits 123 0x777fffffffffffffffffffffffffe80 0xd8000000000000000000000000001b0 0xaaa8000000000000000000000000000 0x8484000000000000000000000000010 := by
  exact walk_sound 114 _ _ _ _ 0xe9015428dca2288d18a1c2dd202274e1a1ac8c9a34b4c92163171c2870c9724f4f98407c90b14850964230f1114950103ab499116384bd74b0d1c1c8121544e8a8b2090a98444909e262d1a31c89d96162453638692185a5080b468d0914eecb0b128cfa12485d951681d1674e1e0d1228607 0 (by decide +kernel) 123
private theorem h316 : ¬Fits 123 0x777fffffffffffffffffffffffffea0 0xd8000000000000000000000000001b0 0xaaa8000000000000000000000000000 0x8080000000000000000000000000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h314
  · intro e0 e1 bit; exact h315
private theorem h317 : ¬Fits 123 0x77ffffffffffffffffffffffffffea0 0xd800000000000000000000000000000 0xaaa8000000000000000000000000000 0x8080000000000000000000000000010 := by
  apply split (p:=115) (by decide)
  · intro bit; exact h316
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h318 : ¬Fits 123 0x77fffffffffffffffffffffffffffa0 0xd800000000000000000000000000000 0xaaa8000000000000000000000000000 0x8000000000000000000000000000010 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h312
  · intro e0 bit; exact h313
  · intro e0 e1 bit; exact h317
private theorem h319 : ¬Fits 123 0x74efffffffffffffffffffffffff700 0xd9bb36000000000000000000000006c 0xaf50000000000000000000000000000 0x82000000000000000000000000008b2 := by
  exact walk_sound 111 _ _ _ _ 0x1ba52881190488880a18d0c9a42e0a0c4af090a1ab92163694d0d463d21c2c4141030908a47a5852728c0b8a40f4a0f1821c9b2a8d08c1c8129036d4c8c149d21d76386136c59b0e2221da5327ce9a109120a3aa0c101894da02274e147868689 0 (by decide +kernel) 123
private theorem h320 : ¬Fits 123 0x74efffffffffffffffffffffffff700 0xd9b000000000000000000000000006c 0xaf55ea0000000000000000000000000 0x82000000000000000000000000008b2 := by
  exact walk_sound 111 _ _ _ _ 0xccc163e60b136a68c20705068c6e74a9938506261cf079112e4a9844410b9784c62240351332844417688dda93cacb1a489440d604ce9c64607091eb53954c912091ec0b1738c8c1410f12983a74c081e9dcbc223860a 0 (by decide +kernel) 123
private theorem h321 : ¬Fits 123 0x74effffffffffffffffffffffffff00 0xd9b000000000000000000000000006c 0xaf50000000000000000000000000000 0x82000000000000000000000000008b2 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h319
  · intro e0 bit; exact h320
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h322 : ¬Fits 123 0x75effffffffffffffffffffffffff00 0xd9b000000000000000000000000006c 0xaf50000000000000000000000000000 0x8200000000000000000000000000830 := by
  apply split (p:=116) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h321
private theorem h323 : ¬Fits 123 0x75fffffffffffffffffffffffffff00 0xd9b000000000000000000000000006c 0xaf50000000000000000000000000000 0x8200000000000000000000000000010 := by
  apply split (p:=112) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h322
private theorem h324 : ¬Fits 123 0x75fffffffffffffffffffffffffff00 0xd80000000000000000000000000006c 0xaf5ea00000000000000000000000000 0x8200000000000000000000000000010 := by
  exact walk_sound 114 _ _ _ _ 0x24748c8b33e5cfa420287994655121202939b506480b1aa4d194654e21168cc8f2028ea91a71d94125d914763c88e1044f262889022222872740b8a8b44f09091e6909e76f501738f58a0262dda23084f891645da526905a33c487881af5b9a2835e212c78f1216414183299493308c88f4e7090d12ed11436e0c11467c8a56a547095434e166a4c897684dd10242050c 0 (by decide +kernel) 123
private theorem h325 : ¬Fits 123 0x74ffffffffffffffffffffffffffd00 0xd86c0000000000000000000000000fc 0xaf50000000000000000000000000000 0x8304000000000000000000000000010 := by
  exact walk_sound 112 _ _ _ _ 0x1a8c4278cb63a48fa2183c69e424053430591913c7091b6c50610748472438306a06a4c88a748889f403c5224428eb5303c621443129d703c53a2e3440b 0 (by decide +kernel) 123
private theorem h326 : ¬Fits 123 0x74ffffffffffffffffffffffffffd00 0xd8000000000000000000000000000fc 0xaf57a80000000000000000000000000 0x8304000000000000000000000000010 := by
  exact walk_sound 112 _ _ _ _ 0x50e4da03245a9e2875e941e3869d4a512a5463c4244220fad2a4058a6c889233a487a736a8c90148930b52bcb0f44e891e462868c 0 (by decide +kernel) 123
private theorem h327 : ¬Fits 123 0x74ffffffffffffffffffffffffffd00 0xd8000000000000000000000000000fc 0xaf50000000000000000000000000000 0x8345820000000000000000000000010 := by
  exact walk_sound 112 _ _ _ _ 0x749cda14074b3844407a33c7490c165581d288520b24f4f1a4678a0c1ae9113366cb9f6e4c61014e909040945924c3cf2518908ab303058e648cd27489060b40805bb2a38508 0 (by decide +kernel) 123
private theorem h328 : ¬Fits 123 0x74fffffffffffffffffffffffffff00 0xd8000000000000000000000000000fc 0xaf50000000000000000000000000000 0x8304000000000000000000000000010 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h325
  · intro e0 bit; exact h326
  · intro e0 e1 bit; exact h327
private theorem h329 : ¬Fits 123 0x75fffffffffffffffffffffffffff00 0xd80000000000000000000000000006c 0xaf50000000000000000000000000000 0x8304000000000000000000000000010 := by
  apply split (p:=116) (by decide)
  · intro bit; exact h328
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h330 : ¬Fits 123 0x75fffffffffffffffffffffffffff80 0xd80000000000000000000000000006c 0xaf50000000000000000000000000000 0x8200000000000000000000000000010 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h323
  · intro e0 bit; exact h324
  · intro e0 e1 bit; exact h329
private theorem h331 : ¬Fits 123 0x75fffffffffffffffffffffffffff00 0xd9b000000000000000000000000006c 0xaa00000000000000000000000000000 0x8610000000000000000000000000010 := by
  exact walk_sound 114 _ _ _ _ 0xe5e9926a121b74e8d1520d0b96447c61214f5016468c50f1ad0d153e8860f365cd19665c90d72808a2462899f484d1bd24306885060b234430a2340412bc20306a82061191388881f664c68a429051c764090c102dea424a8c9b4821024242869d443119e243503a283c72b2664b251c94ca8303c6b53664eb82c4919b6e48829764840a4c5d1bb4444589 0 (by decide +kernel) 123
private theorem h332 : ¬Fits 123 0x75fffffffffffffffffffffffffff00 0xd80000000000000000000000000006c 0xab54000000000000000000000000000 0x8610000000000000000000000000010 := by
  exact walk_sound 114 _ _ _ _ 0xf5d3a404c5bc365cb9738386a8768ca1a3848d2c2c4478c54e91924a8459e6a584903a948214a404986451b10243053b36511a01a41d222481d922230f242880f11188508c3eb09141a2520e348c8a446384a72ee8a921a6cf1974e90173a2c508 0 (by decide +kernel) 123
private theorem h333 : ¬Fits 123 0x75ffffffffffffffffffffffffffd00 0xd86c00000000000000000000000006c 0xaa00000000000000000000000000000 0x871c200000000000000000000000010 := by
  exact walk_sound 113 _ _ _ _ 0x7498c1918e918f14e90923880a0f1aece12407898f3860b1d506889016b4d953a7c7133e78aa2344c70f487d18f3cf498c488873d2440508 0 (by decide +kernel) 123
private theorem h334 : ¬Fits 123 0x75ffffffffffffffffffffffffffd00 0xd80000000000000000000000000006c 0xaa55000000000000000000000000000 0x871c200000000000000000000000010 := by
  exact walk_sound 113 _ _ _ _ 0x1eba7a8488e66608221c74f14183d81a2c64b9c20790132ca4c941c2139b3060d14246cf0f40acb11208518e428490b488c73a223c40a 0 (by decide +kernel) 123
private theorem h335 : ¬Fits 123 0x75ffffffffffffffffffffffffffd00 0xd80000000000000000000000000006c 0xaa00000000000000000000000000000 0x875fae1000000000000000000000010 := by
  exact walk_sound 113 _ _ _ _ 0x7270e3b78e899722a8f1574949a53c3491876a11914284a214a3840f3684b203a5052040352b2264440b74a8896482882f3254d9f26507394e54e211a61713224840c 0 (by decide +kernel) 123
private theorem h336 : ¬Fits 123 0x75fffffffffffffffffffffffffff00 0xd80000000000000000000000000006c 0xaa00000000000000000000000000000 0x871c200000000000000000000000010 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h333
  · intro e0 bit; exact h334
  · intro e0 e1 bit; exact h335
private theorem h337 : ¬Fits 123 0x75fffffffffffffffffffffffffff80 0xd80000000000000000000000000006c 0xaa00000000000000000000000000000 0x8610000000000000000000000000010 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h331
  · intro e0 bit; exact h332
  · intro e0 e1 bit; exact h336
private theorem h338 : ¬Fits 123 0x75fffffffffffffffffffffffffffa0 0xd80000000000000000000000000006c 0xaa00000000000000000000000000000 0x8200000000000000000000000000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h330
  · intro e0 e1 bit; exact h337
private theorem h339 : ¬Fits 123 0x77fffffffffffffffffffffffffffa0 0xd800000000000000000000000000000 0xaa00000000000000000000000000000 0x8200000000000000000000000000010 := by
  apply split (p:=117) (by decide)
  · intro bit; exact h338
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h340 : ¬Fits 123 0x77fffffffffffffffffffffffffffe0 0xd800000000000000000000000000000 0xaa00000000000000000000000000000 0x8000000000000000000000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h307
  · intro e0 bit; exact h318
  · intro e0 e1 bit; exact h339
private theorem h341 : ¬Fits 123 0x7ffffffffffffffffffffffffffffe0 0xd800000000000000000000000000000 0xaa00000000000000000000000000000 0x8000000000000000000000000000000 := by
  apply split (p:=119) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h340
private theorem h342 : ¬Fits 123 0x77ffffffffffffffffffffffffffb80 0xdffffec000000000000000000000000 0xa000000000000000000000000000014 0x8800000000000000000000000000000 := by
  exact walk_sound 115 _ _ _ _ 0x118b6aad21876954a82ca52a830a5e96249d00b6ee4fa0303d79a567100c2c7cd1c2a7910e52995962440d9e50999a21694c2238d9014 0 (by decide +kernel) 123
private theorem h343 : ¬Fits 123 0x77ffffffffffffffffffffffffffb80 0xdffb000000000000000000000000000 0xa028000000000000000000000000014 0x8800000000000000000000000000000 := by
  exact walk_sound 115 _ _ _ _ 0x8198b1e9540b1ed5b9f4e98c234c1c5b772954163699aa028484133eed29c7264d203064d26705090e56e9eab3c613b06c70d1b50c51104ab0f35205072778f51a620bcf3c2861197446dc8e349cc373849592389d427445840c 0 (by decide +kernel) 123
private theorem h344 : ¬Fits 123 0x77ffffffffffffffffffffffffffb80 0xdffb000000000000000000000000000 0xa000000000000000000000000000014 0x8822000000000000000000000000000 := by
  exact walk_sound 115 _ _ _ _ 0x42709b16acc79b1a854a6349d40b76d56ac386d614384072b78f4fb434750223084d2a3a6149628406251ec4eac2cecd9c48493a9407dc982884da25e80b2b44c8b10367902924e0f2d4438608 0 (by decide +kernel) 123
private theorem h345 : ¬Fits 123 0x77fffffffffffffffffffffffffff80 0xdffb000000000000000000000000000 0xa000000000000000000000000000014 0x8800000000000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h342
  · intro e0 bit; exact h343
  · intro e0 e1 bit; exact h344
private theorem h346 : ¬Fits 123 0x757fffffffffffffffffffffffffc80 0xdeffef6000000000000000000000000 0xa280000000000000000000000000014 0x8800000000000000000000000000154 := by
  exact walk_sound 112 _ _ _ _ 0x5ae1d9d64611964c50f9d487cc1c42cc930305051d4cbd0164a81a18146cd22704880c3a59aaf3ac0d1f5058e143e7521b40710b062686235e81a962028d9d40d4f1f4688ea430dce0e 0 (by decide +kernel) 123
private theorem h347 : ¬Fits 123 0x757fffffffffffffffffffffffffc80 0xdedec00000000000000000000000000 0xa2d1400000000000000000000000014 0x8800000000000000000000000000154 := by
  exact walk_sound 112 _ _ _ _ 0x385e4cb903e8491b3a605116a74b1f4c4c52a2cf0a0e18c911846d1e122a8911636d0a3a1e44687 0 (by decide +kernel) 123
private theorem h348 : ¬Fits 123 0x757fffffffffffffffffffffffffc80 0xdedec00000000000000000000000000 0xa280000000000000000000000000014 0x8844000000000000000000000000154 := by
  exact walk_sound 112 _ _ _ _ 0x1c3b7090c116e7499e444c78d747caa3783c9215030f3d245050e748cb234690512386c9144c294392c4063c2e50828188db941c853bb4634587 0 (by decide +kernel) 123
private theorem h349 : ¬Fits 123 0x757fffffffffffffffffffffffffe80 0xdedec00000000000000000000000000 0xa280000000000000000000000000014 0x8800000000000000000000000000154 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h346
  · intro e0 bit; exact h347
  · intro e0 e1 bit; exact h348
private theorem h350 : ¬Fits 123 0x757fffffffffffffffffffffffffa80 0xdef7b00000000000000000000000000 0xa2a2800000000000000000000000014 0x8800000000000000000000000000154 := by
  exact walk_sound 112 _ _ _ _ 0x5d7bc3a7d09c18ed2ba7a9531a1c7cea43e70d124a6d12d485949a287091b5c68c3a36a4cb51230710 0 (by decide +kernel) 123
private theorem h351 : ¬Fits 123 0x757fffffffffffffffffffffffffa80 0xdec0000000000000000000000000000 0xa2aaa8a000000000000000000000014 0x8800000000000000000000000000154 := by
  exact walk_sound 112 _ _ _ _ 0xd4d973864b0d6e64b236c4870b3e70a1e78587222098d0d2490d3a1a3c589485c7233840b2b22e9cbd46e9ea34480c2d788de10767d3a624854217268a0c 0 (by decide +kernel) 123
private theorem h352 : ¬Fits 123 0x757fffffffffffffffffffffffffa80 0xdec0000000000000000000000000000 0xa2a2800000000000000000000000014 0x8822000000000000000000000000154 := by
  exact walk_sound 112 _ _ _ _ 0x1d373c487b6364520f20dd192448ce92282da9a28909351a6d2140e8509242d8b101878f1642d890f4aede140e71c1822ec79b6a59a8e0e34589 0 (by decide +kernel) 123
private theorem h353 : ¬Fits 123 0x757fffffffffffffffffffffffffe80 0xdec0000000000000000000000000000 0xa2a2800000000000000000000000014 0x8800000000000000000000000000154 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h350
  · intro e0 bit; exact h351
  · intro e0 e1 bit; exact h352
private theorem h354 : ¬Fits 123 0x757ffffffffffffffffffffffffff80 0xdec0000000000000000000000000000 0xa280000000000000000000000000014 0x8800000000000000000000000000154 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h349
  · intro e0 bit; exact h353
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h355 : ¬Fits 123 0x777ffffffffffffffffffffffffff80 0xdec0000000000000000000000000000 0xa280000000000000000000000000014 0x8800000000000000000000000000110 := by
  apply split (p:=117) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h354
private theorem h356 : ¬Fits 123 0x77fffffffffffffffffffffffffff80 0xdec0000000000000000000000000000 0xa280000000000000000000000000014 0x8800000000000000000000000000000 := by
  apply split (p:=115) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h355
private theorem h357 : ¬Fits 123 0x75ffffffffffffffffffffffffffd80 0xdeef600000000000000000000000000 0xa000000000000000000000000000054 0x8a20000000000000000000000000000 := by
  exact walk_sound 114 _ _ _ _ 0x4aa858d668cf9e1ced1a1448d70a248dba36c790b9407061f66890986478e235c75aa2146d0311c4861056f1e975868faa4048c1d488521a5639033284862342915aa44617ba6e9c71424ac7125c50b230ed14b37a68508 0 (by decide +kernel) 123
private theorem h358 : ¬Fits 123 0x75bfffffffffffffffffffffffffc80 0xdedec00000000000000000000000000 0xa050000000000000000000000000054 0x8a20000000000000000000000000228 := by
  exact walk_sound 112 _ _ _ _ 0xe90906c549924a2c8ba3a50f251c3d1195858a0b1ae9da32670d9126c0c0d1e907221e45518723890c14a499d36787914a99d901cd0c9a3ef478d2081b9424a523a3e28587 0 (by decide +kernel) 123
private theorem h359 : ¬Fits 123 0x75bfffffffffffffffffffffffffc80 0xdec0000000000000000000000000000 0xa0f0500000000000000000000000054 0x8a20000000000000000000000000228 := by
  exact walk_sound 112 _ _ _ _ 0x1ca020d8e9816e8f925290622725458f6880d1e724c7a5724d037202c88d6a84a204a3c5a24639198222c69f4240eb824351b7262c61b4034f20203123a282cf1e22e0f972269ca72ae0c9834e8a0e163c507 0 (by decide +kernel) 123
private theorem h360 : ¬Fits 123 0x75bfffffffffffffffffffffffffc80 0xdec0000000000000000000000000000 0xa050000000000000000000000000054 0x8aaa20000000000000000000000022a := by
  exact walk_sound 112 _ _ _ _ 0xd9d1d268cf9036dcf923e84a110edce90728481f3c3038d769882142303a4744468f4a4cda92c74e9a2edcd0f1a2db2028812911a88f1442d4a101ed4e94408078e2894eb52c4069e443109622352a36e4470b0e84e8f3aec78d2289bb71c4880a 0 (by decide +kernel) 123
private theorem h361 : ¬Fits 123 0x75bfffffffffffffffffffffffffd80 0xdec0000000000000000000000000000 0xa050000000000000000000000000054 0x8a20000000000000000000000000228 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h358
  · intro e0 bit; exact h359
  · intro e0 e1 bit; exact h360
private theorem h362 : ¬Fits 123 0x75ffffffffffffffffffffffffffd80 0xdec0000000000000000000000000000 0xa050000000000000000000000000054 0x8a20000000000000000000000000000 := by
  apply split (p:=114) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h361
private theorem h363 : ¬Fits 123 0x75ffffffffffffffffffffffffffd80 0xdec0000000000000000000000000000 0xa000000000000000000000000000054 0x8a65100000000000000000000000000 := by
  exact walk_sound 114 _ _ _ _ 0x7add19358a91196c69193288510e3e908881ac4d994ce8c9024e9a9b2e35a982c4929114e92933af0b1018d50124a70c14468c61f6a5070f10f50944a886923a84b9f606090e16a5cab32747af26692a2184069f708cc21706480b5270c104c59c1f2671a162428f2524b1b191491b93222c407 0 (by decide +kernel) 123
private theorem h364 : ¬Fits 123 0x75fffffffffffffffffffffffffff80 0xdec0000000000000000000000000000 0xa000000000000000000000000000054 0x8a20000000000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h357
  · intro e0 bit; exact h362
  · intro e0 e1 bit; exact h363
private theorem h365 : ¬Fits 123 0x77fffffffffffffffffffffffffff80 0xdec0000000000000000000000000000 0xa000000000000000000000000000014 0x8a20000000000000000000000000000 := by
  apply split (p:=117) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h364
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h366 : ¬Fits 123 0x77fffffffffffffffffffffffffffc0 0xdec0000000000000000000000000000 0xa000000000000000000000000000014 0x8800000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h345
  · intro e0 bit; exact h356
  · intro e0 e1 bit; exact h365
private theorem h367 : ¬Fits 123 0x76fffffffffffffffffffffffffff00 0xdbf6c00000000000000000000000000 0xa500000000000000000000000000014 0x8800000000000000000000000000088 := by
  exact walk_sound 114 _ _ _ _ 0xe11113e8890e4e4cd251ea9317784c70a16d51984634f121c78e904ae48131631ca328951a224310a6188dc962629198725082578505234ce908d1621cb62e488b7364cd1b30307231e710975094aa7345068b5668b0f4a55226265cd083868b0d165d18e52688935861d0e20305344a68f9f147d08d18211241a95a91203d8212a550a3143cca51e6d3992638dbc4065d1d7684909 0 (by decide +kernel) 123
private theorem h368 : ¬Fits 123 0x76fffffffffffffffffffffffffff00 0xd9b0000000000000000000000000000 0xa794000000000000000000000000014 0x8800000000000000000000000000088 := by
  exact walk_sound 114 _ _ _ _ 0x8cab33249d3b407ca185864aa62488f9048789091c295992c80e9022f0e9630c8b1118f0d1638d4b10508dc151e285b844493146454713387c8a522bca8a1c9528e4adca0f123071d4441d24684dd8c1a25613324181c22592aa784c71d425ceb72c252b82cd9e891a28588 0 (by decide +kernel) 123
private theorem h369 : ¬Fits 123 0x76dfffffffffffffffffffffffffe00 0xd9f9b00000000000000000000000000 0xa50000000000000000000000000053c 0x8a2000000000000000000000000008a := by
  exact walk_sound 112 _ _ _ _ 0x7a8c9a442308a61e690124af490c1a9889b3e7860e3468c1d784860d443519248e890f16257992c7d1111a6dd943eecb8c20e50974c453992038e1c3075e121689c101c24c393e65d9d727878a 0 (by decide +kernel) 123
private theorem h370 : ¬Fits 123 0x76dfffffffffffffffffffffffffe00 0xd9b0000000000000000000000000000 0xa50000000000000000000000000053c 0x8aaa20000000000000000000000008a := by
  exact walk_sound 112 _ _ _ _ 0xe142344e5292428490b72ed28f468c58c2249da4229113b2a349b84a4909e283861d4a59219525c78d1625c212ac4d984a2c7b83e60fbc2c4062b2e6128f4a6559620311996a446955859e0d202c48a 0 (by decide +kernel) 123
private theorem h371 : ¬Fits 123 0x76dffffffffffffffffffffffffff00 0xd9b0000000000000000000000000000 0xa50000000000000000000000000053c 0x8a2000000000000000000000000008a := by
  apply split (p:=8) (by decide)
  · intro bit; exact h369
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h370
private theorem h372 : ¬Fits 123 0x76fffffffffffffffffffffffffff00 0xd9b0000000000000000000000000000 0xa500000000000000000000000000014 0x8a2000000000000000000000000008a := by
  apply split (p:=113) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h371
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h373 : ¬Fits 123 0x76fffffffffffffffffffffffffff40 0xd9b0000000000000000000000000000 0xa500000000000000000000000000014 0x8800000000000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h367
  · intro e0 bit; exact h368
  · intro e0 e1 bit; exact h372
private theorem h374 : ¬Fits 123 0x77fffffffffffffffffffffffffff40 0xd9b0000000000000000000000000000 0xa500000000000000000000000000014 0x8800000000000000000000000000000 := by
  apply split (p:=116) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h373
private theorem h375 : ¬Fits 123 0x77ffffffffffffffffffffffffffe40 0xd8d8000000000000000000000000000 0xa54a000000000000000000000000014 0x8800000000000000000000000000000 := by
  exact walk_sound 115 _ _ _ _ 0x34a10b53041cba3aa88952eed3103e78a0f167dd222e8909242ec88a1a8941244ecb9116319a02a851a12038fa226a12a4161913b28286a0428500d3860b91427891d60485b442817221438609 0 (by decide +kernel) 123
private theorem h376 : ¬Fits 123 0x77ffffffffffffffffffffffffffe40 0xd800000000000000000000000000000 0xa5ef4a0000000000000000000000014 0x8800000000000000000000000000000 := by
  exact walk_sound 115 _ _ _ _ 0x31d29484d2222494d9018399a13271194167530e40ecb901419d9f2679b141ca522648290bb2c2c3217450eba24ed1b0781850c1a49d2a2c85cba224d43848e5ca94a85daf308128c22b8b8f2050fbb6af1ca626196a32e6130f14a0c19248c8a344492211c1858c7a84aa7765c926166d314508de122018689 0 (by decide +kernel) 123
private theorem h377 : ¬Fits 123 0x77ffffffffffffffffffffffffffe40 0xd800000000000000000000000000000 0xa54a000000000000000000000000014 0x8888000000000000000000000000000 := by
  exact walk_sound 115 _ _ _ _ 0xdddbb46485323e58e9c203c7323a550a0224d1a4169591420286ba3e40e1d224dda12a80e14202cd242a950121c7ce8f36eca12162830c748c7a84a81b101a45c9f28751101a91eba243851e423d3211e28f3a2e355a472795113a30589 0 (by decide +kernel) 123
private theorem h378 : ¬Fits 123 0x77fffffffffffffffffffffffffff40 0xd800000000000000000000000000000 0xa54a000000000000000000000000014 0x8800000000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h375
  · intro e0 bit; exact h376
  · intro e0 e1 bit; exact h377
private theorem h379 : ¬Fits 123 0x76fffffffffffffffffffffffffff00 0xd8000000000000000000000000000d8 0xa794000000000000000000000000014 0x8910000000000000000000000000000 := by
  exact walk_sound 114 _ _ _ _ 0x74ecf16688898d7490b2448246a64c4063a405cfa226311a02291d1018345aa3058f992844e192e556992438d20228d00d208911050ec90e1229d1a3648a1b3e58bb12c4879e46493212430e1e2491d1420344b7445121f1a30ea020715152238e3b30e9c3a404530e322c508 0 (by decide +kernel) 123
private theorem h380 : ¬Fits 123 0x76ffffffffffffffffffffffffffb00 0xd8360000000000000000000000000d8 0xa500000000000000000000000000014 0x8b34400000000000000000000000000 := by
  exact walk_sound 113 _ _ _ _ 0xe15992435c232231c1a3070e97222dc1b2c79e99268109246c0b901239c21289108e208101144f090e18d8f95468078e44f07924e61c8f1844488 0 (by decide +kernel) 123
private theorem h381 : ¬Fits 123 0x76ffffffffffffffffffffffffffb00 0xd8000000000000000000000000000d8 0xa529400000000000000000000000014 0x8b34400000000000000000000000000 := by
  exact walk_sound 113 _ _ _ _ 0x1dba36488b44258f2126308282c65294448c41a506490c169cb9940746924855396284111b2e89b151c8d00f1679d0e2030409 0 (by decide +kernel) 123
private theorem h382 : ¬Fits 123 0x76ffffffffffffffffffffffffffb00 0xd8000000000000000000000000000d8 0xa500000000000000000000000000014 0x8b36cd1000000000000000000000000 := by
  exact walk_sound 113 _ _ _ _ 0x3a7068e3c366903b465909f28451a02c8dd131a31aa128f4e97489048818ecf9628a12a41030e9924755162624590 0 (by decide +kernel) 123
private theorem h383 : ¬Fits 123 0x76fffffffffffffffffffffffffff00 0xd8000000000000000000000000000d8 0xa500000000000000000000000000014 0x8b34400000000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h380
  · intro e0 bit; exact h381
  · intro e0 e1 bit; exact h382
private theorem h384 : ¬Fits 123 0x76fffffffffffffffffffffffffff40 0xd8000000000000000000000000000d8 0xa500000000000000000000000000014 0x8910000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h379
  · intro e0 e1 bit; exact h383
private theorem h385 : ¬Fits 123 0x77fffffffffffffffffffffffffff40 0xd800000000000000000000000000000 0xa500000000000000000000000000014 0x8910000000000000000000000000000 := by
  apply split (p:=116) (by decide)
  · intro bit; exact h384
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h386 : ¬Fits 123 0x77fffffffffffffffffffffffffffc0 0xd800000000000000000000000000000 0xa500000000000000000000000000014 0x8800000000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h374
  · intro e0 bit; exact h378
  · intro e0 e1 bit; exact h385
private theorem h387 : ¬Fits 123 0x77bfffffffffffffffffffffffffc40 0xd9fdfcd800000000000000000000000 0xa000000000000000000000000000294 0x8c40000000000000000000000000000 := by
  exact walk_sound 113 _ _ _ _ 0x5454e1f422c8197a54fab2c486ab345928e447cf940c80f0d2adcb0e42f090616793104c849064adcb0b3adca8e3adc88b1829c3d387502034e8f0f 0 (by decide +kernel) 123
private theorem h388 : ¬Fits 123 0x77bfffffffffffffffffffffffffc40 0xd9fcd80000000000000000000000000 0xa0a0000000000000000000000000296 0x8c40000000000000000000000000000 := by
  exact walk_sound 113 _ _ _ _ 0x6e7ca22464479f3e30eba223c71f3e451bd22391a31c40f391c3c68b5034da5229cda92c4862922b0b8f36dcab918405a0443923a2430ea02095d8f1aa14b7465030a 0 (by decide +kernel) 123
private theorem h389 : ¬Fits 123 0x77bfffffffffffffffffffffffffc40 0xd9fcd80000000000000000000000000 0xa000000000000000000000000000294 0x8ccc400000000000000000000000000 := by
  exact walk_sound 113 _ _ _ _ 0x2e385109b224ce231c75915243dba2328cfbb2a40fa420990150c8513c223c50b 0 (by decide +kernel) 123
private theorem h390 : ¬Fits 123 0x77bfffffffffffffffffffffffffd40 0xd9fcd80000000000000000000000000 0xa000000000000000000000000000294 0x8c40000000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h387
  · intro e0 bit; exact h388
  · intro e0 e1 bit; exact h389
private theorem h391 : ¬Fits 123 0x77bfffffffffffffffffffffffffd40 0xd86c000000000000000000000000000 0xa000000000000000000000000000294 0x8d58800000000000000000000000000 := by
  exact walk_sound 114 _ _ _ _ 0xf5618323133a4a485bd46513201e446bd4854d1b2c9928d1ea891a4a4121030e8a0d162163a5050e292a817161e450a22075798227181a24545ba203860a 0 (by decide +kernel) 123
private theorem h392 : ¬Fits 123 0x77bfffffffffffffffffffffffffdc0 0xd86c000000000000000000000000000 0xa000000000000000000000000000294 0x8c40000000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h390
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h391
private theorem h393 : ¬Fits 123 0x77ffffffffffffffffffffffffffdc0 0xd86c000000000000000000000000000 0xa000000000000000000000000000014 0x8c40000000000000000000000000000 := by
  apply split (p:=114) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h392
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h394 : ¬Fits 123 0x77bfffffffffffffffffffffffffd80 0xd800000000000000000000000000360 0xa2d1400000000000000000000000014 0x8c40000000000000000000000000000 := by
  exact walk_sound 114 _ _ _ _ 0xe902118445a146312a4162883b404921a3031296505c90e1ae9195447c98e3c88d252898c1016317932c8c62376487223e8471e744480b141dda42c890982694fb0243438c407c91f3c486a2764880b408871c705c8a47658f226e60722481c7a3483931f1c1c6146cf1ca52435da51e8cf8c202dc1e26810902498e9342e8a921a38508 0 (by decide +kernel) 123
private theorem h395 : ¬Fits 123 0x77bfffffffffffffffffffffffffd80 0xd800000000000000000000000000360 0xa050000000000000000000000000014 0x8e71000000000000000000000000000 := by
  exact walk_sound 114 _ _ _ _ 0x1d2130951ba3c3d02318443b94c55293586879016e949544886913688a1f3e505a344d8b0d1e29da74640d1d2e5d9951c49e9f24890121884f8a50f490e1a9cd971690a1e4640eae2c44622462923524310b228edc0c1e38388 0 (by decide +kernel) 123
private theorem h396 : ¬Fits 123 0x77bfffffffffffffffffffffffffdc0 0xd800000000000000000000000000360 0xa050000000000000000000000000014 0x8c40000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h394
  · intro e0 e1 bit; exact h395
private theorem h397 : ¬Fits 123 0x77ffffffffffffffffffffffffffdc0 0xd800000000000000000000000000000 0xa050000000000000000000000000014 0x8c40000000000000000000000000000 := by
  apply split (p:=114) (by decide)
  · intro bit; exact h396
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h398 : ¬Fits 123 0x77ffffffffffffffffffffffffffdc0 0xd800000000000000000000000000000 0xa000000000000000000000000000014 0x8c46200000000000000000000000000 := by
  exact walk_sound 116 _ _ _ _ 0x28605cc9f4068e302c5cbae3461e9e3e419a638a4c9a36edc1a3641b9b327120c143d8223091410149109644c8b0a1835d2134911951edcd9432b4b921470d944660b0d486c9ba6eede8d14305bd44488a23e3483a3848f9c26447bb42452a02434ca82894d8d2a81d92164060e 0 (by decide +kernel) 123
private theorem h399 : ¬Fits 123 0x77fffffffffffffffffffffffffffc0 0xd800000000000000000000000000000 0xa000000000000000000000000000014 0x8c40000000000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h393
  · intro e0 bit; exact h397
  · intro e0 e1 bit; exact h398
private theorem h400 : ¬Fits 123 0x77fffffffffffffffffffffffffffe0 0xd800000000000000000000000000000 0xa000000000000000000000000000014 0x8800000000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h366
  · intro e0 bit; exact h386
  · intro e0 e1 bit; exact h399
private theorem h401 : ¬Fits 123 0x7ffffffffffffffffffffffffffffe0 0xd800000000000000000000000000000 0xa000000000000000000000000000000 0x8800000000000000000000000000000 := by
  apply split (p:=119) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h400
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h402 : ¬Fits 123 0x7fffffffffffffffffffffffffffff0 0xd800000000000000000000000000000 0xa000000000000000000000000000000 0x8000000000000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h286
  · intro e0 bit; exact h341
  · intro e0 e1 bit; exact h401
private theorem h403 : ¬Fits 123 0x7bfffffffffffffffffffffffffff10 0xc79e300000000000000000000000000 0xb400000000000000000000000000000 0x8000000000000000000000000000020 := by
  exact walk_sound 116 _ _ _ _ 0x373a4139f3a7c48c489cb1e12409a5428049b3e308267a4c88e5c84b23463c89b4ce8a123e7ca1d3c2923a224d41a4680c8910b8c922a78c0d4a609195a6c693288510f58e8792607423468404a674615372c347173c7caaa7454a1e5234f962820f3b2e294924ae900c12c10184cd8c104c808aa74409952e5ccb27468f1e4284a3b707070b 0 (by decide +kernel) 123
private theorem h404 : ¬Fits 123 0x7bfffffffffffffffffffffffffff10 0xc718000000000000000000000000000 0xb568000000000000000000000000000 0x8000000000000000000000000000020 := by
  exact walk_sound 116 _ _ _ _ 0x8508d4af070a32d4d3c1440ea120859151c75a9c48354bc448423c405ce1b2e38d212a416a0143458842bd28840d4a8f42b423938711166488b1e3e60b8b36dd495486ca944c3cd261c91c982a284bd7880c1f3c407174a60fa8305078808c4c984c4dca12869a151c351a3208c93a204c5ad2860c1c2c4cc2226dcb0d34992342a4d59b428d638302848c 0 (by decide +kernel) 123
private theorem h405 : ¬Fits 123 0x7affffffffffffffffffffffffffd00 0xcf7fbcc000000000000000000000000 0xb4000000000000000000000000000b4 0x8100000000000000000000000000020 := by
  exact walk_sound 113 _ _ _ _ 0x5878b203a308215230f36263c523423921e24313a01ef5d9222285a73864da8184121d185549a1c44ba12a85d94229108e36dc8121620e1e3e6cc0f38ec9967aecd0d 0 (by decide +kernel) 123
private theorem h406 : ¬Fits 123 0x7affffffffffffffffffffffffffd00 0xcf79800000000000000000000000000 0xb45a0000000000000000000000000b4 0x8100000000000000000000000000020 := by
  exact walk_sound 113 _ _ _ _ 0x728083c484c59f404519b24347a838612a71644ea4248dd93144042f40513a8209930d38acc901e8d31f1ea9d931494e3b463858c 0 (by decide +kernel) 123
private theorem h407 : ¬Fits 123 0x7affffffffffffffffffffffffffd00 0xcf79800000000000000000000000000 0xb4000000000000000000000000000b4 0x8140800000000000000000000000020 := by
  exact walk_sound 113 _ _ _ _ 0x1d1e2034ea42239d20329118d1c315ba4454ea61e716181c4441d6ea4c9b4689713243922628acc9330e8b35203868b 0 (by decide +kernel) 123
private theorem h408 : ¬Fits 123 0x7afffffffffffffffffffffffffff00 0xcf79800000000000000000000000000 0xb4000000000000000000000000000b4 0x8100000000000000000000000000020 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h405
  · intro e0 bit; exact h406
  · intro e0 e1 bit; exact h407
private theorem h409 : ¬Fits 123 0x7afffffffffffffffffffffffffff00 0xc718000000000000000000000000000 0xb4000000000000000000000000000b4 0x8910000000000000000000000000022 := by
  exact walk_sound 114 _ _ _ _ 0x4ca0fa4728ca0b7488aa3403878c526cb17346c99d3c691b8243868a74708a14a3091c4844eba284069f46311bd1c4921e1c91d11203450976a12113e74921402871042945a5364451e7a49d111c3c79d424caa638ec98a188528a40aca131a6de9742ecc37382c488 0 (by decide +kernel) 123
private theorem h410 : ¬Fits 123 0x7afffffffffffffffffffffffffff10 0xc718000000000000000000000000000 0xb4000000000000000000000000000b4 0x8100000000000000000000000000020 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h408
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h409
private theorem h411 : ¬Fits 123 0x7bfffffffffffffffffffffffffff10 0xc718000000000000000000000000000 0xb400000000000000000000000000000 0x8100000000000000000000000000020 := by
  apply split (p:=116) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h410
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h412 : ¬Fits 123 0x7bfffffffffffffffffffffffffff90 0xc718000000000000000000000000000 0xb400000000000000000000000000000 0x8000000000000000000000000000020 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h403
  · intro e0 bit; exact h404
  · intro e0 e1 bit; exact h411
private theorem h413 : ¬Fits 123 0x79ffffffffffffffffffffffffffe90 0xc6c6000000000000000000000000000 0xb6d0000000000000000000000000000 0x8000000000000000000000000000060 := by
  exact walk_sound 115 _ _ _ _ 0xfb628110343c8d29036850041e345146065822428c91b404c69f6e84a1d3e4c88b5258da676587a1745d11038ade1854f47941cd0e934a510a31a8130d0875d10183db1434912102471e9442d0b0c1a1db202e853121e6ce933cd4a8e188861e484d0ba2c4838a3ae53964c8488f3c808a6685898d488082444345226a5061c4c553043cd0c8c4cd0b3918343b856614342844696687942f403c589 0 (by decide +kernel) 123
private theorem h414 : ¬Fits 123 0x79ffffffffffffffffffffffffffe90 0xc600000000000000000000000000000 0xb6f6d00000000000000000000000000 0x8000000000000000000000000000060 := by
  exact walk_sound 115 _ _ _ _ 0x3b4c7ca8946a44923e80c1f746878e5a8cb2028e919d745888a3cac92b746098b0e8059e44290a214412a544253ba263879e46594b43285d27204118b3890a0a2e1c629409c4a4248c38a307961c2e2cba740e850b2ee0db4164062a30e0e1370794a33ac53962460d9d2c5c8b974c52923a8c80a709900e4278c145c653332881990143898d 0 (by decide +kernel) 123
private theorem h415 : ¬Fits 123 0x797fffffffffffffffffffffffffe10 0xc60000000000000000000000000018c 0xb7fda00000000000000000000000000 0x8080000000000000000000000000060 := by
  exact walk_sound 113 _ _ _ _ 0xe9012503ce22202d1221295e0d1e45ba23494cae28405a146412b978406844a65d16207cc8b70446891894d995448f3c2e3d4384c9503a48492a612312bb2c44a3b74ace1418f0e114a3078e3e9c922345c6905a88924268872436506a54e4959b1c859921e3058a 0 (by decide +kernel) 123
private theorem h416 : ¬Fits 123 0x797fffffffffffffffffffffffffe10 0xc60000000000000000000000000018c 0xb6d0000000000000000000000000000 0x8181000000000000000000000000060 := by
  exact walk_sound 113 _ _ _ _ 0x3852b0c223ee10953c94c0c16f5cbc4630ea2163d824388cc2e2e3068e088dba626c4f18429870c16c4f954e948263c4d038283860d78d91911ed0d971a9498c747d20e22dcf963e8c71016e4f97449080e3c8c9a2685068b18104b94a5109e1865c171c49d2030dcf12249460b4278925705c60e088c99d4445211487080d504531d24713996af058f1c25da42cd0d1340d0b3b183458a 0 (by decide +kernel) 123
private theorem h417 : ¬Fits 123 0x797fffffffffffffffffffffffffe90 0xc60000000000000000000000000018c 0xb6d0000000000000000000000000000 0x8080000000000000000000000000060 := by
  apply split (p:=7) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h415
  · intro e0 e1 bit; exact h416
private theorem h418 : ¬Fits 123 0x79ffffffffffffffffffffffffffe90 0xc600000000000000000000000000000 0xb6d0000000000000000000000000000 0x8080000000000000000000000000060 := by
  apply split (p:=115) (by decide)
  · intro bit; exact h417
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h419 : ¬Fits 123 0x79fffffffffffffffffffffffffff90 0xc600000000000000000000000000000 0xb6d0000000000000000000000000000 0x8000000000000000000000000000060 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h413
  · intro e0 bit; exact h414
  · intro e0 e1 bit; exact h418
private theorem h420 : ¬Fits 123 0x7bfffffffffffffffffffffffffff90 0xc600000000000000000000000000000 0xb6d0000000000000000000000000000 0x8000000000000000000000000000020 := by
  apply split (p:=117) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h419
private theorem h421 : ¬Fits 123 0x79fffffffffffffffffffffffffff00 0xcffcc00000000000000000000000000 0xb40000000000000000000000000005a 0x8200000000000000000000000000020 := by
  exact walk_sound 114 _ _ _ _ 0x3976887106a649251a4569e308130d208938f3eeca0d1229d272c8ccb02a287a04c411bb2e3c4a34e392bd1c40bae34f470f1031e385c6cb0c6a88722224129134849a36ef488f1a98a1b3e60b13429c61d586090f4698b227a3c6207a5193c1a4040a30714174af4a967094b2646310a21a205174c7179a1095e971838e3a4691e19747c90b 0 (by decide +kernel) 123
private theorem h422 : ¬Fits 123 0x79fffffffffffffffffffffffffff00 0xce60000000000000000000000000000 0xb56800000000000000000000000005a 0x8200000000000000000000000000020 := by
  exact walk_sound 114 _ _ _ _ 0x2d3c511902e98c342c385a24640aa82cdc7111a98a223a4dd1e4458c374a5932420a4c941e31da94c4cda12694e931630c9d287989b1e98e0e4aa8b1016344aa424ce9b2450ea42a89b971834b9a2a75c952274e973af0a8f1a21aa52265c96209069d4445191526880b4a70c257a4858848a48206a607a42ec498e327cfa3283048a 0 (by decide +kernel) 123
private theorem h423 : ¬Fits 123 0x79ffffffffffffffffffffffffffe00 0xceee600000000000000000000000000 0xb40000000000000000000000000005a 0x8304000000000000000000000000020 := by
  exact walk_sound 113 _ _ _ _ 0x3a4041d2620396173459719263ceb942552185c5c70c4884725765878914d10163ef4a0e4a61d131289d151c311272479d981e8543b463450b 0 (by decide +kernel) 123
private theorem h424 : ¬Fits 123 0x79ffffffffffffffffffffffffffe00 0xce60000000000000000000000000000 0xb4b400000000000000000000000005a 0x8304000000000000000000000000020 := by
  exact walk_sound 113 _ _ _ _ 0x6a84b3832691bc262c614307111a222d339223070e389488a7074ba23e3c71f4038fb430405a538d0c903ed11a41a31d254e50509 0 (by decide +kernel) 123
private theorem h425 : ¬Fits 123 0x79ffffffffffffffffffffffffffe00 0xce60000000000000000000000000000 0xb40000000000000000000000000005a 0x8387040000000000000000000000020 := by
  exact walk_sound 113 _ _ _ _ 0x74652226a889b4345c4b93a4cfa020245a83c58a26223dc22247109522d0a1a34789114a79b1628304bb4051e9e342d1a01c8ce9416306b56e7c90e6e6c99b365070f7088a252e8cd13222daa32e9462336587b93e44cb42e4113a28f488c1625819289108922c8c17483911d644480916e91184a4539b20252211295613242c60a 0 (by decide +kernel) 123
private theorem h426 : ¬Fits 123 0x79fffffffffffffffffffffffffff00 0xce60000000000000000000000000000 0xb40000000000000000000000000005a 0x8304000000000000000000000000020 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h423
  · intro e0 bit; exact h424
  · intro e0 e1 bit; exact h425
private theorem h427 : ¬Fits 123 0x79fffffffffffffffffffffffffff80 0xce60000000000000000000000000000 0xb40000000000000000000000000005a 0x8200000000000000000000000000020 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h421
  · intro e0 bit; exact h422
  · intro e0 e1 bit; exact h426
private theorem h428 : ¬Fits 123 0x79ffffffffffffffffffffffffffb80 0xc631800000000000000000000000000 0xb40000000000000000000000000005a 0x8a20000000000000000000000000022 := by
  exact walk_sound 114 _ _ _ _ 0x1ebb667ca8d7464a9e6e5488e7684a207a5471d3a60fb02e4048c6a90ab0325d20e1668f1c3ae8b8e18dcf9434ccb9040d4b3d1c3c4885664a1e424099932710bd284073a4258fbc28410915c545a1743c80d128cfa5207de951eac99b447848c448869a74347104c953ba4450407 0 (by decide +kernel) 123
private theorem h429 : ¬Fits 123 0x79ffffffffffffffffffffffffffb80 0xc600000000000000000000000000000 0xb42d00000000000000000000000005a 0x8a20000000000000000000000000022 := by
  exact walk_sound 114 _ _ _ _ 0x387070a8f74809234e2080c7278a1f76589244a5113a2a3040e744d2124284592586089040808207a58426744c70c0ee0e98468c811728cba442cc88d161dd22209528b188520c36a0b911a20c9b204dc1824b1c2744dd191489878d2ed8f94748088b4c913a41894629343439070888a040345a63ae0c121e20709 0 (by decide +kernel) 123
private theorem h430 : ¬Fits 123 0x79ffffffffffffffffffffffffffb80 0xc600000000000000000000000000000 0xb40000000000000000000000000005a 0x8a22880000000000000000000000022 := by
  exact walk_sound 114 _ _ _ _ 0x3a7480c383a68e09728d40c227cf8848a040944e0b8b1ee919f1241c1c3085e93123c6bb424d22412499a52a889ae2c309083484aa03a484214a20b2d30443a546492bc221d1b7262048d7a78a234e906103c7caa146e491116e918b407c58c44946a17a4840748885bd243c48e 0 (by decide +kernel) 123
private theorem h431 : ¬Fits 123 0x79fffffffffffffffffffffffffff80 0xc600000000000000000000000000000 0xb40000000000000000000000000005a 0x8a20000000000000000000000000022 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h428
  · intro e0 bit; exact h429
  · intro e0 e1 bit; exact h430
private theorem h432 : ¬Fits 123 0x79fffffffffffffffffffffffffff90 0xc600000000000000000000000000000 0xb40000000000000000000000000005a 0x8200000000000000000000000000020 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h427
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h431
private theorem h433 : ¬Fits 123 0x7bfffffffffffffffffffffffffff90 0xc600000000000000000000000000000 0xb400000000000000000000000000000 0x8200000000000000000000000000020 := by
  apply split (p:=117) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h432
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h434 : ¬Fits 123 0x7bfffffffffffffffffffffffffffd0 0xc600000000000000000000000000000 0xb400000000000000000000000000000 0x8000000000000000000000000000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h412
  · intro e0 bit; exact h420
  · intro e0 e1 bit; exact h433
private theorem h435 : ¬Fits 123 0x7ffffffffffffffffffffffffffffd0 0xc600000000000000000000000000000 0xb400000000000000000000000000000 0x8000000000000000000000000000000 := by
  apply split (p:=118) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h434
private theorem h436 : ¬Fits 123 0x7e7fffffffffffffffffffffffffc50 0xc1e1e0c000000000000000000000000 0xb5a0000000000000000000000000000 0x8000000000000000000000000000180 := by
  exact walk_sound 114 _ _ _ _ 0x30506513d26490b6367ceba243c8bb3058c201889d981a75d1a36d8d3a18387a230acc9b4ca599456f1195726488a 0 (by decide +kernel) 123
private theorem h437 : ¬Fits 123 0x7e7fffffffffffffffffffffffffc50 0xc1c1800000000000000000000000000 0xb5fad00000000000000000000000000 0x8000000000000000000000000000180 := by
  exact walk_sound 114 _ _ _ _ 0x2281d8a782dc19248050f4668d8b4cb9e9f2c607ac46713372a4c6256281099507c6a16268fb42630890 0 (by decide +kernel) 123
private theorem h438 : ¬Fits 123 0x7e7fffffffffffffffffffffffffc50 0xc1c1800000000000000000000000000 0xb5a0000000000000000000000000000 0x8040000000000000000000000000180 := by
  exact walk_sound 114 _ _ _ _ 0x1d363c545b528655242231ca4247d20e169ccb62c4860d6c948b7365d2a516306b83e6131f1834f222885b17182c7046e8cba04a3861f4a38fb52a305a04640fb72c2ceb528d878c1a29ebb42987126e74ba4705070b6074b9a705891548ddd141631595367d1101881c151e7de913ed4b0e3a85aa416345384058fbb2c450281c99d12282dcaa2a89e931c8d30c3c8080d30a9aa22c28206 0 (by decide +kernel) 123
private theorem h439 : ¬Fits 123 0x7e7fffffffffffffffffffffffffe50 0xc1c1800000000000000000000000000 0xb5a0000000000000000000000000000 0x8000000000000000000000000000180 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h436
  · intro e0 bit; exact h437
  · intro e0 e1 bit; exact h438
private theorem h440 : ¬Fits 123 0x7e7fffffffffffffffffffffffffe50 0xc180000000000000000000000000000 0xb5b5a00000000000000000000000000 0x8000000000000000000000000000180 := by
  exact walk_sound 115 _ _ _ _ 0x373844e252439b1b2a7510f2411c9c28a0f941e2d2933a55214485549d1a99c9316486273a6919c2830ca438e4d102681c9f64e4c1b3ad90194c8460e30a131b183503a261879112d0f1946a879e4c5db18262d0a0325cfb1764c68c547459d6a589b93e98f25726d8153a90f2f5cd8a9c28dde91706c8963e9078e7a70e9f7a74a8b467099b5074d390874d9a50f1d39262c90a 0 (by decide +kernel) 123
private theorem h441 : ¬Fits 123 0x7e7ffffffffffffffffffffffffff50 0xc180000000000000000000000000000 0xb5a0000000000000000000000000000 0x8000000000000000000000000000180 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h439
  · intro e0 bit; exact h440
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h442 : ¬Fits 123 0x7f7ffffffffffffffffffffffffff50 0xc180000000000000000000000000000 0xb5a0000000000000000000000000000 0x8000000000000000000000000000100 := by
  apply split (p:=116) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h441
private theorem h443 : ¬Fits 123 0x7ffffffffffffffffffffffffffff50 0xc180000000000000000000000000000 0xb5a0000000000000000000000000000 0x8000000000000000000000000000000 := by
  apply split (p:=115) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h442
private theorem h444 : ¬Fits 123 0x7ffffffffffffffffffffffffffbf50 0xc003000000000000000000000000000 0xb5eb400000000000000000000000000 0x8000000000000000000000000000000 := by
  exact walk_sound 117 _ _ _ _ 0xe1b1a8d4211628fbc16e88902e91d9226717a344b8c192aac9101421c292a80f0a1031e1d2c8d284182c31c424d0842c844392e294aa729193a6c9d09a4c64c31425d098628cc184e78a0a12e179114182095c2cdaf62f172f3e796ae3ebd0245cf0e2d7a4480f 0 (by decide +kernel) 123
private theorem h445 : ¬Fits 123 0x7ffffffffffffffffffffffffffbf50 0xc000000000000000000000000000000 0xb5ebd7ad00000000000000000000000 0x8000000000000000000000000000000 := by
  exact walk_sound 117 _ _ _ _ 0x79142916aa587c58f546478d54d831a2a2521d2a9553d3e78d9520c9612305cb1628e56896680f9e3aa5d9116189af1e60b954044c2374a1729685919f4878e9c 0 (by decide +kernel) 123
private theorem h446 : ¬Fits 123 0x7ffffffffffffffffffffffffffbf50 0xc000000000000000000000000000000 0xb5eb400000000000000000000000000 0x8002000000000000000000000000000 := by
  exact walk_sound 117 _ _ _ _ 0x266cd92161269217148d19948c4c9816ecdad4098ca9626cd04189d1243cc4f9d4871d1d1e7dd99749909340719963ec519340a0e1a4a986096e849a24a18a224a2048a084480d 0 (by decide +kernel) 123
private theorem h447 : ¬Fits 123 0x7ffffffffffffffffffffffffffff50 0xc000000000000000000000000000000 0xb5eb400000000000000000000000000 0x8000000000000000000000000000000 := by
  apply split (p:=14) (by decide)
  · intro bit; exact h444
  · intro e0 bit; exact h445
  · intro e0 e1 bit; exact h446
private theorem h448 : ¬Fits 123 0x7effffffffffffffffffffffffffd10 0xc0600000000000000000000000000c0 0xb7f6800000000000000000000000000 0x8100000000000000000000000000000 := by
  exact walk_sound 115 _ _ _ _ 0x3a4458f9e2288d941035a10368c8a738e090d1610ea720a479f2021721785058c408ccb73a80b1c5468c1f3e4881a3450eb4262c88e64f0fa11c510251e90f8e2030c9a208110f229d324705070d5870c272099498585c7914a8c81a7a606226851e8b1c3420a 0 (by decide +kernel) 123
private theorem h449 : ¬Fits 123 0x7effffffffffffffffffffffffffd10 0xc0000000000000000000000000000c0 0xb7fffb4000000000000000000000000 0x8100000000000000000000000000000 := by
  exact walk_sound 115 _ _ _ _ 0x64a0b1e525c8195465d9822992253c59bb16e690193eb9d9e4c4dd9d2e79090547c688082d29f7a7cb974a785bc2634612 0 (by decide +kernel) 123
private theorem h450 : ¬Fits 123 0x7effffffffffffffffffffffffffd10 0xc0000000000000000000000000000c0 0xb7f6800000000000000000000000000 0x8140800000000000000000000000000 := by
  exact walk_sound 115 _ _ _ _ 0x851385e74ab0385068c3e7ca902e70d9c7a506a558e8b8e1e80c37465d2184e78a8e3c5d31f2c6561a4cb5db762a488c1640788 0 (by decide +kernel) 123
private theorem h451 : ¬Fits 123 0x7efffffffffffffffffffffffffff10 0xc0000000000000000000000000000c0 0xb7f6800000000000000000000000000 0x8100000000000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h448
  · intro e0 bit; exact h449
  · intro e0 e1 bit; exact h450
private theorem h452 : ¬Fits 123 0x7effffffffffffffffffffffffffb10 0xc0300000000000000000000000000c0 0xb5a0000000000000000000000000000 0x8304000000000000000000000000000 := by
  exact walk_sound 115 _ _ _ _ 0x1ca930e908e32d8b911080f913a808902ca4fb330444094884923444442176484a266a118d18f1e0f727c9906e8082140407a1705c688449903a1ccdd8d102460b6ed89171edce14483c6bb40451332c54735345cd1b263509f2479c11202511f1e78e901281b1026305bb682dd8e6c8488f6a7ca214a388362c70e372e3862d2e64fb62c3d1b82a384a14c48f9e243939d6c608094495b9d1a2c404 0 (by decide +kernel) 123
private theorem h453 : ¬Fits 123 0x7effffffffffffffffffffffffffb10 0xc0000000000000000000000000000c0 0xb5ad680000000000000000000000000 0x8304000000000000000000000000000 := by
  exact walk_sound 115 _ _ _ _ 0x91d201a7549620a91a54640f9e76605912864f973cc8c924e5c99e5654727546cc1d4495a24442468c 0 (by decide +kernel) 123
private theorem h454 : ¬Fits 123 0x7effffffffffffffffffffffffffb10 0xc0000000000000000000000000000c0 0xb5a0000000000000000000000000000 0x8324c10000000000000000000000000 := by
  exact walk_sound 115 _ _ _ _ 0x100b76f4d986688aa0422071730e9313427cc0e76d8c9a1c7ce1720e1191443529b224840f4ee8e962a4509e284111d2a9cebb2c40789 0 (by decide +kernel) 123
private theorem h455 : ¬Fits 123 0x7efffffffffffffffffffffffffff10 0xc0000000000000000000000000000c0 0xb5a0000000000000000000000000000 0x8304000000000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h452
  · intro e0 bit; exact h453
  · intro e0 e1 bit; exact h454
private theorem h456 : ¬Fits 123 0x7efffffffffffffffffffffffffff50 0xc0000000000000000000000000000c0 0xb5a0000000000000000000000000000 0x8100000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h451
  · intro e0 e1 bit; exact h455
private theorem h457 : ¬Fits 123 0x7ffffffffffffffffffffffffffff50 0xc000000000000000000000000000000 0xb5a0000000000000000000000000000 0x8100000000000000000000000000000 := by
  apply split (p:=116) (by decide)
  · intro bit; exact h456
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h458 : ¬Fits 123 0x7ffffffffffffffffffffffffffffd0 0xc000000000000000000000000000000 0xb5a0000000000000000000000000000 0x8000000000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h443
  · intro e0 bit; exact h447
  · intro e0 e1 bit; exact h457
private theorem h459 : ¬Fits 123 0x78ffffffffffffffffffffffffffd00 0xc3e7c30000000000000000000000030 0xbf40000000000000000000000000000 0x84000000000000000000000000000c6 := by
  exact walk_sound 112 _ _ _ _ 0xe74909b9345cf3c1c405b83460bb82c447251ef088b18e4d143e9470b367c81c6c5870c4679b131c71b186c2c78d10b10174474a123684c223c5840c6264b934c6cc244248fad224c40b40807a1287888b487860f7a407204851033363142418954962620e9d2861e21726868a 0 (by decide +kernel) 123
private theorem h460 : ¬Fits 123 0x78ffffffffffffffffffffffffffd00 0xc386000000000000000000000000030 0xbf5fa00000000000000000000000000 0x84000000000000000000000000000c6 := by
  exact walk_sound 112 _ _ _ _ 0x307d82944c0f9646905901ae50114880590406c91b565c98a1cb4f9642846117470b18626488b78849a43e3459878553b92048508 0 (by decide +kernel) 123
private theorem h461 : ¬Fits 123 0x78ffffffffffffffffffffffffffd00 0xc386000000000000000000000000030 0xbf40000000000000000000000000000 0x84420000000000000000000000000c6 := by
  exact walk_sound 112 _ _ _ _ 0x1c3640585b9748c80c76908a5403080d5258ba52094cb62a485224430d362c4c58e 0 (by decide +kernel) 123
private theorem h462 : ¬Fits 123 0x78fffffffffffffffffffffffffff00 0xc386000000000000000000000000030 0xbf40000000000000000000000000000 0x84000000000000000000000000000c6 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h459
  · intro e0 bit; exact h460
  · intro e0 e1 bit; exact h461
private theorem h463 : ¬Fits 123 0x78ffffffffffffffffffffffffffd00 0xc361800000000000000000000000030 0xbf7e800000000000000000000000000 0x84000000000000000000000000000c6 := by
  exact walk_sound 112 _ _ _ _ 0xe971e2a2948a349c88f5c64a264649192486c88c20a8d16509c908505139a24354a728bcc0d26a8d381a4060b 0 (by decide +kernel) 123
private theorem h464 : ¬Fits 123 0x78ffffffffffffffffffffffffffd00 0xc300000000000000000000000000030 0xbf7fbf4000000000000000000000000 0x84000000000000000000000000000c6 := by
  exact walk_sound 112 _ _ _ _ 0xdcd982c9c8a428dca911888f88505890c42dc98e1a6ce9c74f4d9a3ce9e294e45d202274e8e1829b9d24b1008188dd3c223458f 0 (by decide +kernel) 123
private theorem h465 : ¬Fits 123 0x78ffffffffffffffffffffffffffd00 0xc300000000000000000000000000030 0xbf7e800000000000000000000000000 0x84420000000000000000000000000c6 := by
  exact walk_sound 112 _ _ _ _ 0xf72b8e1b208dba42671113142dba02880f8f42f0888149520840e8a8f1630eba4654b93346199416312241681b951e291a71679b9518a1baa463840d 0 (by decide +kernel) 123
private theorem h466 : ¬Fits 123 0x78fffffffffffffffffffffffffff00 0xc300000000000000000000000000030 0xbf7e800000000000000000000000000 0x84000000000000000000000000000c6 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h463
  · intro e0 bit; exact h464
  · intro e0 e1 bit; exact h465
private theorem h467 : ¬Fits 123 0x78fffffffffffffffffffffffffff80 0xc300000000000000000000000000030 0xbf40000000000000000000000000000 0x84000000000000000000000000000c6 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h462
  · intro e0 bit; exact h466
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h468 : ¬Fits 123 0x7afffffffffffffffffffffffffff80 0xc300000000000000000000000000030 0xbf40000000000000000000000000000 0x8400000000000000000000000000084 := by
  apply split (p:=117) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h467
private theorem h469 : ¬Fits 123 0x7bfffffffffffffffffffffffffff80 0xc300000000000000000000000000030 0xbf40000000000000000000000000000 0x8400000000000000000000000000000 := by
  apply split (p:=116) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h468
private theorem h470 : ¬Fits 123 0x7bffffffffffffffffffffffffffb80 0xc030000000000000000000000000030 0xbffd000000000000000000000000000 0x8400000000000000000000000000000 := by
  exact walk_sound 115 _ _ _ _ 0xe9017767099566608896e8081d384c72634ccc91181ceab2085e0f1c954230ee1e111820eb83ce1d204058d344a4d21f7a507124a38da72285e9820206bd4a40e152e88e881a457192e992091c8108830a4c8f1a1d0a32278f10107d208249ce0f0e5929f2eec922784de87103460b 0 (by decide +kernel) 123
private theorem h471 : ¬Fits 123 0x7bffffffffffffffffffffffffffb80 0xc000000000000000000000000000030 0xbfffff4000000000000000000000000 0x8400000000000000000000000000000 := by
  exact walk_sound 115 _ _ _ _ 0x4e9cb2b4c48bab3ee4c134aa1a2426e5c9d3881aae485521f482c7a53e310ac2c54814 0 (by decide +kernel) 123
private theorem h472 : ¬Fits 123 0x7bffffffffffffffffffffffffffb80 0xc000000000000000000000000000030 0xbffd000000000000000000000000000 0x8421000000000000000000000000000 := by
  exact walk_sound 115 _ _ _ _ 0x8dda520707b33e7071f749cd1d4050e372a4038c4aed1143c80a8c38a489f605c90d10a1018387461142a48af5e5c90d3a6492c58609aa3accaa25a50fa342995a40e3c709 0 (by decide +kernel) 123
private theorem h473 : ¬Fits 123 0x7bfffffffffffffffffffffffffff80 0xc000000000000000000000000000030 0xbffd000000000000000000000000000 0x8400000000000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h470
  · intro e0 bit; exact h471
  · intro e0 e1 bit; exact h472
private theorem h474 : ¬Fits 123 0x79bfffffffffffffffffffffffffd00 0xc1e0c00000000000000000000000070 0xbf40000000000000000000000000000 0x8610000000000000000000000000218 := by
  exact walk_sound 112 _ _ _ _ 0x70e4f121ce0c173c8478c14d8a184648f1f1c6db171e286b02241b133294623428088e4861d951485c1022345b834786916a68b9e404870c7078b21443851e423cfbd1e286213c491bd243c6b53c50f1f26352241c61d161a3142344351bd1839c9d2c61a951c9de181461d95447c737323c588 0 (by decide +kernel) 123
private theorem h475 : ¬Fits 123 0x79bfffffffffffffffffffffffffd00 0xc060000000000000000000000000070 0xbf7e800000000000000000000000000 0x8610000000000000000000000000218 := by
  exact walk_sound 112 _ _ _ _ 0xd5099428871d764c6884a8caa0685468f468c7a7403069f4c891bb3e450202030b0b 0 (by decide +kernel) 123
private theorem h476 : ¬Fits 123 0x79bfffffffffffffffffffffffffd00 0xc060000000000000000000000000070 0xbf40000000000000000000000000000 0x871c20000000000000000000000021c := by
  exact walk_sound 112 _ _ _ _ 0xd932840d0d983454c0c4290b0a708492244386106a7ca1e386c9ba445913c2044534444911f24350232475e1722385b64261318565880f4e8d2a31c8da1222319a82a6069540847926c48b91463d19c565478e18e8f8f388078d48f498e3a9471e6e44616644db101e28588 0 (by decide +kernel) 123
private theorem h477 : ¬Fits 123 0x79bfffffffffffffffffffffffffd80 0xc060000000000000000000000000070 0xbf40000000000000000000000000000 0x8610000000000000000000000000218 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h474
  · intro e0 bit; exact h475
  · intro e0 e1 bit; exact h476
private theorem h478 : ¬Fits 123 0x79ffffffffffffffffffffffffffd80 0xc060000000000000000000000000070 0xbf40000000000000000000000000000 0x8610000000000000000000000000000 := by
  apply split (p:=114) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h477
private theorem h479 : ¬Fits 123 0x79ffffffffffffffffffffffffffd80 0xc000000000000000000000000000070 0xbf5fa00000000000000000000000000 0x8610000000000000000000000000000 := by
  exact walk_sound 114 _ _ _ _ 0x14ba46806116c94920744880d5e609a4208cebb2a507364a48ea02639296765479f6c814ae76d5a172434e94307058a 0 (by decide +kernel) 123
private theorem h480 : ¬Fits 123 0x79ffffffffffffffffffffffffffd80 0xc000000000000000000000000000070 0xbf40000000000000000000000000000 0x8653080000000000000000000000000 := by
  exact walk_sound 114 _ _ _ _ 0x2c4e68f223cf501a6edca961c911241c488b33c54e1d3040ea22691b952031d363854537484c5ba3e4d2a07a4090b1cd91124890710428451a6c6080f0e3592022907a04c288231c712914a4949a222863a4a44fb62e48f2726797932828688 0 (by decide +kernel) 123
private theorem h481 : ¬Fits 123 0x79fffffffffffffffffffffffffff80 0xc000000000000000000000000000070 0xbf40000000000000000000000000000 0x8610000000000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h478
  · intro e0 bit; exact h479
  · intro e0 e1 bit; exact h480
private theorem h482 : ¬Fits 123 0x7bfffffffffffffffffffffffffff80 0xc000000000000000000000000000030 0xbf40000000000000000000000000000 0x8610000000000000000000000000000 := by
  apply split (p:=117) (by decide)
  · intro bit; exact h481
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h483 : ¬Fits 123 0x7bfffffffffffffffffffffffffffc0 0xc000000000000000000000000000030 0xbf40000000000000000000000000000 0x8400000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h469
  · intro e0 bit; exact h473
  · intro e0 e1 bit; exact h482
private theorem h484 : ¬Fits 123 0x7bbfffffffffffffffffffffffffd80 0xc361800000000000000000000000030 0xb4000000000000000000000000002d0 0x8c40000000000000000000000000000 := by
  exact walk_sound 114 _ _ _ _ 0x1dbd3c48827206d2121ce8e183674c0e3c8071f745488a18c0e18447c70c3270a1d565c90d4a9061e6a5069c6c4dc101c285ad324d3143e7ca1b745480b3a7caa242304236e5078a6e849bc3e611a3222862342809a66cf088c169871a504d4a1229cc13146dd9640e071218214244a2d0bc2639d1a3085c15167d0922edcaad742058a4c610ba4444687 0 (by decide +kernel) 123
private theorem h485 : ¬Fits 123 0x7bbfffffffffffffffffffffffffd80 0xc060000000000000000000000000030 0xb4000000000000000000000000002d0 0x8e71000000000000000000000000000 := by
  exact walk_sound 114 _ _ _ _ 0xe5d1b3c78f1534e919f1ab4a944a2c730284d10d44495181a2c7887a8508d22c8e1232c4c131c9ca1846391213434d1b2c9530c444dc911a205877488a12489128d2284f91447c60744f4a901ca09194c3101d20352a11885d141a3d1221c9533d203121c24e1e8f1a1c40a 0 (by decide +kernel) 123
private theorem h486 : ¬Fits 123 0x7bbfffffffffffffffffffffffffdc0 0xc060000000000000000000000000030 0xb4000000000000000000000000002d0 0x8c40000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h484
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h485
private theorem h487 : ¬Fits 123 0x7bffffffffffffffffffffffffffdc0 0xc060000000000000000000000000030 0xb400000000000000000000000000000 0x8c40000000000000000000000000000 := by
  apply split (p:=114) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h486
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h488 : ¬Fits 123 0x7bffffffffffffffffffffffffffdc0 0xc000000000000000000000000000030 0xb45a000000000000000000000000000 0x8c40000000000000000000000000000 := by
  exact walk_sound 116 _ _ _ _ 0x4058c8c74d91121cb8b1a4c78a911ab0f972aa49224a44fad2c4870a5478b23268cdab2e4c7a428f4a9128a8e25744480c16c539542886133290fbb163d31f78546105c64b945a74c245cbcd1e42d1e20521c81c2c44da01c48615469908b74e8e1330c9217406cb187a5c5921ce51144c787934c40d202a78f0f36dcb8e1619b9e327d0921e88d8f7af0b0b0e28688 0 (by decide +kernel) 123
private theorem h489 : ¬Fits 123 0x7bffffffffffffffffffffffffffdc0 0xc000000000000000000000000000030 0xb400000000000000000000000000000 0x8c46200000000000000000000000000 := by
  exact walk_sound 116 _ _ _ _ 0x503d93a52f4eb02c64d9e3ce0f9c3e84fa73c64c9b2c6d22f1844a9a14e9012389cd0e3c7c9ae305080f6c6881d443892c6e5473c244463a7498a0a3894b0e7484a363c412a00c3c38b56d8f96548cdae3444a8c7294a261c6d2904c94d37263030a5850ba22091138263c5b13c490a3242901d2a45314605c62944ec80f161c40d 0 (by decide +kernel) 123
private theorem h490 : ¬Fits 123 0x7bfffffffffffffffffffffffffffc0 0xc000000000000000000000000000030 0xb400000000000000000000000000000 0x8c40000000000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h487
  · intro e0 bit; exact h488
  · intro e0 e1 bit; exact h489
private theorem h491 : ¬Fits 123 0x7bfffffffffffffffffffffffffffd0 0xc000000000000000000000000000030 0xb400000000000000000000000000000 0x8400000000000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h483
  · intro e0 e1 bit; exact h490
private theorem h492 : ¬Fits 123 0x7ffffffffffffffffffffffffffffd0 0xc000000000000000000000000000000 0xb400000000000000000000000000000 0x8400000000000000000000000000000 := by
  apply split (p:=118) (by decide)
  · intro bit; exact h491
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h493 : ¬Fits 123 0x7fffffffffffffffffffffffffffff0 0xc000000000000000000000000000000 0xb400000000000000000000000000000 0x8000000000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h435
  · intro e0 bit; exact h458
  · intro e0 e1 bit; exact h492
private theorem h494 : ¬Fits 123 0x7fffffffffffffffffffffffffffd80 0xcf7fbcc000000000000000000000000 0xa000000000000000000000000000000 0x9000000000000000000000000000000 := by
  exact walk_sound 116 _ _ _ _ 0x1e6688aa4443891b5478f0f1891e931c44c3a48450292c1cea82ca1e9c1828ea1164969c184523d243c69e7684d3a3aed010 0 (by decide +kernel) 123
private theorem h495 : ¬Fits 123 0x7fffffffffffffffffffffffffffd80 0xcf79800000000000000000000000000 0xa050000000000000000000000000000 0x9000000000000000000000000000000 := by
  exact walk_sound 116 _ _ _ _ 0x2870e0e1220acb9a446cc901a9cb194a512377a5468c2ce119440a069f7a4c510448c61f7a546a1744c80e0ec1115428860f4c7d30f486c8900eac99b4e394ba264451d3c2901a1a38f276ce890c3e648247a449a270591a94250588 0 (by decide +kernel) 123
private theorem h496 : ¬Fits 123 0x7fffffffffffffffffffffffffffd80 0xcf79800000000000000000000000000 0xa000000000000000000000000000000 0x9048000000000000000000000000000 := by
  exact walk_sound 116 _ _ _ _ 0x1e28266c72c2261092208c79a405519f765870d3ce52953a78b0f3e90921764c88e107cbba48511221c5951c203cfa41e85092225540d7a5058840808224a3859f7a586a338d8fbd4030507 0 (by decide +kernel) 123
private theorem h497 : ¬Fits 123 0x7ffffffffffffffffffffffffffff80 0xcf79800000000000000000000000000 0xa000000000000000000000000000000 0x9000000000000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h494
  · intro e0 bit; exact h495
  · intro e0 e1 bit; exact h496
private theorem h498 : ¬Fits 123 0x7dfffffffffffffffffffffffffff00 0xcffcc00000000000000000000000000 0xa280000000000000000000000000000 0x9000000000000000000000000000048 := by
  exact walk_sound 115 _ _ _ _ 0x162222bce9c1cbcf964a70b111264bba3e612a726a8c12182969736751141ca5397526090a525de931e5d715743880b1ae9196427c79240909247648609468920f28949a6323c49e3045d101c2d4123288b26207d28b4a8480a129100e4ce8a094ee890a187cf3a3678b9f32a58b97668688 0 (by decide +kernel) 123
private theorem h499 : ¬Fits 123 0x7dfffffffffffffffffffffffffff00 0xce60000000000000000000000000000 0xa3c5000000000000000000000000000 0x9000000000000000000000000000048 := by
  exact walk_sound 115 _ _ _ _ 0x1ca24631220204d22346405a16c5088e3e947174284708405108818f06903274aaa527d1ba4c3d235364092a4250e9b3045795305d61b28315163271a18287900e46b0a931820538464cda12e8d00814417182c7191a247d20e2eb4c0f142cfa72e85d141c989a83248c2a3239e0d1e28609 0 (by decide +kernel) 123
private theorem h500 : ¬Fits 123 0x7ddfffffffffffffffffffffffffe00 0xceee600000000000000000000000000 0xa280000000000000000000000000514 0x9120000000000000000000000000048 := by
  exact walk_sound 113 _ _ _ _ 0xe51923e8860f4a8928f4a6989318248262669192464d617242542738f07094ce890f182dc252a8cb3a22385a446905a3705070d4854ca328a52936a6080d42948206c585a44ae088d128d31d704c82540f498e766060a 0 (by decide +kernel) 123
private theorem h501 : ¬Fits 123 0x7ddfffffffffffffffffffffffffe00 0xce60000000000000000000000000000 0xa280000000000000000000000000514 0x91b1200000000000000000000000048 := by
  exact walk_sound 113 _ _ _ _ 0x6e654206e949a3462468e3c806163a5c6946884810469920e24dd09548c9e102625ba224b8c1a3870b8e1ae521648ec990122dca3288100e227521546dcb0e1aacd954645094545898b4e516961c75e12203448a 0 (by decide +kernel) 123
private theorem h502 : ¬Fits 123 0x7ddffffffffffffffffffffffffff00 0xce60000000000000000000000000000 0xa280000000000000000000000000514 0x9120000000000000000000000000048 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h500
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h501
private theorem h503 : ¬Fits 123 0x7dfffffffffffffffffffffffffff00 0xce60000000000000000000000000000 0xa280000000000000000000000000000 0x9120000000000000000000000000048 := by
  apply split (p:=113) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h502
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h504 : ¬Fits 123 0x7dfffffffffffffffffffffffffff80 0xce60000000000000000000000000000 0xa280000000000000000000000000000 0x9000000000000000000000000000048 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h498
  · intro e0 bit; exact h499
  · intro e0 e1 bit; exact h503
private theorem h505 : ¬Fits 123 0x7ffffffffffffffffffffffffffff80 0xce60000000000000000000000000000 0xa280000000000000000000000000000 0x9000000000000000000000000000000 := by
  apply split (p:=117) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h504
private theorem h506 : ¬Fits 123 0x7dbffffffffffffffffffffffffff00 0xcffcc00000000000000000000000000 0xa0000000000000000000000000002d0 0x9240000000000000000000000000000 := by
  exact walk_sound 114 _ _ _ _ 0xf769c79f22e121c1cc0e993270b8e3e9caa370447081679ca7306921534d0a0e1690ab1283923b244068a5084b934a492241880c971c45c3a4a58e292275b141a3d50f407d20d16948a8303c4272c845923ed868f1829430426db9f7480809 0 (by decide +kernel) 123
private theorem h507 : ¬Fits 123 0x7dbffffffffffffffffffffffffff00 0xce60000000000000000000000000000 0xa0000000000000000000000000002d0 0x9364800000000000000000000000000 := by
  exact walk_sound 114 _ _ _ _ 0x76d0f9d3874e1936b0f143290c115c5cc155c64a0c14ec623266ce9734ecb8a209889b4690b1b32511282c4c60b12f5192448c7103a74b2052ec98c1e8451a40592104e6498c526ca945061d8d2038588 0 (by decide +kernel) 123
private theorem h508 : ¬Fits 123 0x7dbffffffffffffffffffffffffff80 0xce60000000000000000000000000000 0xa0000000000000000000000000002d0 0x9240000000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h506
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h507
private theorem h509 : ¬Fits 123 0x7fbffffffffffffffffffffffffff80 0xce60000000000000000000000000000 0xa000000000000000000000000000280 0x9240000000000000000000000000000 := by
  apply split (p:=117) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h508
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h510 : ¬Fits 123 0x7ffffffffffffffffffffffffffff80 0xce60000000000000000000000000000 0xa000000000000000000000000000000 0x9240000000000000000000000000000 := by
  apply split (p:=114) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h509
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h511 : ¬Fits 123 0x7ffffffffffffffffffffffffffffc0 0xce60000000000000000000000000000 0xa000000000000000000000000000000 0x9000000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h497
  · intro e0 bit; exact h505
  · intro e0 e1 bit; exact h510
private theorem h512 : ¬Fits 123 0x7affffffffffffffffffffffffffe40 0xcddd980000000000000000000000000 0xa500000000000000000000000000000 0x90000000000000000000000000000b4 := by
  exact walk_sound 114 _ _ _ _ 0x1c1e288920a22692174a415191e304b342612a018253b728445bc4454f1c1e79c971c44da72690d94187dc912890db9202c7090c79925289921f36547103898b1f744c4a67a50611408c4a044307aa62e0a0e488528f3668b9234e9126748498d 0 (by decide +kernel) 123
private theorem h513 : ¬Fits 123 0x7affffffffffffffffffffffffffe40 0xcd98000000000000000000000000000 0xa5a5000000000000000000000000000 0x90000000000000000000000000000b4 := by
  exact walk_sound 114 _ _ _ _ 0x6ef5b242439e241e8501e22519133a9890d48ec90e0c2cd1f26ed41c7698a382e69021242868b40f12123690c0e7270ca3666080b12ed2955e64d1732705894a7caa2745848e4294920724c7267445bbd1a3c50c 0 (by decide +kernel) 123
private theorem h514 : ¬Fits 123 0x7affffffffffffffffffffffffffe40 0xcd98000000000000000000000000000 0xa500000000000000000000000000000 0x90900000000000000000000000000b4 := by
  exact walk_sound 114 _ _ _ _ 0x1c273a91ba22419d1a28908a50c405bb445921f1a78e90164c506728899d3e5d2903e3c30e422909046e87921a31c192a7cf8c247901942f4b0c1ce5118483929b2035398604c6a0724478c14650183c6c89e3a4850d469c6a07444a0c3688b203e65c3c342c309 0 (by decide +kernel) 123
private theorem h515 : ¬Fits 123 0x7afffffffffffffffffffffffffff40 0xcd98000000000000000000000000000 0xa500000000000000000000000000000 0x90000000000000000000000000000b4 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h512
  · intro e0 bit; exact h513
  · intro e0 e1 bit; exact h514
private theorem h516 : ¬Fits 123 0x7bfffffffffffffffffffffffffff40 0xcd98000000000000000000000000000 0xa500000000000000000000000000000 0x9000000000000000000000000000024 := by
  apply split (p:=116) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h515
private theorem h517 : ¬Fits 123 0x7bffffffffffffffffffffffffffd40 0xcc66000000000000000000000000000 0xa54a000000000000000000000000000 0x9000000000000000000000000000024 := by
  exact walk_sound 115 _ _ _ _ 0x1eae3e44325226128f1a48cbc4040e1c2881e960c307284454f9b1e4532428b0c9218ccf9940d8a90469c81f5c58886102969e2c9931124b4d9a22a4d96108900d4c9470850f4a1114e52963ce8b924c888a460506983c915221c3030b 0 (by decide +kernel) 123
private theorem h518 : ¬Fits 123 0x7bffffffffffffffffffffffffffd40 0xcc00000000000000000000000000000 0xa55aa50000000000000000000000000 0x9000000000000000000000000000024 := by
  exact walk_sound 115 _ _ _ _ 0x7a78a1f443119e181879c40449a510810900c89c941835d202888f0f188910838e4b0f0c9c8ab36410b926e430e1a2881a4a615b32450d21767109f3668a1a32689982ceda9c223d02024415192c909124e517171e286ab3654f221c44c9d345149a26356153690d971c99d141e1840b 0 (by decide +kernel) 123
private theorem h519 : ¬Fits 123 0x7bffffffffffffffffffffffffffd40 0xcc00000000000000000000000000000 0xa54a000000000000000000000000000 0x9048000000000000000000000000024 := by
  exact walk_sound 115 _ _ _ _ 0x385a6cb8c5464b154a3c72368949a232d890f2020ca42684e921c6141a50589101ae4f964084811387cb242eec80d146d295448850d48f09a2684c68f0c58f14426488e54a10a82e4452b76e0e213e3040b 0 (by decide +kernel) 123
private theorem h520 : ¬Fits 123 0x7bfffffffffffffffffffffffffff40 0xcc00000000000000000000000000000 0xa54a000000000000000000000000000 0x9000000000000000000000000000024 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h517
  · intro e0 bit; exact h518
  · intro e0 e1 bit; exact h519
private theorem h521 : ¬Fits 123 0x7afffffffffffffffffffffffffff00 0xcc000000000000000000000000000cc 0xa794000000000000000000000000000 0x9120000000000000000000000000024 := by
  exact walk_sound 114 _ _ _ _ 0x3c76e519516f0f17447888e1ae5098448868e6080e226c4098918e501446906913e98925705470b6c80b23483c5a7724c80c10a0c164278694469c59e725c68e6a78b1d3c587a1383483c2438423409472578487a772a12227684b264a206a33e34835364859412e53145098e1b2c2482546911923a7489b6a5c70918992271895e951e84e0e3c787b3322c68a 0 (by decide +kernel) 123
private theorem h522 : ¬Fits 123 0x7affffffffffffffffffffffffffd00 0xcc660000000000000000000000000cc 0xa500000000000000000000000000000 0x9364800000000000000000000000024 := by
  exact walk_sound 113 _ _ _ _ 0x3c7078a0d7068a9c3a4880e4850d2a484caa442a4b131e31518328508c248da3c2c450222478c151c8cc282c31dbd1c4040b 0 (by decide +kernel) 123
private theorem h523 : ¬Fits 123 0x7affffffffffffffffffffffffffd00 0xcc000000000000000000000000000cc 0xa552800000000000000000000000000 0x9364800000000000000000000000024 := by
  exact walk_sound 113 _ _ _ _ 0x3a4040d222635b222e8d08d183d69b2e64e96247cc9440a8b931a2959f2e8d20a2480f1236c0b9018dcf173ecca114a6c739203c588 0 (by decide +kernel) 123
private theorem h524 : ¬Fits 123 0x7affffffffffffffffffffffffffd00 0xcc000000000000000000000000000cc 0xa500000000000000000000000000000 0x936db24000000000000000000000024 := by
  exact walk_sound 113 _ _ _ _ 0x394e54da17298aa43e389193c3d19b1a50b39423d0a514455952c987a33c5050c7a90a1e385861c3848e2730507087080836485869c4250f1e2a307394061021243512114695991c4440b 0 (by decide +kernel) 123
private theorem h525 : ¬Fits 123 0x7afffffffffffffffffffffffffff00 0xcc000000000000000000000000000cc 0xa500000000000000000000000000000 0x9364800000000000000000000000024 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h522
  · intro e0 bit; exact h523
  · intro e0 e1 bit; exact h524
private theorem h526 : ¬Fits 123 0x7afffffffffffffffffffffffffff40 0xcc000000000000000000000000000cc 0xa500000000000000000000000000000 0x9120000000000000000000000000024 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h521
  · intro e0 e1 bit; exact h525
private theorem h527 : ¬Fits 123 0x7bfffffffffffffffffffffffffff40 0xcc00000000000000000000000000000 0xa500000000000000000000000000000 0x9120000000000000000000000000024 := by
  apply split (p:=116) (by decide)
  · intro bit; exact h526
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h528 : ¬Fits 123 0x7bfffffffffffffffffffffffffffc0 0xcc00000000000000000000000000000 0xa500000000000000000000000000000 0x9000000000000000000000000000024 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h516
  · intro e0 bit; exact h520
  · intro e0 e1 bit; exact h527
private theorem h529 : ¬Fits 123 0x7ffffffffffffffffffffffffffffc0 0xcc00000000000000000000000000000 0xa500000000000000000000000000000 0x9000000000000000000000000000000 := by
  apply split (p:=118) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h528
private theorem h530 : ¬Fits 123 0x7b7fffffffffffffffffffffffffe80 0xcfff300000000000000000000000000 0xa000000000000000000000000000168 0x9480000000000000000000000000000 := by
  exact walk_sound 114 _ _ _ _ 0x2f3e4d3234a24825448c8a21c90d91123d6983688e962290f937af091016e1013488908e20a089d2a985a4725078d6e70b234034a20404913724388076e8cca72ab4b0e1e90db72834bb824f071016e4a9830f09112695abd202d3a8707c60712c171a48e091534846a44c40e2464e88935260f207884a0a 0 (by decide +kernel) 123
private theorem h531 : ¬Fits 123 0x7b7fffffffffffffffffffffffffe80 0xcccc000000000000000000000000000 0xa000000000000000000000000000168 0x96d2000000000000000000000000000 := by
  exact walk_sound 114 _ _ _ _ 0xf571e2c3149c2a8cf8e222d59a2e54c1e1e7cf9a1635ea028751941e75c1c46f098e2029ea228651172cb8d0e229471b445cb19346d59520345207488b244a28e2e2a307a04828d283040f2d2ef1e8b1838487 0 (by decide +kernel) 123
private theorem h532 : ¬Fits 123 0x7b7fffffffffffffffffffffffffec0 0xcccc000000000000000000000000000 0xa000000000000000000000000000168 0x9480000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h530
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h531
private theorem h533 : ¬Fits 123 0x7bffffffffffffffffffffffffffec0 0xcccc000000000000000000000000000 0xa000000000000000000000000000028 0x9480000000000000000000000000000 := by
  apply split (p:=115) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h532
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h534 : ¬Fits 123 0x7b7fffffffffffffffffffffffffa40 0xcc33000000000000000000000000198 0xa1e1400000000000000000000000028 0x9480000000000000000000000000000 := by
  exact walk_sound 113 _ _ _ _ 0xd9e2220395962e95189223dd25267ce1338d8b091ab0a174648e1d1a4d598202430b4a64c222884f0f2cb0b921691e9542885b9222470c 0 (by decide +kernel) 123
private theorem h535 : ¬Fits 123 0x7b7fffffffffffffffffffffffffa40 0xcc00000000000000000000000000198 0xa1e9785000000000000000000000028 0x9480000000000000000000000000000 := by
  exact walk_sound 113 _ _ _ _ 0xca52c7d01018950913cf4b101c9ca2734494b93485ca52ae4e914a24593768c81b402d0251c248bc4058da428350241a71c181c2460f 0 (by decide +kernel) 123
private theorem h536 : ¬Fits 123 0x7b7fffffffffffffffffffffffffa40 0xcc00000000000000000000000000198 0xa1e1400000000000000000000000028 0x94a5200000000000000000000000000 := by
  exact walk_sound 113 _ _ _ _ 0x3b6464a107884920423458e5a64c1534708224a19031284058c7684a254a8c68e7888a232ef088e0c8508c48748062ec4a391c44589 0 (by decide +kernel) 123
private theorem h537 : ¬Fits 123 0x7b7fffffffffffffffffffffffffe40 0xcc00000000000000000000000000198 0xa1e1400000000000000000000000028 0x9480000000000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h534
  · intro e0 bit; exact h535
  · intro e0 e1 bit; exact h536
private theorem h538 : ¬Fits 123 0x7b7fffffffffffffffffffffffffe40 0xcc00000000000000000000000000198 0xa0a0000000000000000000000000028 0x95a9000000000000000000000000000 := by
  exact walk_sound 114 _ _ _ _ 0xecf1c2ce4e1d36e859d20e90921eccd943ed4b921a19e1d463491e42491b6303073c404942526b8d8d187501244eca9016184bb40390201c4d61130a518e483d49820250172c6d51922186b93a610b72c3d1a22079c9422390a52091e171a90e392834c2a2aec78e121858a 0 (by decide +kernel) 123
private theorem h539 : ¬Fits 123 0x7b7fffffffffffffffffffffffffec0 0xcc00000000000000000000000000198 0xa0a0000000000000000000000000028 0x9480000000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h537
  · intro e0 e1 bit; exact h538
private theorem h540 : ¬Fits 123 0x7bffffffffffffffffffffffffffec0 0xcc00000000000000000000000000000 0xa0a0000000000000000000000000028 0x9480000000000000000000000000000 := by
  apply split (p:=115) (by decide)
  · intro bit; exact h539
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h541 : ¬Fits 123 0x7bffffffffffffffffffffffffff6c0 0xcc19800000000000000000000000000 0xa000000000000000000000000000028 0x9494800000000000000000000000000 := by
  exact walk_sound 115 _ _ _ _ 0x1e9e20d10961ad0e9740789901cc9317449478d3e748205e5c78c14bd2934e491a624898171e31316566489a5c5943b1a40709 0 (by decide +kernel) 123
private theorem h542 : ¬Fits 123 0x7bffffffffffffffffffffffffff6c0 0xcc00000000000000000000000000000 0xa014000000000000000000000000028 0x9494800000000000000000000000000 := by
  exact walk_sound 115 _ _ _ _ 0xe5d222c29c97328d2071c35c9e309528f26f0f164880f101e1c63b4c5901f184d2a1421c61f725871112ed0936060ba70e411a01c5949b26456153090f8d20986bc24392a01e7d7961c9439e1c41d0f1424606 0 (by decide +kernel) 123
private theorem h543 : ¬Fits 123 0x7bffffffffffffffffffffffffff6c0 0xcc00000000000000000000000000000 0xa000000000000000000000000000028 0x9496929000000000000000000000000 := by
  exact walk_sound 115 _ _ _ _ 0x1dbc366cc18365ccbb525d39476892213498b891c450ba44a8aa9626ca16 0 (by decide +kernel) 123
private theorem h544 : ¬Fits 123 0x7bffffffffffffffffffffffffffec0 0xcc00000000000000000000000000000 0xa000000000000000000000000000028 0x9494800000000000000000000000000 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h541
  · intro e0 bit; exact h542
  · intro e0 e1 bit; exact h543
private theorem h545 : ¬Fits 123 0x7bfffffffffffffffffffffffffffc0 0xcc00000000000000000000000000000 0xa000000000000000000000000000028 0x9480000000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h533
  · intro e0 bit; exact h540
  · intro e0 e1 bit; exact h544
private theorem h546 : ¬Fits 123 0x7ffffffffffffffffffffffffffffc0 0xcc00000000000000000000000000000 0xa000000000000000000000000000000 0x9480000000000000000000000000000 := by
  apply split (p:=118) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h545
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h547 : ¬Fits 123 0x7ffffffffffffffffffffffffffffe0 0xcc00000000000000000000000000000 0xa000000000000000000000000000000 0x9000000000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h511
  · intro e0 bit; exact h529
  · intro e0 e1 bit; exact h546
private theorem h548 : ¬Fits 123 0x7dffffffffffffffffffffffffffe20 0xc3c7860000000000000000000000000 0xaa00000000000000000000000000000 0x9000000000000000000000000000048 := by
  exact walk_sound 115 _ _ _ _ 0x8382a8c9a14244f9f221459e4c40e3a2844f201e79d171c14626226d2124e4d2854c6878b14a523c2471d156e3058e12b909342a08125c60ba4204d31758588091638ea72a948a630485a3464d0bd1c4060a44985a24c2c2aa28c4c0f12a4f3c1c2cdb6223c51f4249116703c89b78694a67a8080d 0 (by decide +kernel) 123
private theorem h549 : ¬Fits 123 0x7dffffffffffffffffffffffffffe20 0xc386000000000000000000000000000 0xaaaa000000000000000000000000000 0x9000000000000000000000000000048 := by
  exact walk_sound 115 _ _ _ _ 0x3d3060b8d5854ca5243933a465511a266171b183852e3c58f9f14392154c64a0f3e7cba37a4c8091631db23a648313660b2e34447a62469194448071f2ef09101498b19464d23d2440d173c85e931a7d8955029d0c1c2c485 0 (by decide +kernel) 123
private theorem h550 : ¬Fits 123 0x7dffffffffffffffffffffffffffe20 0xc386000000000000000000000000000 0xaa00000000000000000000000000000 0x9090000000000000000000000000048 := by
  exact walk_sound 115 _ _ _ _ 0x1e393e44727305d5111ae4e164a8880f6670b9b745088918d91953470a9f3c4868c428caa84e593191e304af3a68a234a246a33834d3a2844785148da1d48dcb183a849091ae91924a809911ca8f16489c71f1c7c98f488081e3e402a0683c90d5e58c21384c7237454525289cb8f3e81d101c3111d2cb53a0745083d2e1448b 0 (by decide +kernel) 123
private theorem h551 : ¬Fits 123 0x7dfffffffffffffffffffffffffff20 0xc386000000000000000000000000000 0xaa00000000000000000000000000000 0x9000000000000000000000000000048 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h548
  · intro e0 bit; exact h549
  · intro e0 e1 bit; exact h550
private theorem h552 : ¬Fits 123 0x7cffffffffffffffffffffffffffe20 0xc3c3000000000000000000000000000 0xab54000000000000000000000000000 0x90000000000000000000000000000d8 := by
  exact walk_sound 114 _ _ _ _ 0xe1313323869e504c79a3e5d195625068f16e11974480a10428471c7a4c88a18d0f9442f13143858c9e3a6050d4a8d1a226990392a286374054fb726391232c90dad2e386224ae491036817a31434589 0 (by decide +kernel) 123
private theorem h553 : ¬Fits 123 0x7cffffffffffffffffffffffffffe20 0xc300000000000000000000000000000 0xabff540000000000000000000000000 0x90000000000000000000000000000d8 := by
  exact walk_sound 114 _ _ _ _ 0xc8e923e749105658e1c38405a236e890f0aa8a29344848c626ca144c3d0a4286db951e25221743c61442dc8901a28a303495b153068fbb4e819a62675998285982124e929522ed2164a4149c1a245ae245d1893a74e0a4c953b9244060e 0 (by decide +kernel) 123
private theorem h554 : ¬Fits 123 0x7cffffffffffffffffffffffffffe20 0xc300000000000000000000000000000 0xab54000000000000000000000000000 0x90900000000000000000000000000d8 := by
  exact walk_sound 114 _ _ _ _ 0x3c6ef5c9f2215d1f2a78f911c35ea2269069d20545a9405892f36611a40a7db931279d941a3c63732593a82438da4248d10f182521e24910910a8d1094edca8f183579b3a71b952690a292c38e3730ec48f186d0967475016341458a 0 (by decide +kernel) 123
private theorem h555 : ¬Fits 123 0x7cfffffffffffffffffffffffffff20 0xc300000000000000000000000000000 0xab54000000000000000000000000000 0x90000000000000000000000000000d8 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h552
  · intro e0 bit; exact h553
  · intro e0 e1 bit; exact h554
private theorem h556 : ¬Fits 123 0x7dfffffffffffffffffffffffffff20 0xc300000000000000000000000000000 0xab54000000000000000000000000000 0x9000000000000000000000000000048 := by
  apply split (p:=116) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h555
private theorem h557 : ¬Fits 123 0x7cffffffffffffffffffffffffffe00 0xc7df180000000000000000000000000 0xaa000000000000000000000000000aa 0x9120000000000000000000000000048 := by
  exact walk_sound 113 _ _ _ _ 0xe4f103e98791447d29244a1e921c2cd2032a0d2f26406274284822744878b12dd1944a94791348491f6c58a107478d2542344a33e2cf2b2e3473b4a50da12889b1816250a318f490e4c5daa1747878a 0 (by decide +kernel) 123
private theorem h558 : ¬Fits 123 0x7cffffffffffffffffffffffffffe00 0xc718000000000000000000000000000 0xaaaa0000000000000000000000000aa 0x9120000000000000000000000000048 := by
  exact walk_sound 113 _ _ _ _ 0x8d18f3ec899046d4fa414d5314489468e16d4b952e7cc0f4e94a36344070c 0 (by decide +kernel) 123
private theorem h559 : ¬Fits 123 0x7cffffffffffffffffffffffffffe00 0xc718000000000000000000000000000 0xaa000000000000000000000000000aa 0x91b1200000000000000000000000048 := by
  exact walk_sound 113 _ _ _ _ 0x25527923a464c5ba404d29f1a485282e5529448946a1605870f18e4b9548905923884b233e4c58c42906253e3851d7451c3b1c40689 0 (by decide +kernel) 123
private theorem h560 : ¬Fits 123 0x7cfffffffffffffffffffffffffff00 0xc718000000000000000000000000000 0xaa000000000000000000000000000aa 0x9120000000000000000000000000048 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h557
  · intro e0 bit; exact h558
  · intro e0 e1 bit; exact h559
private theorem h561 : ¬Fits 123 0x7cffffffffffffffffffffffffffe00 0xc3c3000000000000000000000000000 0xaa000000000000000000000000000aa 0x95a900000000000000000000000004a := by
  exact walk_sound 113 _ _ _ _ 0x74b4f931ef10111ae4f1736e8b9018d92163258d18745868c407c8a45a58a0b14a4e18488c69444985257a5888c4480aa37a4c7247a39bbd1e34589 0 (by decide +kernel) 123
private theorem h562 : ¬Fits 123 0x7cffffffffffffffffffffffffffe00 0xc300000000000000000000000000000 0xaaaa0000000000000000000000000aa 0x95a900000000000000000000000004a := by
  exact walk_sound 113 _ _ _ _ 0x709cb99185dd232239ba12874e162435c202494f8d2068b1e3cdcb111c25da32c70e903ee8a0d248d18a3ae8a893edc939183c70b 0 (by decide +kernel) 123
private theorem h563 : ¬Fits 123 0x7cffffffffffffffffffffffffffe00 0xc300000000000000000000000000000 0xaa000000000000000000000000000aa 0x95bda9000000000000000000000004a := by
  exact walk_sound 113 _ _ _ _ 0xe53a844f1117429450d38889a36e5c50b5454b272051213546880e24e1ba1203dda52429e2128912131631da13085c912c39d2f2a5083c48446b9484d29f223463a42590212e3522014655152638589 0 (by decide +kernel) 123
private theorem h564 : ¬Fits 123 0x7cfffffffffffffffffffffffffff00 0xc300000000000000000000000000000 0xaa000000000000000000000000000aa 0x95a900000000000000000000000004a := by
  apply split (p:=8) (by decide)
  · intro bit; exact h561
  · intro e0 bit; exact h562
  · intro e0 e1 bit; exact h563
private theorem h565 : ¬Fits 123 0x7cfffffffffffffffffffffffffff20 0xc300000000000000000000000000000 0xaa000000000000000000000000000aa 0x9120000000000000000000000000048 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h560
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h564
private theorem h566 : ¬Fits 123 0x7dfffffffffffffffffffffffffff20 0xc300000000000000000000000000000 0xaa00000000000000000000000000000 0x9120000000000000000000000000048 := by
  apply split (p:=116) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h565
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h567 : ¬Fits 123 0x7dfffffffffffffffffffffffffffa0 0xc300000000000000000000000000000 0xaa00000000000000000000000000000 0x9000000000000000000000000000048 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h551
  · intro e0 bit; exact h556
  · intro e0 e1 bit; exact h566
private theorem h568 : ¬Fits 123 0x7ffffffffffffffffffffffffffffa0 0xc300000000000000000000000000000 0xaa00000000000000000000000000000 0x9000000000000000000000000000000 := by
  apply split (p:=117) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h567
private theorem h569 : ¬Fits 123 0x7f7ffffffffffffffffffffffffff00 0xc78c000000000000000000000000000 0xaaa8000000000000000000000000000 0x9000000000000000000000000000120 := by
  exact walk_sound 115 _ _ _ _ 0x4ac9db7484842a3c5909e1c3c626345c9a3208dd181e3503742512233434c963888f93107dd1220385353a4d2202848ea23091095784468b48888ab305911930f488b3670b1f7a3c89644896a31028609 0 (by decide +kernel) 123
private theorem h570 : ¬Fits 123 0x7f7ffffffffffffffffffffffffff00 0xc180000000000000000000000000000 0xaffd400000000000000000000000000 0x9000000000000000000000000000120 := by
  exact walk_sound 115 _ _ _ _ 0x394658fa02648da7267dc941c2cea7228c832302c4a26c5492830d88091e30e9e7671d3b427cc1a28ed3926670aa03e4c78a788c81e40447a52e65e16122c6bb5e58a0f227501520e9191488c48b4ee8d0a1ab4c194470711429469c60607093858c16587069e7041e911c28608 0 (by decide +kernel) 123
private theorem h571 : ¬Fits 123 0x7f7ffffffffffffffffffffffffff20 0xc180000000000000000000000000000 0xaaa8000000000000000000000000000 0x9000000000000000000000000000120 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h569
  · intro e0 bit; exact h570
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h572 : ¬Fits 123 0x7ffffffffffffffffffffffffffff20 0xc180000000000000000000000000000 0xaaa8000000000000000000000000000 0x9000000000000000000000000000000 := by
  apply split (p:=115) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h571
private theorem h573 : ¬Fits 123 0x7ffffffffffffffffffffffffffff20 0xc000000000000000000000000000000 0xabfd500000000000000000000000000 0x9000000000000000000000000000000 := by
  exact walk_sound 117 _ _ _ _ 0x7bc3c805924268a9b4e3451c6864590369092048504a748410b12c3452040a4e9148c0e9f443c58e625cb9c36c8b9a4a550ab449979b3c819af32554ac2249c942c60b1726e14a06068bac384cb0d2ce52124a65498224c4b84e5151d204c9a048452b62c404a82670c261e68d9830d0a8e0a75a983eac98e202050c 0 (by decide +kernel) 123
private theorem h574 : ¬Fits 123 0x7ffffffffffffffffffffffffffff20 0xc000000000000000000000000000000 0xaaa8000000000000000000000000000 0x9120000000000000000000000000000 := by
  exact walk_sound 117 _ _ _ _ 0xb109d38890bd404dcb742407085c9ca9f3c5888a5874c1b36686a04058eb42c2878c52f13221449126289dc14143989f34759971c4d210724878c1670a3b4c48f28207cc95163981930810121e9c6bb264062f346112720351a072547244e31b944e68e1e70d4f1510e509118d4c962ca05bc4448e1e222c40d72809383c454271635312349489e7a585880a3c509 0 (by decide +kernel) 123
private theorem h575 : ¬Fits 123 0x7ffffffffffffffffffffffffffffa0 0xc000000000000000000000000000000 0xaaa8000000000000000000000000000 0x9000000000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h572
  · intro e0 bit; exact h573
  · intro e0 e1 bit; exact h574
private theorem h576 : ¬Fits 123 0x7dfffffffffffffffffffffffffff80 0xc000000000000000000000000000060 0xaf50000000000000000000000000000 0x9240000000000000000000000000000 := by
  exact walk_sound 116 _ _ _ _ 0x1ad9216305cf323e550201c4c59c70849a1425c8a0464903628446095c6891b4a2ca1e4e492145a5c6091ee8f143a78b8f38c4c297a4480d1481d9f2485199209de202a9092a324068a369caa7189cc901a84e103cc09111c2cd3954554984e64813502db3236790396c6ca0c6c8461f1a8500c0e3db192c9472644846a2305038f1644488 0 (by decide +kernel) 123
private theorem h577 : ¬Fits 123 0x7d3fffffffffffffffffffffffffe00 0xc1c1800000000000000000000000060 0xaa000000000000000000000000003fc 0x96d2000000000000000000000000000 := by
  exact walk_sound 112 _ _ _ _ 0xed5143031210329490d5a70b294c3121d2a3453938550a22238da12a81e151a405a93c58e2026350202631323483523a2e3c534484cd1c2c5d69d1a89d1118e8e963470b9a52606a82a9cd156459d8e1828589 0 (by decide +kernel) 123
private theorem h578 : ¬Fits 123 0x7d3fffffffffffffffffffffffffe00 0xc0c0000000000000000000000000060 0xaa000000000000000000000000003fc 0x97ffa40000000000000000000000000 := by
  exact walk_sound 112 _ _ _ _ 0x1c994e952a06a80aae36693281434721444d216785050b7478b20482869f422d2b62430710767c6ac2a5128b1c910a31a891211a2c7b93e5d13c243d22020856132238609 0 (by decide +kernel) 123
private theorem h579 : ¬Fits 123 0x7d3fffffffffffffffffffffffffe80 0xc0c0000000000000000000000000060 0xaa000000000000000000000000003fc 0x96d2000000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h577
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h578
private theorem h580 : ¬Fits 123 0x7dbfffffffffffffffffffffffffe80 0xc0c0000000000000000000000000060 0xaa000000000000000000000000002a8 0x96d2000000000000000000000000000 := by
  apply split (p:=115) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h579
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h581 : ¬Fits 123 0x7dffffffffffffffffffffffffffe80 0xc0c0000000000000000000000000060 0xaa00000000000000000000000000000 0x96d2000000000000000000000000000 := by
  apply split (p:=114) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h580
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h582 : ¬Fits 123 0x7dffffffffffffffffffffffffffe80 0xc000000000000000000000000000060 0xaaaa000000000000000000000000000 0x96d2000000000000000000000000000 := by
  exact walk_sound 115 _ _ _ _ 0x14bc5c60b8e526cc1b364090b54ed1924278b901a71ba32c78f1c20752934471c94223849f7a78a1c387483b3a691a0765088c3890d14485139a223119e7454e2930a1e0b1c34507 0 (by decide +kernel) 123
private theorem h583 : ¬Fits 123 0x7dffffffffffffffffffffffffffe80 0xc000000000000000000000000000060 0xaa00000000000000000000000000000 0x96d6d20000000000000000000000000 := by
  exact walk_sound 115 _ _ _ _ 0x129d627cf203e65896306ddba2454d117894921425482836612135481c952431bb934547393a5529216e54964c65496204c6394c50e212049da52479916222d20e348c92124a0c91168d11140e8a12141c48d 0 (by decide +kernel) 123
private theorem h584 : ¬Fits 123 0x7dfffffffffffffffffffffffffff80 0xc000000000000000000000000000060 0xaa00000000000000000000000000000 0x96d2000000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h581
  · intro e0 bit; exact h582
  · intro e0 e1 bit; exact h583
private theorem h585 : ¬Fits 123 0x7dfffffffffffffffffffffffffffa0 0xc000000000000000000000000000060 0xaa00000000000000000000000000000 0x9240000000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h576
  · intro e0 e1 bit; exact h584
private theorem h586 : ¬Fits 123 0x7ffffffffffffffffffffffffffffa0 0xc000000000000000000000000000000 0xaa00000000000000000000000000000 0x9240000000000000000000000000000 := by
  apply split (p:=117) (by decide)
  · intro bit; exact h585
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h587 : ¬Fits 123 0x7ffffffffffffffffffffffffffffe0 0xc000000000000000000000000000000 0xaa00000000000000000000000000000 0x9000000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h568
  · intro e0 bit; exact h575
  · intro e0 e1 bit; exact h586
private theorem h588 : ¬Fits 123 0x7efffffffffffffffffffffffffff00 0xc79e300000000000000000000000000 0xa0000000000000000000000000000a0 0x9900000000000000000000000000000 := by
  exact walk_sound 115 _ _ _ _ 0x181d268928a227929342d8a8e209ca1a4e492975e5878c467caa0764880d12ed0105a58b96462471c46451bb22387b8464d2a01c311a51cf490f14f5d24229120c1484f8e4ae498f20851a52491d141c81d1436acb8c527d4241a284885eb4d997060a2d38554a620a89bb244503a3699a147664b0b 0 (by decide +kernel) 123
private theorem h589 : ¬Fits 123 0x7c7fffffffffffffffffffffffffe00 0xc7cf8c0000000000000000000000000 0xa2800000000000000000000000000a2 0x990000000000000000000000000017e := by
  exact walk_sound 112 _ _ _ _ 0xe8c954488492447d29240f498c14aca164c395a736e0b8a127908c764878b6e888a43e60920404d13d22486384460fba28452211679c0e22291261484f9016992ba223d0ba28b5d93766860d 0 (by decide +kernel) 123
private theorem h590 : ¬Fits 123 0x7c7fffffffffffffffffffffffffe00 0xc78c000000000000000000000000000 0xa2a28000000000000000000000000a2 0x990000000000000000000000000017e := by
  exact walk_sound 112 _ _ _ _ 0xc471e1ebc63446492221e91c9352e0e2376f11901ae11934294b0d142dda61c8d2231a3d0251a8dc142428639364d19f1649e9f2e6d79824312a346410ba7a4852514787bd202c689 0 (by decide +kernel) 123
private theorem h591 : ¬Fits 123 0x7c7ffffffffffffffffffffffffff00 0xc78c000000000000000000000000000 0xa2800000000000000000000000000a2 0x990000000000000000000000000017e := by
  apply split (p:=8) (by decide)
  · intro bit; exact h589
  · intro e0 bit; exact h590
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h592 : ¬Fits 123 0x7e7ffffffffffffffffffffffffff00 0xc78c000000000000000000000000000 0xa2800000000000000000000000000a2 0x9900000000000000000000000000132 := by
  apply split (p:=117) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h591
private theorem h593 : ¬Fits 123 0x7efffffffffffffffffffffffffff00 0xc78c000000000000000000000000000 0xa2800000000000000000000000000a2 0x9900000000000000000000000000000 := by
  apply split (p:=115) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h592
private theorem h594 : ¬Fits 123 0x7efffffffffffffffffffffffffff00 0xc78c000000000000000000000000000 0xa0000000000000000000000000000a0 0x9b64000000000000000000000000000 := by
  exact walk_sound 115 _ _ _ _ 0x5c80da146f121050f13101878e1a50e91946670b96346460814a8d175040d163664b1c10292a41e8d81620306a82e593153e70ba3625478e48657981e8d13d2a3121b2c8dc101c9093a268d89442b9d89102868b 0 (by decide +kernel) 123
private theorem h595 : ¬Fits 123 0x7efffffffffffffffffffffffffff40 0xc78c000000000000000000000000000 0xa0000000000000000000000000000a0 0x9900000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h588
  · intro e0 bit; exact h593
  · intro e0 e1 bit; exact h594
private theorem h596 : ¬Fits 123 0x7e7fffffffffffffffffffffffffe40 0xc1c1800000000000000000000000000 0xa0000000000000000000000000001e0 0x9dc8000000000000000000000000000 := by
  exact walk_sound 114 _ _ _ _ 0x1da23e3d91b269c60e7a807135868a90504cda74c4919b266589818249a728b0e8a3ee09101635d242c84aab2c449a040591a7724c78b328c998385c5a94ae8b0d6a789a1744091c3c3ce33284851e3860e2d28411965c857221430486 0 (by decide +kernel) 123
private theorem h597 : ¬Fits 123 0x7e7fffffffffffffffffffffffffe40 0xc180000000000000000000000000000 0xa0000000000000000000000000001e0 0x9dddc80000000000000000000000000 := by
  exact walk_sound 114 _ _ _ _ 0x7658e9f766ce1e7474f251641c9c309ce921439ca22e9d2a316413a44e945a26a5070a12bd3975088914428059d5c6090d1ef589e223551a2ea080c6880ca72ef48121c81ca52c94926364c7b8365ce9f302909c2651d121c24586 0 (by decide +kernel) 123
private theorem h598 : ¬Fits 123 0x7e7ffffffffffffffffffffffffff40 0xc180000000000000000000000000000 0xa0000000000000000000000000001e0 0x9dc8000000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h596
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h597
private theorem h599 : ¬Fits 123 0x7efffffffffffffffffffffffffff40 0xc180000000000000000000000000000 0xa0000000000000000000000000000a0 0x9dc8000000000000000000000000000 := by
  apply split (p:=115) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h598
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h600 : ¬Fits 123 0x7efffffffffffffffffffffffffff60 0xc180000000000000000000000000000 0xa0000000000000000000000000000a0 0x9900000000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h595
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h599
private theorem h601 : ¬Fits 123 0x7ffffffffffffffffffffffffffff60 0xc180000000000000000000000000000 0xa000000000000000000000000000000 0x9900000000000000000000000000000 := by
  apply split (p:=116) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h600
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h602 : ¬Fits 123 0x7effffffffffffffffffffffffffe20 0xc0c00000000000000000000000000c0 0xa3c5000000000000000000000000000 0x9900000000000000000000000000000 := by
  exact walk_sound 115 _ _ _ _ 0x2f2a691261e314b52a50d3944e509e3471d2224e0b114a405bd4048db02e4460e749c8981a8520d1e81294487c790527050c1c8c89a4a34fb92c3d31f2685d1422385894681ca9286073d48545a82c612104a5dc141c2c6ba444dc992e69b941c30e232c81c141c2c4b838611a61c40e1e2a81c172031020288cba630444a37649e8f182c505 0 (by decide +kernel) 123
private theorem h603 : ¬Fits 123 0x7effffffffffffffffffffffffffe20 0xc0000000000000000000000000000c0 0xa3e7c50000000000000000000000000 0x9900000000000000000000000000000 := by
  exact walk_sound 115 _ _ _ _ 0x11384e452952c513a31a858142441998264d71b347522a3e58d1e6a8c8a14228d25461449028e9d20123dcae2c29c1a2e8899f3e4519f221448b7484a2142404a91e6109044890901215120249de94202860e 0 (by decide +kernel) 123
private theorem h604 : ¬Fits 123 0x7effffffffffffffffffffffffffe20 0xc0000000000000000000000000000c0 0xa3c5000000000000000000000000000 0x9999000000000000000000000000000 := by
  exact walk_sound 115 _ _ _ _ 0x287ab4d191a90c1a464463a4a5123928407b1386912f345529c4c589a05c554ba163078e 0 (by decide +kernel) 123
private theorem h605 : ¬Fits 123 0x7efffffffffffffffffffffffffff20 0xc0000000000000000000000000000c0 0xa3c5000000000000000000000000000 0x9900000000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h602
  · intro e0 bit; exact h603
  · intro e0 e1 bit; exact h604
private theorem h606 : ¬Fits 123 0x7efffffffffffffffffffffffffff20 0xc0000000000000000000000000000c0 0xa140000000000000000000000000000 0x9b64000000000000000000000000000 := by
  exact walk_sound 116 _ _ _ _ 0x14d9317387902c2e654904a4ce9724e5c1a282d02416811851a3de9e267199928288b07848da32445ca02a7dc141c3cd1d2884f8c1e94f0c4eb4a9420284b24045da52c41c9f2894d92223949334a0825326ca8c168120b4ab8a911c29a2326991141c78f9350a8b121e6cd172ab4e0e4a89d141690fb82a8571b44d51161a88f0f1828488 0 (by decide +kernel) 123
private theorem h607 : ¬Fits 123 0x7efffffffffffffffffffffffffff60 0xc0000000000000000000000000000c0 0xa140000000000000000000000000000 0x9900000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h605
  · intro e0 e1 bit; exact h606
private theorem h608 : ¬Fits 123 0x7ffffffffffffffffffffffffffff60 0xc000000000000000000000000000000 0xa140000000000000000000000000000 0x9900000000000000000000000000000 := by
  apply split (p:=116) (by decide)
  · intro bit; exact h607
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h609 : ¬Fits 123 0x7fffffffffffffffffffffffffffb60 0xc030000000000000000000000000000 0xa000000000000000000000000000000 0x9932000000000000000000000000000 := by
  exact walk_sound 117 _ _ _ _ 0x6ef1a1f3a74e9a3849c2528f519824bcb9022250bc5050a26249cd112698d9c489c9183465394764088916a5ca626e1216428898e209c99b2e9082546b8611242da9c1eace9422b10b92e40da51e815982274f0f26e08a26c48c2d2ef4705182c488 0 (by decide +kernel) 123
private theorem h610 : ¬Fits 123 0x7fffffffffffffffffffffffffffb60 0xc000000000000000000000000000000 0xa028000000000000000000000000000 0x9932000000000000000000000000000 := by
  exact walk_sound 117 _ _ _ _ 0x4621eb73468c37485d1a51c650395c5d29f2a34637425d1a22859b9b3294e941a913285e5878e182dd9f3c5c2b97a79495569d4332c54a2728752924a5159820214a31cf180e26311a71e79994209d03a1ef4fad74351241e39e221e95e0f208cf1142dc90e1a18589 0 (by decide +kernel) 123
private theorem h611 : ¬Fits 123 0x7fffffffffffffffffffffffffffb60 0xc000000000000000000000000000000 0xa000000000000000000000000000000 0x99364c8000000000000000000000000 := by
  exact walk_sound 117 _ _ _ _ 0xe9eb52ec1eb268a59b14479e207a20f24301511c3a7d4a92ca47243058aa83ca53972cf4a93263931656f14a82a8923d2c5510c3c90d9d12896ac2a4c914 0 (by decide +kernel) 123
private theorem h612 : ¬Fits 123 0x7ffffffffffffffffffffffffffff60 0xc000000000000000000000000000000 0xa000000000000000000000000000000 0x9932000000000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h609
  · intro e0 bit; exact h610
  · intro e0 e1 bit; exact h611
private theorem h613 : ¬Fits 123 0x7ffffffffffffffffffffffffffffe0 0xc000000000000000000000000000000 0xa000000000000000000000000000000 0x9900000000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h601
  · intro e0 bit; exact h608
  · intro e0 e1 bit; exact h612
private theorem h614 : ¬Fits 123 0x7fffffffffffffffffffffffffffff0 0xc000000000000000000000000000000 0xa000000000000000000000000000000 0x9000000000000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h547
  · intro e0 bit; exact h587
  · intro e0 e1 bit; exact h613
private theorem h615 : ¬Fits 123 0x7fffffffffffffffffffffffffffff8 0xc000000000000000000000000000000 0xa000000000000000000000000000000 0x8000000000000000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h402
  · intro e0 bit; exact h493
  · intro e0 e1 bit; exact h614
private theorem h616 : ¬Fits 123 0x7fffffffffffffffffffffffffffffc 0xc000000000000000000000000000000 0x8000000000000000000000000000000 0x8000000000000000000000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h244
  · intro e0 bit; exact h615
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h617 : ¬Fits 123 0x7fffffffffffffffffffffffffffffe 0x8000000000000000000000000000000 0x8000000000000000000000000000000 0x8000000000000000000000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h616
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬TargetSums.Avoidable 123 3 := initial h617
end KG123At123

namespace KB123
theorem forced_123 : ¬TargetSums.Avoidable 123 3 := KG123At123.result
end KB123


theorem TargetSums.composite_123 : TargetSums.composite_123.Statement := KB123.forced_123
