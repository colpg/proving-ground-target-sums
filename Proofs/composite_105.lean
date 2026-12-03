import TargetSums.Statements

namespace KS105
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
end KS105

namespace KS105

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

end KS105

namespace KS105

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
end KS105

namespace KG105At105
open KS105
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 105 0x1fffffffffffffffffffeffefb0 0x3fffffffffffe00000000000000 0x200000000000000000000000000 0x200000000000000000000000000 := by
  exact walk_sound 99 _ _ _ _ 0x6058d1a205d70d28212133a7148e5e38f8a2ac87a35044a1d4aacd9e 0 (by decide +kernel) 105
private theorem h1 : ¬Fits 105 0x1fffffffffffffffffffeffefb0 0x3fffffe00000000000000000000 0x200000200000000000000000000 0x200000000000000000000000000 := by
  exact walk_sound 99 _ _ _ _ 0x14549d39e4c94fad2a387124050d85285552824891ae08202b33e709a82aa8aa628ad5ad504cb23506902564d109b6288e2f328041f3820689146579b16c848d1c2d2221cb4e1e0e805222259811384928f1664db11a491a31e252905ca06955294b17 0 (by decide +kernel) 105
private theorem h2 : ¬Fits 105 0x1ffffffffffffffffffffffefb0 0x3fffffe00000000000000000000 0x200000000000000000000000000 0x200000000000000000000000000 := by
  apply split (p:=24) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h1
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h3 : ¬Fits 105 0x1ffdfffffffffffffffffffe7b0 0x3fffffc00000000000000000000 0x200200000000000000000000000 0x200000000000000000000001000 := by
  exact walk_sound 98 _ _ _ _ 0x324034a322c3d19e64708b02a6469b38488173e4191752389895294a1b2a58e042e6909c2084a9e2a68e10126ce27605041f46650920e6c9221e88ea00e5d620368889c5a39907366d10d5844b1b3684f124c44e9f22754a540793ad2824d9b1e619a752b109b4e1cda7688cb9c5084f2a68cca8a 0 (by decide +kernel) 105
private theorem h4 : ¬Fits 105 0x1ffdfffffffffffffffffffe7b0 0x3ffe00000000000000000000000 0x200600400000000000000000000 0x200000000000000000000001000 := by
  exact walk_sound 98 _ _ _ _ 0xa0c0f6254c161c88e912a789911e35226407c831343cd8a4e3869544b8e2f508cc9a466079d68753921a413b226a50ad5a79888087d912524c517 0 (by decide +kernel) 105
private theorem h5 : ¬Fits 105 0x1ffdfffffffffffffffffffe7b0 0x3ffe00000000000000000000000 0x200200000000000000000000000 0x200400000000000000000001002 := by
  exact walk_sound 98 _ _ _ _ 0x4e74e1b4a6ce9336c0f040abcf1a584c4072448f913260b8f2c6cb9b663c70d5a7091f26112b1587c98734c0e340e6d8102a255202880aab3c90c8e0aa4fa73885018303489b42d0b962498a8422650093c8da0f1c153932a88d0e44c898f0a6cf122a693a126103914678a236648aa024708b4669151028257a33a98e913284c8e087d5a8684c39f408d11e424840a 0 (by decide +kernel) 105
private theorem h6 : ¬Fits 105 0x1ffdfffffffffffffffffffefb0 0x3ffe00000000000000000000000 0x200200000000000000000000000 0x200000000000000000000001000 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h3
  · intro e0 bit; exact h4
  · intro e0 e1 bit; exact h5
private theorem h7 : ¬Fits 105 0x1ffffffffffffffffffffffefb0 0x3ffe00000000000000000000000 0x200200000000000000000000000 0x200000000000000000000000000 := by
  apply split (p:=93) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h6
private theorem h8 : ¬Fits 105 0x1ffffffffffffffffffffffffb0 0x3ffe00000000000000000000000 0x200000000000000000000000000 0x200000000000000000000000000 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h2
  · intro e0 bit; exact h7
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h9 : ¬Fits 105 0x1f7fffffffffffffffffffffd80 0x3fffffe00000000000000000000 0x208000000000000000000000000 0x200000000000000000000000040 := by
  exact walk_sound 97 _ _ _ _ 0x2f2e44c0a3e3559f2694c0d0e88aa760ccdb0302cb1c3a2d18d3c90ea144d0b974664b22684461b266cf0f60347a1425872f22752a92e617a148799311eb8ca7424059646717a54298f92 0 (by decide +kernel) 105
private theorem h10 : ¬Fits 105 0x1f7fffffffffffffffffffffd80 0x3fffc0000000000000000000000 0x209040000000000000000000000 0x200000000000000000000000040 := by
  exact walk_sound 97 _ _ _ _ 0xe19603471b54313a4309139e2a8518c3ca880d305cf103eb4b084878d264674a2346c86a2547070f 0 (by decide +kernel) 105
private theorem h11 : ¬Fits 105 0x1f6fffffffffffffffffffffc80 0x3fffffc00000000000000000000 0x208000000000000000000000208 0x201000000000000000000000040 := by
  exact walk_sound 95 _ _ _ _ 0x80a9766805b13a612171c2999d3a293332c403a82c552171638c9d1e5d5941c1cea620915a8424c518605493330ccd8d 0 (by decide +kernel) 105
private theorem h12 : ¬Fits 105 0x1f6fffffffffffffffffffffc80 0x3fffc0000000000000000000000 0x20a08000000000000000000020a 0x201000000000000000000000040 := by
  exact walk_sound 95 _ _ _ _ 0x619225c51c525479f2c3d6b4424d11c3070519644c58d327c6a2342c3996248c31241c51a3a2ceae283109d5c7878e 0 (by decide +kernel) 105
private theorem h13 : ¬Fits 105 0x1f6fffffffffffffffffffffc80 0x3fffc0000000000000000000000 0x208000000000000000000000208 0x203010000000000000000000040 := by
  exact walk_sound 95 _ _ _ _ 0x898b23828f1040645913a687235e4858f5a7489d146c70f387568f1c6d6935c3052b682cca2148d90e1e6c8ae2a3112b222858d5478b2c38611161c34ca2286cf2b4244587 0 (by decide +kernel) 105
private theorem h14 : ¬Fits 105 0x1f6fffffffffffffffffffffd80 0x3fffc0000000000000000000000 0x208000000000000000000000208 0x201000000000000000000000040 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h11
  · intro e0 bit; exact h12
  · intro e0 e1 bit; exact h13
private theorem h15 : ¬Fits 105 0x1f7fffffffffffffffffffffd80 0x3fffc0000000000000000000000 0x208000000000000000000000000 0x201000000000000000000000040 := by
  apply split (p:=96) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h14
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h16 : ¬Fits 105 0x1f7ffffffffffffffffffffff80 0x3fffc0000000000000000000000 0x208000000000000000000000000 0x200000000000000000000000040 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h9
  · intro e0 bit; exact h10
  · intro e0 e1 bit; exact h15
private theorem h17 : ¬Fits 105 0x1d77ffffffffffffffffffffb80 0x3fffff000000000000000000000 0x228800000000000000000000000 0x200000000000000000000000450 := by
  exact walk_sound 95 _ _ _ _ 0x2e2c54d231a38da020718101c2599d30cc60f34686b3183841c4a389323034c971e7190c208cdb2444439f22c089e2a6c891625479736784a33c2139c524090f2680e1a4aa4da258ccb0b 0 (by decide +kernel) 105
private theorem h18 : ¬Fits 105 0x1d77ffffffffffffffffffffb80 0x3ffc00000000000000000000000 0x2288a2000000000000000000000 0x200000000000000000000000450 := by
  exact walk_sound 95 _ _ _ _ 0x169b2468f8f1cc108d40b4a911050d0e3c5c68836b871f564441066504b32640e1b38249172e58db22420eb22824707308069c1a686093c70620544c4883c7c79f564c49f584d4b2122039d5a3d422308c8992a8cc941c7ce075eccba02c6cb1d3c5071b3e88d935e5080b 0 (by decide +kernel) 105
private theorem h19 : ¬Fits 105 0x1d77fffffffffffffffffffff80 0x3ffc00000000000000000000000 0x228800000000000000000000000 0x200000000000000000000000450 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h17
  · intro e0 bit; exact h18
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h20 : ¬Fits 105 0x1f77fffffffffffffffffffff80 0x3ffc00000000000000000000000 0x228800000000000000000000000 0x200000000000000000000000440 := by
  apply split (p:=101) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h19
private theorem h21 : ¬Fits 105 0x1f7ffffffffffffffffffffff80 0x3ffc00000000000000000000000 0x228800000000000000000000000 0x200000000000000000000000040 := by
  apply split (p:=95) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h20
private theorem h22 : ¬Fits 105 0x1d7ffffffffffffffffffffff00 0x3ffff8000000000000000000000 0x208000000000000000000000010 0x220000000000000000000000044 := by
  exact walk_sound 96 _ _ _ _ 0x174ab48973c40ba4527092568bd492342d3983440a0846c98a72858f945258719428cd9014651a9328881948c4d1242c99973471098245880a3ad18af4670d1342610982c405153880e895e487083ac199c42288232458fb13c84b1a287d2ab5a8d3ab5eccc0c 0 (by decide +kernel) 105
private theorem h23 : ¬Fits 105 0x1d7ffffffffffffffffffffff00 0x3ffc00000000000000000000000 0x20c100000000000000000000010 0x220000000000000000000000044 := by
  exact walk_sound 96 _ _ _ _ 0x5c3cc8d607478c5a6c7a3384070b5c68a1e3a3879c344ce2b263c58a58689a438348ab327471a5c5860a4068820584461b323c719583460a1621520247ce101860d8e3ed088d14d0c143e3d5161a30d1e1c7560e1e2841e3c28d2c1e34eab1aa0d17286c6a342308293658e222220f98485890c165d89f28889a32c3c832408c41f5a485972e416b06850689 0 (by decide +kernel) 105
private theorem h24 : ¬Fits 105 0x1d7ffffffffffffffffffffff00 0x3ffc00000000000000000000000 0x208000000000000000000000010 0x224400000000000000000000044 := by
  exact walk_sound 96 _ _ _ _ 0xc17952460bab3650e9c1a2979e22699151420da21878c8c144151d1c551111aa9092386c98d10b8f9130707083a7471f684440c14c8e94387050d407051b4a5880c12b50163a78e901288f113c24caf2a3c42c3658c1e1c20ca01a6da111024e9d1a7990e107978f604048c3664a9e324099f109590f1270e9a445050b 0 (by decide +kernel) 105
private theorem h25 : ¬Fits 105 0x1d7ffffffffffffffffffffff80 0x3ffc00000000000000000000000 0x208000000000000000000000010 0x220000000000000000000000044 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h22
  · intro e0 bit; exact h23
  · intro e0 e1 bit; exact h24
private theorem h26 : ¬Fits 105 0x1f7ffffffffffffffffffffff80 0x3ffc00000000000000000000000 0x208000000000000000000000000 0x220000000000000000000000044 := by
  apply split (p:=101) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h25
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h27 : ¬Fits 105 0x1f7ffffffffffffffffffffff90 0x3ffc00000000000000000000000 0x208000000000000000000000000 0x200000000000000000000000040 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h16
  · intro e0 bit; exact h21
  · intro e0 e1 bit; exact h26
private theorem h28 : ¬Fits 105 0x1e7bffffffffffffffffffff780 0x3fffff000000000000000000000 0x218400000000000000000000000 0x200000000000000000000000860 := by
  exact walk_sound 95 _ _ _ _ 0x17972a78c8918c1016585070d38888213c3c49b66451b41a303b23a50d9e206da12181cca124995931c2571d3c30e9818d08876860799564c71c3c8111210808302878a9f60a88151e7cda25e38917383d1b31e3849a247cb1a3270dac5884a0a 0 (by decide +kernel) 105
private theorem h29 : ¬Fits 105 0x1e7bffffffffffffffffffff780 0x3f87f0000000000000000000000 0x239c40000000000000000000000 0x200000000000000000000000860 := by
  exact walk_sound 95 _ _ _ _ 0x4e7889b402482c3260e1e1a303a1648489c146508d4455913142443120590a0126d98e148449e32346a530cc48a0e6c9153694b9134b4a0d3e612ae122840f 0 (by decide +kernel) 105
private theorem h30 : ¬Fits 105 0x1e7bffffffffffffffffffff780 0x3f87f0000000000000000000000 0x218400000000000000000000000 0x2200000000000000000000008e6 := by
  exact walk_sound 95 _ _ _ _ 0xd0f0f40390172240d8c346c81e684451f24b088a3ca090e102560f3078830424d194202989e3cc450e3ab088c1098c98348480a387451a4c507092a78c1f6268687 0 (by decide +kernel) 105
private theorem h31 : ¬Fits 105 0x1e7bffffffffffffffffffff790 0x3f87f0000000000000000000000 0x218400000000000000000000000 0x200000000000000000000000860 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h28
  · intro e0 bit; exact h29
  · intro e0 e1 bit; exact h30
private theorem h32 : ¬Fits 105 0x1e7fffffffffffffffffffff790 0x3f87f0000000000000000000000 0x218400000000000000000000000 0x200000000000000000000000060 := by
  apply split (p:=94) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h31
private theorem h33 : ¬Fits 105 0x1e7fffffffffffffffffffff790 0x3f8000000000000000000000000 0x218430800000000000000000000 0x200000000000000000000000060 := by
  exact walk_sound 97 _ _ _ _ 0x342e2942330390252a5998f1430d1c2a78e8f1454daf1e3868f3e68c9a2a7d3ab2c519ad30cd72828c9320426cbac4244e1c5844b10 0 (by decide +kernel) 105
private theorem h34 : ¬Fits 105 0x1e7fffffffffffffffffffff790 0x3f8000000000000000000000000 0x218400000000000000000000000 0x200400000000000000000000060 := by
  exact walk_sound 97 _ _ _ _ 0x17a22e78798607c99c2e3070a68c501234889a05c3868c12b8d92306870d1c6508d3a40c0d182521d1a7489e684460a10bd00e389860f367c71b623c68a2e64c1d464051334cc90f1054d201e69911207900c30c090d38c0d221028487 0 (by decide +kernel) 105
private theorem h35 : ¬Fits 105 0x1e7ffffffffffffffffffffff90 0x3f8000000000000000000000000 0x218400000000000000000000000 0x200000000000000000000000060 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h32
  · intro e0 bit; exact h33
  · intro e0 e1 bit; exact h34
private theorem h36 : ¬Fits 105 0x1f7ffffffffffffffffffffff90 0x3f8000000000000000000000000 0x218400000000000000000000000 0x200000000000000000000000040 := by
  apply split (p:=100) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h35
private theorem h37 : ¬Fits 105 0x1e7fffffffffffffffffffffb80 0x3ffffe000000000000000000000 0x208000000000000000000000020 0x210000000000000000000000042 := by
  exact walk_sound 96 _ _ _ _ 0xf12547899a442101a2a1c6203c884a6364039536b89881a5591a1e4ce92287ce9e208d8141e24c1a686cc302ec4e0e 0 (by decide +kernel) 105
private theorem h38 : ¬Fits 105 0x1e7fffffffffffffffffffffb80 0x3ff800000000000000000000000 0x208820000000000000000000020 0x210000000000000000000000042 := by
  exact walk_sound 96 _ _ _ _ 0x315e7478d5a5ca95565c78e5c7099b32306a726c090f10b8f963e5d614203d5993c34fb42230e0d303188e166cf1438ac90c1c20caa2c848a92c3070f2e387aa2cb071016203ad2e5109c0e2d0af2638f11684ca2f66c510e347c5904448ba13c3861e2a8ca0e163d1212674d871a44da368586173468d911a711aa3a40589 0 (by decide +kernel) 105
private theorem h39 : ¬Fits 105 0x1e7fffffffffffffffffffffb80 0x3ff800000000000000000000000 0x208000000000000000000000020 0x210840000000000000000000042 := by
  exact walk_sound 96 _ _ _ _ 0x64c561c30747b23644bab364cea11a3171d2274a12162171b2070f901688d8d44cc80b101d31c3080fa00e2ce9f0e698121a20731586088c5a6c9ac3c4072c364ce1c203109b625070d10b0d153c40f9e16696131838e1d167580e1a6ce8d62386080ec9012307c70b365c7253040e082e5098e0e6ce144cd080b34d08331a8d09624585ab341c789 0 (by decide +kernel) 105
private theorem h40 : ¬Fits 105 0x1e7ffffffffffffffffffffff80 0x3ff800000000000000000000000 0x208000000000000000000000020 0x210000000000000000000000042 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h37
  · intro e0 bit; exact h38
  · intro e0 e1 bit; exact h39
private theorem h41 : ¬Fits 105 0x1c7fffffffffffffffffffffb80 0x3f8fe0000000000000000000000 0x228800000000000000000000022 0x210000000000000000000000052 := by
  exact walk_sound 95 _ _ _ _ 0x567c7b2265cc30222482e1e60f9136cc88e10b8a163090689389049b5e4c6883668899309d190181cf324e648093c6c60e38706a5604060f5450917421cf2c2440a97247590c204cea1687088b 0 (by decide +kernel) 105
private theorem h42 : ¬Fits 105 0x1c7fffffffffffffffffffffb80 0x3f8000000000000000000000000 0x2288a2000000000000000000022 0x210000000000000000000000052 := by
  exact walk_sound 95 _ _ _ _ 0xf64785b1403cd9e0e2461b2c48ea9203d09b5c4840d3080e28244c9996884e2f3e34d923a3458f628ca1e3e1cc3424205b42e50d2a2c30f341e2c48e 0 (by decide +kernel) 105
private theorem h43 : ¬Fits 105 0x1c7fffffffffffffffffffffb80 0x3f8000000000000000000000000 0x228800000000000000000000022 0x210840000000000000000000052 := by
  exact walk_sound 95 _ _ _ _ 0x32606491a3634aae424069c384c587627889a3c486af3e4119e1a3109a624860b0e205b24048a1e246cb10182158f38617942671893166578d1820709 0 (by decide +kernel) 105
private theorem h44 : ¬Fits 105 0x1c7ffffffffffffffffffffff80 0x3f8000000000000000000000000 0x228800000000000000000000022 0x210000000000000000000000052 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h41
  · intro e0 bit; exact h42
  · intro e0 e1 bit; exact h43
private theorem h45 : ¬Fits 105 0x1e7ffffffffffffffffffffff80 0x3f8000000000000000000000000 0x228800000000000000000000022 0x210000000000000000000000042 := by
  apply split (p:=101) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h44
private theorem h46 : ¬Fits 105 0x1c7fffffffffffffffffffffd80 0x3f9fc0000000000000000000000 0x208000000000000000000000030 0x231000000000000000000000046 := by
  exact walk_sound 95 _ _ _ _ 0x6478e8b1ed1094385c80b1ac90904030f21402c3a160cc98d10a880d62ccd931cccd922cc4a0c16b8996307478e2e5899d5c4870c10b8b962e8c7085e808ae263859f44557121a54e31202c6075058ca160389aa2a4cc1f1e8891d0e657121834f21607c80a 0 (by decide +kernel) 105
private theorem h47 : ¬Fits 105 0x1c7fffffffffffffffffffffd80 0x3f8000000000000000000000000 0x209040000000000000000000030 0x231000000000000000000000046 := by
  exact walk_sound 95 _ _ _ _ 0x62c0c901828d1d223579b2078d0c14719161a2d7972a7c61b4648baf282c69d3438db1223101d1ebc70b642842f325581e1c4509c584058c3c78599604478a348859b6238921606529130cce104674f0b2230407 0 (by decide +kernel) 105
private theorem h48 : ¬Fits 105 0x1c7fffffffffffffffffffffd80 0x3f8000000000000000000000000 0x208000000000000000000000030 0x231188000000000000000000046 := by
  exact walk_sound 95 _ _ _ _ 0x18b13a68c9e246191f1c70c931eb4f1164c4f100e68f8f4234d0f0e285b04a6c82022c080f1c74f8f44bc9883a497941e7d90f101c6ae4448e1c1440599464d18e3c6478a10ccc1942451141e2cd1f206970d242038c 0 (by decide +kernel) 105
private theorem h49 : ¬Fits 105 0x1c7ffffffffffffffffffffff80 0x3f8000000000000000000000000 0x208000000000000000000000030 0x231000000000000000000000046 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h46
  · intro e0 bit; exact h47
  · intro e0 e1 bit; exact h48
private theorem h50 : ¬Fits 105 0x1e7ffffffffffffffffffffff80 0x3f8000000000000000000000000 0x208000000000000000000000020 0x231000000000000000000000046 := by
  apply split (p:=101) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h49
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h51 : ¬Fits 105 0x1e7ffffffffffffffffffffff90 0x3f8000000000000000000000000 0x208000000000000000000000020 0x210000000000000000000000042 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h40
  · intro e0 bit; exact h45
  · intro e0 e1 bit; exact h50
private theorem h52 : ¬Fits 105 0x1f7ffffffffffffffffffffff90 0x3f8000000000000000000000000 0x208000000000000000000000000 0x210000000000000000000000042 := by
  apply split (p:=100) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h51
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h53 : ¬Fits 105 0x1f7ffffffffffffffffffffffb0 0x3f8000000000000000000000000 0x208000000000000000000000000 0x200000000000000000000000040 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h27
  · intro e0 bit; exact h36
  · intro e0 e1 bit; exact h52
private theorem h54 : ¬Fits 105 0x1ffffffffffffffffffffffffb0 0x3f8000000000000000000000000 0x208000000000000000000000000 0x200000000000000000000000000 := by
  apply split (p:=99) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h53
private theorem h55 : ¬Fits 105 0x1fffffffffffffffffffffffff0 0x3f8000000000000000000000000 0x200000000000000000000000000 0x200000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h8
  · intro e0 bit; exact h54
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h56 : ¬Fits 105 0x1bffffffffffffffffffffff760 0x3ffffff00000000000000000000 0x240000000000000000000000000 0x200000000000000000000000008 := by
  exact walk_sound 98 _ _ _ _ 0x11a01a891a620a0db230aca9354288081250d346288d955cb429f24a0ab336a0c194654cae427132d4478f96 0 (by decide +kernel) 105
private theorem h57 : ¬Fits 105 0x1bffffffffffffffffffffff760 0x3fff80000000000000000000000 0x240480000000000000000000000 0x200000000000000000000000008 := by
  exact walk_sound 98 _ _ _ _ 0x3c82f183442c5415586107542544511953e4991c228ce322018da3107541418251a8207da1452a1a0928b09a248a11850c2959e266119b20991b11e8d01d646868e 0 (by decide +kernel) 105
private theorem h58 : ¬Fits 105 0x1bffffffffffffffffffffff760 0x3fff80000000000000000000000 0x240000000000000000000000000 0x200400000000000000000000008 := by
  exact walk_sound 98 _ _ _ _ 0xac98e485d0113670a941834e9130887a5605468a5c7869b404cda33089934264029a28b8e953e7d1171c30d253438e2c284432232591a21e951052ab4c0d1481119683c50f3aa880d3ecc89d3ca8d85189491d3858c9c22b4f231e6d02a2e30c1b3c58cab4250488 0 (by decide +kernel) 105
private theorem h59 : ¬Fits 105 0x1bfffffffffffffffffffffff60 0x3fff80000000000000000000000 0x240000000000000000000000000 0x200000000000000000000000008 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h56
  · intro e0 bit; exact h57
  · intro e0 e1 bit; exact h58
private theorem h60 : ¬Fits 105 0x1bbffffffffffffffffffffff20 0x3fff00000000000000000000000 0x244800000000000000000000000 0x200000000000000000000000088 := by
  exact walk_sound 97 _ _ _ _ 0xa8f10466861148a4ba8386941a302d21e2888a112020d314444b9b2eb88941ab09165a8069a363d0100a748242e48f3224145a03e80f8b3eb088e3088e302ec8c85124cb3244490135a587a51e4898f1ec8b205470d245c6460a 0 (by decide +kernel) 105
private theorem h61 : ¬Fits 105 0x1b3fffffffffffffffffffffd20 0x3fdfe0000000000000000000000 0x24d920000000000000000000000 0x2000000000000000000000000c8 := by
  exact walk_sound 95 _ _ _ _ 0x5a859232c6451834450163a2869f3a58b2b2688a246428690 0 (by decide +kernel) 105
private theorem h62 : ¬Fits 105 0x1b3fffffffffffffffffffffd20 0x3fc000000000000000000000000 0x24db6c900000000000000000000 0x2000000000000000000000000c8 := by
  exact walk_sound 95 _ _ _ _ 0x2f3c44b19202ce9a1c7178e162191e38ac88f3ebd9901014d132465814107d710166581136b89b1102c28a409c692624d10a6664f9e3061922267ce1d323c90c 0 (by decide +kernel) 105
private theorem h63 : ¬Fits 105 0x1b3fffffffffffffffffffffd20 0x3fc000000000000000000000000 0x24d920000000000000000000000 0x2010000000000000000000000c8 := by
  exact walk_sound 95 _ _ _ _ 0x189d2060b912ac490a1eb4c163c6971414405a22c4cf11365c81a5c4868b3e6c6985e4861a603d78d16284195c747963a7458e42746185c407281a6ce8f345c78c3ac4da23e34c201678d161444405 0 (by decide +kernel) 105
private theorem h64 : ¬Fits 105 0x1b3ffffffffffffffffffffff20 0x3fc000000000000000000000000 0x24d920000000000000000000000 0x2000000000000000000000000c8 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h61
  · intro e0 bit; exact h62
  · intro e0 e1 bit; exact h63
private theorem h65 : ¬Fits 105 0x1bbffffffffffffffffffffff20 0x3fc000000000000000000000000 0x24d920000000000000000000000 0x200000000000000000000000088 := by
  apply split (p:=99) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h64
private theorem h66 : ¬Fits 105 0x1b3ffffffffffffffffffffff00 0x3ffe00000000000000000000000 0x244800000000000000000000048 0x20800000000000000000000008a := by
  exact walk_sound 95 _ _ _ _ 0x179e248081b1a8588f1230f18206879a1a20e1a5a204ad40518b23c40e1c1e206323e40c991e20fb028385af2a58b1c2034f9b206d7901624e1d1a6cb1012b10b3683c588465caa46844733465d1162034d1b2e70e12686060a 0 (by decide +kernel) 105
private theorem h67 : ¬Fits 105 0x1b3ffffffffffffffffffffff00 0x3fc000000000000000000000000 0x256a4000000000000000000004a 0x20800000000000000000000008a := by
  exact walk_sound 95 _ _ _ _ 0x5e44d8c60648a3182ce2014598151e9c69b3c4108b426060a36bc82f66306996040db0183c731324d01d163901b1824d2f183c6994424caf2a450b22c6ceb13630e9e122c8323a40ab32e459252471a111c24532363909e3e2c7ab4a650b124345334060f14504868b3c6471a4c41a0a1e30488 0 (by decide +kernel) 105
private theorem h68 : ¬Fits 105 0x1b3ffffffffffffffffffffff00 0x3fc000000000000000000000000 0x244800000000000000000000048 0x21840000000000000000000008e := by
  exact walk_sound 95 _ _ _ _ 0xb98b42c51a1c18b100b24c4f134245295183d99c1e7862e2a4088a5e7c8b0443cbb1202c5323c50eb1244062c2268bac2c4103420304b04044c1f2a4141634718942435719263900c3cc098d306c7985e5469b5c6110b12293895650a9a5c4879e2640c2c183c48b5c58a9e303069c3634e2c263c4a124b8d2c322c508 0 (by decide +kernel) 105
private theorem h69 : ¬Fits 105 0x1b3ffffffffffffffffffffff20 0x3fc000000000000000000000000 0x244800000000000000000000048 0x20800000000000000000000008a := by
  apply split (p:=5) (by decide)
  · intro bit; exact h66
  · intro e0 bit; exact h67
  · intro e0 e1 bit; exact h68
private theorem h70 : ¬Fits 105 0x1bbffffffffffffffffffffff20 0x3fc000000000000000000000000 0x244800000000000000000000000 0x20800000000000000000000008a := by
  apply split (p:=99) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h69
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h71 : ¬Fits 105 0x1bbffffffffffffffffffffff60 0x3fc000000000000000000000000 0x244800000000000000000000000 0x200000000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h60
  · intro e0 bit; exact h65
  · intro e0 e1 bit; exact h70
private theorem h72 : ¬Fits 105 0x1bfffffffffffffffffffffff60 0x3fc000000000000000000000000 0x244800000000000000000000000 0x200000000000000000000000008 := by
  apply split (p:=98) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h71
private theorem h73 : ¬Fits 105 0x1bbffffffffffffffffffffff00 0x3ffff8000000000000000000000 0x240000000000000000000000090 0x204000000000000000000000008 := by
  exact walk_sound 96 _ _ _ _ 0xb2f424871b464449c3e34d292e406201a68d0924b4b8c3ac890f10c19154644f9c46b8915147108c3aa0a0d407cd971230b9b468880e3068e1d3cacd131e64c8e3cbc7924494c9d3e84b0b 0 (by decide +kernel) 105
private theorem h74 : ¬Fits 105 0x1bbffffffffffffffffffffff00 0x3fff00000000000000000000000 0x252000000000000000000000094 0x204000000000000000000000008 := by
  exact walk_sound 96 _ _ _ _ 0x206c81c148191a366181e2230f8c307479e3c7470916bce1a46b9a121470d8c386d70b20246b0404891f402471b442d0342424eae222862b385591c285cc8f142ce1c18616151c24db43264c165c68688 0 (by decide +kernel) 105
private theorem h75 : ¬Fits 105 0x1bbffffffffffffffffffffff00 0x3fff00000000000000000000000 0x240000000000000000000000090 0x214200000000000000000000008 := by
  exact walk_sound 96 _ _ _ _ 0x5d231526490a34707a7305909e242c6a52c60c1d262903124346242c5518d3c5d2151c40a9a2678f0850ac90a6258609 0 (by decide +kernel) 105
private theorem h76 : ¬Fits 105 0x1bbffffffffffffffffffffff20 0x3fff00000000000000000000000 0x240000000000000000000000090 0x204000000000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h73
  · intro e0 bit; exact h74
  · intro e0 e1 bit; exact h75
private theorem h77 : ¬Fits 105 0x1b3ffffffffffffffffffffff00 0x3ffe00000000000000000000000 0x249000000000000000000000092 0x204000000000000000000000048 := by
  exact walk_sound 95 _ _ _ _ 0xe343cd8d3a6080a1a70fb1102993440519a0207cf203c3840b2c64ba442493931a28b8f2c60b0d14796921620629404899d4028731426990e168d810143569e2a8879d30d080d148879d3c5868a40b5a0e1620b9c3258d976460609 0 (by decide +kernel) 105
private theorem h78 : ¬Fits 105 0x1a3fffffffffffffffffffffe00 0x3fffc0000000000000000000000 0x25b480000000000000000000096 0x204000000000000000000000068 := by
  exact walk_sound 93 _ _ _ _ 0xd0d0c388050e3064b9e684050f5e80b9f42452951a29034247ce26462c709 0 (by decide +kernel) 105
private theorem h79 : ¬Fits 105 0x1a3fffffffffffffffffffffe00 0x3fc000000000000000000000000 0x25b5b4800000000000000000096 0x204000000000000000000000068 := by
  exact walk_sound 93 _ _ _ _ 0x1931423ce1b2430b99245980f1441796662c70d32707995e449233eb909a587ca172e5450d5a606993a3071528612b01e30809 0 (by decide +kernel) 105
private theorem h80 : ¬Fits 105 0x1a3fffffffffffffffffffffe00 0x3fc000000000000000000000000 0x25b480000000000000000000096 0x206040000000000000000000068 := by
  exact walk_sound 93 _ _ _ _ 0x2f5c7871d1a98a153a7c68c3e6868b60688924038b9524717921a2d0321a292942a7481a2c40db11c306a03ec458c3cbc6331c3453414acf8f52585341838589 0 (by decide +kernel) 105
private theorem h81 : ¬Fits 105 0x1a3ffffffffffffffffffffff00 0x3fc000000000000000000000000 0x25b480000000000000000000096 0x204000000000000000000000068 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h78
  · intro e0 bit; exact h79
  · intro e0 e1 bit; exact h80
private theorem h82 : ¬Fits 105 0x1b3ffffffffffffffffffffff00 0x3fc000000000000000000000000 0x25b480000000000000000000096 0x204000000000000000000000048 := by
  apply split (p:=100) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h81
private theorem h83 : ¬Fits 105 0x1b3ffffffffffffffffffffff00 0x3fc000000000000000000000000 0x249000000000000000000000092 0x21420000000000000000000004a := by
  exact walk_sound 95 _ _ _ _ 0x5ed0b8e32746954440b221c7ce0d16b49962844b8b5e4cb975a4858a1eb8e8f3a7478d1c64d1442bd98f182842c3a44e9c223591b208ce0e1ab8f945c5878a1070d933c91a0e1a818331e617135c2060a16c8d8d386c68f1a68e8e2e5c90b40516951e205193e38f991e28d9622555942470d304040609 0 (by decide +kernel) 105
private theorem h84 : ¬Fits 105 0x1b3ffffffffffffffffffffff20 0x3fc000000000000000000000000 0x249000000000000000000000092 0x204000000000000000000000048 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h77
  · intro e0 bit; exact h82
  · intro e0 e1 bit; exact h83
private theorem h85 : ¬Fits 105 0x1bbffffffffffffffffffffff20 0x3fc000000000000000000000000 0x249000000000000000000000092 0x204000000000000000000000008 := by
  apply split (p:=99) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h84
private theorem h86 : ¬Fits 105 0x1bbffffffffffffffffffffff20 0x3fc000000000000000000000000 0x240000000000000000000000090 0x20c100000000000000000000008 := by
  exact walk_sound 97 _ _ _ _ 0x2b2e84eac3a391116874b90607879b3e445b33050c085e2c88e587ca1f2288c24284470d60bcb951aace903ecc90e18c0f144671713202d79b28808ae3e697961e3901b22653151c7970f603460b107171c1e7cd8c5c8488834c4b902e7871b2884f92303c29f58505a02cac7ac384468a 0 (by decide +kernel) 105
private theorem h87 : ¬Fits 105 0x1bbffffffffffffffffffffff60 0x3fc000000000000000000000000 0x240000000000000000000000090 0x204000000000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h76
  · intro e0 bit; exact h85
  · intro e0 e1 bit; exact h86
private theorem h88 : ¬Fits 105 0x1bfffffffffffffffffffffff60 0x3fc000000000000000000000000 0x240000000000000000000000000 0x204000000000000000000000008 := by
  apply split (p:=98) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h87
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h89 : ¬Fits 105 0x1bfffffffffffffffffffffffe0 0x3fc000000000000000000000000 0x240000000000000000000000000 0x200000000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h59
  · intro e0 bit; exact h72
  · intro e0 e1 bit; exact h88
private theorem h90 : ¬Fits 105 0x1bbffffffffffffffffffffff00 0x3dffef000000000000000000000 0x264000000000000000000000000 0x200000000000000000000000088 := by
  exact walk_sound 96 _ _ _ _ 0xeae3c410934e4868e3474e8a48a89111070f1e1485810228c91d2ab0d08127c9b2465111e624c82854514aa285491b3e6ce281ab11aa68c0c0c 0 (by decide +kernel) 105
private theorem h91 : ¬Fits 105 0x1bbffffffffffffffffffffff00 0x3dfbc0000000000000000000000 0x26d900000000000000000000000 0x200000000000000000000000088 := by
  exact walk_sound 96 _ _ _ _ 0x1d66886181c64e921e65920288103026345292c60cab2c44f8e425c896586d42c3e28689 0 (by decide +kernel) 105
private theorem h92 : ¬Fits 105 0x1bbffffffffffffffffffffff00 0x3dfbc0000000000000000000000 0x264000000000000000000000000 0x20800000000000000000000008a := by
  exact walk_sound 96 _ _ _ _ 0x2d48787ad3a40f211a2c61e1a64f0b42d0690148c89638418211e90b0d18d10114c5071d3cbc78c1621a1d343879a3840f16663850b186cd9022888a7282c41d2c399901435a313c44f95684058a3e707235e445884048c2322897b420350a25e78789 0 (by decide +kernel) 105
private theorem h93 : ¬Fits 105 0x1bbffffffffffffffffffffff40 0x3dfbc0000000000000000000000 0x264000000000000000000000000 0x200000000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h90
  · intro e0 bit; exact h91
  · intro e0 e1 bit; exact h92
private theorem h94 : ¬Fits 105 0x1bbffffffffffffffffffffff40 0x3c7800000000000000000000000 0x277200000000000000000000000 0x200000000000000000000000088 := by
  exact walk_sound 97 _ _ _ _ 0xa9c144912b281859d18645311a3892b2a199a02ea08192aa8a121e459202088a26225490830cce934a40b9e403459b3a4cd2726504163448eaa283d01d50c48a42e6d1312820609 0 (by decide +kernel) 105
private theorem h95 : ¬Fits 105 0x1bbfffffffffffffffffffffb40 0x3c7f1e000000000000000000000 0x264000000000000000000000000 0x21000000000000000000000008c := by
  exact walk_sound 96 _ _ _ _ 0x189c28750091c9502042210311e24609346c79d343861d2278c0f3cbc789161929a2868b151cb4f95445498b0c7ce1f1868b130c5902f683c5883678e0952a8a8c66849282a38f9c5e8498d 0 (by decide +kernel) 105
private theorem h96 : ¬Fits 105 0x1bbfffffffffffffffffffffb40 0x3c7800000000000000000000000 0x264990000000000000000000000 0x21000000000000000000000008c := by
  exact walk_sound 96 _ _ _ _ 0x191e303c82d3c41098183442e324c720187d7911a2d60d308059f38344222654832223132e26b0c192054618647491e2c54b2f222058e66c511f1a8109a545058e4e3cc964c5081b363d1b12220609 0 (by decide +kernel) 105
private theorem h97 : ¬Fits 105 0x1bbfffffffffffffffffffffb40 0x3c7800000000000000000000000 0x264000000000000000000000000 0x21084000000000000000000008c := by
  exact walk_sound 96 _ _ _ _ 0x325658a9e34384a2284d10c1eace11626890d5e788965c506095a90823387460f16c981d1c3181d1e69a11183589c1e5cc1118898131c2589b2488e9e1c2d78f3070c14126d90e1a304333c41996285da10182d495284110c3e9da101c25a31464501e18517931234a2020bca0d3a7988f182c406 0 (by decide +kernel) 105
private theorem h98 : ¬Fits 105 0x1bbffffffffffffffffffffff40 0x3c7800000000000000000000000 0x264000000000000000000000000 0x21000000000000000000000008c := by
  apply split (p:=10) (by decide)
  · intro bit; exact h95
  · intro e0 bit; exact h96
  · intro e0 e1 bit; exact h97
private theorem h99 : ¬Fits 105 0x1bbffffffffffffffffffffff60 0x3c7800000000000000000000000 0x264000000000000000000000000 0x200000000000000000000000088 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h93
  · intro e0 bit; exact h94
  · intro e0 e1 bit; exact h98
private theorem h100 : ¬Fits 105 0x1bfffffffffffffffffffffff60 0x3c7800000000000000000000000 0x264000000000000000000000000 0x200000000000000000000000008 := by
  apply split (p:=98) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h99
private theorem h101 : ¬Fits 105 0x1bffffffffffffffffffffff760 0x3c0780000000000000000000000 0x264c80000000000000000000000 0x200000000000000000000000008 := by
  exact walk_sound 98 _ _ _ _ 0xb068c22cc6b23e6cd861a2442d18b11175870d8d5c88aa34664c0a1ad0f22504450d446122a24c048a1014d1f1e79513203c82a0aa99061470d913898e2a683460e 0 (by decide +kernel) 105
private theorem h102 : ¬Fits 105 0x1bffffffffffffffffffffff760 0x3c0000000000000000000000000 0x264cc9900000000000000000000 0x200000000000000000000000008 := by
  exact walk_sound 98 _ _ _ _ 0x407a2283cf242274d2734b959324a46aa288d28d529d12e30593a012c97ad1e946b11ab911c4664b15 0 (by decide +kernel) 105
private theorem h103 : ¬Fits 105 0x1bffffffffffffffffffffff760 0x3c0000000000000000000000000 0x264c80000000000000000000000 0x200400000000000000000000008 := by
  exact walk_sound 98 _ _ _ _ 0xc091b1a68c101c4d41d2284e90242191d206d61424712944ac8992102499f2a6cd901e74e124694893105ce9040988124cc0ba13c2048a 0 (by decide +kernel) 105
private theorem h104 : ¬Fits 105 0x1bfffffffffffffffffffffff60 0x3c0000000000000000000000000 0x264c80000000000000000000000 0x200000000000000000000000008 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h101
  · intro e0 bit; exact h102
  · intro e0 e1 bit; exact h103
private theorem h105 : ¬Fits 105 0x1bbffffffffffffffffffffff00 0x3c00000000000000000000000f0 0x27ffc8000000000000000000000 0x204000000000000000000000008 := by
  exact walk_sound 96 _ _ _ _ 0x2b3840da41438e9a1c80c8e12352163070c891844fb3203c41c2a7099e408d0b250449991c48b33645c80c6480a203a4040d645c99c324841a3c218321e3470b 0 (by decide +kernel) 105
private theorem h106 : ¬Fits 105 0x1bbffffffffffffffffffffff00 0x3c00000000000000000000000f0 0x277200000000000000000000000 0x20c100000000000000000000008 := by
  exact walk_sound 96 _ _ _ _ 0xc93182829723222da1a2684f0b1aa8e8e326098f5870798364880a18a0e943878612388089d663860b1080f933e50f9e207190e1e28ea11c70c911460c92663460b5684a1c404051e3a34eaf1e20daf20bc69b14cc5ab1c60f0f36b0b1c5c4851038747995450722603da0d1420609 0 (by decide +kernel) 105
private theorem h107 : ¬Fits 105 0x1bbffffffffffffffffffffff40 0x3c00000000000000000000000f0 0x277200000000000000000000000 0x204000000000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h105
  · intro e0 e1 bit; exact h106
private theorem h108 : ¬Fits 105 0x1bbffffffffffffffffffffff00 0x3c00000000000000000000000f0 0x26d900000000000000000000000 0x214200000000000000000000008 := by
  exact walk_sound 96 _ _ _ _ 0xd0f922a34eb134404253a4908f362911926806a348c880f682d61d2840fa13c245a13c24e32262c4193a38e2528352b31cc190b1228ea5207578f1669592682868c 0 (by decide +kernel) 105
private theorem h109 : ¬Fits 105 0x1bbffffffffffffffffffffff00 0x3c00000000000000000000000f0 0x264000000000000000000000000 0x21c708000000000000000000008 := by
  exact walk_sound 96 _ _ _ _ 0xd091822c8f1028a0a9640b4b14588892e4454530224cf1d28247a4608489d424d01426206b4344cc9f1c20eb324404b05e4888d347c98e608079e62448095e808222e8c98e1e7100f26a0a0e3e8588f142440b 0 (by decide +kernel) 105
private theorem h110 : ¬Fits 105 0x1bbffffffffffffffffffffff40 0x3c00000000000000000000000f0 0x264000000000000000000000000 0x214200000000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h108
  · intro e0 e1 bit; exact h109
private theorem h111 : ¬Fits 105 0x1bbffffffffffffffffffffff60 0x3c00000000000000000000000f0 0x264000000000000000000000000 0x204000000000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h107
  · intro e0 e1 bit; exact h110
private theorem h112 : ¬Fits 105 0x1bfffffffffffffffffffffff60 0x3c0000000000000000000000000 0x264000000000000000000000000 0x204000000000000000000000008 := by
  apply split (p:=98) (by decide)
  · intro bit; exact h111
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h113 : ¬Fits 105 0x1bfffffffffffffffffffffffe0 0x3c0000000000000000000000000 0x264000000000000000000000000 0x200000000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h100
  · intro e0 bit; exact h104
  · intro e0 e1 bit; exact h112
private theorem h114 : ¬Fits 105 0x1bffffffffffffffffffffffec0 0x3dfde0000000000000000000000 0x240000000000000000000000000 0x220000000000000000000000008 := by
  exact walk_sound 98 _ _ _ _ 0x2f343cea20e40d1d26792b4241c60c3490799505491d2ac4c8f5e34ba6423838b3ebcf906848b9a684470b5478c1e68385a444811931e2462028590a222d111c2c4878c388891f5a4c623368cf8d12194144648ba86448b10305d4b222511a2407ca8a 0 (by decide +kernel) 105
private theorem h115 : ¬Fits 105 0x1bdfffffffffffffffffffffe40 0x3dfbc0000000000000000000000 0x242400000000000000000000000 0x220000000000000000000000118 := by
  exact walk_sound 96 _ _ _ _ 0x58c979d243c4ac3650cb12430e1a187d5911a245b02854c172434e981a717121824a2f308589916299991c7908b1e58d9444b1a1118255982874d8f1881a15684468a34c8e913474889326871c2c4878a388c698643851c38511aa6854586 0 (by decide +kernel) 105
private theorem h116 : ¬Fits 105 0x1bdfffffffffffffffffffffe40 0x3de000000000000000000000000 0x246c48000000000000000000000 0x220000000000000000000000118 := by
  exact walk_sound 96 _ _ _ _ 0x2e3840ea11a61712183980e2e788a026b4b1016d03272854e9924390155a4c78b3a6578f205d6915e306a0546c686123cda2203cf165a487062678e06663c59e66c87333468814485ca98225859d3c30e1c201848d6688918325c7342c5cf3028304a9324d1b128350b4243830a 0 (by decide +kernel) 105
private theorem h117 : ¬Fits 105 0x1bdfffffffffffffffffffffe40 0x3de000000000000000000000000 0x242400000000000000000000000 0x22440000000000000000000011a := by
  exact walk_sound 96 _ _ _ _ 0x172342697172a68b0f1a2d8202470a212c486095c7889c384471e269ca0e2cbc7301a3058a5e6c6a03e5082e3640d9b2434c9d24cc809187cd9c22758921c74f0d32b4a0c36b4e9e1624506 0 (by decide +kernel) 105
private theorem h118 : ¬Fits 105 0x1bdfffffffffffffffffffffec0 0x3de000000000000000000000000 0x242400000000000000000000000 0x220000000000000000000000118 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h115
  · intro e0 bit; exact h116
  · intro e0 e1 bit; exact h117
private theorem h119 : ¬Fits 105 0x1bffffffffffffffffffffffec0 0x3de000000000000000000000000 0x242400000000000000000000000 0x220000000000000000000000008 := by
  apply split (p:=97) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h118
private theorem h120 : ¬Fits 105 0x1bdfffffffffffffffffffffe40 0x3dfbc0000000000000000000000 0x240000000000000000000000120 0x222200000000000000000000008 := by
  exact walk_sound 96 _ _ _ _ 0xb62bcd911ed0d922aa4a101c79721227ce10167ce0b3ec890e141910f305cc0e144912068446a1466182250c090b685c609 0 (by decide +kernel) 105
private theorem h121 : ¬Fits 105 0x1bdfffffffffffffffffffffe40 0x3de000000000000000000000000 0x244800000000000000000000122 0x222200000000000000000000008 := by
  exact walk_sound 96 _ _ _ _ 0x5ec59ad2c4910d608859f1a4589f1e848a3284070a5c6c81c3a3c733364cf0c42c888f16257a3205c5b32e4d00a1c5cc913c7880b44597131c2862d3c44b1e203892032b4a0f167caae2c44bae26bc60b14ac89936c090b3e818101a258af26545ad1e58f1f203961826598921c710103eb090e1628f23165d6151c60d0b32b8a1032716201430486 0 (by decide +kernel) 105
private theorem h122 : ¬Fits 105 0x1bdfffffffffffffffffffffe40 0x3de000000000000000000000000 0x240000000000000000000000120 0x226644000000000000000000008 := by
  exact walk_sound 96 _ _ _ _ 0x1295387502f424cb9e3a2c7973e390302a3482f2a7072d3038a97262c6af2c4908e44cc90b14b8d133e38f94584068b3c68595604871f5e4848a0c7cd14227c82b3250c2e243851c4634fb2264048c 0 (by decide +kernel) 105
private theorem h123 : ¬Fits 105 0x1bdfffffffffffffffffffffec0 0x3de000000000000000000000000 0x240000000000000000000000120 0x222200000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h120
  · intro e0 bit; exact h121
  · intro e0 e1 bit; exact h122
private theorem h124 : ¬Fits 105 0x1bffffffffffffffffffffffec0 0x3de000000000000000000000000 0x240000000000000000000000000 0x222200000000000000000000008 := by
  apply split (p:=97) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h123
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h125 : ¬Fits 105 0x1bfffffffffffffffffffffffc0 0x3de000000000000000000000000 0x240000000000000000000000000 0x220000000000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h114
  · intro e0 bit; exact h119
  · intro e0 e1 bit; exact h124
private theorem h126 : ¬Fits 105 0x1bdfffffffffffffffffffffe80 0x3cfcf0000000000000000000000 0x252000000000000000000000000 0x220000000000000000000000118 := by
  exact walk_sound 96 _ _ _ _ 0xb0d91626cb183a4048c5260924443461a3450bb0243048736708a11ebca0d1295892683c60a686881f3c7c5116658b934a5889f2ed088944b878a0e30d20187cd0e1465a103eb890e12d0a973e24fb4243519e687c88b 0 (by decide +kernel) 105
private theorem h127 : ¬Fits 105 0x1bdfffffffffffffffffffffe80 0x3c3c00000000000000000000000 0x25b480000000000000000000000 0x220000000000000000000000118 := by
  exact walk_sound 96 _ _ _ _ 0x8131f46cd91e1a259a21e48b1c1c299b22288918345cd9624286074248b1026747903ed088e5c84b9a60446201e646b41c2838b 0 (by decide +kernel) 105
private theorem h128 : ¬Fits 105 0x1bdfffffffffffffffffffffe80 0x3c3c00000000000000000000000 0x252000000000000000000000000 0x22880000000000000000000011c := by
  exact walk_sound 96 _ _ _ _ 0x2e4258d2a3650e9c1e257b23a446b03c391125c4c60f14bcf903c65712183cf935c48619623180e1a285b24249a152c74e091a318932e7d08c38c478d16d0f9642bc90c686071e1a7cb0d3cac809165ce0e2eb892f2c3c507 0 (by decide +kernel) 105
private theorem h129 : ¬Fits 105 0x1bdfffffffffffffffffffffec0 0x3c3c00000000000000000000000 0x252000000000000000000000000 0x220000000000000000000000118 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h126
  · intro e0 bit; exact h127
  · intro e0 e1 bit; exact h128
private theorem h130 : ¬Fits 105 0x1bffffffffffffffffffffffec0 0x3c3c00000000000000000000000 0x252000000000000000000000000 0x220000000000000000000000008 := by
  apply split (p:=97) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h129
private theorem h131 : ¬Fits 105 0x1bffffffffffffffffffffffec0 0x3c0000000000000000000000000 0x252520000000000000000000000 0x220000000000000000000000008 := by
  exact walk_sound 98 _ _ _ _ 0xb0f90346c58f6494d1c342c50e54789a366548235858eb3202858c32ccb1c2e5c8b138c9a272658b2c2250c3336415992868e110e2d81c266ce150c78c222a4838a54509955a4491b3050c2a263831a1e84a932281a10181c48d 0 (by decide +kernel) 105
private theorem h132 : ¬Fits 105 0x1bffffffffffffffffffffffec0 0x3c0000000000000000000000000 0x252000000000000000000000000 0x222200000000000000000000008 := by
  exact walk_sound 98 _ _ _ _ 0x2f68c8d1c26b8e10403ca33444511e447858c186910b30a0b1012b171a202c49942446963a40cad284460a667072326510891aa4b13426849018b8f11345890e346872364486891418531346c98d424cca03a487283450e9b1240e1c1c8da331c245061268f163ecc80f3868821664049f64488a02cc86091418587 0 (by decide +kernel) 105
private theorem h133 : ¬Fits 105 0x1bfffffffffffffffffffffffc0 0x3c0000000000000000000000000 0x252000000000000000000000000 0x220000000000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h130
  · intro e0 bit; exact h131
  · intro e0 e1 bit; exact h132
private theorem h134 : ¬Fits 105 0x1befffffffffffffffffffffd80 0x3cfe78000000000000000000000 0x240000000000000000000000240 0x231000000000000000000000008 := by
  exact walk_sound 96 _ _ _ _ 0x106488c90247508a2ea0a8e1aa8b9436b8a8e385c8af68406885c7891e3e49813203589d1a90e8e168da0f18217152c7d00e3c8c4341c2cf9c4638caf22717121634cb31c898181829599287110d108cba228405ae2a5109728319a23cc080c1478819246d90a5e306884450b9a6470707 0 (by decide +kernel) 105
private theorem h135 : ¬Fits 105 0x1befffffffffffffffffffffd80 0x3cf000000000000000000000000 0x240000000000000000000000240 0x231188000000000000000000008 := by
  exact walk_sound 96 _ _ _ _ 0xc4a152284cb43e3ca9b1c7118e0e31615288462b2e4cbae223838864c4f112c48d1f664440a1ac5696283589e1a68e8d1031616285cc931e5d20f2eb498c10298202668b113abc78a18d0d1136bc80d3a6c6331e2840756848a230548193a40ba6243878b 0 (by decide +kernel) 105
private theorem h136 : ¬Fits 105 0x1beffffffffffffffffffffff80 0x3cf000000000000000000000000 0x240000000000000000000000240 0x231000000000000000000000008 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h134
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h135
private theorem h137 : ¬Fits 105 0x1bfffffffffffffffffffffff80 0x3cf000000000000000000000000 0x240000000000000000000000000 0x231000000000000000000000008 := by
  apply split (p:=96) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h136
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h138 : ¬Fits 105 0x1bfffffffffffffffffffffff80 0x3c0000000000000000000000000 0x249000000000000000000000000 0x231000000000000000000000008 := by
  exact walk_sound 98 _ _ _ _ 0x149f4688d1b24b4d0d466850e26cce11427511d1a2cd9e22707a02e3858a12c9090346480f387461e1e74b8e1234a9b28750b31e30f191e7d98f1c24508647079a3c3072e3a54d1c243c515344c91e2ecc70a127908a1ac880c16b0d94346888c386c61e664478b306893466c0e0f447088c2a24407 0 (by decide +kernel) 105
private theorem h139 : ¬Fits 105 0x1bffffffffffffffffffffffe80 0x3c3c00000000000000000000000 0x240000000000000000000000000 0x239c40000000000000000000008 := by
  exact walk_sound 97 _ _ _ _ 0xa911d407181d1c255a02088c921c2d1172a70e111a84da4263878a22c4f92686cb95545070b5e48b9d2e3869a5c491341e2c607 0 (by decide +kernel) 105
private theorem h140 : ¬Fits 105 0x1bffffffffffffffffffffffe80 0x3c0000000000000000000000000 0x242400000000000000000000000 0x239c40000000000000000000008 := by
  exact walk_sound 97 _ _ _ _ 0xc8f123e7191c2460f8d182d09a288489b2e44e2c223058a5e74920323479d4640d28283c51b4034d332838c302a6d90e1a30389 0 (by decide +kernel) 105
private theorem h141 : ¬Fits 105 0x1bffffffffffffffffffffffe80 0x3c0000000000000000000000000 0x240000000000000000000000000 0x23bfdc400000000000000000008 := by
  exact walk_sound 97 _ _ _ _ 0x3164c4b9a346ca986488a171a64d8d366880a1c54d8d647c51c2050a8f168981830487963a4d017261c52a2e48e31263d496326d314201c48c 0 (by decide +kernel) 105
private theorem h142 : ¬Fits 105 0x1bfffffffffffffffffffffff80 0x3c0000000000000000000000000 0x240000000000000000000000000 0x239c40000000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h139
  · intro e0 bit; exact h140
  · intro e0 e1 bit; exact h141
private theorem h143 : ¬Fits 105 0x1bfffffffffffffffffffffffc0 0x3c0000000000000000000000000 0x240000000000000000000000000 0x231000000000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h137
  · intro e0 bit; exact h138
  · intro e0 e1 bit; exact h142
private theorem h144 : ¬Fits 105 0x1bfffffffffffffffffffffffe0 0x3c0000000000000000000000000 0x240000000000000000000000000 0x220000000000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h125
  · intro e0 bit; exact h133
  · intro e0 e1 bit; exact h143
private theorem h145 : ¬Fits 105 0x1bffffffffffffffffffffffff0 0x3c0000000000000000000000000 0x240000000000000000000000000 0x200000000000000000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h89
  · intro e0 bit; exact h113
  · intro e0 e1 bit; exact h144
private theorem h146 : ¬Fits 105 0x1fffffffffffffffffffffffff0 0x3c0000000000000000000000000 0x240000000000000000000000000 0x200000000000000000000000000 := by
  apply split (p:=102) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h145
private theorem h147 : ¬Fits 105 0x1fffffffffffffffffffffffff8 0x3c0000000000000000000000000 0x200000000000000000000000000 0x200000000000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h55
  · intro e0 bit; exact h146
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h148 : ¬Fits 105 0x1fffffffffffffffffffffffbc0 0x37fffec00000000000000000000 0x280000000000000000000000000 0x200000000000000000000000000 := by
  exact walk_sound 99 _ _ _ _ 0x4ad19993c80711447d2104088ea6361cb954c80eaf38388301884f0924611a11a94c0d3e693935cb0c0b0e750331a84e9a608d90b2c6cc1534a4e234a895a54094f14 0 (by decide +kernel) 105
private theorem h149 : ¬Fits 105 0x1fffffffffffffffffffffffbc0 0x37fb00000000000000000000000 0x280a00000000000000000000000 0x200000000000000000000000000 := by
  exact walk_sound 99 _ _ _ _ 0x2e341c7981a78d0d36cd7071a2441b1624e8b34b8689108caa35880f2a66354b16634c1c207d0ad3e98d254894b181cbcc973464809386471d683c488448c417544849b36c108d16ccd963a451941c2cb9e1a7590b2424f9f109d9101a60f9f642c6a0368d1120c9cc942ea8a922a988b45444989326cd32204902260444ab3e7ca94527d19b424c38c 0 (by decide +kernel) 105
private theorem h150 : ¬Fits 105 0x1ff7ffffffffffffffffffffac0 0x37fffb000000000000000000000 0x280000000000000000000000500 0x200800000000000000000000000 := by
  exact walk_sound 97 _ _ _ _ 0x9989e26809993cc08920e74d9154a8a9312c0f92327c7072e7cdad1c4079b663990f4485994467569b0e352975a787ab3c50c9b389491c186491a42c060e329162356ccb0b 0 (by decide +kernel) 105
private theorem h151 : ¬Fits 105 0x1ff7ffffffffffffffffffffac0 0x37fb00000000000000000000000 0x280000000000000000000000500 0x202808000000000000000000000 := by
  exact walk_sound 97 _ _ _ _ 0x756b268c99ad3e34c9f388549c20494a8324849e0e6978f1a75a335a8549a2cb5394605870c4a8038962bc4993838e9c3a50b0e245cf2e308c4ac6848806 0 (by decide +kernel) 105
private theorem h152 : ¬Fits 105 0x1ff7ffffffffffffffffffffbc0 0x37fb00000000000000000000000 0x280000000000000000000000500 0x200800000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h150
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h151
private theorem h153 : ¬Fits 105 0x1fffffffffffffffffffffffbc0 0x37fb00000000000000000000000 0x280000000000000000000000000 0x200800000000000000000000000 := by
  apply split (p:=95) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h152
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h154 : ¬Fits 105 0x1ffffffffffffffffffffffffc0 0x37fb00000000000000000000000 0x280000000000000000000000000 0x200000000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h148
  · intro e0 bit; exact h149
  · intro e0 e1 bit; exact h153
private theorem h155 : ¬Fits 105 0x1ebffffffffffffffffffffff40 0x376ec0000000000000000000000 0x294000000000000000000000000 0x2000000000000000000000000a0 := by
  exact walk_sound 97 _ _ _ _ 0x60707b02a498a11435a1724598141660f0b34c480d14306983e48e98203d093604869c2e6118e182599d2a78f0e126cd8c42d098b20ccf126854b1866585892840e18685849e685050c328899b6651a1a1a197181c7528e1e5cf0d2ca4a1118b8d1222bcc8d3c70a184e8d5b41a3c5153650ea11824c991e319911c98d1a227d816128d12b362c31d24ad3163e65892289c9ab2cad8183e9108f6068688 0 (by decide +kernel) 105
private theorem h156 : ¬Fits 105 0x1ebfffffffffffffffffffffe40 0x377760000000000000000000000 0x295280000000000000000000000 0x2000000000000000000000000a0 := by
  exact walk_sound 96 _ _ _ _ 0x1a5e6c83028490a0183501b3840f10624860b326081f3e6888e4a71a103a655aa4438609 0 (by decide +kernel) 105
private theorem h157 : ¬Fits 105 0x1ebfffffffffffffffffffffe40 0x376000000000000000000000000 0x297bd2800000000000000000000 0x2000000000000000000000000a0 := by
  exact walk_sound 96 _ _ _ _ 0x5e909973a38f32182869f3838caf2430e9518c870a167108c36b4b1342b501c5048b231a81110665858c1c18ead3c3922f18b868f286d3a140949974874a90527081944288963644c272c34709 0 (by decide +kernel) 105
private theorem h158 : ¬Fits 105 0x1ebfffffffffffffffffffffe40 0x376000000000000000000000000 0x295280000000000000000000000 0x2020000000000000000000000a0 := by
  exact walk_sound 96 _ _ _ _ 0x1832344459b3844d3220306a32651820168979220296992c786a064447ae407d58f208988c643458a12b91902c34d9d1860b911438f0f2c6c89e683c68b6660ba038347a2269490d38694a21838486 0 (by decide +kernel) 105
private theorem h159 : ¬Fits 105 0x1ebffffffffffffffffffffff40 0x376000000000000000000000000 0x295280000000000000000000000 0x2000000000000000000000000a0 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h156
  · intro e0 bit; exact h157
  · intro e0 e1 bit; exact h158
private theorem h160 : ¬Fits 105 0x1ebffffffffffffffffffffffc0 0x376000000000000000000000000 0x294000000000000000000000000 0x2000000000000000000000000a0 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h155
  · intro e0 bit; exact h159
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h161 : ¬Fits 105 0x1fbffffffffffffffffffffffc0 0x376000000000000000000000000 0x294000000000000000000000000 0x200000000000000000000000080 := by
  apply split (p:=100) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h160
private theorem h162 : ¬Fits 105 0x1ffffffffffffffffffffffffc0 0x376000000000000000000000000 0x294000000000000000000000000 0x200000000000000000000000000 := by
  apply split (p:=98) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h161
private theorem h163 : ¬Fits 105 0x1effffffffffffffffffffffec0 0x377760000000000000000000000 0x280000000000000000000000028 0x210000000000000000000000000 := by
  exact walk_sound 98 _ _ _ _ 0xe5e7c81f225cfa02628aaf3c5100e405c6120e849943a290b3223103026d19901c258b3505c886328049d481838c503caa03c4071a54d0a861460f9040747873eb898c30c8a165a4c51740499b42a186a82e48f175064a262654e0e6644c203a3961c447cb0b 0 (by decide +kernel) 105
private theorem h164 : ¬Fits 105 0x1edfffffffffffffffffffffe40 0x376ec0000000000000000000000 0x282800000000000000000000028 0x210000000000000000000000108 := by
  exact walk_sound 96 _ _ _ _ 0x1916c8f9d40187283648cb1223c4912e6cb1b665078c5a909a124786893861712166d891123cc2e3a58eb0223c9b33658d13666060a 0 (by decide +kernel) 105
private theorem h165 : ¬Fits 105 0x1edfffffffffffffffffffffe40 0x376000000000000000000000000 0x287850000000000000000000028 0x210000000000000000000000108 := by
  exact walk_sound 96 _ _ _ _ 0xc0b093050b11647099e30b480b1238e8d3258fad2251713662c48e18b4c1424c0b0f2a8583120350302474ab05eb9a26304cd9d202472f404ca212494b0d1c3121a2468f8b1aa4d153a6c80e128ce9b1c4cdb31e4460a 0 (by decide +kernel) 105
private theorem h166 : ¬Fits 105 0x1edfffffffffffffffffffffe40 0x376000000000000000000000000 0x282800000000000000000000028 0x21420000000000000000000010a := by
  exact walk_sound 96 _ _ _ _ 0xc0e9d22c0b0e3a2ca2d2e4cd991e2c89f28c890d1cc90106074a98644c70c14c0f103c7080f5c48a9c3a345a05e4478a5e6458e5868c22303458a3acc98c0cc100d4464a0f5880b19225078a487cd1d1a38e991c8d68f1418e2f406459d3848daf242cf991a7d5931c186201c5d00b3ca5a0b1e7cea25460609 0 (by decide +kernel) 105
private theorem h167 : ¬Fits 105 0x1edfffffffffffffffffffffec0 0x376000000000000000000000000 0x282800000000000000000000028 0x210000000000000000000000108 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h164
  · intro e0 bit; exact h165
  · intro e0 e1 bit; exact h166
private theorem h168 : ¬Fits 105 0x1effffffffffffffffffffffec0 0x376000000000000000000000000 0x282800000000000000000000028 0x210000000000000000000000000 := by
  apply split (p:=97) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h167
private theorem h169 : ¬Fits 105 0x1effffffffffffffffffffffec0 0x376000000000000000000000000 0x280000000000000000000000028 0x212100000000000000000000000 := by
  exact walk_sound 98 _ _ _ _ 0x282c848333c5d5324848d9e0e70e8712352942e615171e458ad2a4469e1a5979b22318a01c60d113ea0889202989e1e708b02a40517383cdb0244c60768748a23a7c80a3a646a14e4c88c168592520546993c30b1c241c7211a5508f3ccda1022249192261992267d00e54586333234586 0 (by decide +kernel) 105
private theorem h170 : ¬Fits 105 0x1efffffffffffffffffffffffc0 0x376000000000000000000000000 0x280000000000000000000000028 0x210000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h163
  · intro e0 bit; exact h168
  · intro e0 e1 bit; exact h169
private theorem h171 : ¬Fits 105 0x1ffffffffffffffffffffffffc0 0x376000000000000000000000000 0x280000000000000000000000000 0x210000000000000000000000000 := by
  apply split (p:=100) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h170
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h172 : ¬Fits 105 0x1ffffffffffffffffffffffffe0 0x376000000000000000000000000 0x280000000000000000000000000 0x200000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h154
  · intro e0 bit; exact h162
  · intro e0 e1 bit; exact h171
private theorem h173 : ¬Fits 105 0x1d7ffffffffffffffffffffff20 0x36fdb0000000000000000000000 0x2a8000000000000000000000000 0x200000000000000000000000050 := by
  exact walk_sound 97 _ _ _ _ 0x626c7a03a288302e507a11a64d0d24c8a8c1420f8d3074418323461d2098988207cb321430709507c9993c3051d624881c3844d1d208d0b21c2841c36a11131214788186d61e1c78f171a78f1c5ecc41b38bc70d228593146287163a6900c3e68f174ec07102a842b16654c1c36797182c6ca2934655263e8090b 0 (by decide +kernel) 105
private theorem h174 : ¬Fits 105 0x1d7ffffffffffffffffffffff20 0x36d800000000000000000000000 0x2ad500000000000000000000000 0x200000000000000000000000050 := by
  exact walk_sound 97 _ _ _ _ 0x527c99c3c3479e362d02d223c630424988e30392162231816286cb911e7508e2688b0f181441d286c9153cb878c1ca8fac4281820324119d287108d22710903498b0f1628db1383d11a683c99e5a40e8f406061f30b110b1064e9432989902c9cc20526d4341628689 0 (by decide +kernel) 105
private theorem h175 : ¬Fits 105 0x1d3ffffffffffffffffffffff00 0x37fec0000000000000000000000 0x2a80000000000000000000000aa 0x204000000000000000000000050 := by
  exact walk_sound 95 _ _ _ _ 0x323a40b09368848d387c49c664060f4448c201a49118505060a4274e0e3ccc78d122c8b03a787b0648078a6884c1f2ac878b1230d1f1a75a0d168598d366d1a214307232e50aa11e64f9e664c625225d0231828e9a148598f163519f6680808 0 (by decide +kernel) 105
private theorem h176 : ¬Fits 105 0x1d3ffffffffffffffffffffff00 0x36d800000000000000000000000 0x2a80000000000000000000000aa 0x214200000000000000000000052 := by
  exact walk_sound 95 _ _ _ _ 0x19ac304510c3a9c79460d11121a7959c243d9211e78d9216298b23c2c6313c3ceb3202c72f3c48e1c223921b225d7131c2c5235e8889c3a445282c5510a40d090e16256981a74d8d16818911e5d10e34b098f3cbc831182c4ab3850530344109f123d916204908944cc80d167118b38cc90f44ad0b23630508 0 (by decide +kernel) 105
private theorem h177 : ¬Fits 105 0x1d3ffffffffffffffffffffff20 0x36d800000000000000000000000 0x2a80000000000000000000000aa 0x204000000000000000000000050 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h175
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h176
private theorem h178 : ¬Fits 105 0x1d7ffffffffffffffffffffff20 0x36d800000000000000000000000 0x2a8000000000000000000000000 0x204000000000000000000000050 := by
  apply split (p:=98) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h177
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h179 : ¬Fits 105 0x1d7ffffffffffffffffffffffa0 0x36d800000000000000000000000 0x2a8000000000000000000000000 0x200000000000000000000000050 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h173
  · intro e0 bit; exact h174
  · intro e0 e1 bit; exact h178
private theorem h180 : ¬Fits 105 0x1dfffffffffffffffffffffffa0 0x36d800000000000000000000000 0x2a8000000000000000000000000 0x200000000000000000000000010 := by
  apply split (p:=99) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h179
private theorem h181 : ¬Fits 105 0x1dffffffffffffffffffffffea0 0x363600000000000000000000000 0x2aaa00000000000000000000000 0x200000000000000000000000010 := by
  exact walk_sound 98 _ _ _ _ 0x14af6264a942a68eb11e345850ea56945c84c222c5cf182c3c5a1381d7b336989115278a1d3e791b02460a0a1274f8d40bc90b3e547b41c297a0322ceb2163429b2e3598e40698a10a283a3285cd9a263cbb42a6d2151a2cfa1407501e2858ab3267cdaf2e2848c 0 (by decide +kernel) 105
private theorem h182 : ¬Fits 105 0x1dffffffffffffffffffffffea0 0x360000000000000000000000000 0x2aaaaa000000000000000000000 0x200000000000000000000000010 := by
  exact walk_sound 98 _ _ _ _ 0x19212671214166cc0b40c4c0d12c59195098e0f3e78ead1e346192c6d89a2a4538b22b4ab1522d6b11c9911e5e5859d3674587565c9a53a70ea8182598512a4ba548982b32444a10 0 (by decide +kernel) 105
private theorem h183 : ¬Fits 105 0x1dffffffffffffffffffffffea0 0x360000000000000000000000000 0x2aaa00000000000000000000000 0x202000000000000000000000010 := by
  exact walk_sound 98 _ _ _ _ 0x94f9f469991e1c2d419228869a384858c607491d3a2c51f4078524544458e12d0e8e3660590645091f16848222c2c48a4838d201684a202c2c4a24065215163d196623448a181d799207900b1c60f1134c480e1270f89407458a34c489a623c58e188c917424d0312830eb1428189d2868f921270e8e3ab89891640385 0 (by decide +kernel) 105
private theorem h184 : ¬Fits 105 0x1dfffffffffffffffffffffffa0 0x360000000000000000000000000 0x2aaa00000000000000000000000 0x200000000000000000000000010 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h181
  · intro e0 bit; exact h182
  · intro e0 e1 bit; exact h183
private theorem h185 : ¬Fits 105 0x1d7ffffffffffffffffffffff00 0x366c0000000000000000000006c 0x2bd400000000000000000000000 0x208000000000000000000000010 := by
  exact walk_sound 96 _ _ _ _ 0x5e7099c40346183c30dae1e444b03c40aaa26311b222211b2307861a3c34f981c247b2423ce222820e9e107d8111c3052d3050e221430ea1187569214359231a61696205cc9134d0b0a38c078c1070f0e42d060a2e81a111078f083ac880c1e790b1343448b 0 (by decide +kernel) 105
private theorem h186 : ¬Fits 105 0x1d7ffffffffffffffffffffff00 0x36000000000000000000000006c 0x2bd7a8000000000000000000000 0x208000000000000000000000010 := by
  exact walk_sound 96 _ _ _ _ 0x3136453a11e6cf8a36c480b1aa8d95347080a40c888e10a4b944428db116cd912123d0b26658b9c64888a92a4ce99243c40d586869f3c2c8323a4d2b124344a11c50e913e491951c24d992269310242050c 0 (by decide +kernel) 105
private theorem h187 : ¬Fits 105 0x1d7ffffffffffffffffffffff00 0x36000000000000000000000006c 0x2bd400000000000000000000000 0x20c100000000000000000000010 := by
  exact walk_sound 96 _ _ _ _ 0x66c4d965a6081d16559202484e8c1ab8c9338d061014c8e12407458e467518b34c8a8e14218992274f8f1cc4b944020eb0202c519423ce192028f171ec850d18b16b2607078d36297982280f8c206cc8d3ab09911474e0a3cb878c44796971a20589 0 (by decide +kernel) 105
private theorem h188 : ¬Fits 105 0x1d7ffffffffffffffffffffff80 0x36000000000000000000000006c 0x2bd400000000000000000000000 0x208000000000000000000000010 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h185
  · intro e0 bit; exact h186
  · intro e0 e1 bit; exact h187
private theorem h189 : ¬Fits 105 0x1d7ffffffffffffffffffffff00 0x366c0000000000000000000006c 0x2a8000000000000000000000000 0x218400000000000000000000010 := by
  exact walk_sound 96 _ _ _ _ 0x605ca9b5c7481c32485221c58d8f1ab8f8f2cc890d607499e26d090c1a218a02884b2a20306b33e44d341a29131243040b4c5c91d402869b3e34d32283c7323a390121e34c21246d9903ab49081470fb24444589 0 (by decide +kernel) 105
private theorem h190 : ¬Fits 105 0x1d7ffffffffffffffffffffff00 0x36000000000000000000000006c 0x2ad500000000000000000000000 0x218400000000000000000000010 := by
  exact walk_sound 96 _ _ _ _ 0x32405498b647070d526ca1b344478c506491f382481b3c24da4204860a688081c324461d3a30e31283449e3a787093cc490d3cc491e3a2c508 0 (by decide +kernel) 105
private theorem h191 : ¬Fits 105 0x1d7ffffffffffffffffffffff00 0x36000000000000000000000006c 0x2a8000000000000000000000000 0x21c708000000000000000000010 := by
  exact walk_sound 96 _ _ _ _ 0x19b23654c94246191922750081ec4a963e28f1b22205b03c40f1f28398182a7171124206323838da1183da2020698141c21a1c247d791207ce8b3cc488f1029a302c3c523284900f1ac100f405889016c4f933e6ce0e1e7ce1d1881a122028409 0 (by decide +kernel) 105
private theorem h192 : ¬Fits 105 0x1d7ffffffffffffffffffffff80 0x36000000000000000000000006c 0x2a8000000000000000000000000 0x218400000000000000000000010 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h189
  · intro e0 bit; exact h190
  · intro e0 e1 bit; exact h191
private theorem h193 : ¬Fits 105 0x1d7ffffffffffffffffffffffa0 0x36000000000000000000000006c 0x2a8000000000000000000000000 0x208000000000000000000000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h188
  · intro e0 e1 bit; exact h192
private theorem h194 : ¬Fits 105 0x1dfffffffffffffffffffffffa0 0x360000000000000000000000000 0x2a8000000000000000000000000 0x208000000000000000000000010 := by
  apply split (p:=99) (by decide)
  · intro bit; exact h193
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h195 : ¬Fits 105 0x1dfffffffffffffffffffffffe0 0x360000000000000000000000000 0x2a8000000000000000000000000 0x200000000000000000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h180
  · intro e0 bit; exact h184
  · intro e0 e1 bit; exact h194
private theorem h196 : ¬Fits 105 0x1ffffffffffffffffffffffffe0 0x360000000000000000000000000 0x2a8000000000000000000000000 0x200000000000000000000000000 := by
  apply split (p:=101) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h195
private theorem h197 : ¬Fits 105 0x1dffffffffffffffffffffffb80 0x37ffffb00000000000000000000 0x280000000000000000000000014 0x220000000000000000000000000 := by
  exact walk_sound 97 _ _ _ _ 0x456a94e608162ea14962494b985a946202c44fa20ebc91046549973684f94 0 (by decide +kernel) 105
private theorem h198 : ¬Fits 105 0x1dffffffffffffffffffffffb80 0x37fec0000000000000000000000 0x280a00000000000000000000014 0x220000000000000000000000000 := by
  exact walk_sound 97 _ _ _ _ 0x9111e7d5b4627d318426d1a62cc4b9c404842168c4f963085790585090e3a906af5a6ce1a42a4c2c2838b9e38c8c1b347ce1232944ad625840c 0 (by decide +kernel) 105
private theorem h199 : ¬Fits 105 0x1dffffffffffffffffffffffb80 0x37fec0000000000000000000000 0x280000000000000000000000014 0x220880000000000000000000000 := by
  exact walk_sound 97 _ _ _ _ 0x3e9d59b167d11a36b4b9c46ace101c84d2b4680c234a695142030fb466a4f9c24855903460a153a8109234413a02e50d174438608 0 (by decide +kernel) 105
private theorem h200 : ¬Fits 105 0x1dfffffffffffffffffffffff80 0x37fec0000000000000000000000 0x280000000000000000000000014 0x220000000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h197
  · intro e0 bit; exact h198
  · intro e0 e1 bit; exact h199
private theorem h201 : ¬Fits 105 0x1d5fffffffffffffffffffffe80 0x37b7b0000000000000000000000 0x28a000000000000000000000014 0x220000000000000000000000154 := by
  exact walk_sound 95 _ _ _ _ 0xb4d91368078d3a6891d625050e3a44b1b2488ba42c406333e559141c94f2f46345874c7881d482889c3e28caa283861e2260f9e2a48c1638a07911a1ceb45a94e143670b9628295a138749181474b25244062764cd79d6068fad3850e9a407d5923e5880a6254b293c54c204a70709 0 (by decide +kernel) 105
private theorem h202 : ¬Fits 105 0x1d5fffffffffffffffffffffe80 0x37b000000000000000000000000 0x28a8a0000000000000000000014 0x220000000000000000000000154 := by
  exact walk_sound 95 _ _ _ _ 0x1831383c82e2c48b2824505af4449017281cf8f585880c466879658503985e3d8871a2c4b14234d9f1c2d71d1eb4b0e3eb078b1270a163a5d9333278d2030348a95e75312329881a283069152bcca01c6522d3448ca242709235cc8c2c183880a 0 (by decide +kernel) 105
private theorem h203 : ¬Fits 105 0x1d5ffffffffffffffffffffff80 0x37b000000000000000000000000 0x28a000000000000000000000014 0x220000000000000000000000154 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h201
  · intro e0 bit; exact h202
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h204 : ¬Fits 105 0x1ddffffffffffffffffffffff80 0x37b000000000000000000000000 0x28a000000000000000000000014 0x220000000000000000000000110 := by
  apply split (p:=99) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h203
private theorem h205 : ¬Fits 105 0x1dfffffffffffffffffffffff80 0x37b000000000000000000000000 0x28a000000000000000000000014 0x220000000000000000000000000 := by
  apply split (p:=97) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h204
private theorem h206 : ¬Fits 105 0x1d7fffffffffffffffffffffd80 0x37bbd8000000000000000000000 0x280000000000000000000000054 0x228800000000000000000000000 := by
  exact walk_sound 96 _ _ _ _ 0x42d19ad2e9091f2e78a1c1865031388d11b5a486104274d313ebcf183668f172c80a12188489c447ce9c4a50b215e68508 0 (by decide +kernel) 105
private theorem h207 : ¬Fits 105 0x1d7fffffffffffffffffffffd80 0x37b000000000000000000000000 0x281400000000000000000000054 0x228800000000000000000000000 := by
  exact walk_sound 96 _ _ _ _ 0xb102036398a0221c6313c3509c1a3d71b2c7590f1a2d619287c69f2eb0a101ec4e8e32c080d3e6869c584470b0e6cf0d684058a62909981678a2f2a2c79b3c3d69c5a2c88d306859e402c6a03e34c2c262c62126b4a0b40b511a5c4ca98363858f141d79e225ce8f34c8a0b1ad089336cc68f40cc90c1470c9138c480e4289a123a6589f142c388 0 (by decide +kernel) 105
private theorem h208 : ¬Fits 105 0x1d7fffffffffffffffffffffd80 0x37b000000000000000000000000 0x280000000000000000000000054 0x229944000000000000000000000 := by
  exact walk_sound 96 _ _ _ _ 0x70f325a749a0422069b32409315c7488a58509b23c4063038510155a5070f106d9a0248469e304870b687c79940406b42e60ba632405ab4458d1e2428da41465493222c407 0 (by decide +kernel) 105
private theorem h209 : ¬Fits 105 0x1d7ffffffffffffffffffffff80 0x37b000000000000000000000000 0x280000000000000000000000054 0x228800000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h206
  · intro e0 bit; exact h207
  · intro e0 e1 bit; exact h208
private theorem h210 : ¬Fits 105 0x1dfffffffffffffffffffffff80 0x37b000000000000000000000000 0x280000000000000000000000014 0x228800000000000000000000000 := by
  apply split (p:=99) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h209
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h211 : ¬Fits 105 0x1dfffffffffffffffffffffffc0 0x37b000000000000000000000000 0x280000000000000000000000014 0x220000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h200
  · intro e0 bit; exact h205
  · intro e0 e1 bit; exact h210
private theorem h212 : ¬Fits 105 0x1dbffffffffffffffffffffff00 0x36fdb0000000000000000000000 0x294000000000000000000000014 0x220000000000000000000000088 := by
  exact walk_sound 96 _ _ _ _ 0x2f3c7c72f2e3cd191c285b02260f0e3ebc98b189cd1444c890c38a59931459111505051a36c508d1621998226908c1cc8e973668a0d16b50153c7068b30648b220305222668e231820fb1203d933423cd2e263901f6484909 0 (by decide +kernel) 105
private theorem h213 : ¬Fits 105 0x1dbffffffffffffffffffffff00 0x366c00000000000000000000000 0x29e500000000000000000000014 0x220000000000000000000000088 := by
  exact walk_sound 96 _ _ _ _ 0x2a50933406149c24810091c29a1f226cc911870d903894a8f142c932487c99f3638fb21e246293aacaaa26c460d125d09138a898e40847a22c256b41a28588 0 (by decide +kernel) 105
private theorem h214 : ¬Fits 105 0x1dbffffffffffffffffffffff00 0x366c00000000000000000000000 0x294000000000000000000000014 0x22880000000000000000000008a := by
  exact walk_sound 96 _ _ _ _ 0x315ecd598246cc121680e1f1845698228d70d26c4992325ca0e6060b1b5c3c68b1290b153e3ce8d445880c326c799604060d44c480b12297202291017664860d5e747212a306a3663c589387c6a36630830225cb98203899f3ec480e12750b03c3c508 0 (by decide +kernel) 105
private theorem h215 : ¬Fits 105 0x1dbffffffffffffffffffffff40 0x366c00000000000000000000000 0x294000000000000000000000014 0x220000000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h212
  · intro e0 bit; exact h213
  · intro e0 e1 bit; exact h214
private theorem h216 : ¬Fits 105 0x1dfffffffffffffffffffffff40 0x366c00000000000000000000000 0x294000000000000000000000014 0x220000000000000000000000000 := by
  apply split (p:=98) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h215
private theorem h217 : ¬Fits 105 0x1dffffffffffffffffffffffe40 0x363600000000000000000000000 0x295280000000000000000000014 0x220000000000000000000000000 := by
  exact walk_sound 97 _ _ _ _ 0xf3020bd0154e70814463c5a5285ce9e14356233084b9116310992a887213e18c2d28286af426ce112ec05b11438609 0 (by decide +kernel) 105
private theorem h218 : ¬Fits 105 0x1dffffffffffffffffffffffe40 0x360000000000000000000000000 0x297bd2800000000000000000014 0x220000000000000000000000000 := by
  exact walk_sound 97 _ _ _ _ 0x28384ce1d183908f3248f8b3a6880a0c78e0e3a3d2161618e1228c980a18354172ca18112681820429c898427c790288d82b343c52a324509c0c2c62b2654aa62e48c1f28694122018689 0 (by decide +kernel) 105
private theorem h219 : ¬Fits 105 0x1dffffffffffffffffffffffe40 0x360000000000000000000000000 0x295280000000000000000000014 0x222200000000000000000000000 := by
  exact walk_sound 97 _ _ _ _ 0x6684b92145cf8f1c5cf933cc9a10143561e266ce1016c88953a38fb0242c506507c7a0228110d48c890e147510a30a0b8d3cc579a3a30589 0 (by decide +kernel) 105
private theorem h220 : ¬Fits 105 0x1dfffffffffffffffffffffff40 0x360000000000000000000000000 0x295280000000000000000000014 0x220000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h217
  · intro e0 bit; exact h218
  · intro e0 e1 bit; exact h219
private theorem h221 : ¬Fits 105 0x1dbffffffffffffffffffffff00 0x3600000000000000000000000d8 0x29e500000000000000000000014 0x224400000000000000000000000 := by
  exact walk_sound 96 _ _ _ _ 0x333e38b29204c69e2058f8d363100e2e7861f3c7060d16c8f1136c890e3674820624870914c8e943a6890f3a746256640689387c6202a4472362cce0e322c508 0 (by decide +kernel) 105
private theorem h222 : ¬Fits 105 0x1dbffffffffffffffffffffff00 0x3600000000000000000000000d8 0x294000000000000000000000014 0x22cd10000000000000000000000 := by
  exact walk_sound 96 _ _ _ _ 0x687d0a066c509142553131a3181d2878d881874f0c38b8989164191b2268d8c20bd19436bc90c16d11123854a10387471e604060812c5814223189b222cc9e2679a101239796287481f2a9c90e1874d8e387580c222440a 0 (by decide +kernel) 105
private theorem h223 : ¬Fits 105 0x1dbffffffffffffffffffffff40 0x3600000000000000000000000d8 0x294000000000000000000000014 0x224400000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h221
  · intro e0 e1 bit; exact h222
private theorem h224 : ¬Fits 105 0x1dfffffffffffffffffffffff40 0x360000000000000000000000000 0x294000000000000000000000014 0x224400000000000000000000000 := by
  apply split (p:=98) (by decide)
  · intro bit; exact h223
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h225 : ¬Fits 105 0x1dfffffffffffffffffffffffc0 0x360000000000000000000000000 0x294000000000000000000000014 0x220000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h216
  · intro e0 bit; exact h220
  · intro e0 e1 bit; exact h224
private theorem h226 : ¬Fits 105 0x1dffffffffffffffffffffffdc0 0x361b00000000000000000000000 0x280000000000000000000000014 0x231000000000000000000000000 := by
  exact walk_sound 98 _ _ _ _ 0x897a830485a22050e111a90b15228479a3c40b2928345885a74a1d2e3c8993445029203860a30cce13366090f467c8a52a410a040c478a16b4e8f3a7478e3e6c71a5c3c68b367c89c604861f623d81016888302430f8f3435a140c28e1f20997121abcc8e3068a063e7c7195c4830b4258d8b20b8ab016305202ec0d273c3c407 0 (by decide +kernel) 105
private theorem h227 : ¬Fits 105 0x1dffffffffffffffffffffffdc0 0x360000000000000000000000000 0x281400000000000000000000014 0x231000000000000000000000000 := by
  exact walk_sound 98 _ _ _ _ 0x1324388d81a221d8962a6cd0f202d91d2284ca42c3478a627481a383891a3a310b224386ac3e51234223111918c1a0f1c1c4283a44ca21440e1d18655921c34f912a7071f36a880b18788a72438e32202c5076874b243ac86871884d8d2c949101674d115ccd92b3c3d09b0e30a305c4c90d5cc8e9016ccd9236c490d1c28406 0 (by decide +kernel) 105
private theorem h228 : ¬Fits 105 0x1dffffffffffffffffffffffdc0 0x360000000000000000000000000 0x280000000000000000000000014 0x231188000000000000000000000 := by
  exact walk_sound 98 _ _ _ _ 0x1d18ad91d3268c196668db43e6450f2c68e0a326850c1a5cc8f2ed090a386c697384cf2d1a2860b38c4e90387088f3c786a13a34933164060e 0 (by decide +kernel) 105
private theorem h229 : ¬Fits 105 0x1dfffffffffffffffffffffffc0 0x360000000000000000000000000 0x280000000000000000000000014 0x231000000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h226
  · intro e0 bit; exact h227
  · intro e0 e1 bit; exact h228
private theorem h230 : ¬Fits 105 0x1dfffffffffffffffffffffffe0 0x360000000000000000000000000 0x280000000000000000000000014 0x220000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h211
  · intro e0 bit; exact h225
  · intro e0 e1 bit; exact h229
private theorem h231 : ¬Fits 105 0x1ffffffffffffffffffffffffe0 0x360000000000000000000000000 0x280000000000000000000000000 0x220000000000000000000000000 := by
  apply split (p:=101) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h230
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h232 : ¬Fits 105 0x1fffffffffffffffffffffffff0 0x360000000000000000000000000 0x280000000000000000000000000 0x200000000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h172
  · intro e0 bit; exact h196
  · intro e0 e1 bit; exact h231
private theorem h233 : ¬Fits 105 0x1efffffffffffffffffffffff10 0x31e78c000000000000000000000 0x2d0000000000000000000000000 0x200000000000000000000000020 := by
  exact walk_sound 98 _ _ _ _ 0x189c187cc902684b9046b09911c34c1a228d8942484f1c26b0c8910697181a78c8d2668d123a1159312615961a38c982a6d11528792082ac4b8a3a898a01825998208d8102640aa9347d09e4e7070b 0 (by decide +kernel) 105
private theorem h234 : ¬Fits 105 0x1efffffffffffffffffffffff10 0x31c600000000000000000000000 0x2d5a00000000000000000000000 0x200000000000000000000000020 := by
  exact walk_sound 98 _ _ _ _ 0x1c30299103ac07331a7cf19421199f1c5d00a1a2c42048c47886484b2e2058b1c2e2d5162a7ca203c391182a284b13e40c1f1c717141e20229284d0171c351a2544098b38709984a58696584cfb0302848c 0 (by decide +kernel) 105
private theorem h235 : ¬Fits 105 0x1ebffffffffffffffffffffff00 0x33de60000000000000000000000 0x2d00000000000000000000000b4 0x204000000000000000000000020 := by
  exact walk_sound 96 _ _ _ _ 0x6870723388070c5060a9e36388884a70ca25c4871c644d9b1203868b5a94913166cd8d1ec0e114245213144041b3840e32203cb9f209498a52b5a0e163108e2c7881d343c51c3c3103122285ae3040f311c4509a228591216212313e559166468689 0 (by decide +kernel) 105
private theorem h236 : ¬Fits 105 0x1ebffffffffffffffffffffff00 0x31c600000000000000000000000 0x2d00000000000000000000000b4 0x224400000000000000000000022 := by
  exact walk_sound 96 _ _ _ _ 0x588cb14167c8153a3c6343c4cf9d383868a628c91d36406983048db3203450964908a23e388233c28e2722387a13a8461d684c69d64b8c32382c488 0 (by decide +kernel) 105
private theorem h237 : ¬Fits 105 0x1ebffffffffffffffffffffff10 0x31c600000000000000000000000 0x2d00000000000000000000000b4 0x204000000000000000000000020 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h235
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h236
private theorem h238 : ¬Fits 105 0x1efffffffffffffffffffffff10 0x31c600000000000000000000000 0x2d0000000000000000000000000 0x204000000000000000000000020 := by
  apply split (p:=98) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h237
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h239 : ¬Fits 105 0x1efffffffffffffffffffffff90 0x31c600000000000000000000000 0x2d0000000000000000000000000 0x200000000000000000000000020 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h233
  · intro e0 bit; exact h234
  · intro e0 e1 bit; exact h238
private theorem h240 : ¬Fits 105 0x1e7fffffffffffffffffffffe90 0x31b180000000000000000000000 0x2db400000000000000000000000 0x200000000000000000000000060 := by
  exact walk_sound 97 _ _ _ _ 0xba728119ae2c3c68a46c54942635219287c88b648879730c07941cd0e143cace0c1ec4d1246c860d0e8591e1e74e9c1c31995263d196241c5292e58a201e707212c4c69f3428fab2830c991848dae18343a22488a115e691ae403c589 0 (by decide +kernel) 105
private theorem h241 : ¬Fits 105 0x1e7fffffffffffffffffffffe90 0x318000000000000000000000000 0x2dbdb4000000000000000000000 0x200000000000000000000000060 := by
  exact walk_sound 97 _ _ _ _ 0x1b5264910347c78e4e5ca164628f18262c39c4640d2d1c3d19f628ce9c145c38c386c51e625c59c5e4061b56712a33a9ce163a5c8b030c4c0a36b500e2878c162860c31143898d 0 (by decide +kernel) 105
private theorem h242 : ¬Fits 105 0x1e7fffffffffffffffffffffe90 0x318000000000000000000000000 0x2db400000000000000000000000 0x202000000000000000000000060 := by
  exact walk_sound 97 _ _ _ _ 0x2f328cfa22c5508c16c4f0f487510d1c10899266528c1684d9038cc70c1ab4b8f5c7498c5e9089c384059d42390331a2c60412c0e143c6c712403cc143e2cf13425c60e0874e1140cc80d3acc9331e384a934c89b41a2c5125e94e8b40787916048d1b66405af3e6d7901a10eb420897911a2461b3648fb32e3d1333c8199d186541622516a03c3cf94645c6905a6099e64506a742b998f182c507 0 (by decide +kernel) 105
private theorem h243 : ¬Fits 105 0x1e7ffffffffffffffffffffff90 0x318000000000000000000000000 0x2db400000000000000000000000 0x200000000000000000000000060 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h240
  · intro e0 bit; exact h241
  · intro e0 e1 bit; exact h242
private theorem h244 : ¬Fits 105 0x1efffffffffffffffffffffff90 0x318000000000000000000000000 0x2db400000000000000000000000 0x200000000000000000000000020 := by
  apply split (p:=99) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h243
private theorem h245 : ¬Fits 105 0x1e7ffffffffffffffffffffff00 0x33ff30000000000000000000000 0x2d000000000000000000000005a 0x208000000000000000000000020 := by
  exact walk_sound 96 _ _ _ _ 0xcd8964244d9d208889b1a2451d383cdb0683c49a3a40e341c3c40c6458e1120c8c9330ac88f1abce9334b890f3c7461a6834808149099730c8a966440b1f14757b41839022687c90b 0 (by decide +kernel) 105
private theorem h246 : ¬Fits 105 0x1e7ffffffffffffffffffffff00 0x339800000000000000000000000 0x2d5a0000000000000000000005a 0x208000000000000000000000020 := by
  exact walk_sound 96 _ _ _ _ 0x366c81c3e3859a62446975c4d92230949164068a0f18b90933c7858c326c7a15e4058d12c0d1444808252e3069d366889e623c688307c8343044d17202ca14305d3921620b9a1e8502c283048a 0 (by decide +kernel) 105
private theorem h247 : ¬Fits 105 0x1e7ffffffffffffffffffffff00 0x339800000000000000000000000 0x2d000000000000000000000005a 0x20c100000000000000000000020 := by
  exact walk_sound 96 _ _ _ _ 0x68bce893c2d61f223d8144044d9c225cc941824f9528845a1382c60d6274f0e1eb0c142aac99116ac99728b0b0f3074825564460b12c8f113a8471a3c4048b4c80c192024eb2242c60a6054b1b3c2c61a422ceb3223071b1468f8e44b880b36b48301a3159f28284b04038c9c263da162a70d8e187c9a02c3c48a3a6c71b68c870c3abda0f3c6d2a31a28588 0 (by decide +kernel) 105
private theorem h248 : ¬Fits 105 0x1e7ffffffffffffffffffffff80 0x339800000000000000000000000 0x2d000000000000000000000005a 0x208000000000000000000000020 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h245
  · intro e0 bit; exact h246
  · intro e0 e1 bit; exact h247
private theorem h249 : ¬Fits 105 0x1e7fffffffffffffffffffffb80 0x318c60000000000000000000000 0x2d000000000000000000000005a 0x228800000000000000000000022 := by
  exact walk_sound 96 _ _ _ _ 0x1a1c1a70d911c947944278722684048c5248a93402d10b405c70c306081c683878910c4d933cd080e3e7481e624068962788b12a3cb22187588e2070fb04250407 0 (by decide +kernel) 105
private theorem h250 : ¬Fits 105 0x1e7fffffffffffffffffffffb80 0x318000000000000000000000000 0x2d0b4000000000000000000005a 0x228800000000000000000000022 := by
  exact walk_sound 96 _ _ _ _ 0x2f323cb202030c9d24848a32a3040e627491968448103c844215e4c70c0ec4e11467d00b0e8100c34b888d1058d925c48c9c1a5d71f169101e0e40da316796121e20709 0 (by decide +kernel) 105
private theorem h251 : ¬Fits 105 0x1e7fffffffffffffffffffffb80 0x318000000000000000000000000 0x2d000000000000000000000005a 0x2288a2000000000000000000022 := by
  exact walk_sound 96 _ _ _ _ 0xc8b202660e313644e913a2c7a83a40ea0123c6b23e48f9b384841d3e20e14221d19d26a088740bc98812358a220747a7244459d4230e9b101cfb4243c48e 0 (by decide +kernel) 105
private theorem h252 : ¬Fits 105 0x1e7ffffffffffffffffffffff80 0x318000000000000000000000000 0x2d000000000000000000000005a 0x228800000000000000000000022 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h249
  · intro e0 bit; exact h250
  · intro e0 e1 bit; exact h251
private theorem h253 : ¬Fits 105 0x1e7ffffffffffffffffffffff90 0x318000000000000000000000000 0x2d000000000000000000000005a 0x208000000000000000000000020 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h248
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h252
private theorem h254 : ¬Fits 105 0x1efffffffffffffffffffffff90 0x318000000000000000000000000 0x2d0000000000000000000000000 0x208000000000000000000000020 := by
  apply split (p:=99) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h253
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h255 : ¬Fits 105 0x1efffffffffffffffffffffffd0 0x318000000000000000000000000 0x2d0000000000000000000000000 0x200000000000000000000000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h239
  · intro e0 bit; exact h244
  · intro e0 e1 bit; exact h254
private theorem h256 : ¬Fits 105 0x1ffffffffffffffffffffffffd0 0x318000000000000000000000000 0x2d0000000000000000000000000 0x200000000000000000000000000 := by
  apply split (p:=100) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h255
private theorem h257 : ¬Fits 105 0x1f9fffffffffffffffffffffe50 0x307060000000000000000000000 0x2d6800000000000000000000000 0x200000000000000000000000180 := by
  exact walk_sound 97 _ _ _ _ 0xb0d8b647488c306c59a3a4860d5a808993a3069a3c34f30182c704387061f683059f662d632183452d3648f211c2ce9c248171416318a028b0a8f3ed072d622c68a4638b203e45031282cf943838c9b1accb0a081999e1e7971e1e719a0263189f3268f9b583089032c91925a8cf301e4599a1c7869334c070f66b0dab52511ad3244509 0 (by decide +kernel) 105
private theorem h258 : ¬Fits 105 0x1f9fffffffffffffffffffffe50 0x306000000000000000000000000 0x2d6d68000000000000000000000 0x200000000000000000000000180 := by
  exact walk_sound 97 _ _ _ _ 0x62787345a68904605ca203c3c59e4a5099d602c90c34506235a409a06040d1d3260727427030f222579e1e5cf9316610173ea098d183d6964a7cf1562cd89c28cd71122bd00e3ac8e95169159a4c111af262c90a 0 (by decide +kernel) 105
private theorem h259 : ¬Fits 105 0x1f9ffffffffffffffffffffff50 0x306000000000000000000000000 0x2d6800000000000000000000000 0x200000000000000000000000180 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h257
  · intro e0 bit; exact h258
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h260 : ¬Fits 105 0x1fdffffffffffffffffffffff50 0x306000000000000000000000000 0x2d6800000000000000000000000 0x200000000000000000000000100 := by
  apply split (p:=98) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h259
private theorem h261 : ¬Fits 105 0x1ffffffffffffffffffffffff50 0x306000000000000000000000000 0x2d6800000000000000000000000 0x200000000000000000000000000 := by
  apply split (p:=97) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h260
private theorem h262 : ¬Fits 105 0x1ffffffffffffffffffffffbf50 0x3000c0000000000000000000000 0x2d7ad0000000000000000000000 0x200000000000000000000000000 := by
  exact walk_sound 99 _ _ _ _ 0x6d00a50cc82456497b15a6080a10b99211854f0c161831242712164c5c51614c149930bcb983074a0a12c06860824ead5c78f9d4c50b2a564480f 0 (by decide +kernel) 105
private theorem h263 : ¬Fits 105 0x1ffffffffffffffffffffffbf50 0x300000000000000000000000000 0x2d7af5eb4000000000000000000 0x200000000000000000000000000 := by
  exact walk_sound 99 _ _ _ _ 0xd141a32d150f3eac2202ec89893cbc8152ec4d8a1241408222cda5209958a5eb983464cd8901e7d6941e7c62e5a7930a44c982336bce9c 0 (by decide +kernel) 105
private theorem h264 : ¬Fits 105 0x1ffffffffffffffffffffffbf50 0x300000000000000000000000000 0x2d7ad0000000000000000000000 0x200080000000000000000000000 := by
  exact walk_sound 99 _ _ _ _ 0x12ad5a6cb8a506951a302da194ebcd9a083161e5a98e8f5cb95a12680eb02c8d9b34a30493445130a084480d 0 (by decide +kernel) 105
private theorem h265 : ¬Fits 105 0x1ffffffffffffffffffffffff50 0x300000000000000000000000000 0x2d7ad0000000000000000000000 0x200000000000000000000000000 := by
  apply split (p:=14) (by decide)
  · intro bit; exact h262
  · intro e0 bit; exact h263
  · intro e0 e1 bit; exact h264
private theorem h266 : ¬Fits 105 0x1fbffffffffffffffffffffff10 0x3000000000000000000000000c0 0x2dfda0000000000000000000000 0x204000000000000000000000000 := by
  exact walk_sound 98 _ _ _ _ 0x3440859173c548173a352a82e387a52c5d2332a38bb12cc0da264407882e60b9032a4c1146913b23260f2e3c4d4962e6cf88082cf9c2e795931a3092c205900d66648a066345844261710107d59416309ab32bcf1c606081b288898b2239796287cd101884d113e98a0e1aacd103668791406c61c36b058e1a10509 0 (by decide +kernel) 105
private theorem h267 : ¬Fits 105 0x1fbfffffffffffffffffffffb10 0x300c000000000000000000000c0 0x2d6800000000000000000000000 0x20c100000000000000000000000 := by
  exact walk_sound 97 _ _ _ _ 0x5e6cc2042444192e40e1922204a34420bad2424caa2e8c68c5c7880d2a7c78e585c688305cdb01cc868812305b4686878d3064a8e1c68e0d306080942d098c16cd58e2e3d61c2068f8e1868d8f2eb8a8e127100e38b8809367961d1a2c404 0 (by decide +kernel) 105
private theorem h268 : ¬Fits 105 0x1fbfffffffffffffffffffffb10 0x3000000000000000000000000c0 0x2d6b5a000000000000000000000 0x20c100000000000000000000000 := by
  exact walk_sound 97 _ _ _ _ 0x40497a3208ce9026acc0b2274c973c94c92388970e48a4d27666159b442468c 0 (by decide +kernel) 105
private theorem h269 : ¬Fits 105 0x1fbfffffffffffffffffffffb10 0x3000000000000000000000000c0 0x2d6800000000000000000000000 0x20c930400000000000000000000 := by
  exact walk_sound 97 _ _ _ _ 0x149f588071750609915a607316080b90586089826449081ea0f912e6ca103a80aa12c40789 0 (by decide +kernel) 105
private theorem h270 : ¬Fits 105 0x1fbffffffffffffffffffffff10 0x3000000000000000000000000c0 0x2d6800000000000000000000000 0x20c100000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h267
  · intro e0 bit; exact h268
  · intro e0 e1 bit; exact h269
private theorem h271 : ¬Fits 105 0x1fbffffffffffffffffffffff50 0x3000000000000000000000000c0 0x2d6800000000000000000000000 0x204000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h266
  · intro e0 e1 bit; exact h270
private theorem h272 : ¬Fits 105 0x1ffffffffffffffffffffffff50 0x300000000000000000000000000 0x2d6800000000000000000000000 0x204000000000000000000000000 := by
  apply split (p:=98) (by decide)
  · intro bit; exact h271
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h273 : ¬Fits 105 0x1ffffffffffffffffffffffffd0 0x300000000000000000000000000 0x2d6800000000000000000000000 0x200000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h261
  · intro e0 bit; exact h265
  · intro e0 e1 bit; exact h272
private theorem h274 : ¬Fits 105 0x1e3ffffffffffffffffffffff00 0x30e180000000000000000000030 0x2fd000000000000000000000000 0x2100000000000000000000000c6 := by
  exact walk_sound 95 _ _ _ _ 0x62b4c9018d0a1140406973040b962428f2f262c7305ed0d1b2034e1e209589314398a02270d9c222cd1f1681a10242842d324cb9b202cb1a22798111630e1f166980e1860c8e5e3c688607892328d0b0818698183cd09881680f0b3ac080e407cf0c3cb89885c711b33434509 0 (by decide +kernel) 105
private theorem h275 : ¬Fits 105 0x1e3ffffffffffffffffffffff00 0x30c000000000000000000000030 0x2fdfa0000000000000000000000 0x2100000000000000000000000c6 := by
  exact walk_sound 95 _ _ _ _ 0x303c418922648f0a16c07143a28d9b1e2c6322c55120188198f147c82e2a310a62c8c7081aad011426888c42617131c351b13e799a1226900c1470e8c34ac88d163d7af2e447952a48bad223082e3848d302434e1e1a6c6b22030589 0 (by decide +kernel) 105
private theorem h276 : ¬Fits 105 0x1e3ffffffffffffffffffffff80 0x30c000000000000000000000030 0x2fd000000000000000000000000 0x2100000000000000000000000c6 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h274
  · intro e0 bit; exact h275
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h277 : ¬Fits 105 0x1ebffffffffffffffffffffff80 0x30c000000000000000000000030 0x2fd000000000000000000000000 0x210000000000000000000000084 := by
  apply split (p:=99) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h276
private theorem h278 : ¬Fits 105 0x1efffffffffffffffffffffff80 0x30c000000000000000000000030 0x2fd000000000000000000000000 0x210000000000000000000000000 := by
  apply split (p:=98) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h277
private theorem h279 : ¬Fits 105 0x1efffffffffffffffffffffff80 0x300000000000000000000000030 0x2fff40000000000000000000000 0x210000000000000000000000000 := by
  exact walk_sound 98 _ _ _ _ 0x10af422ce0e5064d1a2e4038c4860a17365461f2c84b921a2171f2258b921a5ca1342c141a683c709565c91c506099f4458da042ccd9f1e80f8f5e548145e68b9e344449f4a38c2e223039e3a38c2a223041350797a034aca133e48f9142608081a98e10386c6912c6c71c623c6874278418383c39d504879834259081a3058a 0 (by decide +kernel) 105
private theorem h280 : ¬Fits 105 0x1e6fffffffffffffffffffffd00 0x307830000000000000000000070 0x2fd000000000000000000000000 0x218400000000000000000000218 := by
  exact walk_sound 94 _ _ _ _ 0x171d1cc900c14bcb12347878a1ab09993a30c9a2238e2f22345ac4244c1d1c307173628f1d1430fb41e3591d1a78c8d1878d2c1838e1d1c4d618148112d323c588 0 (by decide +kernel) 105
private theorem h281 : ¬Fits 105 0x1e6fffffffffffffffffffffd00 0x301800000000000000000000070 0x2fdfa0000000000000000000000 0x218400000000000000000000218 := by
  exact walk_sound 94 _ _ _ _ 0x232864c1b1a20f0c66347a238357203a30b0b 0 (by decide +kernel) 105
private theorem h282 : ¬Fits 105 0x1e6fffffffffffffffffffffd00 0x301800000000000000000000070 0x2fd000000000000000000000000 0x21c70800000000000000000021c := by
  exact walk_sound 94 _ _ _ _ 0x172b68b8d8c2648b0a5a4c91f184192326bcc1634bc81114b8a923e34e923e5c88e1690a18326480f268999118b91122e887963a3c70c2a78697684c71d3a306b31e28588 0 (by decide +kernel) 105
private theorem h283 : ¬Fits 105 0x1e6fffffffffffffffffffffd80 0x301800000000000000000000070 0x2fd000000000000000000000000 0x218400000000000000000000218 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h280
  · intro e0 bit; exact h281
  · intro e0 e1 bit; exact h282
private theorem h284 : ¬Fits 105 0x1e7fffffffffffffffffffffd80 0x301800000000000000000000070 0x2fd000000000000000000000000 0x218400000000000000000000000 := by
  apply split (p:=96) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h283
private theorem h285 : ¬Fits 105 0x1e7fffffffffffffffffffffd80 0x300000000000000000000000070 0x2fd7e8000000000000000000000 0x218400000000000000000000000 := by
  exact walk_sound 96 _ _ _ _ 0x2ec8e113a5c80d30748244454a0e4268f8e32aca8f40b1797307058a 0 (by decide +kernel) 105
private theorem h286 : ¬Fits 105 0x1e7fffffffffffffffffffffd80 0x300000000000000000000000070 0x2fd000000000000000000000000 0x2194c2000000000000000000000 := by
  exact walk_sound 96 _ _ _ _ 0x1e4cd131734b9092228989f207cd9018b5692262d6992654c12163971e2090e101e1c69c626c82d30452211430f1e2478cb22828688 0 (by decide +kernel) 105
private theorem h287 : ¬Fits 105 0x1e7ffffffffffffffffffffff80 0x300000000000000000000000070 0x2fd000000000000000000000000 0x218400000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h284
  · intro e0 bit; exact h285
  · intro e0 e1 bit; exact h286
private theorem h288 : ¬Fits 105 0x1efffffffffffffffffffffff80 0x300000000000000000000000030 0x2fd000000000000000000000000 0x218400000000000000000000000 := by
  apply split (p:=99) (by decide)
  · intro bit; exact h287
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h289 : ¬Fits 105 0x1efffffffffffffffffffffffc0 0x300000000000000000000000030 0x2fd000000000000000000000000 0x210000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h278
  · intro e0 bit; exact h279
  · intro e0 e1 bit; exact h288
private theorem h290 : ¬Fits 105 0x1effffffffffffffffffffffdc0 0x301800000000000000000000030 0x2d0000000000000000000000000 0x231000000000000000000000000 := by
  exact walk_sound 98 _ _ _ _ 0xc56313c7cd31403909d163c42b3044f9826396961c7c6a23830cb1223440b0e9cd14464492234c4a901c38e201a819b11a3d099544061b643c6871029915205cc921c34d1e1c8c698222861e1c60f0c34bc90d38646985e4070a16d0e14347080b36804195e5078a606c9a23c28615224cd302230599384cc9a262922c243041f309498e347059a622c5342234386 0 (by decide +kernel) 105
private theorem h291 : ¬Fits 105 0x1effffffffffffffffffffffdc0 0x300000000000000000000000030 0x2d1680000000000000000000000 0x231000000000000000000000000 := by
  exact walk_sound 98 _ _ _ _ 0x1b646871740446963448e9b243852e2e4cf9c263d2332275411203059f60809a03c3d1252a3081a62610aa66b0e903c6090c2a818223094e1b24399a026b0d95306470b0c6cd0f34c0b0b0e28688 0 (by decide +kernel) 105
private theorem h292 : ¬Fits 105 0x1effffffffffffffffffffffdc0 0x300000000000000000000000030 0x2d0000000000000000000000000 0x231188000000000000000000000 := by
  exact walk_sound 98 _ _ _ _ 0x6072b68c072e3c619993eacb2b2444a9a525c91f1c74e901e78e923ca891118bd9132c3989b2880c8f0e2cb992c655112a31917287d1a00c28c1d20653131e2d89d1439315228108c38c080f161c40d 0 (by decide +kernel) 105
private theorem h293 : ¬Fits 105 0x1efffffffffffffffffffffffc0 0x300000000000000000000000030 0x2d0000000000000000000000000 0x231000000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h290
  · intro e0 bit; exact h291
  · intro e0 e1 bit; exact h292
private theorem h294 : ¬Fits 105 0x1efffffffffffffffffffffffd0 0x300000000000000000000000030 0x2d0000000000000000000000000 0x210000000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h289
  · intro e0 e1 bit; exact h293
private theorem h295 : ¬Fits 105 0x1ffffffffffffffffffffffffd0 0x300000000000000000000000000 0x2d0000000000000000000000000 0x210000000000000000000000000 := by
  apply split (p:=100) (by decide)
  · intro bit; exact h294
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h296 : ¬Fits 105 0x1fffffffffffffffffffffffff0 0x300000000000000000000000000 0x2d0000000000000000000000000 0x200000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h256
  · intro e0 bit; exact h273
  · intro e0 e1 bit; exact h295
private theorem h297 : ¬Fits 105 0x1ffffffffffffffffffffffff80 0x33de60000000000000000000000 0x280000000000000000000000000 0x240000000000000000000000000 := by
  exact walk_sound 99 _ _ _ _ 0x8989736488343454c282c386a72654a152c3cf9364447085068a1e384079a3c44f34282c41e382cc2b2c34f113aa900c141d41d2060f901ab8d9438b0a8d1890d943c645103e8c6b16840707205599b1e78d900e64d8e3858991148508e48b890c32689920ec1632282c41f668891e3e8d88e22a0d113e64b072c78e0c147cf0c46d078d44850a26880809 0 (by decide +kernel) 105
private theorem h298 : ¬Fits 105 0x1f7ffffffffffffffffffffff00 0x33ff30000000000000000000000 0x28a000000000000000000000000 0x240000000000000000000000048 := by
  exact walk_sound 97 _ _ _ _ 0x687870c2e748895064c1a624860a327c722604851b343d890163599e2460f122abc90c1290e321e24f2f20385a92e58e9e1424f9c1271412143099d3661a196268688 0 (by decide +kernel) 105
private theorem h299 : ¬Fits 105 0x1f7ffffffffffffffffffffff00 0x339800000000000000000000000 0x28f140000000000000000000000 0x240000000000000000000000048 := by
  exact walk_sound 97 _ _ _ _ 0x33404ceb1644471a4220faa1a41127387cda22049920226cf141854f143c5898c1029093667d20a2074d123a6078a1658e9730a4a0e30b89311e28609 0 (by decide +kernel) 105
private theorem h300 : ¬Fits 105 0x1f7ffffffffffffffffffffff00 0x339800000000000000000000000 0x28a000000000000000000000000 0x244800000000000000000000048 := by
  exact walk_sound 97 _ _ _ _ 0x171a4634ba51a516b240497922a61510262581c2470d0e1ac4c962ed0990122d81f227c8a42c386ae3844d2f262c71d684068914acf8f3e7590c124189a245d912127990f182d9972a7d18b42c870d5a5ca1a624069c3c2cc2c22344a03c747323030508 0 (by decide +kernel) 105
private theorem h301 : ¬Fits 105 0x1f7ffffffffffffffffffffff80 0x339800000000000000000000000 0x28a000000000000000000000000 0x240000000000000000000000048 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h298
  · intro e0 bit; exact h299
  · intro e0 e1 bit; exact h300
private theorem h302 : ¬Fits 105 0x1ffffffffffffffffffffffff80 0x339800000000000000000000000 0x28a000000000000000000000000 0x240000000000000000000000000 := by
  apply split (p:=99) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h301
private theorem h303 : ¬Fits 105 0x1ffffffffffffffffffffffff80 0x339800000000000000000000000 0x280000000000000000000000000 0x249000000000000000000000000 := by
  exact walk_sound 99 _ _ _ _ 0x132c2a7101b687489d2a5060a466499f46288192a58eac263058942c869f2091096524c60f5260b1c644c61e664070b1098d914c40e0e368472224ac88e102da213070b8e167c93220345194a48f301c454152c5c6191a3d09d323c41c5c3c60a3c58ea74040487 0 (by decide +kernel) 105
private theorem h304 : ¬Fits 105 0x1ffffffffffffffffffffffffc0 0x339800000000000000000000000 0x280000000000000000000000000 0x240000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h297
  · intro e0 bit; exact h302
  · intro e0 e1 bit; exact h303
private theorem h305 : ¬Fits 105 0x1ebfffffffffffffffffffffe40 0x337766000000000000000000000 0x294000000000000000000000000 0x2400000000000000000000000b4 := by
  exact walk_sound 96 _ _ _ _ 0x3cb8f116048b8e3e3049a3c2502d28445aa3454f171c4499c3c30a3022d058e12190202851010388049b50506112c847a85a507142c3c82a2e4911e3a8498d 0 (by decide +kernel) 105
private theorem h306 : ¬Fits 105 0x1ebfffffffffffffffffffffe40 0x336600000000000000000000000 0x296940000000000000000000000 0x2400000000000000000000000b4 := by
  exact walk_sound 96 _ _ _ _ 0x2b3a395191e70a1d2e48d30243830b286d31a3898c1442345a53848a11303909f2284c1016252182a68e8b1244b1524a0b091c7cf0e4070e2b1a3c50c 0 (by decide +kernel) 105
private theorem h307 : ¬Fits 105 0x1ebfffffffffffffffffffffe40 0x336600000000000000000000000 0x294000000000000000000000000 0x2424000000000000000000000b4 := by
  exact walk_sound 96 _ _ _ _ 0x2e5e8890636bd010168ca963e6c59314c0c933e8430e26798332434631404891f1e90b0c1cbc79834b480d40c078c14887181c806a268506232a58cb0342c309 0 (by decide +kernel) 105
private theorem h308 : ¬Fits 105 0x1ebffffffffffffffffffffff40 0x336600000000000000000000000 0x294000000000000000000000000 0x2400000000000000000000000b4 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h305
  · intro e0 bit; exact h306
  · intro e0 e1 bit; exact h307
private theorem h309 : ¬Fits 105 0x1efffffffffffffffffffffff40 0x336600000000000000000000000 0x294000000000000000000000000 0x240000000000000000000000024 := by
  apply split (p:=98) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h308
private theorem h310 : ¬Fits 105 0x1effffffffffffffffffffffd40 0x331980000000000000000000000 0x295280000000000000000000000 0x240000000000000000000000024 := by
  exact walk_sound 97 _ _ _ _ 0x2d526878d5864823183959c2284f12186cf903eb19110c205313e48d192c20c9e1095314222989e1c94b9238c46b41c3030b 0 (by decide +kernel) 105
private theorem h311 : ¬Fits 105 0x1effffffffffffffffffffffd40 0x330000000000000000000000000 0x2956a9400000000000000000000 0x240000000000000000000000024 := by
  exact walk_sound 97 _ _ _ _ 0x109828750061e5919b605060d367061c363c314604190e1a29392306199438316313474c16687481a3848e1a1e286ae384501d2634b9d1c694941e1840b 0 (by decide +kernel) 105
private theorem h312 : ¬Fits 105 0x1effffffffffffffffffffffd40 0x330000000000000000000000000 0x295280000000000000000000000 0x241200000000000000000000024 := by
  exact walk_sound 97 _ _ _ _ 0x10af627078e44649a1202099b3e38f31244069e1a58f11406d8101a28d231a6980d1e18f1e1c7cb91146d9243e3040b 0 (by decide +kernel) 105
private theorem h313 : ¬Fits 105 0x1efffffffffffffffffffffff40 0x330000000000000000000000000 0x295280000000000000000000000 0x240000000000000000000000024 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h310
  · intro e0 bit; exact h311
  · intro e0 e1 bit; exact h312
private theorem h314 : ¬Fits 105 0x1ebffffffffffffffffffffff00 0x3300000000000000000000000cc 0x29e500000000000000000000000 0x244800000000000000000000024 := by
  exact walk_sound 96 _ _ _ _ 0xc0f912a2d9a01c34f0f307471f384c48c5a7489c3e385a0462ce3026406082a68a1c1880b8d1c6cf0f36c090e10749b0243cea4408989e1a70d9216504af669881b2e48f2f1c246113e596151e8d1ac322c68a 0 (by decide +kernel) 105
private theorem h315 : ¬Fits 105 0x1ebffffffffffffffffffffff00 0x3300000000000000000000000cc 0x294000000000000000000000000 0x24d920000000000000000000024 := by
  exact walk_sound 96 _ _ _ _ 0x3230689314a64a165c808992c3d00a18889143e30f19283842d40746a13c84f0c1c3191e1a8190e22205b13634e9c183c59a404902f26345333e4920a344061e3244db0203c588606c69c364072f3c4ce12263c6314848db42c4501b1c6da0e2020589 0 (by decide +kernel) 105
private theorem h316 : ¬Fits 105 0x1ebffffffffffffffffffffff40 0x3300000000000000000000000cc 0x294000000000000000000000000 0x244800000000000000000000024 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h314
  · intro e0 e1 bit; exact h315
private theorem h317 : ¬Fits 105 0x1efffffffffffffffffffffff40 0x330000000000000000000000000 0x294000000000000000000000000 0x244800000000000000000000024 := by
  apply split (p:=98) (by decide)
  · intro bit; exact h316
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h318 : ¬Fits 105 0x1efffffffffffffffffffffffc0 0x330000000000000000000000000 0x294000000000000000000000000 0x240000000000000000000000024 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h309
  · intro e0 bit; exact h313
  · intro e0 e1 bit; exact h317
private theorem h319 : ¬Fits 105 0x1ffffffffffffffffffffffffc0 0x330000000000000000000000000 0x294000000000000000000000000 0x240000000000000000000000000 := by
  apply split (p:=100) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h318
private theorem h320 : ¬Fits 105 0x1effffffffffffffffffffffec0 0x333300000000000000000000000 0x280000000000000000000000028 0x252000000000000000000000000 := by
  exact walk_sound 98 _ _ _ _ 0x68b990c586c88b6678792546858d4254a221e890a6683880a4c68a203e38898325cf2e20345283058e1c183cc2e20d198c1c2439f608882a4260e91123cf1d2271992202d7b2444109f20b8a0f1ac0d9438c47100ec889930c070f22817b2202cf23226d790167d12f3c3038936417122ac581f2075611267d19b4250506 0 (by decide +kernel) 105
private theorem h321 : ¬Fits 105 0x1edfffffffffffffffffffffe40 0x330000000000000000000000198 0x287850000000000000000000028 0x252000000000000000000000000 := by
  exact walk_sound 96 _ _ _ _ 0x607c81a3a2c7163c40d96202c6241e510a01c78ab3223832b443599116251102c806221a84b101c9cd125cb8b95462c9b14044e9d1a7d98e123078e68c8d111eb8b934034c18247899012185b43850d31242ceac2a7d811123860a 0 (by decide +kernel) 105
private theorem h322 : ¬Fits 105 0x1edfffffffffffffffffffffe40 0x330000000000000000000000198 0x282800000000000000000000028 0x256a40000000000000000000000 := by
  exact walk_sound 96 _ _ _ _ 0x18225cc0e9b607879c3848686608491d407860e4e54921343461f2280a9016184b2364cf9f1274499221869e383cfb32239011405c69d383598e121858a 0 (by decide +kernel) 105
private theorem h323 : ¬Fits 105 0x1edfffffffffffffffffffffec0 0x330000000000000000000000198 0x282800000000000000000000028 0x252000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h321
  · intro e0 e1 bit; exact h322
private theorem h324 : ¬Fits 105 0x1effffffffffffffffffffffec0 0x330000000000000000000000000 0x282800000000000000000000028 0x252000000000000000000000000 := by
  apply split (p:=97) (by decide)
  · intro bit; exact h323
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h325 : ¬Fits 105 0x1effffffffffffffffffffffec0 0x330000000000000000000000000 0x280000000000000000000000028 0x252520000000000000000000000 := by
  exact walk_sound 98 _ _ _ _ 0x890112860c342e6549528610a912388b25454c203650b0762c128e1a5ce133678e0f0e317a22690f153c5871112c4e1046709913c6881c544871f3438c301e2848c0cd089b1a64c101c809974434d96683c60a2e6891c3c3c61d3045a33203848b 0 (by decide +kernel) 105
private theorem h326 : ¬Fits 105 0x1efffffffffffffffffffffffc0 0x330000000000000000000000000 0x280000000000000000000000028 0x252000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h320
  · intro e0 bit; exact h324
  · intro e0 e1 bit; exact h325
private theorem h327 : ¬Fits 105 0x1ffffffffffffffffffffffffc0 0x330000000000000000000000000 0x280000000000000000000000000 0x252000000000000000000000000 := by
  apply split (p:=100) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h326
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h328 : ¬Fits 105 0x1ffffffffffffffffffffffffe0 0x330000000000000000000000000 0x280000000000000000000000000 0x240000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h304
  · intro e0 bit; exact h319
  · intro e0 e1 bit; exact h327
private theorem h329 : ¬Fits 105 0x1f7fffffffffffffffffffffe20 0x30f1e1800000000000000000000 0x2a8000000000000000000000000 0x240000000000000000000000048 := by
  exact walk_sound 97 _ _ _ _ 0x131a2680f9f0a2cf99226da0e0a30c99245cc0b1471892622c7092ac4f92287c81c604048b407d01f1669a10182911f0a6cd0f127970f14811931e4519f688080d 0 (by decide +kernel) 105
private theorem h330 : ¬Fits 105 0x1f7fffffffffffffffffffffe20 0x30e180000000000000000000000 0x2aaa80000000000000000000000 0x240000000000000000000000048 := by
  exact walk_sound 97 _ _ _ _ 0x263434c9b24396162a78c8c1c2991c1c696941e4ca972c90990122d79e2074f111eb8e9436ac91014b4c932eac9103e706b41c2c485 0 (by decide +kernel) 105
private theorem h331 : ¬Fits 105 0x1f7fffffffffffffffffffffe20 0x30e180000000000000000000000 0x2a8000000000000000000000000 0x242400000000000000000000048 := by
  exact walk_sound 97 _ _ _ _ 0x30586488d1a5ce8f365888918a4b1546886182c54ead1e3049a3e35031223c28a5cc8e091a78e1c223959c1c6cc931e918921a6ce0e2ed0a8a28cc7ae1c30da036c88312e1448b 0 (by decide +kernel) 105
private theorem h332 : ¬Fits 105 0x1f7ffffffffffffffffffffff20 0x30e180000000000000000000000 0x2a8000000000000000000000000 0x240000000000000000000000048 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h329
  · intro e0 bit; exact h330
  · intro e0 e1 bit; exact h331
private theorem h333 : ¬Fits 105 0x1f3fffffffffffffffffffffe20 0x30f0c0000000000000000000000 0x2ad500000000000000000000000 0x2400000000000000000000000d8 := by
  exact walk_sound 96 _ _ _ _ 0x1e6680f0f4638b9e1e2d2112e80f103c5c9b322286334860a211a64c132c98a8a187ce0e2a48b1b58386194e4912f1434589 0 (by decide +kernel) 105
private theorem h334 : ¬Fits 105 0x1f3fffffffffffffffffffffe20 0x30c000000000000000000000000 0x2affd5000000000000000000000 0x2400000000000000000000000d8 := by
  exact walk_sound 96 _ _ _ _ 0x3064bce903e8429c284848c367479c303c4913acc80d145cd3230c581d3650b344044fa23e2459d3228fa6244060e 0 (by decide +kernel) 105
private theorem h335 : ¬Fits 105 0x1f3fffffffffffffffffffffe20 0x30c000000000000000000000000 0x2ad500000000000000000000000 0x2424000000000000000000000d8 := by
  exact walk_sound 96 _ _ _ _ 0x60c8e0e1acc69d2a2d6a0304109d4c5068f1850f12348c609427829a5c3c60d3c24c1338c878c44c55a1341458a 0 (by decide +kernel) 105
private theorem h336 : ¬Fits 105 0x1f3ffffffffffffffffffffff20 0x30c000000000000000000000000 0x2ad500000000000000000000000 0x2400000000000000000000000d8 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h333
  · intro e0 bit; exact h334
  · intro e0 e1 bit; exact h335
private theorem h337 : ¬Fits 105 0x1f7ffffffffffffffffffffff20 0x30c000000000000000000000000 0x2ad500000000000000000000000 0x240000000000000000000000048 := by
  apply split (p:=98) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h336
private theorem h338 : ¬Fits 105 0x1f3ffffffffffffffffffffff00 0x31c600000000000000000000000 0x2a80000000000000000000000aa 0x244800000000000000000000048 := by
  exact walk_sound 96 _ _ _ _ 0x1a312c4c5b0424853442510b41c3c62f3a48f17664c58c4088520663880d1279690622981e1c2d69c1e64e101c3181f2288f95644870b6258c9d324061e5ec878b12bd0113ec8a10368c4a03234732265112112819121c790b13a3c508 0 (by decide +kernel) 105
private theorem h339 : ¬Fits 105 0x1f3ffffffffffffffffffffff00 0x30c000000000000000000000000 0x2a80000000000000000000000aa 0x256a4000000000000000000004a := by
  exact walk_sound 96 _ _ _ _ 0x606ce2264c4e0d3a7050b607481c644071266a4b9214c0794422c6242a60e2e225872e625088d644899e1a3108f2c886a15c4c70b12b97922238519444869e627c81f3444709484cb1c623491b3c246331e385b3645c88d4034b9c20312122c80e0d1889914162991d2891a111870e9c1c7988f1a2c488 0 (by decide +kernel) 105
private theorem h340 : ¬Fits 105 0x1f3ffffffffffffffffffffff20 0x30c000000000000000000000000 0x2a80000000000000000000000aa 0x244800000000000000000000048 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h338
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h339
private theorem h341 : ¬Fits 105 0x1f7ffffffffffffffffffffff20 0x30c000000000000000000000000 0x2a8000000000000000000000000 0x244800000000000000000000048 := by
  apply split (p:=98) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h340
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h342 : ¬Fits 105 0x1f7ffffffffffffffffffffffa0 0x30c000000000000000000000000 0x2a8000000000000000000000000 0x240000000000000000000000048 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h332
  · intro e0 bit; exact h337
  · intro e0 e1 bit; exact h341
private theorem h343 : ¬Fits 105 0x1ffffffffffffffffffffffffa0 0x30c000000000000000000000000 0x2a8000000000000000000000000 0x240000000000000000000000000 := by
  apply split (p:=99) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h342
private theorem h344 : ¬Fits 105 0x1ffffffffffffffffffffffff20 0x306000000000000000000000000 0x2aaa00000000000000000000000 0x240000000000000000000000000 := by
  exact walk_sound 99 _ _ _ _ 0xe329892f3a44d8e1690e0920b4ab0123c617267191f446979c246cf8f1470f8f30a8b0916358943e40e21165d41a1434e1d228459e303849e3034e24223850c107c4315c7878c5668813526078d4a60a112a6869f684070a426099f246499836a888d1668d963ad088b42d08a240911881430485 0 (by decide +kernel) 105
private theorem h345 : ¬Fits 105 0x1ffffffffffffffffffffffff20 0x300000000000000000000000000 0x2aff54000000000000000000000 0x240000000000000000000000000 := by
  exact walk_sound 99 _ _ _ _ 0x3ab4f122c7050f56645903c844a3343451a58450b21e2c71d3668d1650ad73064a1595269ca16308d2aa40bcf961a9cc924ac08931278e942c6c9a53e4d19620249a01e70d8e0a71a0e202050c 0 (by decide +kernel) 105
private theorem h346 : ¬Fits 105 0x1ffffffffffffffffffffffff20 0x300000000000000000000000000 0x2aaa00000000000000000000000 0x244800000000000000000000000 := by
  exact walk_sound 99 _ _ _ _ 0x113444749aa323841b628888a5e8469d342878c5a8c91c38287212c38f27243c60b527891d3a2c71d423cfa926406173e34c272a38eac2670f2e584088c2a685a1103561c249508d607089a58585880a3c509 0 (by decide +kernel) 105
private theorem h347 : ¬Fits 105 0x1ffffffffffffffffffffffffa0 0x300000000000000000000000000 0x2aaa00000000000000000000000 0x240000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h344
  · intro e0 bit; exact h345
  · intro e0 e1 bit; exact h346
private theorem h348 : ¬Fits 105 0x1f7ffffffffffffffffffffff80 0x300000000000000000000000060 0x2bd400000000000000000000000 0x249000000000000000000000000 := by
  exact walk_sound 98 _ _ _ _ 0x9ce903678a15647498b4e589a022747242844609566ca2336d06091e6100f2ea08901a28f92648082a3054d9920345213c8cf8d346d8111c2d3922a65790267d492368169718750871ec0f8e387038f1644488 0 (by decide +kernel) 105
private theorem h349 : ¬Fits 105 0x1f7fffffffffffffffffffffe80 0x303000000000000000000000060 0x2a8000000000000000000000000 0x25b480000000000000000000000 := by
  exact walk_sound 97 _ _ _ _ 0xc0f9a40cd00d1e84aac28285b03c3519818388303238e1c163ce9e1e71a111c304b0606890d5c6c617305468a3680724623480b646c698304c61e2280b8f14b999144694111874f2e1a5d78c142c487 0 (by decide +kernel) 105
private theorem h350 : ¬Fits 105 0x1f7fffffffffffffffffffffe80 0x300000000000000000000000060 0x2aaa80000000000000000000000 0x25b480000000000000000000000 := by
  exact walk_sound 97 _ _ _ _ 0x733586490b584c9154e5c80d4644b204441090425088e1284c944040f954a5088c5040d17364461650550b31c34507 0 (by decide +kernel) 105
private theorem h351 : ¬Fits 105 0x1f7fffffffffffffffffffffe80 0x300000000000000000000000060 0x2a8000000000000000000000000 0x25b5b4800000000000000000000 := by
  exact walk_sound 97 _ _ _ _ 0x6c7ae687d91936ccd9534a10924258a90325499a4a5490c0ecd91e242d8172c7498c5e7c91932445b136490a01681792141c48d 0 (by decide +kernel) 105
private theorem h352 : ¬Fits 105 0x1f7ffffffffffffffffffffff80 0x300000000000000000000000060 0x2a8000000000000000000000000 0x25b480000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h349
  · intro e0 bit; exact h350
  · intro e0 e1 bit; exact h351
private theorem h353 : ¬Fits 105 0x1f7ffffffffffffffffffffffa0 0x300000000000000000000000060 0x2a8000000000000000000000000 0x249000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h348
  · intro e0 e1 bit; exact h352
private theorem h354 : ¬Fits 105 0x1ffffffffffffffffffffffffa0 0x300000000000000000000000000 0x2a8000000000000000000000000 0x249000000000000000000000000 := by
  apply split (p:=99) (by decide)
  · intro bit; exact h353
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h355 : ¬Fits 105 0x1ffffffffffffffffffffffffe0 0x300000000000000000000000000 0x2a8000000000000000000000000 0x240000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h343
  · intro e0 bit; exact h347
  · intro e0 e1 bit; exact h354
private theorem h356 : ¬Fits 105 0x1fbffffffffffffffffffffff00 0x31e78c000000000000000000000 0x2800000000000000000000000a0 0x264000000000000000000000000 := by
  exact walk_sound 97 _ _ _ _ 0x38c4f913c354151c41619246990f18787b120344ad3438f91343879d3c30fb0243c5342e4508a3ebc7906480aa32838f9518bc68a1220d9b28c10104ea4911363d4945064b0b 0 (by decide +kernel) 105
private theorem h357 : ¬Fits 105 0x1fbffffffffffffffffffffff00 0x31e300000000000000000000000 0x28a0000000000000000000000a2 0x264000000000000000000000000 := by
  exact walk_sound 97 _ _ _ _ 0x158c52549203ebd81a2035816264500d14c4b0e3c3d034242862e3e48e1d2430c212055792147981016344ae484911f34c498c147508934c490f169cf114484934427d911243101922859111488d8b42bc88f4c7d12f3430688 0 (by decide +kernel) 105
private theorem h358 : ¬Fits 105 0x1fbffffffffffffffffffffff00 0x31e300000000000000000000000 0x2800000000000000000000000a0 0x26d900000000000000000000000 := by
  exact walk_sound 97 _ _ _ _ 0xc8e31304061f5064a19463040a5668811442928e3c5880c1abcf953ed078e4064794505461d3a38e2726884b2102868b 0 (by decide +kernel) 105
private theorem h359 : ¬Fits 105 0x1fbffffffffffffffffffffff40 0x31e300000000000000000000000 0x2800000000000000000000000a0 0x264000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h356
  · intro e0 bit; exact h357
  · intro e0 e1 bit; exact h358
private theorem h360 : ¬Fits 105 0x1fbffffffffffffffffffffff40 0x306000000000000000000000000 0x2800000000000000000000000a0 0x277200000000000000000000000 := by
  exact walk_sound 98 _ _ _ _ 0x1931307cf9e607c81f607850e4444b9e208caa528385095c70a221688c121a3d9305e5880c3e70e121c9cc16347498f386c51c5048709161991438390192a40d992478d0c12b4f92624058d4050b21404ca9d2c713131e2cea016614161a6d012386490a3a6da1038a1a0a1824308 0 (by decide +kernel) 105
private theorem h361 : ¬Fits 105 0x1fbffffffffffffffffffffff60 0x306000000000000000000000000 0x2800000000000000000000000a0 0x264000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h359
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h360
private theorem h362 : ¬Fits 105 0x1ffffffffffffffffffffffff60 0x306000000000000000000000000 0x280000000000000000000000000 0x264000000000000000000000000 := by
  apply split (p:=98) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h361
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h363 : ¬Fits 105 0x1fbfffffffffffffffffffffe20 0x3030000000000000000000000c0 0x28f140000000000000000000000 0x264000000000000000000000000 := by
  exact walk_sound 97 _ _ _ _ 0x1d2e30cac2a51130407179824785a03a4460e667079e4078f8c1c78e1d1e7d6911c2c498629499516d0b90306870b1abcb13306c70c4684b2f28385895eccd903838f172030b15285d891127988f182c505 0 (by decide +kernel) 105
private theorem h364 : ¬Fits 105 0x1fbfffffffffffffffffffffe20 0x3000000000000000000000000c0 0x28f9f1400000000000000000000 0x264000000000000000000000000 := by
  exact walk_sound 97 _ _ _ _ 0x60b303a50aa638c89102cc4d2354c961e228881468c57972c2981b2678f85122d79728844904084f890ac0f34202860e 0 (by decide +kernel) 105
private theorem h365 : ¬Fits 105 0x1fbfffffffffffffffffffffe20 0x3000000000000000000000000c0 0x28f140000000000000000000000 0x266640000000000000000000000 := by
  exact walk_sound 97 _ _ _ _ 0x44c4c18223109e2a9ca101e70f153ac49a3623078e 0 (by decide +kernel) 105
private theorem h366 : ¬Fits 105 0x1fbffffffffffffffffffffff20 0x3000000000000000000000000c0 0x28f140000000000000000000000 0x264000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h363
  · intro e0 bit; exact h364
  · intro e0 e1 bit; exact h365
private theorem h367 : ¬Fits 105 0x1fbffffffffffffffffffffff20 0x3000000000000000000000000c0 0x285000000000000000000000000 0x26d900000000000000000000000 := by
  exact walk_sound 98 _ _ _ _ 0x159f2a7903030409a82e4981d166508f3670d941444cb04444f1c3c3879c383d029284050936c50103c7488e3658817462d09c624470a504499e1c7cbb0243c9232a98a0b2e98a8f66746a11828488 0 (by decide +kernel) 105
private theorem h368 : ¬Fits 105 0x1fbffffffffffffffffffffff60 0x3000000000000000000000000c0 0x285000000000000000000000000 0x264000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h366
  · intro e0 e1 bit; exact h367
private theorem h369 : ¬Fits 105 0x1ffffffffffffffffffffffff60 0x300000000000000000000000000 0x285000000000000000000000000 0x264000000000000000000000000 := by
  apply split (p:=98) (by decide)
  · intro bit; exact h368
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h370 : ¬Fits 105 0x1fffffffffffffffffffffffb60 0x300c00000000000000000000000 0x280000000000000000000000000 0x264c80000000000000000000000 := by
  exact walk_sound 99 _ _ _ _ 0x3056b8e9d389cd9432d081112a8a94386889360749242c4088916ad3134080710387881c524490b349489b4c5c819266089e4c44ca42439905182c488 0 (by decide +kernel) 105
private theorem h371 : ¬Fits 105 0x1fffffffffffffffffffffffb60 0x300000000000000000000000000 0x280a00000000000000000000000 0x264c80000000000000000000000 := by
  exact walk_sound 99 _ _ _ _ 0x2544b4d8e328ca974460a8d18b98153e58c181a8958f1c3059764a8a9f5654a163a48d9d2020e97664c618304061a34c06a01c64e90367980e1a18589 0 (by decide +kernel) 105
private theorem h372 : ¬Fits 105 0x1fffffffffffffffffffffffb60 0x300000000000000000000000000 0x280000000000000000000000000 0x264d93200000000000000000000 := by
  exact walk_sound 99 _ _ _ _ 0x118b48842b13299427528562d5874fa956554a82caca934e4da1f5454e271a6902436316155e4c914 0 (by decide +kernel) 105
private theorem h373 : ¬Fits 105 0x1ffffffffffffffffffffffff60 0x300000000000000000000000000 0x280000000000000000000000000 0x264c80000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h370
  · intro e0 bit; exact h371
  · intro e0 e1 bit; exact h372
private theorem h374 : ¬Fits 105 0x1ffffffffffffffffffffffffe0 0x300000000000000000000000000 0x280000000000000000000000000 0x264000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h362
  · intro e0 bit; exact h369
  · intro e0 e1 bit; exact h373
private theorem h375 : ¬Fits 105 0x1fffffffffffffffffffffffff0 0x300000000000000000000000000 0x280000000000000000000000000 0x240000000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h328
  · intro e0 bit; exact h355
  · intro e0 e1 bit; exact h374
private theorem h376 : ¬Fits 105 0x1fffffffffffffffffffffffff8 0x300000000000000000000000000 0x280000000000000000000000000 0x200000000000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h232
  · intro e0 bit; exact h296
  · intro e0 e1 bit; exact h375
private theorem h377 : ¬Fits 105 0x1fffffffffffffffffffffffffc 0x300000000000000000000000000 0x200000000000000000000000000 0x200000000000000000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h147
  · intro e0 bit; exact h376
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h378 : ¬Fits 105 0x1fffffffffffffffffffffffffe 0x200000000000000000000000000 0x200000000000000000000000000 0x200000000000000000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h377
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬TargetSums.Avoidable 105 3 := initial h378
end KG105At105

namespace KB105
theorem forced_105 : ¬TargetSums.Avoidable 105 3 := KG105At105.result
end KB105


theorem TargetSums.composite_105 : TargetSums.composite_105.Statement := KB105.forced_105
