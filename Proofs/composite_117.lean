import TargetSums.Statements

namespace KS117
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
end KS117

namespace KS117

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

end KS117

namespace KS117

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
end KS117

namespace KG117At117
open KS117
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 117 0x1ffffffffffffffffffffffeffefb0 0x3fffffffffffe00000000000000000 0x200000000000000000000000000000 0x200000000000000000000000000000 := by
  exact walk_sound 111 _ _ _ _ 0x30345891a4ee06a75c7cb8a0e7543558bd39d2c2459f2ce13a034114193ee1a11221d204481081f5ead39e 0 (by decide +kernel) 117
private theorem h1 : ¬Fits 117 0x1fffffdffffffffffffffffe7fefb0 0x3fffffffffffc00000000000000000 0x200000200000000000000000000000 0x200000000000000000000001000000 := by
  exact walk_sound 109 _ _ _ _ 0xfa1548d2a7703cfa12a91c8d723daab74acc9562bd82e4e64e286ab048f58d5896 0 (by decide +kernel) 117
private theorem h2 : ¬Fits 117 0x1fffffdffffffffffffffffe7fefb0 0x3fffffe00000000000000000000000 0x200000600000400000000000000000 0x200000000000000000000001000000 := by
  exact walk_sound 109 _ _ _ _ 0x8869f1cd5caa24b14af649cdad6e40e2d58818a25c8979970b93b45cad79a4eb98274ec848f10b091152487a622d9016 0 (by decide +kernel) 117
private theorem h3 : ¬Fits 117 0x1fffffdffffffffffffffffe7fefb0 0x3fffffe00000000000000000000000 0x200000200000000000000000000000 0x200000400000000000000001000002 := by
  exact walk_sound 109 _ _ _ _ 0x29129687950960cd1b820cd5b258c52ad2a39292205090f38383b924a85040a9c9252880e8a74a933408ad02432b84ba20990937445c124ead3b728d10a222e8996 0 (by decide +kernel) 117
private theorem h4 : ¬Fits 117 0x1fffffdffffffffffffffffeffefb0 0x3fffffe00000000000000000000000 0x200000200000000000000000000000 0x200000000000000000000001000000 := by
  apply split (p:=23) (by decide)
  · intro bit; exact h1
  · intro e0 bit; exact h2
  · intro e0 e1 bit; exact h3
private theorem h5 : ¬Fits 117 0x1ffffffffffffffffffffffeffefb0 0x3fffffe00000000000000000000000 0x200000200000000000000000000000 0x200000000000000000000000000000 := by
  apply split (p:=93) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h4
private theorem h6 : ¬Fits 117 0x1fffffffffffffffffffffffffefb0 0x3fffffe00000000000000000000000 0x200000000000000000000000000000 0x200000000000000000000000000000 := by
  apply split (p:=24) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h5
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h7 : ¬Fits 117 0x1ffdffffffffffffffffffffffe3b0 0x3ffffffff000000000000000000000 0x200200000000000000000000000000 0x200000000000000000000000001000 := by
  exact walk_sound 109 _ _ _ _ 0x84f0f36b4f124c40ea63a2152b5cd55a040a4ca26e504b0309139e4eccb195051a214058ea62281c133650c3924d4ca556b4f95 0 (by decide +kernel) 117
private theorem h8 : ¬Fits 117 0x1ffdffffffffffffffffffffffe3b0 0x3fffffc00000000000000000000000 0x200a00800000000000000000000000 0x200000000000000000000000001000 := by
  exact walk_sound 109 _ _ _ _ 0x24384a3403d3a24e6c7874474db970753a2227db0e5078d230e7539b3eacd8f50dc896 0 (by decide +kernel) 117
private theorem h9 : ¬Fits 117 0x1ffdffffffffffffffffffffffe3b0 0x3fffffc00000000000000000000000 0x200200000000000000000000000000 0x200800000000000000000000001004 := by
  exact walk_sound 109 _ _ _ _ 0x6e886a236587b142e10b8384571c2e8960f1a94da838488173e8d3103ec489a6a41b0e2624e9840acca23e5100e088cd3238414b2726501e426989c2064e20328189e2820fa34a84907 0 (by decide +kernel) 117
private theorem h10 : ¬Fits 117 0x1ffdffffffffffffffffffffffe7b0 0x3fffffc00000000000000000000000 0x200200000000000000000000000000 0x200000000000000000000000001000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h7
  · intro e0 bit; exact h8
  · intro e0 e1 bit; exact h9
private theorem h11 : ¬Fits 117 0x1ffdffffffffffffffffffffffe7b0 0x3ffe00000000000000000000000000 0x200600400000000000000000000000 0x200000000000000000000000001000 := by
  exact walk_sound 110 _ _ _ _ 0x72d1121303c9182a8cb0e44812112a88831223c6ac44d0eaa64807a30828e9a4a886954461d2e5ed91233270d11386870f74e081d38d890d20719ba246192362859a76c919b70a91b871010d1f3cac7286c4c517 0 (by decide +kernel) 117
private theorem h12 : ¬Fits 117 0x1ff9ffffffffffffffffffffffe3b0 0x3fffff800000000000000000000000 0x200200000000000000000000000800 0x200400000000000000000000001002 := by
  exact walk_sound 108 _ _ _ _ 0x7961508453113c74e0d1259c952a90d0f1c158132a74a99685871e644c785746471e247d228404c2075e74a237448a993aa08a6744d2391ad081412883b742110a32e4029b38c8e913a84728426d81a1c10fa5407898728811a25084908 0 (by decide +kernel) 117
private theorem h13 : ¬Fits 117 0x1ff9ffffffffffffffffffffffe3b0 0x3ffe00000000000000000000000000 0x200a00800000000000000000000802 0x200400000000000000000000001002 := by
  exact walk_sound 108 _ _ _ _ 0xad014467d015567d3b72a5d49f6a7d9b34eb1022129072f74606a766e5898428cca37460b96 0 (by decide +kernel) 117
private theorem h14 : ¬Fits 117 0x1ff9ffffffffffffffffffffffe3b0 0x3ffe00000000000000000000000000 0x200200000000000000000000000800 0x200c01000000000000000000001006 := by
  exact walk_sound 108 _ _ _ _ 0x34489cd9d46550354620207264111c343c2054268e900a99c93101c9334a451a04858b8f4280ba124d878e1ac8d123a8098424c5938404c39e466c70432b9c120ee16b07211cb40e40a89 0 (by decide +kernel) 117
private theorem h15 : ¬Fits 117 0x1ff9ffffffffffffffffffffffe7b0 0x3ffe00000000000000000000000000 0x200200000000000000000000000800 0x200400000000000000000000001002 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h12
  · intro e0 bit; exact h13
  · intro e0 e1 bit; exact h14
private theorem h16 : ¬Fits 117 0x1ffdffffffffffffffffffffffe7b0 0x3ffe00000000000000000000000000 0x200200000000000000000000000000 0x200400000000000000000000001002 := by
  apply split (p:=106) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h15
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h17 : ¬Fits 117 0x1ffdffffffffffffffffffffffefb0 0x3ffe00000000000000000000000000 0x200200000000000000000000000000 0x200000000000000000000000001000 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h10
  · intro e0 bit; exact h11
  · intro e0 e1 bit; exact h16
private theorem h18 : ¬Fits 117 0x1fffffffffffffffffffffffffefb0 0x3ffe00000000000000000000000000 0x200200000000000000000000000000 0x200000000000000000000000000000 := by
  apply split (p:=105) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h17
private theorem h19 : ¬Fits 117 0x1fffffffffffffffffffffffffffb0 0x3ffe00000000000000000000000000 0x200000000000000000000000000000 0x200000000000000000000000000000 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h6
  · intro e0 bit; exact h18
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h20 : ¬Fits 117 0x1f7ffffffffffffffffffffffffd80 0x3fffffe00000000000000000000000 0x208000000000000000000000000000 0x200000000000000000000000000040 := by
  exact walk_sound 109 _ _ _ _ 0x179d2e8c8992a29399102869b227c71f626068742b59953c9d2273c605af46a549d16b482236705a750e8ba5389cb0b2c410a222308a14e556a742c0f16447d23a227589d745cc134e9d09414908b134e4ea352b532562c1012 0 (by decide +kernel) 117
private theorem h21 : ¬Fits 117 0x1f7ffffffffffffffffffffffffd80 0x3fffc0000000000000000000000000 0x209040000000000000000000000000 0x200000000000000000000000000040 := by
  exact walk_sound 109 _ _ _ _ 0x4260d341034711606181e3660db63c55ca138c0a0c3e819901a6d89b207d2975ae8b084869b283a8d61d288d4a62c3529e667070f 0 (by decide +kernel) 117
private theorem h22 : ¬Fits 117 0x1f6ffffffffffffffffffffffffc80 0x3fffffc00000000000000000000000 0x208000000000000000000000000208 0x201000000000000000000000000040 := by
  exact walk_sound 107 _ _ _ _ 0x1ca12e7938e166d2913abcb8e147531440d8b8a46c8b100eb8f1544659151638eab1e9da941c1cfa048808245c950931460f153ce4c0b72d8d8d 0 (by decide +kernel) 117
private theorem h23 : ¬Fits 117 0x1f6ffffffffffffffffffffffffc80 0x3fffc0000000000000000000000000 0x20a08000000000000000000000020a 0x201000000000000000000000000040 := by
  exact walk_sound 107 _ _ _ _ 0x2e4644e182e2911b2a3d21b74587b374e512046289b5423d1992029d2728b4e131635b99248c6b84881d0d161cb9f407c924744838a627c82546445a348e8a0c48e10a3687878e 0 (by decide +kernel) 117
private theorem h24 : ¬Fits 117 0x1f6ffffffffffffffffffffffffc80 0x3fffc0000000000000000000000000 0x208000000000000000000000000208 0x203010000000000000000000000040 := by
  exact walk_sound 107 _ _ _ _ 0x30605c69e28d100a4080510407c7213e285914c44f2336347226ae890b1edcf0a3e44fa01465a0a1c3d21e1e8998f1c75993266990f18291ae242d993387128e1484cb42c3879e4040eb12a3109b18d488a16355b64658f212090e161c3549a2c65a9328913a64244587 0 (by decide +kernel) 117
private theorem h25 : ¬Fits 117 0x1f6ffffffffffffffffffffffffd80 0x3fffc0000000000000000000000000 0x208000000000000000000000000208 0x201000000000000000000000000040 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h22
  · intro e0 bit; exact h23
  · intro e0 e1 bit; exact h24
private theorem h26 : ¬Fits 117 0x1f7ffffffffffffffffffffffffd80 0x3fffc0000000000000000000000000 0x208000000000000000000000000000 0x201000000000000000000000000040 := by
  apply split (p:=108) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h25
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h27 : ¬Fits 117 0x1f7fffffffffffffffffffffffff80 0x3fffc0000000000000000000000000 0x208000000000000000000000000000 0x200000000000000000000000000040 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h20
  · intro e0 bit; exact h21
  · intro e0 e1 bit; exact h26
private theorem h28 : ¬Fits 117 0x1d77fffffffffffffffffffffffb80 0x3fffff000000000000000000000000 0x228800000000000000000000000000 0x200000000000000000000000000450 := by
  exact walk_sound 107 _ _ _ _ 0x6e88aa24661b151a39497288482272407094030eb1402509e403079f2094d0d34e090c1c21112388c71c6a606a5286900f4e6941b18413a170888875ea09aa4844aa0364503222547a72a8148c2060f9e56888084a6112c664092172dd00f5480d2626c8ea75684b0b 0 (by decide +kernel) 117
private theorem h29 : ¬Fits 117 0x1d77fffffffffffffffffffffffb80 0x3ffc00000000000000000000000000 0x2288a2000000000000000000000000 0x200000000000000000000000000450 := by
  exact walk_sound 107 _ _ _ _ 0x1d23248908f1cc8f1748352992a444311a6d0123270a1d644070c3a8871f36307a074446b910e46121291cb14a8881e4a2109138344923694b201e88e92108943828247076e789231a70c9038c898c1268f8f40c488c3ae09891084fb0203d1b726252ba26718186a344880e751a164487a66c654a230b4f193ec0c941c8d21166c51a02c3cda24258f141ccd19c5260d0e3278e331c5080b 0 (by decide +kernel) 117
private theorem h30 : ¬Fits 117 0x1d77ffffffffffffffffffffffff80 0x3ffc00000000000000000000000000 0x228800000000000000000000000000 0x200000000000000000000000000450 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h28
  · intro e0 bit; exact h29
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h31 : ¬Fits 117 0x1f77ffffffffffffffffffffffff80 0x3ffc00000000000000000000000000 0x228800000000000000000000000000 0x200000000000000000000000000440 := by
  apply split (p:=113) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h30
private theorem h32 : ¬Fits 117 0x1f7fffffffffffffffffffffffff80 0x3ffc00000000000000000000000000 0x228800000000000000000000000000 0x200000000000000000000000000040 := by
  apply split (p:=107) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h31
private theorem h33 : ¬Fits 117 0x1d7fffffffffffffffffffffffef00 0x3fffffff8000000000000000000000 0x208000000000000000000000000010 0x220000000000000000000000000044 := by
  exact walk_sound 107 _ _ _ _ 0x28a56ad1440d1f20719122c459ad32808164e5949a2870c9f4e95098 0 (by decide +kernel) 117
private theorem h34 : ¬Fits 117 0x1d7fffffffffffffffffffffffef00 0x3ffff8000000000000000000000000 0x208208000000000000000000000010 0x220000000000000000000000000044 := by
  exact walk_sound 107 _ _ _ _ 0x2744457b53e64f222064da43660d125445aaf5680e174a8199620293ba6e9579c34751a24e61a962028ca1387cb1a289cf994648708 0 (by decide +kernel) 117
private theorem h35 : ¬Fits 117 0x1d7fffffffffffffffffffffffef00 0x3ffff8000000000000000000000000 0x208000000000000000000000000010 0x220220000000000000000000000044 := by
  exact walk_sound 107 _ _ _ _ 0x32b5d353285010326d2183848bad62ace1a3260f243adc814102d40f6ac4e923058fa4405871f4234e8b626c80a 0 (by decide +kernel) 117
private theorem h36 : ¬Fits 117 0x1d7fffffffffffffffffffffffff00 0x3ffff8000000000000000000000000 0x208000000000000000000000000010 0x220000000000000000000000000044 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h33
  · intro e0 bit; exact h34
  · intro e0 e1 bit; exact h35
private theorem h37 : ¬Fits 117 0x1d3ffffffffffffffffffffffffd00 0x3ffffe000000000000000000000000 0x20c100000000000000000000000010 0x2200000000000000000000000000cc := by
  exact walk_sound 106 _ _ _ _ 0x4dbb546510a316718161e40fa31470e911075038242cea61861a1620bd01e5888a0d 0 (by decide +kernel) 117
private theorem h38 : ¬Fits 117 0x1d3ffffffffffffffffffffffffd00 0x3ffc00000000000000000000000000 0x20d160800000000000000000000010 0x2200000000000000000000000000cc := by
  exact walk_sound 106 _ _ _ _ 0xd7480926447dc142031b9d188c7216e4468a667c9a22874f1238c0b0d1888cb32438e3a1ad870f14212a136749084659b9210291221085a111e350126e349333c649974038da61a90fa11c308266a7cb241c790a21c4442150391ac2c4860b 0 (by decide +kernel) 117
private theorem h39 : ¬Fits 117 0x1d3ffffffffffffffffffffffffd00 0x3ffc00000000000000000000000000 0x20c100000000000000000000000010 0x2211000000000000000000000000cc := by
  exact walk_sound 106 _ _ _ _ 0xc981930358193070d111e318182a7d20c1e84bb1284070b6480a2132e490e1e70e9340c498f1629c24268100d22ccf94427c90e44d0b0c14cce8f4441117605488c3c7471b625879b6055c8d1828588 0 (by decide +kernel) 117
private theorem h40 : ¬Fits 117 0x1d3fffffffffffffffffffffffff00 0x3ffc00000000000000000000000000 0x20c100000000000000000000000010 0x2200000000000000000000000000cc := by
  apply split (p:=9) (by decide)
  · intro bit; exact h37
  · intro e0 bit; exact h38
  · intro e0 e1 bit; exact h39
private theorem h41 : ¬Fits 117 0x1d7fffffffffffffffffffffffff00 0x3ffc00000000000000000000000000 0x20c100000000000000000000000010 0x220000000000000000000000000044 := by
  apply split (p:=110) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h40
private theorem h42 : ¬Fits 117 0x1d3bfffffffffffffffffffffff700 0x3fffff800000000000000000000000 0x2080000000000000000000000008b2 0x224400000000000000000000000044 := by
  exact walk_sound 105 _ _ _ _ 0xa10152660c965244f9c605c8096c7c92348344a06a54788649cb262a712251c213143c84b0f1a849b53044409347ca196a506993a44db32a3842122707ab744048c5660b1d6a48a9b3e40a9f3e3442352ccb0f12993a16a88a0a 0 (by decide +kernel) 117
private theorem h43 : ¬Fits 117 0x1d3bfffffffffffffffffffffff700 0x3ffc00000000000000000000000000 0x2080000000000000000000000008b2 0x224448800000000000000000000044 := by
  exact walk_sound 105 _ _ _ _ 0x6cd0e12346c897708ca2e384d08d143ce9d2288f151421292365d28c3a7c8985e5460a20e5a2018398992a8888d18e92123c7898d10c8d974244c1e1a74f111c209a43a6068e4435b91103051e6490a1b3a50f1e22286b9324d2ba22290b52c40609 0 (by decide +kernel) 117
private theorem h44 : ¬Fits 117 0x1d3bffffffffffffffffffffffff00 0x3ffc00000000000000000000000000 0x2080000000000000000000000008b2 0x224400000000000000000000000044 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h42
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h43
private theorem h45 : ¬Fits 117 0x1d7bffffffffffffffffffffffff00 0x3ffc00000000000000000000000000 0x208000000000000000000000000830 0x224400000000000000000000000044 := by
  apply split (p:=110) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h44
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h46 : ¬Fits 117 0x1d7fffffffffffffffffffffffff00 0x3ffc00000000000000000000000000 0x208000000000000000000000000010 0x224400000000000000000000000044 := by
  apply split (p:=106) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h45
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h47 : ¬Fits 117 0x1d7fffffffffffffffffffffffff80 0x3ffc00000000000000000000000000 0x208000000000000000000000000010 0x220000000000000000000000000044 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h36
  · intro e0 bit; exact h41
  · intro e0 e1 bit; exact h46
private theorem h48 : ¬Fits 117 0x1f7fffffffffffffffffffffffff80 0x3ffc00000000000000000000000000 0x208000000000000000000000000000 0x220000000000000000000000000044 := by
  apply split (p:=113) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h47
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h49 : ¬Fits 117 0x1f7fffffffffffffffffffffffff90 0x3ffc00000000000000000000000000 0x208000000000000000000000000000 0x200000000000000000000000000040 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h27
  · intro e0 bit; exact h32
  · intro e0 e1 bit; exact h48
private theorem h50 : ¬Fits 117 0x1e7bfffffffffffffffffffffff780 0x3fffff000000000000000000000000 0x218400000000000000000000000000 0x200000000000000000000000000860 := by
  exact walk_sound 107 _ _ _ _ 0x354054e9e1c78e131230c9c288538c12899141c3590f388882336c898f128c7a33244a9e644868c0ed8f9548e0c944234e2220986a13848607706881a703c91e743d53826384a21274f0e488c68c369c81b64588874640ea51e81d131c753a4444842e325149e20550a036959102a3cfa92c99b0e2478e221e60eb91e3849e48a0f992ab4dab6480a0a 0 (by decide +kernel) 117
private theorem h51 : ¬Fits 117 0x1e7bfffffffffffffffffffffff780 0x3f87f0000000000000000000000000 0x239c40000000000000000000000000 0x200000000000000000000000000860 := by
  exact walk_sound 107 _ _ _ _ 0x333e45b9b2e84e8e1241ba5309118a32cc90d181cfb95448a0e42846115058c9b3a4869d4438f3626284883870b246c604915e710272c385244430ba83234cb93088e2848245073a74aa1645c8a82090c943cbcc265e8563a122840f 0 (by decide +kernel) 117
private theorem h52 : ¬Fits 117 0x1e7bfffffffffffffffffffffff780 0x3f87f0000000000000000000000000 0x218400000000000000000000000000 0x2200000000000000000000000008e6 := by
  exact walk_sound 107 _ _ _ _ 0xe4e0e585cb22103d02010596172241396345581b207d11034a8b11146499b3ce888a30c0ab42438409686cc20463c8214038fb2284051b4a3d0944a6050e4254e8a6ee888c1081c20309d114585c80a387c61944405226e507093671ab83085d166e68687 0 (by decide +kernel) 117
private theorem h53 : ¬Fits 117 0x1e7bfffffffffffffffffffffff790 0x3f87f0000000000000000000000000 0x218400000000000000000000000000 0x200000000000000000000000000860 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h50
  · intro e0 bit; exact h51
  · intro e0 e1 bit; exact h52
private theorem h54 : ¬Fits 117 0x1e7ffffffffffffffffffffffff790 0x3f87f0000000000000000000000000 0x218400000000000000000000000000 0x200000000000000000000000000060 := by
  apply split (p:=106) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h53
private theorem h55 : ¬Fits 117 0x1e7ffffffffffffffffffffffff790 0x3f8000000000000000000000000000 0x218430800000000000000000000000 0x200000000000000000000000000060 := by
  exact walk_sound 109 _ _ _ _ 0x3cd151e28291a3303909a2a74b35323c50c3e94a9c486c78a58d4e351e386a5305c8b03268a925a358202a1d33174211b430ddcae1ccda252a8109b3c89d38709c8b84ea52ab7244b10 0 (by decide +kernel) 117
private theorem h56 : ¬Fits 117 0x1e7ffffffffffffffffffffffff790 0x3f8000000000000000000000000000 0x218400000000000000000000000000 0x200400000000000000000000000060 := by
  exact walk_sound 109 _ _ _ _ 0x6e7cd953c88798729499d3e453201a3070a707c823464491f484d11c6a5870d1825d2424e0e91428c78e1ad4f12368470d366c79b506068c12c11164238f0d2274f0d3cdc811182843a508073a344510c1ed8e133a5890e4285a921e3451638611a0202929a188db13243c42d4650c24283ca244ad89112070e8e3ce088c3edc90d42d93221028487 0 (by decide +kernel) 117
private theorem h57 : ¬Fits 117 0x1e7fffffffffffffffffffffffff90 0x3f8000000000000000000000000000 0x218400000000000000000000000000 0x200000000000000000000000000060 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h54
  · intro e0 bit; exact h55
  · intro e0 e1 bit; exact h56
private theorem h58 : ¬Fits 117 0x1f7fffffffffffffffffffffffff90 0x3f8000000000000000000000000000 0x218400000000000000000000000000 0x200000000000000000000000000040 := by
  apply split (p:=112) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h57
private theorem h59 : ¬Fits 117 0x1e7ffffffffffffffffffffffffb80 0x3ffffe000000000000000000000000 0x208000000000000000000000000020 0x210000000000000000000000000042 := by
  exact walk_sound 108 _ _ _ _ 0xe5b2e4e4cd9c208110f1075d150e30f241680d9012d519a52548073084934744c40d6cd5aa31e80ca73048a143a905a2666081546d8a0f1280d1a746d19844d0e9774e4e0e 0 (by decide +kernel) 117
private theorem h60 : ¬Fits 117 0x1e7ffffffffffffffffffffffffb80 0x3ff800000000000000000000000000 0x208820000000000000000000000020 0x210000000000000000000000000042 := by
  exact walk_sound 108 _ _ _ _ 0x1a9f1ec4a96463c6b43e551b12e3c7363e4d8a0288460d3c90c19705090f10c518e2840f16427cb9d645080f6870a12483501a625c88c367c79b6250616625db8d1c2cf23288dd1218384226a58fa71a757961838bb22438d302cd4710162038c7290a2040211a0101c5a44848ab130cc4131c94f390ec8413286941a3ca0a9a386870b20b8d973e7870c3a9c82d6a5070b1ee91133e90417386038d5a9cba54a6cb0c646891b6a548a37438fab3c40589 0 (by decide +kernel) 117
private theorem h61 : ¬Fits 117 0x1e77fffffffffffffffffffffff980 0x3ffffc000000000000000000000000 0x208000000000000000000000000430 0x210840000000000000000000000042 := by
  exact walk_sound 106 _ _ _ _ 0x3840495942e84f101c2d11362607173e411221a21118744c7073e7d0942ae8a3a202c9253ae0a903c698a41a8db25244088b686838f 0 (by decide +kernel) 117
private theorem h62 : ¬Fits 117 0x1e77fffffffffffffffffffffff980 0x3ff800000000000000000000000000 0x209040000000000000000000000432 0x210840000000000000000000000042 := by
  exact walk_sound 106 _ _ _ _ 0x384444d8f68e121118d0f1340899931640738484cf9f2030da02489a941c344333e5501f16407a3486080b46c898c1cd12933c7480b4269a151c3509c64486986255b0d1c30407 0 (by decide +kernel) 117
private theorem h63 : ¬Fits 117 0x1e77fffffffffffffffffffffff980 0x3ff800000000000000000000000000 0x208000000000000000000000000430 0x2118c4200000000000000000000042 := by
  exact walk_sound 106 _ _ _ _ 0xd1c3128606a31e746a1225dc1f26cce93423463132551913a7c90b10c4a98424129f202d1221a91b9016203b24a60c16388861b201c5aa267cca5201d536243440e 0 (by decide +kernel) 117
private theorem h64 : ¬Fits 117 0x1e77fffffffffffffffffffffffb80 0x3ff800000000000000000000000000 0x208000000000000000000000000430 0x210840000000000000000000000042 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h61
  · intro e0 bit; exact h62
  · intro e0 e1 bit; exact h63
private theorem h65 : ¬Fits 117 0x1e7ffffffffffffffffffffffffb80 0x3ff800000000000000000000000000 0x208000000000000000000000000020 0x210840000000000000000000000042 := by
  apply split (p:=107) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h64
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h66 : ¬Fits 117 0x1e7fffffffffffffffffffffffff80 0x3ff800000000000000000000000000 0x208000000000000000000000000020 0x210000000000000000000000000042 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h59
  · intro e0 bit; exact h60
  · intro e0 e1 bit; exact h65
private theorem h67 : ¬Fits 117 0x1c7ffffffffffffffffffffffffb80 0x3f8fe0000000000000000000000000 0x228800000000000000000000000022 0x210000000000000000000000000052 := by
  exact walk_sound 107 _ _ _ _ 0xddc1c2c3cf9f2e84f1f222483336612181e44d1e2899a9322384324059b182c71a951a2581626e120938e098d10e109c703c89e44d5190181db21187469c667c80966649183c5060e667ca212e586a64ae880c1ed90924088b221a1d23a2440c1670889234e716961840f2d3a6da17707088b 0 (by decide +kernel) 117
private theorem h68 : ¬Fits 117 0x1c7ffffffffffffffffffffffffb80 0x3f8000000000000000000000000000 0x2288a2000000000000000000000022 0x210000000000000000000000000052 := by
  exact walk_sound 107 _ _ _ _ 0x356e849095c6c9a2102cf251e750103c74887123101d2480d901e7cf0c44d88921035b9f2e7dc122675c9e6ce8ea238a8b15447c48d606cb1d442468b1ee8e934c906147078a9936683a52890c12102c39d3e5139b2c3131d3091d141e2c48e 0 (by decide +kernel) 117
private theorem h69 : ¬Fits 117 0x1c7ffffffffffffffffffffffffb80 0x3f8000000000000000000000000000 0x228800000000000000000000000022 0x210840000000000000000000000052 := by
  exact walk_sound 107 _ _ _ _ 0xd9d3926751126a7861d40406956a7c79c3e3882b2a5cdb2284c58718e10232045a1a207cf0b2435b21209110d189100d46e890c161c437484501d2e492172c7c90b445141620304373470fb6284d1944a609986a55b8d1820709 0 (by decide +kernel) 117
private theorem h70 : ¬Fits 117 0x1c7fffffffffffffffffffffffff80 0x3f8000000000000000000000000000 0x228800000000000000000000000022 0x210000000000000000000000000052 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h67
  · intro e0 bit; exact h68
  · intro e0 e1 bit; exact h69
private theorem h71 : ¬Fits 117 0x1e7fffffffffffffffffffffffff80 0x3f8000000000000000000000000000 0x228800000000000000000000000022 0x210000000000000000000000000042 := by
  apply split (p:=113) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h70
private theorem h72 : ¬Fits 117 0x1c7ffffffffffffffffffffffffd80 0x3f9fc0000000000000000000000000 0x208000000000000000000000000030 0x231000000000000000000000000046 := by
  exact walk_sound 107 _ _ _ _ 0x1c23166c72c265920b1e7c71c405138e486c80b1a9cd172c58d105864f23187080b0e84e1142d87131a21b9b1ad13912c3c61b404c72420691924684f94182da1f2c88f0f1c7ce1346d090e1821b222c9089c443841d4c34eb426385a0443cfb424350201ad9c1016303b0446539d583c71360a099d3c487a3442108b3c203a8644860d4651a1d6c8080a 0 (by decide +kernel) 117
private theorem h73 : ¬Fits 117 0x1c7ffffffffffffffffffffffffd80 0x3f8000000000000000000000000000 0x209040000000000000000000000030 0x231000000000000000000000000046 := by
  exact walk_sound 107 _ _ _ _ 0xd879c1c68f901864f8c44886111ad9190409060a42695982c345b646551a0203111f2489c14163499f48390b56e44620187079f6a3c70b40b498a10d4f95448058e38808a3328ca90163101e2a8ce8d169500b6a4478a5e5ca1c343c5a26e389214049c9e4244c246c7920b208d18a42d098b2230407 0 (by decide +kernel) 117
private theorem h74 : ¬Fits 117 0x1c7ffffffffffffffffffffffffd80 0x3f8000000000000000000000000000 0x208000000000000000000000000030 0x231188000000000000000000000046 := by
  exact walk_sound 107 _ _ _ _ 0x65c154068f203c48c3626706993a407195034f2d364c7b55c6cc114a5cc252e508076c7492234587994048bb2263c38a16e1a1b2841b25226cf101e39c1b2294f0e1e90da3304c41f4428f2c283cf962285a911e2038d7480938465cf322e288262464e1c2c4ce2126615191e284386e7cc9f3c40eae283c5a140908185c51b0d242038c 0 (by decide +kernel) 117
private theorem h75 : ¬Fits 117 0x1c7fffffffffffffffffffffffff80 0x3f8000000000000000000000000000 0x208000000000000000000000000030 0x231000000000000000000000000046 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h72
  · intro e0 bit; exact h73
  · intro e0 e1 bit; exact h74
private theorem h76 : ¬Fits 117 0x1e7fffffffffffffffffffffffff80 0x3f8000000000000000000000000000 0x208000000000000000000000000020 0x231000000000000000000000000046 := by
  apply split (p:=113) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h75
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h77 : ¬Fits 117 0x1e7fffffffffffffffffffffffff90 0x3f8000000000000000000000000000 0x208000000000000000000000000020 0x210000000000000000000000000042 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h66
  · intro e0 bit; exact h71
  · intro e0 e1 bit; exact h76
private theorem h78 : ¬Fits 117 0x1f7fffffffffffffffffffffffff90 0x3f8000000000000000000000000000 0x208000000000000000000000000000 0x210000000000000000000000000042 := by
  apply split (p:=112) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h77
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h79 : ¬Fits 117 0x1f7fffffffffffffffffffffffffb0 0x3f8000000000000000000000000000 0x208000000000000000000000000000 0x200000000000000000000000000040 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h49
  · intro e0 bit; exact h58
  · intro e0 e1 bit; exact h78
private theorem h80 : ¬Fits 117 0x1fffffffffffffffffffffffffffb0 0x3f8000000000000000000000000000 0x208000000000000000000000000000 0x200000000000000000000000000000 := by
  apply split (p:=111) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h79
private theorem h81 : ¬Fits 117 0x1ffffffffffffffffffffffffffff0 0x3f8000000000000000000000000000 0x200000000000000000000000000000 0x200000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h19
  · intro e0 bit; exact h80
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h82 : ¬Fits 117 0x1bfffffffffffffffffffffffff760 0x3ffffff00000000000000000000000 0x240000000000000000000000000000 0x200000000000000000000000000008 := by
  exact walk_sound 110 _ _ _ _ 0x90a1534297a92a74e201ac51a9209541e36998986291a1526452271ca93b238949975c5572d6860ca62e85c3a6e70f1e50b90a568c552224b4f96 0 (by decide +kernel) 117
private theorem h83 : ¬Fits 117 0x1bfffffffffffffffffffffffff760 0x3fff80000000000000000000000000 0x240480000000000000000000000000 0x200000000000000000000000000008 := by
  exact walk_sound 110 _ _ _ _ 0xe19383dc0c1a219ae0ac430856a0b8a14e1b9b6848c1f6e88a262aa5d374e7d22732708a94c312175c508063e7dc93106db941824da06a40c1b2089b9128bd021643c4a6644d0215c8c2861474b373a4cf313640f265280a2d2e3d2a7646868e 0 (by decide +kernel) 117
private theorem h84 : ¬Fits 117 0x1bfffffffffffffffffffffffff760 0x3fff80000000000000000000000000 0x240000000000000000000000000000 0x200400000000000000000000000008 := by
  exact walk_sound 110 _ _ _ _ 0x42e563822392175878d98305060d5268c18265c7b84a694182a3451514c951e2a35195403499d3c6168a3ab51132015624288918e2a8110f44b8b8e1858d1a38a9b191c95a142219c282c850221c3d3253a8870542c0c0d148500e4c907063ae878a38e87b7203531a2479c8f72388996e68e1e32dcd851858fa71c64cb238459a026819151e550332e30ea82ac4c234050488 0 (by decide +kernel) 117
private theorem h85 : ¬Fits 117 0x1bffffffffffffffffffffffffff60 0x3fff80000000000000000000000000 0x240000000000000000000000000000 0x200000000000000000000000000008 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h82
  · intro e0 bit; exact h83
  · intro e0 e1 bit; exact h84
private theorem h86 : ¬Fits 117 0x1bbfffffffffffffffffffffffff20 0x3fff00000000000000000000000000 0x244800000000000000000000000000 0x200000000000000000000000000088 := by
  exact walk_sound 109 _ _ _ _ 0xe9090467859f743c61156c4bae4268f373e605a726c0e943c790912020d916c94b9e449d33822506b83c594a43e689881ad908f46e89100a7d00836a8b924c9041c7038905167918d4e7080b52587b82238c222c8101764e0c8512a12164a789924095cac26587a820a09a15448b173c7dc9c4cc13b1746460a 0 (by decide +kernel) 117
private theorem h87 : ¬Fits 117 0x1b3ffffffffffffffffffffffffd20 0x3fdfe0000000000000000000000000 0x24d920000000000000000000000000 0x2000000000000000000000000000c8 := by
  exact walk_sound 107 _ _ _ _ 0x2c34494b95844c8b649cc8a444cda1229d89d14355992e5121d2c9ca3626e1d14466d3361628690 0 (by decide +kernel) 117
private theorem h88 : ¬Fits 117 0x1b3ffffffffffffffffffffffffd20 0x3fc000000000000000000000000000 0x24db6c900000000000000000000000 0x2000000000000000000000000000c8 := by
  exact walk_sound 107 _ _ _ _ 0x356c908a23c405a04039012446470b10c11983edc88f448869b6a508080a7ce123ed8a0838d4937202d29b6a508a2684d1af70e840b0a28fa41a7c8302c4d29f34e0f9f3c612b75a909a14a3502c323c90c 0 (by decide +kernel) 117
private theorem h89 : ¬Fits 117 0x1b3ffffffffffffffffffffffffd20 0x3fc000000000000000000000000000 0x24d920000000000000000000000000 0x2010000000000000000000000000c8 := by
  exact walk_sound 107 _ _ _ _ 0xd4c9f1c40fa02271092143d3202680b234030e35282880b6e6c99f42348a13a410b924345a14234fb524310b5723c92330d070d16284363445025163cf202485b90163901f1888f0b1485b8c70388351a94a1b463d1984e6478c4cdd2226264c1830645a01680e961444405 0 (by decide +kernel) 117
private theorem h90 : ¬Fits 117 0x1b3fffffffffffffffffffffffff20 0x3fc000000000000000000000000000 0x24d920000000000000000000000000 0x2000000000000000000000000000c8 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h87
  · intro e0 bit; exact h88
  · intro e0 e1 bit; exact h89
private theorem h91 : ¬Fits 117 0x1bbfffffffffffffffffffffffff20 0x3fc000000000000000000000000000 0x24d920000000000000000000000000 0x200000000000000000000000000088 := by
  apply split (p:=111) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h90
private theorem h92 : ¬Fits 117 0x1b3fffffffffffffffffffffffff00 0x3ffe00000000000000000000000000 0x244800000000000000000000000048 0x20800000000000000000000000008a := by
  exact walk_sound 107 _ _ _ _ 0xd52123a6c71a746069a2e40caf303c48c667c79f6c4c81c46391b0223441f38d468840e440966d8e221c513163080e892078e1036d4b0f103121b2e9139068748205c647882e94a9e6a44a0e16bd096448080d643cf222090ca52e405894a4cea040406a12490d10129908e2ac8c35123c5887290a9d464472346450332c406a83c7991b2e7cfa2249111f426060a 0 (by decide +kernel) 117
private theorem h93 : ¬Fits 117 0x1a3ffffffffffffffffffffffffe00 0x3fffc0000000000000000000000000 0x256a4000000000000000000000004a 0x2080000000000000000000000000aa := by
  exact walk_sound 105 _ _ _ _ 0x6c9cb1d1ca8a1e48e4b8b1e79ba5329929a526090d148db9f308cf8e3ce890d167d00d2eb8a8e38e883a143c609 0 (by decide +kernel) 117
private theorem h94 : ¬Fits 117 0x1a3ffffffffffffffffffffffffe00 0x3fc000000000000000000000000000 0x256f6a40000000000000000000004a 0x2080000000000000000000000000aa := by
  exact walk_sound 105 _ _ _ _ 0x31ba0267d08946e460b1c7510e36c4a0c2ad4bb6183c6b044552094cd8a915ce4b39724ca9b4c68ba34024619486109b262459068b4b172070e97229079a205ce124a71417223848a 0 (by decide +kernel) 117
private theorem h95 : ¬Fits 117 0x1a3ffffffffffffffffffffffffe00 0x3fc000000000000000000000000000 0x256a4000000000000000000000004a 0x20a0800000000000000000000000aa := by
  exact walk_sound 105 _ _ _ _ 0x6c2dba11229c1c2a7c91f18a8d163a8858a44d4a8f6635a1a248c8223c24ab730305212a94c903ad0bb514306a33e7882262498b2143078e 0 (by decide +kernel) 117
private theorem h96 : ¬Fits 117 0x1a3fffffffffffffffffffffffff00 0x3fc000000000000000000000000000 0x256a4000000000000000000000004a 0x2080000000000000000000000000aa := by
  apply split (p:=8) (by decide)
  · intro bit; exact h93
  · intro e0 bit; exact h94
  · intro e0 e1 bit; exact h95
private theorem h97 : ¬Fits 117 0x1b3fffffffffffffffffffffffff00 0x3fc000000000000000000000000000 0x256a4000000000000000000000004a 0x20800000000000000000000000008a := by
  apply split (p:=112) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h96
private theorem h98 : ¬Fits 117 0x1b3fffffffffffffffffffffffff00 0x3fc000000000000000000000000000 0x244800000000000000000000000048 0x21840000000000000000000000008e := by
  exact walk_sound 107 _ _ _ _ 0x68794234640c1f28b9c23185cb9a1648a373874593447c81d625460f6c74736404879b4430c322a4088a6884920442c8a5205d20f1e80f10162921f40510b424406323868db52c4101d1e9991320304b24044e1f2a41a1c348dd142435aa12680e10188108b6ae498d427879d70546a0689110b12296b312d101542e890f3e8c8176455c0c1e245b4445522630c890c1a8528d42c898f1274e17366cd3a322c508 0 (by decide +kernel) 117
private theorem h99 : ¬Fits 117 0x1b3fffffffffffffffffffffffff20 0x3fc000000000000000000000000000 0x244800000000000000000000000048 0x20800000000000000000000000008a := by
  apply split (p:=5) (by decide)
  · intro bit; exact h92
  · intro e0 bit; exact h97
  · intro e0 e1 bit; exact h98
private theorem h100 : ¬Fits 117 0x1bbfffffffffffffffffffffffff20 0x3fc000000000000000000000000000 0x244800000000000000000000000000 0x20800000000000000000000000008a := by
  apply split (p:=111) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h99
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h101 : ¬Fits 117 0x1bbfffffffffffffffffffffffff60 0x3fc000000000000000000000000000 0x244800000000000000000000000000 0x200000000000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h86
  · intro e0 bit; exact h91
  · intro e0 e1 bit; exact h100
private theorem h102 : ¬Fits 117 0x1bffffffffffffffffffffffffff60 0x3fc000000000000000000000000000 0x244800000000000000000000000000 0x200000000000000000000000000008 := by
  apply split (p:=110) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h101
private theorem h103 : ¬Fits 117 0x1bbfffffffffffffffffffffffff00 0x3ffff8000000000000000000000000 0x240000000000000000000000000090 0x204000000000000000000000000008 := by
  exact walk_sound 108 _ _ _ _ 0x6c8b4529092830589a3222528f329c6a2625c80c4a5cd1e445049a425c6166669a2050e890f108da3a3e34fa62844a1c4e60e19245451b48291ba1e30eb42835412345d3894e6d51712313265c8880e28a8d173ac4d1364805274839435743c9273e5571c4680b0b 0 (by decide +kernel) 117
private theorem h104 : ¬Fits 117 0x1bbfffffffffffffffffffffffff00 0x3fff00000000000000000000000000 0x252000000000000000000000000094 0x204000000000000000000000000008 := by
  exact walk_sound 108 _ _ _ _ 0x3e8071f683c50f44e129c4654ca52231419307930a1e7520c38e888e122dc1e34751132c98c92148d00a368088c34bca3a164048d70d539242985a320a0b0b123951832885a336484a74a25a3a222862328dd3157270a233e7878a16bcd1738e4a0c4ed0a8e1275099366cb347468688 0 (by decide +kernel) 117
private theorem h105 : ¬Fits 117 0x1bbfffffffffffffffffffffffff00 0x3fff00000000000000000000000000 0x240000000000000000000000000090 0x214200000000000000000000000008 := by
  exact walk_sound 108 _ _ _ _ 0x150f3678f992ed529214c51143ec490f1c69296408490b1ac5218427498a38907aa505490d18c11153894a0d3c8c5a35854710367cc1f2680f902e8c8883edc90a4680eb14258609 0 (by decide +kernel) 117
private theorem h106 : ¬Fits 117 0x1bbfffffffffffffffffffffffff20 0x3fff00000000000000000000000000 0x240000000000000000000000000090 0x204000000000000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h103
  · intro e0 bit; exact h104
  · intro e0 e1 bit; exact h105
private theorem h107 : ¬Fits 117 0x1b3fffffffffffffffffffffffff00 0x3ffe00000000000000000000000000 0x249000000000000000000000000092 0x204000000000000000000000000048 := by
  exact walk_sound 107 _ _ _ _ 0x6518e469070d3a787195e6080a448041f24bcd08147db383e8c6945068ba54c2881d4035039223840b4a58c22485da183479d131a28e182c909282c345203c397ba242c40c6ed539246845a2287458a1c74e0e4a20fba1c2cfa31ccdd101435ca42ab891d42e880d14b921d42497131a290a014615151c2c4203e64e9e2e8d2a34460609 0 (by decide +kernel) 117
private theorem h108 : ¬Fits 117 0x1a3ffffffffffffffffffffffffe00 0x3fffc0000000000000000000000000 0x25b480000000000000000000000096 0x204000000000000000000000000068 := by
  exact walk_sound 105 _ _ _ _ 0x749881b18a0c1d448068a1c7c59e3e84b942a68e262e4050f7080b9e4230dba2a345244c513992484e29462c709 0 (by decide +kernel) 117
private theorem h109 : ¬Fits 117 0x1a3ffffffffffffffffffffffffe00 0x3fc000000000000000000000000000 0x25b5b4800000000000000000000096 0x204000000000000000000000000068 := by
  exact walk_sound 105 _ _ _ _ 0x1b9a2a80e111e80f1340d48921868d92446c78a34d8b10722c70d4a4cda11e81b112475a9f687509334e09a428b4b1424a8c151435a2c2c546ae28552a61838d9b30912ba1e30809 0 (by decide +kernel) 117
private theorem h110 : ¬Fits 117 0x1a3ffffffffffffffffffffffffe00 0x3fc000000000000000000000000000 0x25b480000000000000000000000096 0x206040000000000000000000000068 := by
  exact walk_sound 105 _ _ _ _ 0x364a60b1f188ca17443991b2c35ca02a9108d18c0f163ccca8d16e9111447c68e4290921724868b36749235c5468a6884a9e42388214640f33743860d5085020202d1124e6458c483d09a18d9c8e1a28a225e48536426481a5c5851e5c59b0a1838589 0 (by decide +kernel) 117
private theorem h111 : ¬Fits 117 0x1a3fffffffffffffffffffffffff00 0x3fc000000000000000000000000000 0x25b480000000000000000000000096 0x204000000000000000000000000068 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h108
  · intro e0 bit; exact h109
  · intro e0 e1 bit; exact h110
private theorem h112 : ¬Fits 117 0x1b3fffffffffffffffffffffffff00 0x3fc000000000000000000000000000 0x25b480000000000000000000000096 0x204000000000000000000000000048 := by
  apply split (p:=112) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h111
private theorem h113 : ¬Fits 117 0x1a3ffffffffffffffffffffffffd00 0x3fdfe0000000000000000000000000 0x2490000000000000000000000000b6 0x21420000000000000000000000004a := by
  exact walk_sound 105 _ _ _ _ 0xdda1f20358a1247cd901628e1c2090e901485d121a3d392345cb941c90928323c5394c450b628491266c8080c 0 (by decide +kernel) 117
private theorem h114 : ¬Fits 117 0x1a3ffffffffffffffffffffffffd00 0x3fc000000000000000000000000000 0x2492480000000000000000000000b6 0x21420000000000000000000000004a := by
  exact walk_sound 105 _ _ _ _ 0x1b383e945116c68a19606088d6e908223e386a03c390342c3c5086c84821363899c7248d38263869b40410342a3d1b526d1a3a103050b 0 (by decide +kernel) 117
private theorem h115 : ¬Fits 117 0x1a3ffffffffffffffffffffffffd00 0x3fc000000000000000000000000000 0x2490000000000000000000000000b6 0x2152a100000000000000000000004a := by
  exact walk_sound 105 _ _ _ _ 0x7240ea01cd4e0c14806956a70b1d3e347203c40d3526345b43e58e9f2e2db1e2e91c1216287b44040fa2203c59d48311b6243c6b5345d2981a50da02471a141e30508 0 (by decide +kernel) 117
private theorem h116 : ¬Fits 117 0x1a3fffffffffffffffffffffffff00 0x3fc000000000000000000000000000 0x2490000000000000000000000000b6 0x21420000000000000000000000004a := by
  apply split (p:=9) (by decide)
  · intro bit; exact h113
  · intro e0 bit; exact h114
  · intro e0 e1 bit; exact h115
private theorem h117 : ¬Fits 117 0x1b3fffffffffffffffffffffffff00 0x3fc000000000000000000000000000 0x249000000000000000000000000092 0x21420000000000000000000000004a := by
  apply split (p:=112) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h116
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h118 : ¬Fits 117 0x1b3fffffffffffffffffffffffff20 0x3fc000000000000000000000000000 0x249000000000000000000000000092 0x204000000000000000000000000048 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h107
  · intro e0 bit; exact h112
  · intro e0 e1 bit; exact h117
private theorem h119 : ¬Fits 117 0x1bbfffffffffffffffffffffffff20 0x3fc000000000000000000000000000 0x249000000000000000000000000092 0x204000000000000000000000000008 := by
  apply split (p:=111) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h118
private theorem h120 : ¬Fits 117 0x1bbfffffffffffffffffffffffff20 0x3fc000000000000000000000000000 0x240000000000000000000000000090 0x20c100000000000000000000000008 := by
  exact walk_sound 109 _ _ _ _ 0xe8f302e9119d726108e4284711484d6a42894e8e2e41b3438447b53850f21284459e4250d1e2889b8f16447324a510251644d9b309579422386b96ed0e940a25a1d2a35ba12084f921c31a1e2e84f0c2894eb8184c80b706ca233e5489d2a4100c3cd4b0f1c8129138d4a8e4855a191e6da156c2468c1621d372e4879f4e3129d2a908883a9cd1b6244b904a5cf222e38a204848e9c20659121e152ab72505a63ee07aa384468a 0 (by decide +kernel) 117
private theorem h121 : ¬Fits 117 0x1bbfffffffffffffffffffffffff60 0x3fc000000000000000000000000000 0x240000000000000000000000000090 0x204000000000000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h106
  · intro e0 bit; exact h119
  · intro e0 e1 bit; exact h120
private theorem h122 : ¬Fits 117 0x1bffffffffffffffffffffffffff60 0x3fc000000000000000000000000000 0x240000000000000000000000000000 0x204000000000000000000000000008 := by
  apply split (p:=110) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h121
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h123 : ¬Fits 117 0x1bffffffffffffffffffffffffffe0 0x3fc000000000000000000000000000 0x240000000000000000000000000000 0x200000000000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h85
  · intro e0 bit; exact h102
  · intro e0 e1 bit; exact h122
private theorem h124 : ¬Fits 117 0x1bbfffffffffffffffffffffffff00 0x3dffef000000000000000000000000 0x264000000000000000000000000000 0x200000000000000000000000000088 := by
  exact walk_sound 108 _ _ _ _ 0x1b1c2478f0a208d08f3ee890d1cb4f983e7468a48d4911107538b3c9470a38e46b820451232e78e9570684095e7c9a63e3ca25463d11b6e3c99034a86a628a18142a6cf9c2ab0ca74280c0c 0 (by decide +kernel) 117
private theorem h125 : ¬Fits 117 0x1bbfffffffffffffffffffffffff00 0x3dfbc0000000000000000000000000 0x26d900000000000000000000000000 0x200000000000000000000000000088 := by
  exact walk_sound 108 _ _ _ _ 0x706b85c68c0e5e50b97625090f504cc9d3244a294c81316263451a7288c2334d8b11369499d505c892687122f4028689 0 (by decide +kernel) 117
private theorem h126 : ¬Fits 117 0x1b3ffffffffffffffffffffffffd00 0x3dfffde00000000000000000000000 0x26400000000000000000000000004c 0x20800000000000000000000000008a := by
  exact walk_sound 106 _ _ _ _ 0x1297307d20c227929042e080b1480f903c6868e367051272445885268c1f3e288a240291ab2c4069c7480e3730d4f0f 0 (by decide +kernel) 117
private theorem h127 : ¬Fits 117 0x1b3ffffffffffffffffffffffffd00 0x3dfbc0000000000000000000000000 0x26532000000000000000000000004c 0x20800000000000000000000000008a := by
  exact walk_sound 106 _ _ _ _ 0x657a01674725206518e1e8879b4a413201088d0e142c62a2870d303240d9f2c75a9416209212ce488e1e8ce39184050d 0 (by decide +kernel) 117
private theorem h128 : ¬Fits 117 0x1b3ffffffffffffffffffffffffd00 0x3dfbc0000000000000000000000000 0x26400000000000000000000000004c 0x20904000000000000000000000008a := by
  exact walk_sound 106 _ _ _ _ 0xd459c1cdd0971e9069b4c41222423458c545cca24e305a040313b5283480a7274b1e4c34823429051b6a5868c448130a56e0a0e46e47381e30588 0 (by decide +kernel) 117
private theorem h129 : ¬Fits 117 0x1b3fffffffffffffffffffffffff00 0x3dfbc0000000000000000000000000 0x26400000000000000000000000004c 0x20800000000000000000000000008a := by
  apply split (p:=9) (by decide)
  · intro bit; exact h126
  · intro e0 bit; exact h127
  · intro e0 e1 bit; exact h128
private theorem h130 : ¬Fits 117 0x1bbfffffffffffffffffffffffff00 0x3dfbc0000000000000000000000000 0x264000000000000000000000000000 0x20800000000000000000000000008a := by
  apply split (p:=111) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h129
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h131 : ¬Fits 117 0x1bbfffffffffffffffffffffffff40 0x3dfbc0000000000000000000000000 0x264000000000000000000000000000 0x200000000000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h124
  · intro e0 bit; exact h125
  · intro e0 e1 bit; exact h130
private theorem h132 : ¬Fits 117 0x1bbfffffffffffffffffffffffff40 0x3c7800000000000000000000000000 0x277200000000000000000000000000 0x200000000000000000000000000088 := by
  exact walk_sound 109 _ _ _ _ 0x188c3685286148918a26c4d8a0c2d198626451c6c29a8c1a394b42a6c7376c6cd175a6cca13a5090f36d901144808903284e9f5c44a92109dba426c4f17407078d16d92134e79b1328214103085192467db141e94f0b46c07913cccda8629d7ba2820609 0 (by decide +kernel) 117
private theorem h133 : ¬Fits 117 0x1bbffffffffffffffffffffffffb40 0x3c7f1e000000000000000000000000 0x264000000000000000000000000000 0x21000000000000000000000000008c := by
  exact walk_sound 108 _ _ _ _ 0x1a9e28b0b1c3a708091c711904c8908b10951913ad4a8f1231195345930f3c908946a5870c3a8c61454607a03831a3a1e245867280a1d38547394e551164e5c98b0cbcb152668c8c42395162618d9b2e955941e2c4264259086487c4094ce8a8c5658ca31268b951c9d1276a8098d 0 (by decide +kernel) 117
private theorem h134 : ¬Fits 117 0x1bbffffffffffffffffffffffffb40 0x3c7800000000000000000000000000 0x264990000000000000000000000000 0x21000000000000000000000000008c := by
  exact walk_sound 108 _ _ _ _ 0x647089f403c8312c612104879a921834435424cd99206da1110311a01081a1222345b33260ea1202cf992a79b101a2121e2a8991022312a6646099e44e089e4a40aa62e6119a18491222a89aba222058e72849a824693881ae4e143074a0648dca0b1cccb9944d4a103a7c799584990d2220609 0 (by decide +kernel) 117
private theorem h135 : ¬Fits 117 0x1bb7fffffffffffffffffffffffb00 0x3cf9e0000000000000000000000000 0x2640000000000000000000000004c8 0x21084000000000000000000000008c := by
  exact walk_sound 106 _ _ _ _ 0x353c3db1f284069b4451093525480c16d5014469458c3c8c6246a5080e1294c98427849148557161881b9312350a33e7c70938dca0d3cdc8371e30588 0 (by decide +kernel) 117
private theorem h136 : ¬Fits 117 0x1bb7fffffffffffffffffffffffb00 0x3c7800000000000000000000000000 0x2640000000000000000000000004c8 0x218c6100000000000000000000008e := by
  exact walk_sound 106 _ _ _ _ 0x354a89034445599822a100e12e4f93467c48c1ed911122793121ac479a444508d4068a0c12a4b954a908172c74f37223078b6accb141cccb924838631245d18f444929722306b36e887a0467488c3c88617625098e12e9b9e423892f445d0ba26385b24060e1e2824e9d2281b921c34608 0 (by decide +kernel) 117
private theorem h137 : ¬Fits 117 0x1bb7fffffffffffffffffffffffb40 0x3c7800000000000000000000000000 0x2640000000000000000000000004c8 0x21084000000000000000000000008c := by
  apply split (p:=6) (by decide)
  · intro bit; exact h135
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h136
private theorem h138 : ¬Fits 117 0x1bbffffffffffffffffffffffffb40 0x3c7800000000000000000000000000 0x264000000000000000000000000000 0x21084000000000000000000000008c := by
  apply split (p:=107) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h137
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h139 : ¬Fits 117 0x1bbfffffffffffffffffffffffff40 0x3c7800000000000000000000000000 0x264000000000000000000000000000 0x21000000000000000000000000008c := by
  apply split (p:=10) (by decide)
  · intro bit; exact h133
  · intro e0 bit; exact h134
  · intro e0 e1 bit; exact h138
private theorem h140 : ¬Fits 117 0x1bbfffffffffffffffffffffffff60 0x3c7800000000000000000000000000 0x264000000000000000000000000000 0x200000000000000000000000000088 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h131
  · intro e0 bit; exact h132
  · intro e0 e1 bit; exact h139
private theorem h141 : ¬Fits 117 0x1bffffffffffffffffffffffffff60 0x3c7800000000000000000000000000 0x264000000000000000000000000000 0x200000000000000000000000000008 := by
  apply split (p:=110) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h140
private theorem h142 : ¬Fits 117 0x1bfffffffffffffffffffffffff760 0x3c0780000000000000000000000000 0x264c80000000000000000000000000 0x200000000000000000000000000008 := by
  exact walk_sound 110 _ _ _ _ 0xe060d66306b36e7880c6e7889a3c5430d1220a391845ca32ed131b1a898222a8d71930289302cd069e46411342228cb8309d81260e848a101539938807a132b4b1320743370ae1b890c29294426c8a366412b2343460e 0 (by decide +kernel) 117
private theorem h143 : ¬Fits 117 0x1bfffffffffffffffffffffffff760 0x3c0000000000000000000000000000 0x264cc9900000000000000000000000 0x200000000000000000000000000008 := by
  exact walk_sound 110 _ _ _ _ 0x149044513a62298a146e4c92726e1b944e30bb86ac0cb93260b366a7ca095e60b8f4a357276264b15 0 (by decide +kernel) 117
private theorem h144 : ¬Fits 117 0x1bfffffffffffffffffffffffff760 0x3c0000000000000000000000000000 0x264c80000000000000000000000000 0x200400000000000000000000000008 := by
  exact walk_sound 110 _ _ _ _ 0x99a3a44486a526690231e4072068908a33088d9024218231c888273a5091f206ca26704c9081259aa12ae1129363880f507539248e08931050e8e4a4103920498a670d8f963c2048a 0 (by decide +kernel) 117
private theorem h145 : ¬Fits 117 0x1bffffffffffffffffffffffffff60 0x3c0000000000000000000000000000 0x264c80000000000000000000000000 0x200000000000000000000000000008 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h142
  · intro e0 bit; exact h143
  · intro e0 e1 bit; exact h144
private theorem h146 : ¬Fits 117 0x1bbfffffffffffffffffffffffff00 0x3c00000000000000000000000000f0 0x27ffc8000000000000000000000000 0x204000000000000000000000000008 := by
  exact walk_sound 108 _ _ _ _ 0x38424149a364920a1ca8d9a3ee0a8e4a694171c246b03660e201c78b8e1230e211c85c11203c42d5260f38344d2b84c8d039444521346647122ca969c46e111018a8d1344511094c708081a98a15444d08a4a689084c5141c10815921e3470b 0 (by decide +kernel) 117
private theorem h147 : ¬Fits 117 0x1bbffffffffffffffffffffffffd00 0x3c1e000000000000000000000000f0 0x277200000000000000000000000000 0x20c100000000000000000000000008 := by
  exact walk_sound 107 _ _ _ _ 0x1ba228d0d972ec0b10146d19236d0a0d485d8161e210b820659174834c1b2c28f36242db9a308900a1e81b9646c890a20c8d19423d1b32838aa432c0b8f3a718a21a2840c 0 (by decide +kernel) 117
private theorem h148 : ¬Fits 117 0x1bbffffffffffffffffffffffffd00 0x3c00000000000000000000000000f0 0x2773b9000000000000000000000000 0x20c100000000000000000000000008 := by
  exact walk_sound 107 _ _ _ _ 0x191b2688e0e2894fa0208dd391c3c52e32590b8283909b4c5c88a485dd122e9cab9143460b 0 (by decide +kernel) 117
private theorem h149 : ¬Fits 117 0x1bbffffffffffffffffffffffffd00 0x3c00000000000000000000000000f0 0x277200000000000000000000000000 0x20d160800000000000000000000008 := by
  exact walk_sound 107 _ _ _ _ 0x3ca9b3838505243c58a23222d337444cd992e758941635bb02a5071e384c7b4286518f44e89101431c9f2888cb026309292c64e1c1c44e1a269d4141c30588 0 (by decide +kernel) 117
private theorem h150 : ¬Fits 117 0x1bbfffffffffffffffffffffffff00 0x3c00000000000000000000000000f0 0x277200000000000000000000000000 0x20c100000000000000000000000008 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h147
  · intro e0 bit; exact h148
  · intro e0 e1 bit; exact h149
private theorem h151 : ¬Fits 117 0x1bbfffffffffffffffffffffffff40 0x3c00000000000000000000000000f0 0x277200000000000000000000000000 0x204000000000000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h146
  · intro e0 e1 bit; exact h150
private theorem h152 : ¬Fits 117 0x1bbfffffffffffffffffffffffff00 0x3c00000000000000000000000000f0 0x26d900000000000000000000000000 0x214200000000000000000000000008 := by
  exact walk_sound 108 _ _ _ _ 0x385678a8d46e0ea51240420707492642387a3343c52e404ce212034e95287dc16203d0322a2d4384650c193890d90122d0231a90e0e1291c9316211196a4c7216a506a540a0b0e3ee0999442c48a468101046698951e2d1b92478d31442868c 0 (by decide +kernel) 117
private theorem h153 : ¬Fits 117 0x1bbfffffffffffffffffffffffff00 0x3c00000000000000000000000000f0 0x264000000000000000000000000000 0x21c708000000000000000000000008 := by
  exact walk_sound 108 _ _ _ _ 0x367475c2422e0f8e5c888147490b1b3858a3842493162888a8a70789a27438a091ee111044846115250b20268ca23304c40d3ae10934465a931c2129c143dc122025d37708488d6a50aa4464c725345cc1d223c9243aa0b91202529e2c7110c2074e9146dc98e1e7500f3ed0a0e447d08c3adc70f142440b 0 (by decide +kernel) 117
private theorem h154 : ¬Fits 117 0x1bbfffffffffffffffffffffffff40 0x3c00000000000000000000000000f0 0x264000000000000000000000000000 0x214200000000000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h152
  · intro e0 e1 bit; exact h153
private theorem h155 : ¬Fits 117 0x1bbfffffffffffffffffffffffff60 0x3c00000000000000000000000000f0 0x264000000000000000000000000000 0x204000000000000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h151
  · intro e0 e1 bit; exact h154
private theorem h156 : ¬Fits 117 0x1bffffffffffffffffffffffffff60 0x3c0000000000000000000000000000 0x264000000000000000000000000000 0x204000000000000000000000000008 := by
  apply split (p:=110) (by decide)
  · intro bit; exact h155
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h157 : ¬Fits 117 0x1bffffffffffffffffffffffffffe0 0x3c0000000000000000000000000000 0x264000000000000000000000000000 0x200000000000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h141
  · intro e0 bit; exact h145
  · intro e0 e1 bit; exact h156
private theorem h158 : ¬Fits 117 0x1bfffffffffffffffffffffffffec0 0x3dfde0000000000000000000000000 0x240000000000000000000000000000 0x220000000000000000000000000008 := by
  exact walk_sound 110 _ _ _ _ 0x42d5b9f1a3ce281a890890e4171d286999626813933ca8b120e3141a2eb920f40d4a9242a061c566479e249d027423838b727c7b02c5120720c52174624e111c2db2430909a8303858d4661d111699d131e2462c4459221442c89c3044e3a282cfb4243c61e44493382630caf4079b1f1a2431a585c9a47048b2f3494ba664d88943679421746dd1f7080a8a 0 (by decide +kernel) 117
private theorem h159 : ¬Fits 117 0x1bdffffffffffffffffffffffffe40 0x3dfbc0000000000000000000000000 0x242400000000000000000000000000 0x220000000000000000000000000118 := by
  exact walk_sound 108 _ _ _ _ 0x366234e8e3a8090f12c9c2328806a534486343e60db424310b4223448b6880aa31888d921ad0d1234d0a8d48d490c1279c983084bba322c52568a4a991cccd134868b8b1e94b184650c1d265149722304936e84a234a5d6941e30f3a2a413186c3888d14991952a988a62878e3428444b53c349ba3239235243c51e3e411b6243502446b0b0e14b8c133ac4894287d32c4454586 0 (by decide +kernel) 117
private theorem h160 : ¬Fits 117 0x1bdffffffffffffffffffffffffe40 0x3de000000000000000000000000000 0x246c48000000000000000000000000 0x220000000000000000000000000118 := by
  exact walk_sound 108 _ _ _ _ 0x19a2228508d208118d46dc90c1cd0d173a849113e9461f665880b545c3333e54f1f2438ea22485a131e2cf1e1681a8f208db112e98c3716306946a68a302e34309687899f3c3881e384d1b3243831f4040e9f1c18e3528e430f167ce0b42cca8e36e5c24226131028e51953a94b0b5a70d1874586214038a2930403091ae91123a74b8e442cda02e91b3a28304b54a4d11c28350202275b0f243830a 0 (by decide +kernel) 117
private theorem h161 : ¬Fits 117 0x1bdffffffffffffffffffffffffe40 0x3de000000000000000000000000000 0x242400000000000000000000000000 0x22440000000000000000000000011a := by
  exact walk_sound 108 _ _ _ _ 0x6c90e1b1e69aa42a80f8f1a2d99b268d08d24e10103ed8b121825996288128c22d0f9430d8a911c7cf9148cca0e483ce8e30d0bb3123460b14d9bb43e5069f3e50827304d1904ce490d467491f684c80918dcd143a847913e8861c684c90e449510d42e4a0c4ecd29e1624506 0 (by decide +kernel) 117
private theorem h162 : ¬Fits 117 0x1bdffffffffffffffffffffffffec0 0x3de000000000000000000000000000 0x242400000000000000000000000000 0x220000000000000000000000000118 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h159
  · intro e0 bit; exact h160
  · intro e0 e1 bit; exact h161
private theorem h163 : ¬Fits 117 0x1bfffffffffffffffffffffffffec0 0x3de000000000000000000000000000 0x242400000000000000000000000000 0x220000000000000000000000000008 := by
  apply split (p:=109) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h162
private theorem h164 : ¬Fits 117 0x1bdffffffffffffffffffffffffe40 0x3dfbc0000000000000000000000000 0x240000000000000000000000000120 0x222200000000000000000000000008 := by
  exact walk_sound 108 _ _ _ _ 0x42d10903834ea3223c51d3c490b528407294454e9e20455143869894202db9d208500f1690ab624385065c6cc20448870a3898722305488d32e8c223a9452074485b8745c609 0 (by decide +kernel) 117
private theorem h165 : ¬Fits 117 0x1b9ffffffffffffffffffffffffe00 0x3df780000000000000000000000000 0x244800000000000000000000000122 0x222200000000000000000000000088 := by
  exact walk_sound 106 _ _ _ _ 0x3a6450b8d6688a8b606cb1f6a5080e70949a040487224040f32243858a6e5c891462d1b22a38d9a1e7dc0f1681a1420853324028609 0 (by decide +kernel) 117
private theorem h166 : ¬Fits 117 0x1b9ffffffffffffffffffffffffe00 0x3de000000000000000000000000000 0x24d920000000000000000000000126 0x222200000000000000000000000088 := by
  exact walk_sound 106 _ _ _ _ 0x343c3db9b2e2dba0268d01314391922e888a21a98c10169118b38d098e1431aa52280f101c7d29042d0a0f1668d9240d0b1146d099c667920c1629a1e3284a322a485a222c8a8b30c8b321440689 0 (by decide +kernel) 117
private theorem h167 : ¬Fits 117 0x1b9ffffffffffffffffffffffffe00 0x3de000000000000000000000000000 0x244800000000000000000000000122 0x22aa8800000000000000000000008a := by
  exact walk_sound 106 _ _ _ _ 0xcd0a744e9092488860d74e110b447c58d22d0f93468480f387c61b5e5080e14cce923c846107268a1f6a4078e72749a53e4061e7041cb7223c589 0 (by decide +kernel) 117
private theorem h168 : ¬Fits 117 0x1b9ffffffffffffffffffffffffe40 0x3de000000000000000000000000000 0x244800000000000000000000000122 0x222200000000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h165
  · intro e0 bit; exact h166
  · intro e0 e1 bit; exact h167
private theorem h169 : ¬Fits 117 0x1bdffffffffffffffffffffffffe40 0x3de000000000000000000000000000 0x244800000000000000000000000122 0x222200000000000000000000000008 := by
  apply split (p:=110) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h168
private theorem h170 : ¬Fits 117 0x1bdffffffffffffffffffffffffe40 0x3de000000000000000000000000000 0x240000000000000000000000000120 0x226644000000000000000000000008 := by
  exact walk_sound 108 _ _ _ _ 0x3d89c32612a024e0d22266cb173c6cb206e3830b1e8cb98483911f2a348376c6c98e4240c251c6cf931635aa3246d1121c7901142d8b1216299a0266d0101c75090407480d16ccd91422d1362438e9e208d99124245066a78a1e366481a425123824385333a48e1f2235138264048c 0 (by decide +kernel) 117
private theorem h171 : ¬Fits 117 0x1bdffffffffffffffffffffffffec0 0x3de000000000000000000000000000 0x240000000000000000000000000120 0x222200000000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h164
  · intro e0 bit; exact h169
  · intro e0 e1 bit; exact h170
private theorem h172 : ¬Fits 117 0x1bfffffffffffffffffffffffffec0 0x3de000000000000000000000000000 0x240000000000000000000000000000 0x222200000000000000000000000008 := by
  apply split (p:=109) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h171
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h173 : ¬Fits 117 0x1bffffffffffffffffffffffffffc0 0x3de000000000000000000000000000 0x240000000000000000000000000000 0x220000000000000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h158
  · intro e0 bit; exact h163
  · intro e0 e1 bit; exact h172
private theorem h174 : ¬Fits 117 0x1bdffffffffffffffffffffffffe80 0x3cfcf0000000000000000000000000 0x252000000000000000000000000000 0x220000000000000000000000000118 := by
  exact walk_sound 108 _ _ _ _ 0x1d383478a113280b253e808091875aa124891a21a3101b288db1218243aa3058fb824451250e6db941a2528e4c64926684dd071e30526708510a207500d404d3161a288b3445ce972c44b963e8cd111275c8e743c50718c4d144a319a33ad080e148101040e890e12bcf97408880944e890d36dd027747c88b 0 (by decide +kernel) 117
private theorem h175 : ¬Fits 117 0x1bdffffffffffffffffffffffffe80 0x3c3c00000000000000000000000000 0x25b480000000000000000000000000 0x220000000000000000000000000118 := by
  exact walk_sound 108 _ _ _ _ 0x25587d1aa325189634344b9708c7a16c7070a726c89e405491d3a5d11c4c5490a181db1e2c58e1d1e8111040b0a911c908163a5d31a4e5088c5298c2c2a34fad26d5b891c2838b 0 (by decide +kernel) 117
private theorem h176 : ¬Fits 117 0x1bdffffffffffffffffffffffffe80 0x3c3c00000000000000000000000000 0x252000000000000000000000000000 0x22880000000000000000000000011c := by
  exact walk_sound 108 _ _ _ _ 0x6a4502434e11146044d1730587896a6cc18344c88d6c9899e464071e3850f32263078a6878b1d403881c3460f3224307a04238fb724311203e31d0e1a285b5707d10d24cd0964a5d81212346313e5cf9924312231885a111e345a21271116446d3162431c241ca10a2123521d704069e6a4048b4644e8e42e09372c3c507 0 (by decide +kernel) 117
private theorem h177 : ¬Fits 117 0x1bdffffffffffffffffffffffffec0 0x3c3c00000000000000000000000000 0x252000000000000000000000000000 0x220000000000000000000000000118 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h174
  · intro e0 bit; exact h175
  · intro e0 e1 bit; exact h176
private theorem h178 : ¬Fits 117 0x1bfffffffffffffffffffffffffec0 0x3c3c00000000000000000000000000 0x252000000000000000000000000000 0x220000000000000000000000000008 := by
  apply split (p:=109) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h177
private theorem h179 : ¬Fits 117 0x1bfffffffffffffffffffffffffec0 0x3c0000000000000000000000000000 0x252520000000000000000000000000 0x220000000000000000000000000008 := by
  exact walk_sound 110 _ _ _ _ 0xe4e902e7c4a4163cb243494eab2e2c50e2470f933a60a904ad5c1652e87a66e4050b18b0a962ac0c975a5dc9952b4b9634b97163248d11286073a388099038dce143e7c887168879a464d1a04280a866e889a35c5490714d8f9342e88923a74a266a4c7067270918305499f743dd10181c48d 0 (by decide +kernel) 117
private theorem h180 : ¬Fits 117 0x1bdffffffffffffffffffffffffe40 0x3c00000000000000000000000001e0 0x256a40000000000000000000000000 0x222200000000000000000000000008 := by
  exact walk_sound 108 _ _ _ _ 0x1c282c5479c424c6ad3a64d302c4871c7080a1d4230fb8282482f3a611392438da5207d4961c245065248c9b5668b1d3c3503922407af365ceb12840f241a713952024a2448e491d7059b0c122830b 0 (by decide +kernel) 117
private theorem h181 : ¬Fits 117 0x1bdffffffffffffffffffffffffe40 0x3c00000000000000000000000001e0 0x252000000000000000000000000000 0x226644000000000000000000000008 := by
  exact walk_sound 108 _ _ _ _ 0xe12123489c1c246d61a26cce102a99223123ca106c64f8b22790903078b8b18b4e942c5cd0b447da162025ab86e8480b6878917365488d6e5c9214024821705088c14e151a2a39c1f287cc951234fb5444cea01a6d7141240627345d1114855396243981d2e698161c89c121a24506 0 (by decide +kernel) 117
private theorem h182 : ¬Fits 117 0x1bdffffffffffffffffffffffffec0 0x3c00000000000000000000000001e0 0x252000000000000000000000000000 0x222200000000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h180
  · intro e0 e1 bit; exact h181
private theorem h183 : ¬Fits 117 0x1bfffffffffffffffffffffffffec0 0x3c0000000000000000000000000000 0x252000000000000000000000000000 0x222200000000000000000000000008 := by
  apply split (p:=109) (by decide)
  · intro bit; exact h182
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h184 : ¬Fits 117 0x1bffffffffffffffffffffffffffc0 0x3c0000000000000000000000000000 0x252000000000000000000000000000 0x220000000000000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h178
  · intro e0 bit; exact h179
  · intro e0 e1 bit; exact h183
private theorem h185 : ¬Fits 117 0x1beffffffffffffffffffffffffd00 0x3cfffcf00000000000000000000000 0x240000000000000000000000000240 0x231000000000000000000000000008 := by
  exact walk_sound 107 _ _ _ _ 0x26dd2946a6ca9f6c44688409c6a35c5080b6488a2340506214235338203051e4430b342a490124a6051a4c59a0a183441a6e64e9f34e0e0e 0 (by decide +kernel) 117
private theorem h186 : ¬Fits 117 0x1beffffffffffffffffffffffffd00 0x3cfe78000000000000000000000000 0x244800000000000000000000000244 0x231000000000000000000000000008 := by
  exact walk_sound 107 _ _ _ _ 0x1a1e228cf8c247901334d89901aa0c9528906a230d0b8e168cf1040d880f1821aa22c90f201a391a4462103824385af2c5519e163931d2295a92163509e1c74f8f6a6060a 0 (by decide +kernel) 117
private theorem h187 : ¬Fits 117 0x1beffffffffffffffffffffffffd00 0x3cfe78000000000000000000000000 0x240000000000000000000000000240 0x235620000000000000000000000008 := by
  exact walk_sound 107 _ _ _ _ 0x6d8a22280e1024acc9a245ce0a44e8a8e1a75b232885d151c8ce912498cb21840688 0 (by decide +kernel) 117
private theorem h188 : ¬Fits 117 0x1beffffffffffffffffffffffffd80 0x3cfe78000000000000000000000000 0x240000000000000000000000000240 0x231000000000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h185
  · intro e0 bit; exact h186
  · intro e0 e1 bit; exact h187
private theorem h189 : ¬Fits 117 0x1beffffffffffffffffffffffffd80 0x3cf000000000000000000000000000 0x240000000000000000000000000240 0x231188000000000000000000000008 := by
  exact walk_sound 108 _ _ _ _ 0x74dd89c248889c425ccb526790871e8479a3e38f9f1c1c635405111f2631ba32689b911c1c4273e58f1b1845b1c3494622344440a1ad99192a21b1d2835912324d18d6a74aa6463440c6a84a213e4c7b0464508f40d5c9318205343c5128e3e289b33e34f9144819131e286321c61211423119b203512442310b5223c5080e819a02278f152088d312841235243878b 0 (by decide +kernel) 117
private theorem h190 : ¬Fits 117 0x1befffffffffffffffffffffffff80 0x3cf000000000000000000000000000 0x240000000000000000000000000240 0x231000000000000000000000000008 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h188
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h189
private theorem h191 : ¬Fits 117 0x1bffffffffffffffffffffffffff80 0x3cf000000000000000000000000000 0x240000000000000000000000000000 0x231000000000000000000000000008 := by
  apply split (p:=108) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h190
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h192 : ¬Fits 117 0x1befffffffffffffffffffffffff00 0x3c00000000000000000000000003c0 0x24d920000000000000000000000000 0x231000000000000000000000000008 := by
  exact walk_sound 108 _ _ _ _ 0x1b312a507b0324cb9930307227278aa32a90b121e2919032990933458e2372385094880f0e1481c0f20305a97084a303a5cb2b2a446353e5cf1c2231039223c5b6383ceb526491b87269130726108f467d0911854488 0 (by decide +kernel) 117
private theorem h193 : ¬Fits 117 0x1befffffffffffffffffffffffff00 0x3c00000000000000000000000003c0 0x249000000000000000000000000000 0x235620000000000000000000000008 := by
  exact walk_sound 108 _ _ _ _ 0xe11973889c992a70c1424cce8f407c50d408859b6a4850e26e5b9f42348994240e9d2a345ad3050f1c2a44b17386d4971c2c50972788203c407b23850c9a2c30f95286d6171c246a5305d094306cb99505c78c50911b51a3d0b61a41a0f1c24508 0 (by decide +kernel) 117
private theorem h194 : ¬Fits 117 0x1befffffffffffffffffffffffff80 0x3c00000000000000000000000003c0 0x249000000000000000000000000000 0x231000000000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h192
  · intro e0 e1 bit; exact h193
private theorem h195 : ¬Fits 117 0x1bffffffffffffffffffffffffff80 0x3c0000000000000000000000000000 0x249000000000000000000000000000 0x231000000000000000000000000008 := by
  apply split (p:=108) (by decide)
  · intro bit; exact h194
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h196 : ¬Fits 117 0x1bfffffffffffffffffffffffffe80 0x3c3c00000000000000000000000000 0x240000000000000000000000000000 0x239c40000000000000000000000008 := by
  exact walk_sound 109 _ _ _ _ 0x5858f2140b13143c7098e1299ba42088fa024385b5485502522350201a85c131c3c5374244f221a49aa12e81b141c2cea22e88c252e386a32ae891b5059d0a1e2c607 0 (by decide +kernel) 117
private theorem h197 : ¬Fits 117 0x1bfffffffffffffffffffffffffe80 0x3c0000000000000000000000000000 0x242400000000000000000000000000 0x239c40000000000000000000000008 := by
  exact walk_sound 109 _ _ _ _ 0xe511d3644e1f6a949353854f9c243460b7074a1e42408a440808a32ee088c1629c262474e9030c4a0d1ea889a44410a0685078a4c4cc9448351a6705072014e4a9f6241d0e1a30389 0 (by decide +kernel) 117
private theorem h198 : ¬Fits 117 0x1bfffffffffffffffffffffffffe80 0x3c0000000000000000000000000000 0x240000000000000000000000000000 0x23bfdc400000000000000000000008 := by
  exact walk_sound 109 _ _ _ _ 0x3e71c1c3675c3974b4b965e70e9a5e5cb16546ca986ca4b1814b90171ac8f104834e213a4050e4650ca11ae4f93369480714952126e5478b74948171c78f121ea0a194e889a828688a9324c38a3cd92124651217263dd1e328dd14201c48c 0 (by decide +kernel) 117
private theorem h199 : ¬Fits 117 0x1bffffffffffffffffffffffffff80 0x3c0000000000000000000000000000 0x240000000000000000000000000000 0x239c40000000000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h196
  · intro e0 bit; exact h197
  · intro e0 e1 bit; exact h198
private theorem h200 : ¬Fits 117 0x1bffffffffffffffffffffffffffc0 0x3c0000000000000000000000000000 0x240000000000000000000000000000 0x231000000000000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h191
  · intro e0 bit; exact h195
  · intro e0 e1 bit; exact h199
private theorem h201 : ¬Fits 117 0x1bffffffffffffffffffffffffffe0 0x3c0000000000000000000000000000 0x240000000000000000000000000000 0x220000000000000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h173
  · intro e0 bit; exact h184
  · intro e0 e1 bit; exact h200
private theorem h202 : ¬Fits 117 0x1bfffffffffffffffffffffffffff0 0x3c0000000000000000000000000000 0x240000000000000000000000000000 0x200000000000000000000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h123
  · intro e0 bit; exact h157
  · intro e0 e1 bit; exact h201
private theorem h203 : ¬Fits 117 0x1ffffffffffffffffffffffffffff0 0x3c0000000000000000000000000000 0x240000000000000000000000000000 0x200000000000000000000000000000 := by
  apply split (p:=114) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h202
private theorem h204 : ¬Fits 117 0x1ffffffffffffffffffffffffffff8 0x3c0000000000000000000000000000 0x200000000000000000000000000000 0x200000000000000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h81
  · intro e0 bit; exact h203
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h205 : ¬Fits 117 0x1ffffffffffffffffffffffffffbc0 0x37fffec00000000000000000000000 0x280000000000000000000000000000 0x200000000000000000000000000000 := by
  exact walk_sound 111 _ _ _ _ 0x1d4a7d00c627ca9e4038f9b44ad21038907225a6c3972a91135409ce1a3054bb718acf0924d19383e60f8d567c8b362846b1565581a2275618169cf2b387d08d3ee46ad5e8d4a1165901e74e4bb63a4c6975aad7255ec4b2366d5a2126d8f94 0 (by decide +kernel) 117
private theorem h206 : ¬Fits 117 0x1ff5ffffffffffffffffffffffebc0 0x37fb7fb00000000000000000000000 0x280a00000000000000000000000000 0x200000000000000000000000001400 := by
  exact walk_sound 108 _ _ _ _ 0x35465cd1b28559972024d9d266da171c452a166587891078f1246dc90846e89093e75b211a2dab940591a11a65c141c2d2223a9058d22acb3a16484b03e8449948404275ee480d60688a916810292a2c6a43e8dc2124189996690a216c5491c4c4521c6c4498972707244618e1a2048f241e84f36703488954a8ba1567caa73670b1e428d2225e80987 0 (by decide +kernel) 117
private theorem h207 : ¬Fits 117 0x1ff5ffffffffffffffffffffffebc0 0x37fb00000000000000000000000000 0x280a80a00000000000000000000000 0x200000000000000000000000001400 := by
  exact walk_sound 108 _ _ _ _ 0x1825227039f60486a046cc78d268530620e56ba0e344883649a0d0e48eb41a18d331a2441f285919f12d5ba548813961acdaa94c7082b26b5aa14c692a45e58c0e 0 (by decide +kernel) 117
private theorem h208 : ¬Fits 117 0x1ff5fffffffffffffffffffffffbc0 0x37fb00000000000000000000000000 0x280a00000000000000000000000000 0x200000000000000000000000001400 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h206
  · intro e0 bit; exact h207
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h209 : ¬Fits 117 0x1ffdfffffffffffffffffffffffbc0 0x37fb00000000000000000000000000 0x280a00000000000000000000000000 0x200000000000000000000000001000 := by
  apply split (p:=107) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h208
private theorem h210 : ¬Fits 117 0x1ffffffffffffffffffffffffffbc0 0x37fb00000000000000000000000000 0x280a00000000000000000000000000 0x200000000000000000000000000000 := by
  apply split (p:=105) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h209
private theorem h211 : ¬Fits 117 0x1ff7fffffffffffffffffffffffac0 0x37fffb000000000000000000000000 0x280000000000000000000000000500 0x200800000000000000000000000000 := by
  exact walk_sound 109 _ _ _ _ 0x5e94a9c363c9ac4e6511c22483a82a78d9e2281b1526248b33c49395326148e0e910a9404431b683880f40519951c899111e7d08c34e4914468c71e3c4da1b0e353ba7254d1c249d3373c513ba629ca1c2474e26186cf2d34bc310526060e3e457194a84b0b 0 (by decide +kernel) 117
private theorem h212 : ¬Fits 117 0x1ff7fffffffffffffffffffffffac0 0x37fb00000000000000000000000000 0x280000000000000000000000000500 0x202808000000000000000000000000 := by
  exact walk_sound 109 _ _ _ _ 0xa4eb32c90dac44c8f8742351ba726cb1c32b969c2049ab24a484b136503983c50eaf2e3c6a774e54a2305cd242c852a22e713982c3861126bd49c18cd19540850161c6ce204e5900e24dd19e42a111838a8bba1aa93b90e48806 0 (by decide +kernel) 117
private theorem h213 : ¬Fits 117 0x1ff7fffffffffffffffffffffffbc0 0x37fb00000000000000000000000000 0x280000000000000000000000000500 0x200800000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h211
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h212
private theorem h214 : ¬Fits 117 0x1ffffffffffffffffffffffffffbc0 0x37fb00000000000000000000000000 0x280000000000000000000000000000 0x200800000000000000000000000000 := by
  apply split (p:=107) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h213
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h215 : ¬Fits 117 0x1fffffffffffffffffffffffffffc0 0x37fb00000000000000000000000000 0x280000000000000000000000000000 0x200000000000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h205
  · intro e0 bit; exact h210
  · intro e0 e1 bit; exact h214
private theorem h216 : ¬Fits 117 0x1ebffffffffffffffffffffffffe40 0x377feec00000000000000000000000 0x294000000000000000000000000000 0x2000000000000000000000000000a0 := by
  exact walk_sound 108 _ _ _ _ 0x72dd0943c9c5253e4460940747955651c0c223871b4e30fb72644e2148a4996128541c3a55b9b161951d248cb2638b879228b55964e889b930a919c429c73032dcd0d 0 (by decide +kernel) 117
private theorem h217 : ¬Fits 117 0x1ebffffffffffffffffffffffffe40 0x376ec0000000000000000000000000 0x296940000000000000000000000000 0x2000000000000000000000000000a0 := by
  exact walk_sound 108 _ _ _ _ 0x2566b8c931c78e103c7498e1e9899a4a352ac6c5088c4e44b24246db991a54f124270a125e514b3423478a 0 (by decide +kernel) 117
private theorem h218 : ¬Fits 117 0x1ebffffffffffffffffffffffffe40 0x376ec0000000000000000000000000 0x294000000000000000000000000000 0x2020000000000000000000000000a0 := by
  exact walk_sound 108 _ _ _ _ 0xe1b1d442879a4248f9c20286b96e8c91f42505a4482ce3a203450c4874b22247900b2e9cc101e7cf913ee890d3ca1b231c304ba465459c3c30f202238498486db111881b9316413982a8d48a24d8f9648e8b0b12e4b1c38e4b0946d8a0a186501d606c99f2484a337268686 0 (by decide +kernel) 117
private theorem h219 : ¬Fits 117 0x1ebfffffffffffffffffffffffff40 0x376ec0000000000000000000000000 0x294000000000000000000000000000 0x2000000000000000000000000000a0 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h216
  · intro e0 bit; exact h217
  · intro e0 e1 bit; exact h218
private theorem h220 : ¬Fits 117 0x1ebffffffffffffffffffffffffe40 0x377760000000000000000000000000 0x295280000000000000000000000000 0x2000000000000000000000000000a0 := by
  exact walk_sound 108 _ _ _ _ 0x133638807906a6c929443860d5468c2334488174e38f2e2e4860b568c92450448264690d111cdd29a545c8165a813b14438609 0 (by decide +kernel) 117
private theorem h221 : ¬Fits 117 0x1ebffffffffffffffffffffffffe40 0x376000000000000000000000000000 0x297bd2800000000000000000000000 0x2000000000000000000000000000a0 := by
  exact walk_sound 108 _ _ _ _ 0x19982a7920a268d00e446599718286a7429071f704862322ccc0c30d0bb5183850b5c48d1b383c61c6a589a46a85cb83e4ce313c5902014352224428e322c2c60e0ca4f9b3e28f92666860e4265a18187d996682c68f30b8fab468161a2e70d172a4103844808213c30f1a28288a91e6112322891b62c34709 0 (by decide +kernel) 117
private theorem h222 : ¬Fits 117 0x1ebffffffffffffffffffffffffe40 0x376000000000000000000000000000 0x295280000000000000000000000000 0x2020000000000000000000000000a0 := by
  exact walk_sound 108 _ _ _ _ 0xd1a972839b20222dab7424501e20306b53e50fa0182ce1e1a65a132440533465919e1834fa31861997223ce241e95d0f2090ab430309a430d470d16284b85e5cb0d423ce221894e91143951b2c94f8a228ce8e36a4b8f1a2d9a12e9548a2eb8a0d1e78f0b3ec490d4271ca21838486 0 (by decide +kernel) 117
private theorem h223 : ¬Fits 117 0x1ebfffffffffffffffffffffffff40 0x376000000000000000000000000000 0x295280000000000000000000000000 0x2000000000000000000000000000a0 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h220
  · intro e0 bit; exact h221
  · intro e0 e1 bit; exact h222
private theorem h224 : ¬Fits 117 0x1ebfffffffffffffffffffffffffc0 0x376000000000000000000000000000 0x294000000000000000000000000000 0x2000000000000000000000000000a0 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h219
  · intro e0 bit; exact h223
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h225 : ¬Fits 117 0x1fbfffffffffffffffffffffffffc0 0x376000000000000000000000000000 0x294000000000000000000000000000 0x200000000000000000000000000080 := by
  apply split (p:=112) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h224
private theorem h226 : ¬Fits 117 0x1fffffffffffffffffffffffffffc0 0x376000000000000000000000000000 0x294000000000000000000000000000 0x200000000000000000000000000000 := by
  apply split (p:=110) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h225
private theorem h227 : ¬Fits 117 0x1efffffffffffffffffffffffffec0 0x377760000000000000000000000000 0x280000000000000000000000000028 0x210000000000000000000000000000 := by
  exact walk_sound 110 _ _ _ _ 0x6c787a0423482b365ce21403098a20d9214408051a585c6120eb50943ca878a484d39c223109e2680b1f5c8880e12d4f9044d0f910cacc16407c709388ca243a4030718d0f954a8080e3e8881d684ca86149479a4a90824465d5981e1d49f20e498c4288a20724c51f468092652bd0950c3531b3248bae325181a2a7d13a2260da73a6549c4c7cb0b 0 (by decide +kernel) 117
private theorem h228 : ¬Fits 117 0x1edffffffffffffffffffffffffe40 0x376ec0000000000000000000000000 0x282800000000000000000000000028 0x210000000000000000000000000108 := by
  exact walk_sound 108 _ _ _ _ 0x2666a8d1416c8f943c9c8061c4da2124746a0223c4aa3c489212c5c91146dca0f18a4d15404cf20166db931a2521b1a898121671c13664448f486cc28465929d127d596223ceba3689013726060a 0 (by decide +kernel) 117
private theorem h229 : ¬Fits 117 0x1edffffffffffffffffffffffffe40 0x376000000000000000000000000000 0x287850000000000000000000000028 0x210000000000000000000000000108 := by
  exact walk_sound 108 _ _ _ _ 0x1933365049f3c588a43e7c99f3c4d134202c48e5450c216644b2120e48a06a4dc0b12386344850f182c3c9214238db422406a6487d0940c8999024590374c799242698fa720247377278e11266cd903cc4b0d1c3181e24e8d152660c8b1a3cd262a989a43040709605caa8725471e6e4dcb71e4460a 0 (by decide +kernel) 117
private theorem h230 : ¬Fits 117 0x1e9ffffffffffffffffffffffffc40 0x377bb0000000000000000000000000 0x2828000000000000000000000000a8 0x21420000000000000000000000010a := by
  exact walk_sound 106 _ _ _ _ 0x382c5cea5242cf9c1c95a96163cf973838e9a28e8c0c 0 (by decide +kernel) 117
private theorem h231 : ¬Fits 117 0x1e9ffffffffffffffffffffffffc40 0x376000000000000000000000000000 0x283c140000000000000000000000a8 0x21420000000000000000000000010a := by
  exact walk_sound 106 _ _ _ _ 0x39b95484069d3c507b844595b5283c51e4441296665468e428d08e40519961e2831d4445a1a4240c8b6458aa424a5d12168cc322434eb1263830c 0 (by decide +kernel) 117
private theorem h232 : ¬Fits 117 0x1e9ffffffffffffffffffffffffc40 0x376000000000000000000000000000 0x2828000000000000000000000000a8 0x2152a100000000000000000000010a := by
  exact walk_sound 106 _ _ _ _ 0xccfa444cca934245ba21c7918e16519a12640f231e2c7a2402d03424347323a490a12441ba02a95c931c305396e8100d20d4e16426c6901ee10153e8468b2e7091f6a5088f14b8d8d482c7314260e9e2469c8f1a2c51f3834eb41a4c606 0 (by decide +kernel) 117
private theorem h233 : ¬Fits 117 0x1e9ffffffffffffffffffffffffe40 0x376000000000000000000000000000 0x2828000000000000000000000000a8 0x21420000000000000000000000010a := by
  apply split (p:=9) (by decide)
  · intro bit; exact h230
  · intro e0 bit; exact h231
  · intro e0 e1 bit; exact h232
private theorem h234 : ¬Fits 117 0x1edffffffffffffffffffffffffe40 0x376000000000000000000000000000 0x282800000000000000000000000028 0x21420000000000000000000000010a := by
  apply split (p:=110) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h233
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h235 : ¬Fits 117 0x1edffffffffffffffffffffffffec0 0x376000000000000000000000000000 0x282800000000000000000000000028 0x210000000000000000000000000108 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h228
  · intro e0 bit; exact h229
  · intro e0 e1 bit; exact h234
private theorem h236 : ¬Fits 117 0x1efffffffffffffffffffffffffec0 0x376000000000000000000000000000 0x282800000000000000000000000028 0x210000000000000000000000000000 := by
  apply split (p:=109) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h235
private theorem h237 : ¬Fits 117 0x1efffffffffffffffffffffffffec0 0x376000000000000000000000000000 0x280000000000000000000000000028 0x212100000000000000000000000000 := by
  exact walk_sound 110 _ _ _ _ 0x20dc9b65041b192a5c538408c4926e7882144383a23830d33241c48d6274ba86e5c79170d11111ad4c963270b1118cce963c7c90e3a688a16c4449014d0f13368070f708871b685480a4a8108f3ec8913181d69d268938922bce17466879014bcc15487078d1c7cfb9264460b749079a18c4e151ab491928a06223e4838e507ca9c4e347964c8d61620444a51e5d19144e5d12267dc17449c39862586393234586 0 (by decide +kernel) 117
private theorem h238 : ¬Fits 117 0x1effffffffffffffffffffffffffc0 0x376000000000000000000000000000 0x280000000000000000000000000028 0x210000000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h227
  · intro e0 bit; exact h236
  · intro e0 e1 bit; exact h237
private theorem h239 : ¬Fits 117 0x1fffffffffffffffffffffffffffc0 0x376000000000000000000000000000 0x280000000000000000000000000000 0x210000000000000000000000000000 := by
  apply split (p:=112) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h238
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h240 : ¬Fits 117 0x1fffffffffffffffffffffffffffe0 0x376000000000000000000000000000 0x280000000000000000000000000000 0x200000000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h215
  · intro e0 bit; exact h226
  · intro e0 e1 bit; exact h239
private theorem h241 : ¬Fits 117 0x1d7ffffffffffffffffffffffff720 0x36ffffb60000000000000000000000 0x2a8000000000000000000000000000 0x200000000000000000000000000050 := by
  exact walk_sound 108 _ _ _ _ 0xacc9c629cc1a2c64d205628f0e188d3251028f0c662129c60307104e618af32b8e273cc4c163a6ce303cad0aa4cad012 0 (by decide +kernel) 117
private theorem h242 : ¬Fits 117 0x1d7ffffffffffffffffffffffff720 0x36fdb0000000000000000000000000 0x2a8550000000000000000000000000 0x200000000000000000000000000050 := by
  exact walk_sound 108 _ _ _ _ 0x1108185c8385e88b8e4474f1e2e353223471c335e3c4216450f301e38691 0 (by decide +kernel) 117
private theorem h243 : ¬Fits 117 0x1d7ffffffffffffffffffffffff720 0x36fdb0000000000000000000000000 0x2a8000000000000000000000000000 0x200400000000000000000000000050 := by
  exact walk_sound 108 _ _ _ _ 0x8b5708060f3e7c92042485106c94a2442306a144806a0705460a10d8c98408518a1090f3822346223e28e3a2620d382ce850c1c25034444cea01074d9318293261881b0e2440a18446939c1e45415386db922068b9442dc70a107d2b7424c485 0 (by decide +kernel) 117
private theorem h244 : ¬Fits 117 0x1d7fffffffffffffffffffffffff20 0x36fdb0000000000000000000000000 0x2a8000000000000000000000000000 0x200000000000000000000000000050 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h241
  · intro e0 bit; exact h242
  · intro e0 e1 bit; exact h243
private theorem h245 : ¬Fits 117 0x1d7fffffffffffffffffffffffff20 0x36d800000000000000000000000000 0x2ad500000000000000000000000000 0x200000000000000000000000000050 := by
  exact walk_sound 109 _ _ _ _ 0x20d4a1f267cf103ed0a8d1ecce16466080b2ed0a33223c637324502228499a23069c162231ba02898e111e7cf8e3ee4b0f181441c3238f312c48e9668606936271a0d1e30c313ec12204844d135e50c9036d90945094c2a34348ba22592904685a961e2c52340814b94498b0f3894a164e6879336d0ab5206cd9832e4c0c3e79ca21620ea1289113526411a36c6163328a15211628689 0 (by decide +kernel) 117
private theorem h246 : ¬Fits 117 0x1d3fffffffffffffffffffffffff00 0x37fec0000000000000000000000000 0x2a80000000000000000000000000aa 0x204000000000000000000000000050 := by
  exact walk_sound 107 _ _ _ _ 0xddb2938584aa3064e9e1c246973c44f9c1a25119486080c1eb8f18428870d44807246e5060a4284520724871c7249c8f1a2459768d8f911e94a99469048f14d9c1d3064c1c42e078b12314933454d1c1a90e893ae098d168cf094ae088d526dc2214307364851122462879d423d0b92a4c6333a5ce1d127cf8918292251275c981495c0f1634eba34d9c1d7280808 0 (by decide +kernel) 117
private theorem h247 : ¬Fits 117 0x1d3ffffffffffffffffffffffffe00 0x36fed8000000000000000000000000 0x2a80000000000000000000000000aa 0x214200000000000000000000000052 := by
  exact walk_sound 106 _ _ _ _ 0x24d4e1c1c40e9f2890e8d123c61d444109e1c24b17286941420345b12c5d227122d1b9243cc392a69a9c726c60a 0 (by decide +kernel) 117
private theorem h248 : ¬Fits 117 0x1d3ffffffffffffffffffffffffe00 0x36d800000000000000000000000000 0x2aaa800000000000000000000000aa 0x214200000000000000000000000052 := by
  exact walk_sound 106 _ _ _ _ 0x6264ba444350a11a2d0261665894223d0201c91a131e95ab9206989c48305896a94a0a 0 (by decide +kernel) 117
private theorem h249 : ¬Fits 117 0x1d3ffffffffffffffffffffffffe00 0x36d800000000000000000000000000 0x2a80000000000000000000000000aa 0x216342000000000000000000000052 := by
  exact walk_sound 106 _ _ _ _ 0xd5a3a6c8489e4834636344108f28c4f906e8090d7474a15626490f6c68a213c307b8385cb2b324858a66c8b921ec4c944c8c58c6244b201e8c7b3304058e6c809213c447223e451b2263858a6e7499b30588ae345d01a1c445344a55020242933a2438589 0 (by decide +kernel) 117
private theorem h250 : ¬Fits 117 0x1d3fffffffffffffffffffffffff00 0x36d800000000000000000000000000 0x2a80000000000000000000000000aa 0x214200000000000000000000000052 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h247
  · intro e0 bit; exact h248
  · intro e0 e1 bit; exact h249
private theorem h251 : ¬Fits 117 0x1d3fffffffffffffffffffffffff20 0x36d800000000000000000000000000 0x2a80000000000000000000000000aa 0x204000000000000000000000000050 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h246
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h250
private theorem h252 : ¬Fits 117 0x1d7fffffffffffffffffffffffff20 0x36d800000000000000000000000000 0x2a8000000000000000000000000000 0x204000000000000000000000000050 := by
  apply split (p:=110) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h251
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h253 : ¬Fits 117 0x1d7fffffffffffffffffffffffffa0 0x36d800000000000000000000000000 0x2a8000000000000000000000000000 0x200000000000000000000000000050 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h244
  · intro e0 bit; exact h245
  · intro e0 e1 bit; exact h252
private theorem h254 : ¬Fits 117 0x1dffffffffffffffffffffffffffa0 0x36d800000000000000000000000000 0x2a8000000000000000000000000000 0x200000000000000000000000000010 := by
  apply split (p:=111) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h253
private theorem h255 : ¬Fits 117 0x1dfffffffffffffffffffffffffea0 0x363600000000000000000000000000 0x2aaa00000000000000000000000000 0x200000000000000000000000000010 := by
  exact walk_sound 110 _ _ _ _ 0xbd399307171a2a7909a3ce878d16143a152d4a276e6dca13069c222e89c961e2cfaa2acd69b4c490a6467891442883b572a56162ec151828284b34440fa31e3509a4e6090b44619941e59a14684070a388d2231659618722c68546619161a70db244391236e8428a0ebcd97368098f4080aa836d0a8d166cc9e56a892b54cca161a805b1744cda746654342e2848c 0 (by decide +kernel) 117
private theorem h256 : ¬Fits 117 0x1dfffffffffffffffffffffffffea0 0x360000000000000000000000000000 0x2aaaaa000000000000000000000000 0x200000000000000000000000000010 := by
  exact walk_sound 110 _ _ _ _ 0x7d92426a901248505ad4051326142cc9930344986074c986c7079e367071c586d5391e346172a9da165c9103734290115a7cd9a1c2cdb346dd6ac16cdbb11e49a216488f353a29c0f2c2db251c88ba80a2c39f6e9899b669ceb43475327502860966482894a549956a90f2a2444a10 0 (by decide +kernel) 117
private theorem h257 : ¬Fits 117 0x1ddffffffffffffffffffffffffe80 0x3600000000000000000000000001b0 0x2bff50000000000000000000000000 0x202000000000000000000000000010 := by
  exact walk_sound 108 _ _ _ _ 0x74a8c19207d18d38e490b1ca49992698897445d49820384ab3868f271a24da02071c1316291164a648987051b8f1638637345d1a41e4cca81e61c1728312b76e70da06e94a2b2c552232425c1f2c78e951c95d13122c807 0 (by decide +kernel) 117
private theorem h258 : ¬Fits 117 0x1ddffffffffffffffffffffffffe80 0x3600000000000000000000000001b0 0x2aaa00000000000000000000000000 0x212100000000000000000000000010 := by
  exact walk_sound 108 _ _ _ _ 0x6e7d3a35470a20442870b6e808982e686a8464d399242c6226e88930406129f242c51c3058fb7222913a222c7094ad13211c6cf1536e0a8b20d90123e7c98b487c71d6e5858914e8c9a447480b3c788a16e585893a8491e6e5459a7059c0d1228607 0 (by decide +kernel) 117
private theorem h259 : ¬Fits 117 0x1ddffffffffffffffffffffffffea0 0x3600000000000000000000000001b0 0x2aaa00000000000000000000000000 0x202000000000000000000000000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h257
  · intro e0 e1 bit; exact h258
private theorem h260 : ¬Fits 117 0x1dfffffffffffffffffffffffffea0 0x360000000000000000000000000000 0x2aaa00000000000000000000000000 0x202000000000000000000000000010 := by
  apply split (p:=109) (by decide)
  · intro bit; exact h259
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h261 : ¬Fits 117 0x1dffffffffffffffffffffffffffa0 0x360000000000000000000000000000 0x2aaa00000000000000000000000000 0x200000000000000000000000000010 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h255
  · intro e0 bit; exact h256
  · intro e0 e1 bit; exact h260
private theorem h262 : ¬Fits 117 0x1d3bfffffffffffffffffffffff700 0x366ecd80000000000000000000006c 0x2bd400000000000000000000000000 0x2080000000000000000000000008b2 := by
  exact walk_sound 105 _ _ _ _ 0x314850f9f2078f101431a153469c941891b12143561e2c6091a1a74eb92c4109d4a44f3a2c2931e146d4941e304332e5518e367c815686460a427c6216438888705cc953268422744062938454256c68689 0 (by decide +kernel) 117
private theorem h263 : ¬Fits 117 0x1d3bfffffffffffffffffffffff700 0x366c0000000000000000000000006c 0x2bd57a800000000000000000000000 0x2080000000000000000000000008b2 := by
  exact walk_sound 105 _ _ _ _ 0x1aa226d4f9832e0a0d18c4b9542313361e444b03c88821704c61d3834cb02844416588dc233c9481a489440d5440e9658607091e9cc953c9448f5040ba344504383e60a993020fb6223860a 0 (by decide +kernel) 117
private theorem h264 : ¬Fits 117 0x1d3bffffffffffffffffffffffff00 0x366c0000000000000000000000006c 0x2bd400000000000000000000000000 0x2080000000000000000000000008b2 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h262
  · intro e0 bit; exact h263
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h265 : ¬Fits 117 0x1d7bffffffffffffffffffffffff00 0x366c0000000000000000000000006c 0x2bd400000000000000000000000000 0x208000000000000000000000000830 := by
  apply split (p:=110) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h264
private theorem h266 : ¬Fits 117 0x1d7fffffffffffffffffffffffff00 0x366c0000000000000000000000006c 0x2bd400000000000000000000000000 0x208000000000000000000000000010 := by
  apply split (p:=106) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h265
private theorem h267 : ¬Fits 117 0x1d7fffffffffffffffffffffffff00 0x36000000000000000000000000006c 0x2bd7a8000000000000000000000000 0x208000000000000000000000000010 := by
  exact walk_sound 108 _ _ _ _ 0x1a1f22b4c9746287b13a54ea22029095486480b1a8c999425509d643c80a4c851893ce07911c21aa52875111149ccaa2a2ce3424247987079d39285ce38566098b586cc221645ca126784a03c487881ae17162835ca12c7cc921641112328c9a51c84e121a2569a28819182288f913c58a8e12852111681d10242050c 0 (by decide +kernel) 117
private theorem h268 : ¬Fits 117 0x1d7fffffffffffffffffffffffff00 0x36000000000000000000000000006c 0x2bd400000000000000000000000000 0x20c100000000000000000000000010 := by
  exact walk_sound 108 _ _ _ _ 0x3472e1b9e2ce4f903c7460b2aa929416909383068f3828306b44c4ca952e65c9318405236a94920443119f182c72c3a690a4182cfb72a385084ccd191448518f1c5d1943e8c788467d395202c53a3848e34243d1154c6480a46891961e7d8a7462868c6478e99627891c383078d3c8480a6a808a22ae0a0c208100d46cc991146cd913a7878a46e878c46906233829a171a20589 0 (by decide +kernel) 117
private theorem h269 : ¬Fits 117 0x1d7fffffffffffffffffffffffff80 0x36000000000000000000000000006c 0x2bd400000000000000000000000000 0x208000000000000000000000000010 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h266
  · intro e0 bit; exact h267
  · intro e0 e1 bit; exact h268
private theorem h270 : ¬Fits 117 0x1d7fffffffffffffffffffffffff00 0x366c0000000000000000000000006c 0x2a8000000000000000000000000000 0x218400000000000000000000000010 := by
  exact walk_sound 108 _ _ _ _ 0xd8920486da2120c48961c8490a5268b20462878d6074aa61e8c9b12e486b6464db9f267cc12183443846510222088e101834f2522950a01a2922614e490c102dc1e2485208367890a1a8528d46e8a0f1c90fa31c8dd0f1acc9992ec8b124634e904ad490814814384444589 0 (by decide +kernel) 117
private theorem h271 : ¬Fits 117 0x1d7fffffffffffffffffffffffff00 0x36000000000000000000000000006c 0x2ad500000000000000000000000000 0x218400000000000000000000000010 := by
  exact walk_sound 108 _ _ _ _ 0x1bb4726898b4e54b952e7070d747ca232a98b111e30eb44648f2316617961240da3209049d6e4090c14b0c143884690407091a6e4888c6678a1f4244621745068970888a444384a76e486a56ed0f173a2c508 0 (by decide +kernel) 117
private theorem h272 : ¬Fits 117 0x1d7fffffffffffffffffffffffff00 0x36000000000000000000000000006c 0x2a8000000000000000000000000000 0x21c708000000000000000000000010 := by
  exact walk_sound 108 _ _ _ _ 0x3a6c78d1e2adcd93346469230e8f117064a1e3c3840f7284b1a46505243cb0991102da1e442882e26550941ce521546e88921031d383644719423919a28307a53a58aa4208c82332507084c54c242484d252c4481d3a3901d242d1b4223c40a6e9491918d100f14d10123270a0f1aa8c12345098f446129a22405b7444ce1b2a718131c3dc1f1e71c131889a122028409 0 (by decide +kernel) 117
private theorem h273 : ¬Fits 117 0x1d7fffffffffffffffffffffffff80 0x36000000000000000000000000006c 0x2a8000000000000000000000000000 0x218400000000000000000000000010 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h270
  · intro e0 bit; exact h271
  · intro e0 e1 bit; exact h272
private theorem h274 : ¬Fits 117 0x1d7fffffffffffffffffffffffffa0 0x36000000000000000000000000006c 0x2a8000000000000000000000000000 0x208000000000000000000000000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h269
  · intro e0 e1 bit; exact h273
private theorem h275 : ¬Fits 117 0x1dffffffffffffffffffffffffffa0 0x360000000000000000000000000000 0x2a8000000000000000000000000000 0x208000000000000000000000000010 := by
  apply split (p:=111) (by decide)
  · intro bit; exact h274
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h276 : ¬Fits 117 0x1dffffffffffffffffffffffffffe0 0x360000000000000000000000000000 0x2a8000000000000000000000000000 0x200000000000000000000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h254
  · intro e0 bit; exact h261
  · intro e0 e1 bit; exact h275
private theorem h277 : ¬Fits 117 0x1fffffffffffffffffffffffffffe0 0x360000000000000000000000000000 0x2a8000000000000000000000000000 0x200000000000000000000000000000 := by
  apply split (p:=113) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h276
private theorem h278 : ¬Fits 117 0x1dfffffffffffffffffffffffffb80 0x37ffffb00000000000000000000000 0x280000000000000000000000000014 0x220000000000000000000000000000 := by
  exact walk_sound 109 _ _ _ _ 0x5e8549030d4fa35058fa830d4b124295c394e7101636812154c9cb1220a53a648c51191a84c2f38d1014 0 (by decide +kernel) 117
private theorem h279 : ¬Fits 117 0x1dfffffffffffffffffffffffffb80 0x37fec0000000000000000000000000 0x280a00000000000000000000000014 0x220000000000000000000000000000 := by
  exact walk_sound 109 _ _ _ _ 0x28b458f42c5d374a8d3182a9daa14c590a63e80a12109550d66d48b13460aaf34dca121c9dc394ad4f1a3a6121f30bc8141c9da373a48a1046813943084fa24a68f12225cea5425840c 0 (by decide +kernel) 117
private theorem h280 : ¬Fits 117 0x1dfffffffffffffffffffffffffb80 0x37fec0000000000000000000000000 0x280000000000000000000000000014 0x220880000000000000000000000000 := by
  exact walk_sound 109 _ _ _ _ 0x36708af6ac47b21a7d31a3e804b76a6d61c3ab1a9c2038ba146d0d373ecd0182aad22242dca10189dd394ab0b353a7121246819182884da25a80b095e51916202d2a02e710274438608 0 (by decide +kernel) 117
private theorem h281 : ¬Fits 117 0x1dffffffffffffffffffffffffff80 0x37fec0000000000000000000000000 0x280000000000000000000000000014 0x220000000000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h278
  · intro e0 bit; exact h279
  · intro e0 e1 bit; exact h280
private theorem h282 : ¬Fits 117 0x1d5ffffffffffffffffffffffffc80 0x37bffbd80000000000000000000000 0x28a000000000000000000000000014 0x220000000000000000000000000154 := by
  exact walk_sound 106 _ _ _ _ 0x296cdd3b230755a22884fa45a494182828ea63e80b2924b4c0a3e60f2d244062b74dd4b0346d7353850d9f4864d2218a502b2c40519368199e325d13930c8e0e 0 (by decide +kernel) 117
private theorem h283 : ¬Fits 117 0x1d5ffffffffffffffffffffffffc80 0x37b7b0000000000000000000000000 0x28b450000000000000000000000014 0x220000000000000000000000000154 := by
  exact walk_sound 106 _ _ _ _ 0x39448081d3648f1b30288af2e58e9b26292b6283862a36611982454e3a2c7d0371e44687 0 (by decide +kernel) 117
private theorem h284 : ¬Fits 117 0x1d5ffffffffffffffffffffffffc80 0x37b7b0000000000000000000000000 0x28a000000000000000000000000014 0x221100000000000000000000000154 := by
  exact walk_sound 106 _ _ _ _ 0x72b8e9822d4b9340e898f1ad0c953ed47922ea1cb828287343a5919e144911f1475c162030f1e1875c141c990b84434587 0 (by decide +kernel) 117
private theorem h285 : ¬Fits 117 0x1d5ffffffffffffffffffffffffe80 0x37b7b0000000000000000000000000 0x28a000000000000000000000000014 0x220000000000000000000000000154 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h282
  · intro e0 bit; exact h283
  · intro e0 e1 bit; exact h284
private theorem h286 : ¬Fits 117 0x1d5ffffffffffffffffffffffffe80 0x37b000000000000000000000000000 0x28a8a0000000000000000000000014 0x220000000000000000000000000154 := by
  exact walk_sound 107 _ _ _ _ 0x6830e8f40947906a8c9206848a0b6e8491f44503a03648db22c4062330e490f3ee0a0740dc7956459a8e0e345896454ba31a88e32243859c3650c362c3929e1a41c0f1624f151c3dc964e45b3a6e95d373480c2574ddaa1469892150c8d14189dd376a84ca03658d0e3a9079c3448ea3446d88c64709155c58c155025a38183880a 0 (by decide +kernel) 117
private theorem h287 : ¬Fits 117 0x1d5fffffffffffffffffffffffff80 0x37b000000000000000000000000000 0x28a000000000000000000000000014 0x220000000000000000000000000154 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h285
  · intro e0 bit; exact h286
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h288 : ¬Fits 117 0x1ddfffffffffffffffffffffffff80 0x37b000000000000000000000000000 0x28a000000000000000000000000014 0x220000000000000000000000000110 := by
  apply split (p:=111) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h287
private theorem h289 : ¬Fits 117 0x1dffffffffffffffffffffffffff80 0x37b000000000000000000000000000 0x28a000000000000000000000000014 0x220000000000000000000000000000 := by
  apply split (p:=109) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h288
private theorem h290 : ¬Fits 117 0x1d7ffffffffffffffffffffffffd80 0x37bbd8000000000000000000000000 0x280000000000000000000000000054 0x228800000000000000000000000000 := by
  exact walk_sound 108 _ _ _ _ 0xa5d396a7d1a4248cb9e6ecd01c187cca23668e2358bd10a14d890c20718876adcaac349d5162460fa66c6948e2cb4a121884ba23e88c2738cd48c204959018a8a160ed86ae7068508 0 (by decide +kernel) 117
private theorem h291 : ¬Fits 117 0x1d6ffffffffffffffffffffffffc80 0x37b7b0000000000000000000000000 0x281400000000000000000000000054 0x228800000000000000000000000228 := by
  exact walk_sound 106 _ _ _ _ 0x343440fa51645a1728847a3725058d6a749a31698c0d1e88e0f40e07121828f242299b101c889a61a91a1424951373e28587 0 (by decide +kernel) 117
private theorem h292 : ¬Fits 117 0x1d6ffffffffffffffffffffffffc80 0x37b000000000000000000000000000 0x283c14000000000000000000000054 0x228800000000000000000000000228 := by
  exact walk_sound 106 _ _ _ _ 0x6874830406059e4630e332a2c7aa2e68d33263cf332641c8b223599b289518b4675c91163519764486a1664c58c488462364505aa42cc8a334ccf95408d10e163c507 0 (by decide +kernel) 117
private theorem h293 : ¬Fits 117 0x1d6ffffffffffffffffffffffffc80 0x37b000000000000000000000000000 0x281400000000000000000000000054 0x22aa8800000000000000000000022a := by
  exact walk_sound 106 _ _ _ _ 0xc91a7486d9a02484d94221d99d208d0071a8d207405888d1e6db212c9c8a5343c68b6480a1e3c446a43a50db628407b42e5108e4a5d996203509b644469e6c4470b0e84bb51e346a2724880a 0 (by decide +kernel) 117
private theorem h294 : ¬Fits 117 0x1d6ffffffffffffffffffffffffd80 0x37b000000000000000000000000000 0x281400000000000000000000000054 0x228800000000000000000000000228 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h291
  · intro e0 bit; exact h292
  · intro e0 e1 bit; exact h293
private theorem h295 : ¬Fits 117 0x1d7ffffffffffffffffffffffffd80 0x37b000000000000000000000000000 0x281400000000000000000000000054 0x228800000000000000000000000000 := by
  apply split (p:=108) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h294
private theorem h296 : ¬Fits 117 0x1d7ffffffffffffffffffffffffd80 0x37b000000000000000000000000000 0x280000000000000000000000000054 0x229944000000000000000000000000 := by
  exact walk_sound 108 _ _ _ _ 0x74c52133c65b1d2684f8e38788881aac9994c9481268c8c171ad911114d1093346cb101845c23288d08c4adca0e1e216a6287500d246929738b0c121c2d1b74a48e8f4a3cd2220359233085a19202ca986ea0b1b324c8ae2c4851d3a492a41481913222c407 0 (by decide +kernel) 117
private theorem h297 : ¬Fits 117 0x1d7fffffffffffffffffffffffff80 0x37b000000000000000000000000000 0x280000000000000000000000000054 0x228800000000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h290
  · intro e0 bit; exact h295
  · intro e0 e1 bit; exact h296
private theorem h298 : ¬Fits 117 0x1dffffffffffffffffffffffffff80 0x37b000000000000000000000000000 0x280000000000000000000000000014 0x228800000000000000000000000000 := by
  apply split (p:=111) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h297
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h299 : ¬Fits 117 0x1dffffffffffffffffffffffffffc0 0x37b000000000000000000000000000 0x280000000000000000000000000014 0x220000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h281
  · intro e0 bit; exact h289
  · intro e0 e1 bit; exact h298
private theorem h300 : ¬Fits 117 0x1dbfffffffffffffffffffffffff00 0x36fdb0000000000000000000000000 0x294000000000000000000000000014 0x220000000000000000000000000088 := by
  exact walk_sound 108 _ _ _ _ 0x1aa122790921c8469a463d0115c4c70a16bce9840e490e3a8c83a262c6374250f9d2430f2518754962628e9d2075b9414791b74234588748d0917054995326060e6e6cba2705068b70e53954a9c413605868b427888b4c61c0e20305164269322348c608387c6a1644480f5878a9f42287a166e898e36d90267084909 0 (by decide +kernel) 117
private theorem h301 : ¬Fits 117 0x1dbfffffffffffffffffffffffff00 0x366c00000000000000000000000000 0x29e500000000000000000000000014 0x220000000000000000000000000088 := by
  exact walk_sound 108 _ _ _ _ 0x110f6064938367ca184ad5212407481e6e4848e1494f164c45a172c4961622318142c908216a5478a16e4e923c7471374648a13a287203c390aa283c48c6a8c8343ec49b618344a61e6509146dc98e346cb995c5849f5459b891a28588 0 (by decide +kernel) 117
private theorem h302 : ¬Fits 117 0x1dbfffffffffffffffffffffffff00 0x366c00000000000000000000000000 0x294000000000000000000000000014 0x22880000000000000000000000008a := by
  exact walk_sound 108 _ _ _ _ 0x6aa0e226e9091b44485b5443d1a516308b5444511b60546936c8891d40507363e590ba1e345896e68aa24e2c7b63c60bb62c40625226120f4a4d29620311a21a30eb61a4058914d8e9342846113e84921704860d403cd9f1c8cbaf243069f3e49236243c589524cb271a8cca52e308333a5d03a2039222402ce3920384a630d4eb63c3c508 0 (by decide +kernel) 117
private theorem h303 : ¬Fits 117 0x1dbfffffffffffffffffffffffff40 0x366c00000000000000000000000000 0x294000000000000000000000000014 0x220000000000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h300
  · intro e0 bit; exact h301
  · intro e0 e1 bit; exact h302
private theorem h304 : ¬Fits 117 0x1dffffffffffffffffffffffffff40 0x366c00000000000000000000000000 0x294000000000000000000000000014 0x220000000000000000000000000000 := by
  apply split (p:=110) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h303
private theorem h305 : ¬Fits 117 0x1dfffffffffffffffffffffffffe40 0x363600000000000000000000000000 0x295280000000000000000000000014 0x220000000000000000000000000000 := by
  exact walk_sound 109 _ _ _ _ 0x9163720e1ba13c44ab53840c9c283c5af405cba1246db111434f232489517222c62d4a54e1c2038f232688f0b0c81c141434d203a34b2c2e4522346a890b4a7d5231438609 0 (by decide +kernel) 117
private theorem h306 : ¬Fits 117 0x1dfffffffffffffffffffffffffe40 0x360000000000000000000000000000 0x297bd2800000000000000000000014 0x220000000000000000000000000000 := by
  exact walk_sound 109 _ _ _ _ 0xe1093388491e404060e5a6cc9938505a530e0b901418c9f26618141c90f8a36b4b0b0c89b9442e09380c2860d34d119642dc893367db274881b19309501f1e40a396cacd130c5dba11e28cb64a4519a248d18e0c2c6323a54f322e48da42899b922018689 0 (by decide +kernel) 117
private theorem h307 : ¬Fits 117 0x1dfffffffffffffffffffffffffe40 0x360000000000000000000000000000 0x295280000000000000000000000014 0x222200000000000000000000000000 := by
  exact walk_sound 109 _ _ _ _ 0x396e7890a5068b231e396172a8899d3e2cfac284050d18e0f1b224d89b2a69914202d91d2a88b921c6cd0f40b4a121628338403d12240348b7325110d4481a121c2901f1e9051f5e5c6a66ed8c913a30589 0 (by decide +kernel) 117
private theorem h308 : ¬Fits 117 0x1dffffffffffffffffffffffffff40 0x360000000000000000000000000000 0x295280000000000000000000000014 0x220000000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h305
  · intro e0 bit; exact h306
  · intro e0 e1 bit; exact h307
private theorem h309 : ¬Fits 117 0x1dbfffffffffffffffffffffffff00 0x3600000000000000000000000000d8 0x29e500000000000000000000000014 0x224400000000000000000000000000 := by
  exact walk_sound 108 _ _ _ _ 0xe15982cc8e131ab8e16488c48d3c7480c5e68b9b384c6204245098203068b5074b2522887a532487373444e971a41137243848a3ed119448848a92c487973a48f392430fb8246d41420344b13a50fa31a312386e447157061c37384508e322c508 0 (by decide +kernel) 117
private theorem h310 : ¬Fits 117 0x1dbfffffffffffffffffffffffff00 0x3600000000000000000000000000d8 0x294000000000000000000000000014 0x22cd10000000000000000000000000 := by
  exact walk_sound 108 _ _ _ _ 0x37486cb1a40e4e964e64a113660b1d2e4c68c6a98a36365d22012206353e594241030fba2624590707c8ae3658e9b26308222065194424d21924305a522652124691b942070c1738dca8e40e87ba6e4060812e5bb64044636286129116d4b9630b4c933c6c91d525c8091cd8d143c907103c808a16c4870c7464a9e723c724723dc8c222440a 0 (by decide +kernel) 117
private theorem h311 : ¬Fits 117 0x1dbfffffffffffffffffffffffff40 0x3600000000000000000000000000d8 0x294000000000000000000000000014 0x224400000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h309
  · intro e0 e1 bit; exact h310
private theorem h312 : ¬Fits 117 0x1dffffffffffffffffffffffffff40 0x360000000000000000000000000000 0x294000000000000000000000000014 0x224400000000000000000000000000 := by
  apply split (p:=110) (by decide)
  · intro bit; exact h311
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h313 : ¬Fits 117 0x1dffffffffffffffffffffffffffc0 0x360000000000000000000000000000 0x294000000000000000000000000014 0x220000000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h304
  · intro e0 bit; exact h308
  · intro e0 e1 bit; exact h312
private theorem h314 : ¬Fits 117 0x1deffffffffffffffffffffffffd40 0x367f36000000000000000000000000 0x280000000000000000000000000294 0x231000000000000000000000000000 := by
  exact walk_sound 108 _ _ _ _ 0xa1ba3266ce8e2eaca921ee8e193ad0a90487481d645431b5a4478a16ddc9c3e447994230bb6223c735324529622391a31ce878d168869b3e451b9243148d3c3cba72ad0610167500e3cdc90c3e8481f703c6a13ed11940c29211387cf0b208cea52c486a5285908e3c6ca064e40f8e42dc90616850863ab8b0b2eb8a8d722c60a4e80b9a6878788 0 (by decide +kernel) 117
private theorem h315 : ¬Fits 117 0x1deffffffffffffffffffffffffd40 0x361b00000000000000000000000000 0x280000000000000000000000000294 0x235620000000000000000000000000 := by
  exact walk_sound 108 _ _ _ _ 0x1d2226646384a485ae38511221e446ba445511f1a3d025208da141a2c43850509a436a0b0f22a119954608987269238203860a 0 (by decide +kernel) 117
private theorem h316 : ¬Fits 117 0x1deffffffffffffffffffffffffdc0 0x361b00000000000000000000000000 0x280000000000000000000000000294 0x231000000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h314
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h315
private theorem h317 : ¬Fits 117 0x1dfffffffffffffffffffffffffdc0 0x361b00000000000000000000000000 0x280000000000000000000000000014 0x231000000000000000000000000000 := by
  apply split (p:=108) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h316
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h318 : ¬Fits 117 0x1deffffffffffffffffffffffffd80 0x360000000000000000000000000360 0x28b450000000000000000000000014 0x231000000000000000000000000000 := by
  exact walk_sound 108 _ _ _ _ 0x374444f201884f0b1441c1a2458d181888a2b2e4870d6e74a9f3c4c71c3869138202c6204030eb3243901c1ce1c11202c5073ad52163474c2332a890d0e3122148886a56a4880b4088716705c8a470991313238f8f427c7243e3838c28e9b3940486b5343d22218405b4304d1a424a5d121a38508 0 (by decide +kernel) 117
private theorem h319 : ¬Fits 117 0x1deffffffffffffffffffffffffd80 0x360000000000000000000000000360 0x281400000000000000000000000014 0x239c40000000000000000000000000 := by
  exact walk_sound 108 _ _ _ _ 0xdcf2644e0e2018443b74255022403c80b6e90aa240348a44a8c59e6e5868f14dce903e8c712706c91f3a486233ed490e1ae1114485d416223119d5e4861c5451d0c1e38388 0 (by decide +kernel) 117
private theorem h320 : ¬Fits 117 0x1deffffffffffffffffffffffffdc0 0x360000000000000000000000000360 0x281400000000000000000000000014 0x231000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h318
  · intro e0 e1 bit; exact h319
private theorem h321 : ¬Fits 117 0x1dfffffffffffffffffffffffffdc0 0x360000000000000000000000000000 0x281400000000000000000000000014 0x231000000000000000000000000000 := by
  apply split (p:=108) (by decide)
  · intro bit; exact h320
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h322 : ¬Fits 117 0x1dfffffffffffffffffffffffffdc0 0x360000000000000000000000000000 0x280000000000000000000000000014 0x231188000000000000000000000000 := by
  exact walk_sound 110 _ _ _ _ 0x749392079c3a664cb932e4cba63460f393868dba32708392e6529918287b334613a8202929f2c7171614306ad206928f464d397242909628695961a758933ec1d371a2860b4ce109b1a41c222481893223cf1b227dc121a7db3a1a75592164060e 0 (by decide +kernel) 117
private theorem h323 : ¬Fits 117 0x1dffffffffffffffffffffffffffc0 0x360000000000000000000000000000 0x280000000000000000000000000014 0x231000000000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h317
  · intro e0 bit; exact h321
  · intro e0 e1 bit; exact h322
private theorem h324 : ¬Fits 117 0x1dffffffffffffffffffffffffffe0 0x360000000000000000000000000000 0x280000000000000000000000000014 0x220000000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h299
  · intro e0 bit; exact h313
  · intro e0 e1 bit; exact h323
private theorem h325 : ¬Fits 117 0x1fffffffffffffffffffffffffffe0 0x360000000000000000000000000000 0x280000000000000000000000000000 0x220000000000000000000000000000 := by
  apply split (p:=113) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h324
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h326 : ¬Fits 117 0x1ffffffffffffffffffffffffffff0 0x360000000000000000000000000000 0x280000000000000000000000000000 0x200000000000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h240
  · intro e0 bit; exact h277
  · intro e0 e1 bit; exact h325
private theorem h327 : ¬Fits 117 0x1effffffffffffffffffffffffff10 0x31e78c000000000000000000000000 0x2d0000000000000000000000000000 0x200000000000000000000000000020 := by
  exact walk_sound 110 _ _ _ _ 0x89a9e38246263e409a0425d0903ce09911cc4f1646451b92848e242874b0a3cd889364e9c191221a3924b8f181a7d0123c9cd8d268110f3acc792587422066404a648dcb0d1c68f9554d4a943288ea21085b9714795256e806095278c26208d0b4204d6965e6179a4ccd095707070b 0 (by decide +kernel) 117
private theorem h328 : ¬Fits 117 0x1effffffffffffffffffffffffff10 0x31c600000000000000000000000000 0x2d5a00000000000000000000000000 0x200000000000000000000000000020 := by
  exact walk_sound 110 _ _ _ _ 0x368469f2a385135e69b8a2088daf2a38c3236906a4728d0844a68ba34a391a3482868b108121f6a5479f14d8db8445961c2c79d182e2d69e2a90e95287920e34a4c151425ba8346132120393ba283c40446d50134a516951c34ea62070e36204c5a0404d29b705869f22dc9a43485337302848c 0 (by decide +kernel) 117
private theorem h329 : ¬Fits 117 0x1ebfffffffffffffffffffffffff00 0x33de60000000000000000000000000 0x2d00000000000000000000000000b4 0x204000000000000000000000000020 := by
  exact walk_sound 108 _ _ _ _ 0xdcf106a7888e5668ca3363470c3cd0f952890b263038888627cca664e890e5030e1324b4b38203868b72ccf1316e0d113c6c90d1eb8b184a44f212475c13144042b34512904c51319203cea6463ce38262951c708c70b1898c1626908213830c37263c51e3238e37243092270e888a1698b19464130f4668711686ca9660508a44839c121620e9e3e7ce966a68689 0 (by decide +kernel) 117
private theorem h330 : ¬Fits 117 0x1ebfffffffffffffffffffffffff00 0x31c600000000000000000000000000 0x2d00000000000000000000000000b4 0x224400000000000000000000000022 := by
  exact walk_sound 108 _ _ _ _ 0x74e1ba0282db9c2a7508e1e313982c9c9992e690b7243868a58788954848e1f225dc142034fa01885b0e2490f8e16e480d1425c20228d08e208918b3e7c88a42e888e1eccd933e7c50c4699c131a6cf173cd4c3a382c488 0 (by decide +kernel) 117
private theorem h331 : ¬Fits 117 0x1ebfffffffffffffffffffffffff10 0x31c600000000000000000000000000 0x2d00000000000000000000000000b4 0x204000000000000000000000000020 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h329
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h330
private theorem h332 : ¬Fits 117 0x1effffffffffffffffffffffffff10 0x31c600000000000000000000000000 0x2d0000000000000000000000000000 0x204000000000000000000000000020 := by
  apply split (p:=110) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h331
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h333 : ¬Fits 117 0x1effffffffffffffffffffffffff90 0x31c600000000000000000000000000 0x2d0000000000000000000000000000 0x200000000000000000000000000020 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h327
  · intro e0 bit; exact h328
  · intro e0 e1 bit; exact h332
private theorem h334 : ¬Fits 117 0x1e7ffffffffffffffffffffffffe90 0x31b180000000000000000000000000 0x2db400000000000000000000000000 0x200000000000000000000000000060 := by
  exact walk_sound 109 _ _ _ _ 0xf3228112b1308d110368878d145102d4485aa026358a02889c13222d29636887a24695b0f28388363e513233c806843ecc80c1ec479a3e48e37286d89618343b8345d2a0243cea326618151c31d21266db16241c52d4658e1d223cf9b228d6962634ba33ce068a50dca0c4a69899185589668306873288c1f5e5089d62792ae403c589 0 (by decide +kernel) 117
private theorem h335 : ¬Fits 117 0x1e7ffffffffffffffffffffffffe90 0x318000000000000000000000000000 0x2dbdb4000000000000000000000000 0x200000000000000000000000000060 := by
  exact walk_sound 109 _ _ _ _ 0x19a030544a03e249352e60e2d343c71e668ca23464451f4e49037304c5873c7052236288213824d37263879d4659bb770dce10387459c38505170e3102112a538a46d4b8b4ead00b34ad4a8724061730c8e2d529119d5ab0b183058b91687c937667480a388500e4a64c125064c2d288c837143898d 0 (by decide +kernel) 117
private theorem h336 : ¬Fits 117 0x1e5ffffffffffffffffffffffffe10 0x31800000000000000000000000018c 0x2dff68000000000000000000000000 0x202000000000000000000000000060 := by
  exact walk_sound 107 _ _ _ _ 0x1a9d2468f90167d109466068f22d4c1a4080f1016813904ce480d0888a2a2c411b7223448c664cc983a48e352e3d1b94a81c9e2494626725889472acb11403079b4048e362e34837484d41e2834f9f1c6d6921e3058a 0 (by decide +kernel) 117
private theorem h337 : ¬Fits 117 0x1e5ffffffffffffffffffffffffe10 0x31800000000000000000000000018c 0x2db400000000000000000000000000 0x206040000000000000000000000060 := by
  exact walk_sound 107 _ _ _ _ 0x1aa32c84fb54254f1d30305b96c34e24163d51e3884e8c1a38238464d919307128e182cf9f2098f35283860d6cd0e911ec4b174a4c63442458992c8880b6664b9c3e4071a3a4d1b4283458c08259a1287ce8c26a4b8e24d4d18487c60b3a9091e6a5c60e083cf2522907a1384069c7249a36743c7096089d1334d0b38183458a 0 (by decide +kernel) 117
private theorem h338 : ¬Fits 117 0x1e5ffffffffffffffffffffffffe90 0x31800000000000000000000000018c 0x2db400000000000000000000000000 0x202000000000000000000000000060 := by
  apply split (p:=7) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h336
  · intro e0 e1 bit; exact h337
private theorem h339 : ¬Fits 117 0x1e7ffffffffffffffffffffffffe90 0x318000000000000000000000000000 0x2db400000000000000000000000000 0x202000000000000000000000000060 := by
  apply split (p:=109) (by decide)
  · intro bit; exact h338
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h340 : ¬Fits 117 0x1e7fffffffffffffffffffffffff90 0x318000000000000000000000000000 0x2db400000000000000000000000000 0x200000000000000000000000000060 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h334
  · intro e0 bit; exact h335
  · intro e0 e1 bit; exact h339
private theorem h341 : ¬Fits 117 0x1effffffffffffffffffffffffff90 0x318000000000000000000000000000 0x2db400000000000000000000000000 0x200000000000000000000000000020 := by
  apply split (p:=111) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h340
private theorem h342 : ¬Fits 117 0x1e7fffffffffffffffffffffffff00 0x33ff30000000000000000000000000 0x2d000000000000000000000000005a 0x208000000000000000000000000020 := by
  exact walk_sound 108 _ _ _ _ 0x6e7c8223e348a734607a4207138f36dca0d12297212c8ce8a1e6cd9036a8b8f128d0a0204541a703878818c94172c30e272240f21268db911e3500e369c9a46ae890f387cb1c3a3c6185e51d0d202051c565d23a2a5981c2c991154a205214020e3a2e30724466ce196e7c90b 0 (by decide +kernel) 117
private theorem h343 : ¬Fits 117 0x1e7fffffffffffffffffffffffff00 0x339800000000000000000000000000 0x2d5a0000000000000000000000005a 0x208000000000000000000000000020 := by
  exact walk_sound 108 _ _ _ _ 0x75290447c70b3c5881270446a73c4dab63658c34465929d283c6384c4db9b2694d931631997283959b1e9133a202c6896ce49a82870e1538c4b8c1ab4a153868a914864b9c505478d10d4f113eccb1072908a73a4059b3661234242c42332c0c0f4678739283048a 0 (by decide +kernel) 117
private theorem h344 : ¬Fits 117 0x1e7ffffffffffffffffffffffffe00 0x33bb98000000000000000000000000 0x2d000000000000000000000000005a 0x20c100000000000000000000000020 := by
  exact walk_sound 107 _ _ _ _ 0x2d3a41d2020393203e4c7b3425511e1c30fa41c7d5961e245383e58c9b283909e126dc151c30e1924654181e753b8443450b 0 (by decide +kernel) 117
private theorem h345 : ¬Fits 117 0x1e7ffffffffffffffffffffffffe00 0x339800000000000000000000000000 0x2d2d0000000000000000000000005a 0x20c100000000000000000000000020 := by
  exact walk_sound 107 _ _ _ _ 0xd51166448d12462c6172270db7222d33322307353e44532305d18e4665898202d0b9206d89d48346343e50509 0 (by decide +kernel) 117
private theorem h346 : ¬Fits 117 0x1e7ffffffffffffffffffffffffe00 0x339800000000000000000000000000 0x2d000000000000000000000000005a 0x20e1c1000000000000000000000020 := by
  exact walk_sound 107 _ _ _ _ 0x366ae9ab1265c4b42e4d0891688c1644447b1424901e2a4528e348889e3e506097080a1b2e6859e4438fb3282c60d6ac4c921cc4a9348387b24a510ba26445b53c5ce382c3d0a3424103722305895674a124844f1e1c80f10122dd1a30890101290ab8242c60a 0 (by decide +kernel) 117
private theorem h347 : ¬Fits 117 0x1e7fffffffffffffffffffffffff00 0x339800000000000000000000000000 0x2d000000000000000000000000005a 0x20c100000000000000000000000020 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h344
  · intro e0 bit; exact h345
  · intro e0 e1 bit; exact h346
private theorem h348 : ¬Fits 117 0x1e7fffffffffffffffffffffffff80 0x339800000000000000000000000000 0x2d000000000000000000000000005a 0x208000000000000000000000000020 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h342
  · intro e0 bit; exact h343
  · intro e0 e1 bit; exact h347
private theorem h349 : ¬Fits 117 0x1e7ffffffffffffffffffffffffb80 0x318c60000000000000000000000000 0x2d000000000000000000000000005a 0x228800000000000000000000000022 := by
  exact walk_sound 108 _ _ _ _ 0x6ab4c951aa899542447313650d372a38b1a3065497202463a3c5509e1c2cb9738656971c31899285569720657966e387891094c14464d4a536b4a101cc0d9632c4a10427c5ba70406893c948196e547a51a6d30c3e35c0e20853b74450407 0 (by decide +kernel) 117
private theorem h350 : ¬Fits 117 0x1e7ffffffffffffffffffffffffb80 0x318000000000000000000000000000 0x2d0b4000000000000000000000005a 0x228800000000000000000000000022 := by
  exact walk_sound 108 _ _ _ _ 0xe5b162a3da9d248880c6c64a1960589203e50e962a3040e3ed10123e493182240d222069b961099a131c303a52e60d1e204599b2e8509f1a2c3943840fa116312b922344204249d3a3c44f9c1e34bb33851a1a222d2241880e8d0e41920228100d1699c121e20709 0 (by decide +kernel) 117
private theorem h351 : ¬Fits 117 0x1e7ffffffffffffffffffffffffb80 0x318000000000000000000000000000 0x2d000000000000000000000000005a 0x2288a2000000000000000000000022 := by
  exact walk_sound 108 _ _ _ _ 0x38686cc1d4068e3742446204224c342e2c791708481d3260f37262478d6a809a1442492d405502118484383a54e9e242120f4a60887388c91f364439d664c4091add4144084610707ca9d664888b70745924830e231a65b92101d337243c48e 0 (by decide +kernel) 117
private theorem h352 : ¬Fits 117 0x1e7fffffffffffffffffffffffff80 0x318000000000000000000000000000 0x2d000000000000000000000000005a 0x228800000000000000000000000022 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h349
  · intro e0 bit; exact h350
  · intro e0 e1 bit; exact h351
private theorem h353 : ¬Fits 117 0x1e7fffffffffffffffffffffffff90 0x318000000000000000000000000000 0x2d000000000000000000000000005a 0x208000000000000000000000000020 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h348
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h352
private theorem h354 : ¬Fits 117 0x1effffffffffffffffffffffffff90 0x318000000000000000000000000000 0x2d0000000000000000000000000000 0x208000000000000000000000000020 := by
  apply split (p:=111) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h353
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h355 : ¬Fits 117 0x1effffffffffffffffffffffffffd0 0x318000000000000000000000000000 0x2d0000000000000000000000000000 0x200000000000000000000000000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h333
  · intro e0 bit; exact h341
  · intro e0 e1 bit; exact h354
private theorem h356 : ¬Fits 117 0x1fffffffffffffffffffffffffffd0 0x318000000000000000000000000000 0x2d0000000000000000000000000000 0x200000000000000000000000000000 := by
  apply split (p:=112) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h355
private theorem h357 : ¬Fits 117 0x1f9ffffffffffffffffffffffffc50 0x307878300000000000000000000000 0x2d6800000000000000000000000000 0x200000000000000000000000000180 := by
  exact walk_sound 108 _ _ _ _ 0x2a30651992648c9936799121e453122c746165c6069f6669b0e1e991944c64da368519a1646488a 0 (by decide +kernel) 117
private theorem h358 : ¬Fits 117 0x1f9ffffffffffffffffffffffffc50 0x307060000000000000000000000000 0x2d7eb4000000000000000000000000 0x200000000000000000000000000180 := by
  exact walk_sound 108 _ _ _ _ 0x65a8a702cf29143cd2938b1cb63c607a336712232630fa132e51225668db12630890 0 (by decide +kernel) 117
private theorem h359 : ¬Fits 117 0x1f9ffffffffffffffffffffffffc50 0x307060000000000000000000000000 0x2d6800000000000000000000000000 0x201000000000000000000000000180 := by
  exact walk_sound 108 _ _ _ _ 0x68d0c15169471944446333c48e9d1c2d33a24306b040453a1407c58c1aa11241a8cdb22e3058e08d0d973e7870c4a65915182c9a432c8b0b2ec8a331e3068a6a7c936325d2231c2d11f2491a1416312204630f372a3d13a1c68db2482c68a7468b206a588a43c391b724505ad4869c931c7500c30d080d4e759232c28206 0 (by decide +kernel) 117
private theorem h360 : ¬Fits 117 0x1f9ffffffffffffffffffffffffe50 0x307060000000000000000000000000 0x2d6800000000000000000000000000 0x200000000000000000000000000180 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h357
  · intro e0 bit; exact h358
  · intro e0 e1 bit; exact h359
private theorem h361 : ¬Fits 117 0x1f9ffffffffffffffffffffffffe50 0x306000000000000000000000000000 0x2d6d68000000000000000000000000 0x200000000000000000000000000180 := by
  exact walk_sound 109 _ _ _ _ 0x3340450212439b242a6cf8f24119a3288cb941e2d39e3a78a1a3a35336262c90c5660d2318917b9204cbb83ed921d6c68ca44e393a11a8dd130c3c8895c60ca01e793114a6098b3480c923ed498d185caaf2ca91294c799a92a752302a70a356e4573a227cf8f1ca8e1d3884a8b3874d370854e9a3a39a33262c90a 0 (by decide +kernel) 117
private theorem h362 : ¬Fits 117 0x1f9fffffffffffffffffffffffff50 0x306000000000000000000000000000 0x2d6800000000000000000000000000 0x200000000000000000000000000180 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h360
  · intro e0 bit; exact h361
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h363 : ¬Fits 117 0x1fdfffffffffffffffffffffffff50 0x306000000000000000000000000000 0x2d6800000000000000000000000000 0x200000000000000000000000000100 := by
  apply split (p:=110) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h362
private theorem h364 : ¬Fits 117 0x1fffffffffffffffffffffffffff50 0x306000000000000000000000000000 0x2d6800000000000000000000000000 0x200000000000000000000000000000 := by
  apply split (p:=109) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h363
private theorem h365 : ¬Fits 117 0x1fffffffffffffffffffffffffbf50 0x3000c0000000000000000000000000 0x2d7ad0000000000000000000000000 0x200000000000000000000000000000 := by
  exact walk_sound 111 _ _ _ _ 0x80f11402c5236e2dc91209189258a54236adcf1014218202a8d08818acb9642305865450997087cb332e2943510d93a732616354e612222e88f14142523a14182094c19bb64ee56146ea8fba3c75317407d132247442772dd4386c4480f 0 (by decide +kernel) 117
private theorem h366 : ¬Fits 117 0x1fffffffffffffffffffffffffbf50 0x300000000000000000000000000000 0x2d7af5eb4000000000000000000000 0x200000000000000000000000000000 := by
  exact walk_sound 111 _ _ _ _ 0x272cb129232908a46c18d1d4cb589644dcf9e36952aa1e212066ee0f9e6050aa6305cb0f4cb0eba5821b154010838645cd2074e4b092c65c1f7278e9c 0 (by decide +kernel) 117
private theorem h367 : ¬Fits 117 0x1fffffffffffffffffffffffffbf50 0x300000000000000000000000000000 0x2d7ad0000000000000000000000000 0x200080000000000000000000000000 := by
  exact walk_sound 111 _ _ _ _ 0x85ca32e5849b58e0d9714ccd356e9cc9a302daa6329d51b341062b3874f2b3a3d59e3ed1a2e284d0245058eaa4281a16345930c1289922289448a084480d 0 (by decide +kernel) 117
private theorem h368 : ¬Fits 117 0x1fffffffffffffffffffffffffff50 0x300000000000000000000000000000 0x2d7ad0000000000000000000000000 0x200000000000000000000000000000 := by
  apply split (p:=14) (by decide)
  · intro bit; exact h365
  · intro e0 bit; exact h366
  · intro e0 e1 bit; exact h367
private theorem h369 : ¬Fits 117 0x1fbffffffffffffffffffffffffd10 0x3018000000000000000000000000c0 0x2dfda0000000000000000000000000 0x204000000000000000000000000000 := by
  exact walk_sound 109 _ _ _ _ 0x189d2ca1221103469d3a450a11a2c222404109720208a06a5058c3e6ccb13a54b1c5698c1f42488213a51015262c88e68550146e6079f383880c645081a683c8a04ac8a0e1ae4f9048493171e44b1d205161818717943241b8b1c3420a 0 (by decide +kernel) 117
private theorem h370 : ¬Fits 117 0x1fbffffffffffffffffffffffffd10 0x3000000000000000000000000000c0 0x2dfffed00000000000000000000000 0x204000000000000000000000000000 := by
  exact walk_sound 109 _ _ _ _ 0x4a8cb222094f1b70608a44a7853440850193ed0f1f26e919736848224034404167ce973c60cb72634612 0 (by decide +kernel) 117
private theorem h371 : ¬Fits 117 0x1fbffffffffffffffffffffffffd10 0x3000000000000000000000000000c0 0x2dfda0000000000000000000000000 0x205020000000000000000000000000 := by
  exact walk_sound 109 _ _ _ _ 0x89d302e5500d187139520b8b1b20946a634e0b8e1e8cab1465ce983c547203e589243491c345c5c88c1640788 0 (by decide +kernel) 117
private theorem h372 : ¬Fits 117 0x1fbfffffffffffffffffffffffff10 0x3000000000000000000000000000c0 0x2dfda0000000000000000000000000 0x204000000000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h369
  · intro e0 bit; exact h370
  · intro e0 e1 bit; exact h371
private theorem h373 : ¬Fits 117 0x1fbffffffffffffffffffffffffb10 0x300c000000000000000000000000c0 0x2d6800000000000000000000000000 0x20c100000000000000000000000000 := by
  exact walk_sound 109 _ _ _ _ 0x728cc3042888885088bb52241119606088812ad29d3644424704849e607110d18d0d8f1c80831344118f34c8b8d1084ea56839a8d102460b66787b22c5100f1ad4d1130b4b151ccca17389c98d4261d11202501f1281b1026305b4622da0e666c88f665ca2520a879c2cc8b8e18990231e899951c2542232dc90e4ee8809469d91d1a2c404 0 (by decide +kernel) 117
private theorem h374 : ¬Fits 117 0x1fbffffffffffffffffffffffffb10 0x3000000000000000000000000000c0 0x2d6b5a000000000000000000000000 0x20c100000000000000000000000000 := by
  exact walk_sound 109 _ _ _ _ 0xeba3634c222c40f23207d9181644e9e2e796992485b934ab4a8e4ec481c447d8a3422468c 0 (by decide +kernel) 117
private theorem h375 : ¬Fits 117 0x1fbffffffffffffffffffffffffb10 0x3000000000000000000000000000c0 0x2d6800000000000000000000000000 0x20c930400000000000000000000000 := by
  exact walk_sound 109 _ _ _ _ 0x13393a84c32465500e2e91d232665b181cd99133439b182e41920228d011242079d70808a0305081a2e5512d2c40789 0 (by decide +kernel) 117
private theorem h376 : ¬Fits 117 0x1fbfffffffffffffffffffffffff10 0x3000000000000000000000000000c0 0x2d6800000000000000000000000000 0x20c100000000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h373
  · intro e0 bit; exact h374
  · intro e0 e1 bit; exact h375
private theorem h377 : ¬Fits 117 0x1fbfffffffffffffffffffffffff50 0x3000000000000000000000000000c0 0x2d6800000000000000000000000000 0x204000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h372
  · intro e0 e1 bit; exact h376
private theorem h378 : ¬Fits 117 0x1fffffffffffffffffffffffffff50 0x300000000000000000000000000000 0x2d6800000000000000000000000000 0x204000000000000000000000000000 := by
  apply split (p:=110) (by decide)
  · intro bit; exact h377
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h379 : ¬Fits 117 0x1fffffffffffffffffffffffffffd0 0x300000000000000000000000000000 0x2d6800000000000000000000000000 0x200000000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h364
  · intro e0 bit; exact h368
  · intro e0 e1 bit; exact h378
private theorem h380 : ¬Fits 117 0x1e3ffffffffffffffffffffffffd00 0x30f9f0c00000000000000000000030 0x2fd000000000000000000000000000 0x2100000000000000000000000000c6 := by
  exact walk_sound 106 _ _ _ _ 0xe5013408080b467c8a46c4458c6658a1c38385a130d0b0e1880c352639d0f1a20b394648d9a3081a9610311a11a84d98447491a22e0988166918f3ae088b40606362039d1b287169b188dbb92620eb428a0ea1746868a 0 (by decide +kernel) 117
private theorem h381 : ¬Fits 117 0x1e3ffffffffffffffffffffffffd00 0x30e180000000000000000000000030 0x2fd7e8000000000000000000000000 0x2100000000000000000000000000c6 := by
  exact walk_sound 106 _ _ _ _ 0x2856791a928592901ac90913c7c5904a5529726287293c590a2184591f2c49519222cf9b268100d16851342048508 0 (by decide +kernel) 117
private theorem h382 : ¬Fits 117 0x1e3ffffffffffffffffffffffffd00 0x30e180000000000000000000000030 0x2fd000000000000000000000000000 0x2110800000000000000000000000c6 := by
  exact walk_sound 106 _ _ _ _ 0xe1ca5203181e228908c20359912e8881f384851f3e30ab32c4c58e 0 (by decide +kernel) 117
private theorem h383 : ¬Fits 117 0x1e3fffffffffffffffffffffffff00 0x30e180000000000000000000000030 0x2fd000000000000000000000000000 0x2100000000000000000000000000c6 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h380
  · intro e0 bit; exact h381
  · intro e0 e1 bit; exact h382
private theorem h384 : ¬Fits 117 0x1e3fffffffffffffffffffffffff00 0x30c000000000000000000000000030 0x2fdfa0000000000000000000000000 0x2100000000000000000000000000c6 := by
  exact walk_sound 107 _ _ _ _ 0xe1416364189e267d113142d89a2895088146121a545478b18d1295424979416310a4167da151e2901d1665a151871a25463840d70dd091428088c426908c40d098e1a58e9c6c64a9a3cd939168688a6403860a62589221881d36223458f6298f151468f911e7d012463cdb822308242859092503909a243508e526068e4869d0d2030589 0 (by decide +kernel) 117
private theorem h385 : ¬Fits 117 0x1e3fffffffffffffffffffffffff80 0x30c000000000000000000000000030 0x2fd000000000000000000000000000 0x2100000000000000000000000000c6 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h383
  · intro e0 bit; exact h384
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h386 : ¬Fits 117 0x1ebfffffffffffffffffffffffff80 0x30c000000000000000000000000030 0x2fd000000000000000000000000000 0x210000000000000000000000000084 := by
  apply split (p:=111) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h385
private theorem h387 : ¬Fits 117 0x1effffffffffffffffffffffffff80 0x30c000000000000000000000000030 0x2fd000000000000000000000000000 0x210000000000000000000000000000 := by
  apply split (p:=110) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h386
private theorem h388 : ¬Fits 117 0x1efffffffffffffffffffffffffb80 0x300c00000000000000000000000030 0x2fff40000000000000000000000000 0x210000000000000000000000000000 := by
  exact walk_sound 109 _ _ _ _ 0x39465d1a022250251c81b91181cd262080c8f1c951876ae488c106581e6e80b9634c5013548071236988965a608081ad1010427c691504cba64839112466478d0e612114484808484109c1e1d09f6848eab263db87103460b 0 (by decide +kernel) 117
private theorem h389 : ¬Fits 117 0x1efffffffffffffffffffffffffb80 0x300000000000000000000000000030 0x2fffffd00000000000000000000000 0x210000000000000000000000000000 := by
  exact walk_sound 109 _ _ _ _ 0x12116e9531232c4c135099236685ce205694a953c8c58f3e952a52c54814 0 (by decide +kernel) 117
private theorem h390 : ¬Fits 117 0x1efffffffffffffffffffffffffb80 0x300000000000000000000000000030 0x2fff40000000000000000000000000 0x210840000000000000000000000000 := by
  exact walk_sound 109 _ _ _ _ 0x1d72787ad32707344268d1a2858b95201c61c7288a23365461f3e44e2a2e486884e68c164845293545c90d2e84a27304d22b2adcdaa72cd9b80e3c709 0 (by decide +kernel) 117
private theorem h391 : ¬Fits 117 0x1effffffffffffffffffffffffff80 0x300000000000000000000000000030 0x2fff40000000000000000000000000 0x210000000000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h388
  · intro e0 bit; exact h389
  · intro e0 e1 bit; exact h390
private theorem h392 : ¬Fits 117 0x1e6ffffffffffffffffffffffffd00 0x307830000000000000000000000070 0x2fd000000000000000000000000000 0x218400000000000000000000000218 := by
  exact walk_sound 106 _ _ _ _ 0xdd9972439a922e9060a3a8c9232aa0b8f143551022d079946310ba22392233e28f33204468b64848b2265d3241c319982ce110e147900f4a8078a187919244d490f1adce14269869d42389342c346214434eb56e30723428871a6c6052a424d135323c588 0 (by decide +kernel) 117
private theorem h393 : ¬Fits 117 0x1e6ffffffffffffffffffffffffd00 0x301800000000000000000000000070 0x2fdfa0000000000000000000000000 0x218400000000000000000000000218 := by
  exact walk_sound 106 _ _ _ _ 0x3740650a51a20cb92a7d8951a3d2a2426060d60c9d384444f222030b0b 0 (by decide +kernel) 117
private theorem h394 : ¬Fits 117 0x1e6ffffffffffffffffffffffffd00 0x301800000000000000000000000070 0x2fd000000000000000000000000000 0x21c70800000000000000000000021c := by
  exact walk_sound 106 _ _ _ _ 0x66a149f6254c211868f9614c8f12447070c20c4d143ad4d936870b24704088a668c91f42486b840490332e4470b6a80c23167480f407871a624888c687069d443c91d423d3ba1e386343c3d08d48b1b931c951211879d101e28588 0 (by decide +kernel) 117
private theorem h395 : ¬Fits 117 0x1e6ffffffffffffffffffffffffd80 0x301800000000000000000000000070 0x2fd000000000000000000000000000 0x218400000000000000000000000218 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h392
  · intro e0 bit; exact h393
  · intro e0 e1 bit; exact h394
private theorem h396 : ¬Fits 117 0x1e7ffffffffffffffffffffffffd80 0x301800000000000000000000000070 0x2fd000000000000000000000000000 0x218400000000000000000000000000 := by
  apply split (p:=108) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h395
private theorem h397 : ¬Fits 117 0x1e7ffffffffffffffffffffffffd80 0x300000000000000000000000000070 0x2fd7e8000000000000000000000000 0x218400000000000000000000000000 := by
  exact walk_sound 108 _ _ _ _ 0x1068888ba3448d9d244069d5240dae2a507303e48d3a263922070547a44e8073822e0b1d307058a 0 (by decide +kernel) 117
private theorem h398 : ¬Fits 117 0x1e7ffffffffffffffffffffffffd80 0x300000000000000000000000000070 0x2fd000000000000000000000000000 0x2194c2000000000000000000000000 := by
  exact walk_sound 108 _ _ _ _ 0x2f425cda2707cd3136390a21c488ae3654b963040ea2267989520317b33854536464c5b4364ce1f3a4858e666c9203c3881f4628a2930407871a9dc1d402880b389089f384450c3c7c899625c91e50797132828688 0 (by decide +kernel) 117
private theorem h399 : ¬Fits 117 0x1e7fffffffffffffffffffffffff80 0x300000000000000000000000000070 0x2fd000000000000000000000000000 0x218400000000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h396
  · intro e0 bit; exact h397
  · intro e0 e1 bit; exact h398
private theorem h400 : ¬Fits 117 0x1effffffffffffffffffffffffff80 0x300000000000000000000000000030 0x2fd000000000000000000000000000 0x218400000000000000000000000000 := by
  apply split (p:=111) (by decide)
  · intro bit; exact h399
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h401 : ¬Fits 117 0x1effffffffffffffffffffffffffc0 0x300000000000000000000000000030 0x2fd000000000000000000000000000 0x210000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h387
  · intro e0 bit; exact h391
  · intro e0 e1 bit; exact h400
private theorem h402 : ¬Fits 117 0x1eeffffffffffffffffffffffffd80 0x30d860000000000000000000000030 0x2d00000000000000000000000002d0 0x231000000000000000000000000000 := by
  exact walk_sound 108 _ _ _ _ 0xddb98244108d369c90e5458c1436607244a65495222862a2c60fa21c31098485c90d38806185e506985e4d9901c285ba4c50e992861715202cf1f2a7910c1091c941e298a026951a31430e212691b91182cfa42684f131490e9638d07121820f251690b131c690983cdca8b3cd491f3cd040b14a13b74444687 0 (by decide +kernel) 117
private theorem h403 : ¬Fits 117 0x1eeffffffffffffffffffffffffd80 0x301800000000000000000000000030 0x2d00000000000000000000000002d0 0x239c40000000000000000000000000 := by
  exact walk_sound 108 _ _ _ _ 0x387054f383c54d10706d10b1c7d20d427468b1e21ba1228cfa4263928f308c72464686a23e311ba223440b0edd41442786913c848a4423039d6e5480e6e886243c406a23630c37283479c4238f9a2030f3a24e9b0f1a1c40a 0 (by decide +kernel) 117
private theorem h404 : ¬Fits 117 0x1eeffffffffffffffffffffffffdc0 0x301800000000000000000000000030 0x2d00000000000000000000000002d0 0x231000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h402
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h403
private theorem h405 : ¬Fits 117 0x1efffffffffffffffffffffffffdc0 0x301800000000000000000000000030 0x2d0000000000000000000000000000 0x231000000000000000000000000000 := by
  apply split (p:=108) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h404
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h406 : ¬Fits 117 0x1efffffffffffffffffffffffffdc0 0x300000000000000000000000000030 0x2d1680000000000000000000000000 0x231000000000000000000000000000 := by
  exact walk_sound 110 _ _ _ _ 0x1339607090e4840d1d325488d4c64ba12488ca72c4870a3ad91134e55417263d0a02284f34224060b609caa83a309a1423ce9a6c546103c70a3a309549f3c856b93a8481a3c8cf121854ea116e10986c74b9c382c90e6c78a203c3c99d44552154e5c70b0cd0b993cd490f44d4b0b0e28688 0 (by decide +kernel) 117
private theorem h407 : ¬Fits 117 0x1efffffffffffffffffffffffffdc0 0x300000000000000000000000000030 0x2d0000000000000000000000000000 0x231188000000000000000000000000 := by
  exact walk_sound 110 _ _ _ _ 0x224e89b9d3678f1e32bcc16308cc912a696a024c8f9a1ce0f9346c8a101ed4e904448e9e2a89a122231b3740587343c51220488878716c0c963c4939a22546374a50da0208910c0c28f9e207dd131e2d598249d00a34c8a91408108c3adc80f161c40d 0 (by decide +kernel) 117
private theorem h408 : ¬Fits 117 0x1effffffffffffffffffffffffffc0 0x300000000000000000000000000030 0x2d0000000000000000000000000000 0x231000000000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h405
  · intro e0 bit; exact h406
  · intro e0 e1 bit; exact h407
private theorem h409 : ¬Fits 117 0x1effffffffffffffffffffffffffd0 0x300000000000000000000000000030 0x2d0000000000000000000000000000 0x210000000000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h401
  · intro e0 e1 bit; exact h408
private theorem h410 : ¬Fits 117 0x1fffffffffffffffffffffffffffd0 0x300000000000000000000000000000 0x2d0000000000000000000000000000 0x210000000000000000000000000000 := by
  apply split (p:=112) (by decide)
  · intro bit; exact h409
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h411 : ¬Fits 117 0x1ffffffffffffffffffffffffffff0 0x300000000000000000000000000000 0x2d0000000000000000000000000000 0x200000000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h356
  · intro e0 bit; exact h379
  · intro e0 e1 bit; exact h410
private theorem h412 : ¬Fits 117 0x1ffffffffffffffffffffffffffd80 0x33dfef300000000000000000000000 0x280000000000000000000000000000 0x240000000000000000000000000000 := by
  exact walk_sound 110 _ _ _ _ 0x58f953e847123c88f8c42e898e2279a2622753160e78e963cace0c1468d8b36ace0c44e890f1a3c9227484e3a3ae9010 0 (by decide +kernel) 117
private theorem h413 : ¬Fits 117 0x1ffffffffffffffffffffffffffd80 0x33de60000000000000000000000000 0x281400000000000000000000000000 0x240000000000000000000000000000 := by
  exact walk_sound 110 _ _ _ _ 0x1d302c4882522691901a848193c510b72a346384050ca332c498a208100d34dc9901c1d51c2a7d38c1e5d00f3c588900e8938e4ce8991148d1a11ca5d121880d102ec8893328cfb04450588 0 (by decide +kernel) 117
private theorem h414 : ¬Fits 117 0x1ffffffffffffffffffffffffffd80 0x33de60000000000000000000000000 0x280000000000000000000000000000 0x241200000000000000000000000000 := by
  exact walk_sound 110 _ _ _ _ 0x708851b1c7d312206d21546d0b0e1ac0f9540e4b0f3690924584c88e1085ba028848a338407b73e3cd9c24450966e50588406082446385a274586a328a8fa94030507 0 (by decide +kernel) 117
private theorem h415 : ¬Fits 117 0x1fffffffffffffffffffffffffff80 0x33de60000000000000000000000000 0x280000000000000000000000000000 0x240000000000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h412
  · intro e0 bit; exact h413
  · intro e0 e1 bit; exact h414
private theorem h416 : ¬Fits 117 0x1f7fffffffffffffffffffffffff00 0x33ff30000000000000000000000000 0x28a000000000000000000000000000 0x240000000000000000000000000048 := by
  exact walk_sound 109 _ _ _ _ 0x1c22dd49338393992c90889687cc1f2090c121829391369128e464521824294a01e454156e3880b1ad0e963c78792369c91d6a48609369079b3c3c4987045c101c2ce354a590a51694f901424f231c79994129dd121430e9d3674f997468688 0 (by decide +kernel) 117
private theorem h417 : ¬Fits 117 0x1f7fffffffffffffffffffffffff00 0x339800000000000000000000000000 0x28f140000000000000000000000000 0x240000000000000000000000000048 := by
  exact walk_sound 109 _ _ _ _ 0x1b241888c90267d30b36c4a111c7530e3e7c7084421b0d20590a8487da231e5579b2049719284d291523cc0e4c6ca0c4840ca128892ba263040a58749a24a90510504cb2024948a7303c50b6e84ba13cd4a0e46709124865d0d1e28609 0 (by decide +kernel) 117
private theorem h418 : ¬Fits 117 0x1f7fffffffffffffffffffffffff00 0x339800000000000000000000000000 0x28a000000000000000000000000000 0x244800000000000000000000000048 := by
  exact walk_sound 109 _ _ _ _ 0x19b274e0f9350986b83e311a71a5189c207ce8e24d0d953cd881312d1292408070d6674b236a4c80916d0b9444887116e68a9d745870d4a58aa32279d131684e0e30dc9101a24537408460f3a9479f407c609208069a424919e24251a01291b921e305b246551a01c2d09f1691a941c3459c4651111486080d4a90d342c2cf3322344a638412976e4c73a3030508 0 (by decide +kernel) 117
private theorem h419 : ¬Fits 117 0x1f7fffffffffffffffffffffffff80 0x339800000000000000000000000000 0x28a000000000000000000000000000 0x240000000000000000000000000048 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h416
  · intro e0 bit; exact h417
  · intro e0 e1 bit; exact h418
private theorem h420 : ¬Fits 117 0x1fffffffffffffffffffffffffff80 0x339800000000000000000000000000 0x28a000000000000000000000000000 0x240000000000000000000000000000 := by
  apply split (p:=111) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h419
private theorem h421 : ¬Fits 117 0x1fffffffffffffffffffffffffff80 0x339800000000000000000000000000 0x280000000000000000000000000000 0x249000000000000000000000000000 := by
  exact walk_sound 111 _ _ _ _ 0x70c4e9c3294da76e8c8a340810941829b9c2660f1738c8b8a2074e964099c13182c4ac4648da41c40ea02c89b13183daa42c8cf13186da951ae880e1621d1e22c8e9c1ca8b994460b8e3290a9e644470816cd2182e68a925c5070b4a7471e584880d148dca42490c142e3889d6888b232ecca0d1e9118b3a7078848845b61e305242ce4fb94040487 0 (by decide +kernel) 117
private theorem h422 : ¬Fits 117 0x1fffffffffffffffffffffffffffc0 0x339800000000000000000000000000 0x280000000000000000000000000000 0x240000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h415
  · intro e0 bit; exact h420
  · intro e0 e1 bit; exact h421
private theorem h423 : ¬Fits 117 0x1ebffffffffffffffffffffffffe40 0x337766000000000000000000000000 0x294000000000000000000000000000 0x2400000000000000000000000000b4 := by
  exact walk_sound 108 _ _ _ _ 0x6c54a2346288b13c5d11f1e304ad3460fa71825036284459d6c84aa73098b8e2288d133cd8a0c4adc89b6c4058e1219725287d00e2060e96407898946dca0c22bd0a0443d1b32838f221ea97972458ea56e8498d 0 (by decide +kernel) 117
private theorem h424 : ¬Fits 117 0x1ebffffffffffffffffffffffffe40 0x336600000000000000000000000000 0x296940000000000000000000000000 0x2400000000000000000000000000b4 := by
  exact walk_sound 108 _ _ _ _ 0x68c0f121cccf8f44e08943e8c9237448706167ca137094e3848511a3482868b687891b38607312e64eb130405897098aa9206938b1271d153cdcb091c74f9234c898e44cc8b71a3c50c 0 (by decide +kernel) 117
private theorem h425 : ¬Fits 117 0x1ebffffffffffffffffffffffffe40 0x336600000000000000000000000000 0x294000000000000000000000000000 0x2424000000000000000000000000b4 := by
  exact walk_sound 108 _ _ _ _ 0x3466e9b9c2419b17285129016bd0964261890164c533444cd182e80c8f0c390a12081d0f24346352c54f9e1848d1d326db961839b243084c3a20352201a7db911e3052e346122144286954ad1d14187d29636d8cba342c309 0 (by decide +kernel) 117
private theorem h426 : ¬Fits 117 0x1ebfffffffffffffffffffffffff40 0x336600000000000000000000000000 0x294000000000000000000000000000 0x2400000000000000000000000000b4 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h423
  · intro e0 bit; exact h424
  · intro e0 e1 bit; exact h425
private theorem h427 : ¬Fits 117 0x1effffffffffffffffffffffffff40 0x336600000000000000000000000000 0x294000000000000000000000000000 0x240000000000000000000000000024 := by
  apply split (p:=110) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h426
private theorem h428 : ¬Fits 117 0x1efffffffffffffffffffffffffd40 0x331980000000000000000000000000 0x295280000000000000000000000000 0x240000000000000000000000000024 := by
  exact walk_sound 109 _ _ _ _ 0x128672d528f1ad8f102690d1a2c1860e28dd0113e7890c5a70c9a62548284a65416221840a5260b244c4900c466cb0834886a0303841d745088a7090b18625c92438a4a0d2e7d4221c3030b 0 (by decide +kernel) 117
private theorem h429 : ¬Fits 117 0x1efffffffffffffffffffffffffd40 0x330000000000000000000000000000 0x2956a9400000000000000000000000 0x240000000000000000000000000024 := by
  exact walk_sound 109 _ _ _ _ 0x169b288530c249030f40904244640324705060d3e84a22723c6234a20bb62c3c31e364102e723868a3694c236448a183a9d3213eb96142ec09982c3cc8c72750922090816444920e505c78a1a9cf954a4520e466898d4c48da31c99d141e1840b 0 (by decide +kernel) 117
private theorem h430 : ¬Fits 117 0x1efffffffffffffffffffffffffd40 0x330000000000000000000000000000 0x295280000000000000000000000000 0x241200000000000000000000000024 := by
  exact walk_sound 109 _ _ _ _ 0xdd2152e312132c8c78e6e909a1383c8085a789a84c39124704880d6c64b1c404089e4258fb72034539385511c1434f362681b131a3c331305109f223910f724452870c9a213e3040b 0 (by decide +kernel) 117
private theorem h431 : ¬Fits 117 0x1effffffffffffffffffffffffff40 0x330000000000000000000000000000 0x295280000000000000000000000000 0x240000000000000000000000000024 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h428
  · intro e0 bit; exact h429
  · intro e0 e1 bit; exact h430
private theorem h432 : ¬Fits 117 0x1ebfffffffffffffffffffffffff00 0x3300000000000000000000000000cc 0x29e500000000000000000000000000 0x244800000000000000000000000024 := by
  exact walk_sound 108 _ _ _ _ 0x70d8e9516a0c17289c70d6c6cc24403472a1a71030204c48c7299211708091f705470b6068b233e3c5a4704c80c10e5c21289108b30b8b8d1cbcc163cc4b0f4c91b121c20ea21c99b121e81b26449cd964c9840d467d01216504b2405131f1240f1d2494aa42e3848c429062264547a240390b2322c68a 0 (by decide +kernel) 117
private theorem h433 : ¬Fits 117 0x1ebfffffffffffffffffffffffff00 0x3300000000000000000000000000cc 0x294000000000000000000000000000 0x24d920000000000000000000000024 := by
  exact walk_sound 108 _ _ _ _ 0x1b294a89b1a2aa8f8e24dcd8f46e46942cdcfa21444f221e6dc94143171e286ce161889b3928384396c7cb0d7480a1b745460e6c68c1c3a486a24428a25323888816ddb9a2635c9f2e90e0d183d3952e909243490b931a292992e8cf0a2474d922aa8b901888c2d2844fa01ce080f1621cb530506a928551101c35c1e26894ba263c624266521246d8b113a70918725471f3c31d0e2020589 0 (by decide +kernel) 117
private theorem h434 : ¬Fits 117 0x1ebfffffffffffffffffffffffff40 0x3300000000000000000000000000cc 0x294000000000000000000000000000 0x244800000000000000000000000024 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h432
  · intro e0 e1 bit; exact h433
private theorem h435 : ¬Fits 117 0x1effffffffffffffffffffffffff40 0x330000000000000000000000000000 0x294000000000000000000000000000 0x244800000000000000000000000024 := by
  apply split (p:=110) (by decide)
  · intro bit; exact h434
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h436 : ¬Fits 117 0x1effffffffffffffffffffffffffc0 0x330000000000000000000000000000 0x294000000000000000000000000000 0x240000000000000000000000000024 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h427
  · intro e0 bit; exact h431
  · intro e0 e1 bit; exact h435
private theorem h437 : ¬Fits 117 0x1fffffffffffffffffffffffffffc0 0x330000000000000000000000000000 0x294000000000000000000000000000 0x240000000000000000000000000000 := by
  apply split (p:=112) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h436
private theorem h438 : ¬Fits 117 0x1edffffffffffffffffffffffffe80 0x33ffcc000000000000000000000000 0x280000000000000000000000000168 0x252000000000000000000000000000 := by
  exact walk_sound 108 _ _ _ _ 0x1339468849044848a4187cd91123d392366cd162274c13724880b68809a0403881f482ce36283c6a63259114368492468487100ebd1194e493161c3cf231a79a8e202cf1e228db90169d2353e303895458d246248aaf3c353104ed48934465b207284a0a 0 (by decide +kernel) 117
private theorem h439 : ¬Fits 117 0x1edffffffffffffffffffffffffe80 0x333300000000000000000000000000 0x280000000000000000000000000168 0x25b480000000000000000000000000 := by
  exact walk_sound 108 _ _ _ _ 0x74acc16188c81546445a5285d10f44dcd0b1ab5014405ca0f2c6ce1e5c4c71014e8f14448908e22792174899d101a29a212c94b282a307a44ce8818505dd0b1838487 0 (by decide +kernel) 117
private theorem h440 : ¬Fits 117 0x1edffffffffffffffffffffffffec0 0x333300000000000000000000000000 0x280000000000000000000000000168 0x252000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h438
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h439
private theorem h441 : ¬Fits 117 0x1efffffffffffffffffffffffffec0 0x333300000000000000000000000000 0x280000000000000000000000000028 0x252000000000000000000000000000 := by
  apply split (p:=109) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h440
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h442 : ¬Fits 117 0x1edffffffffffffffffffffffffe40 0x330000000000000000000000000198 0x287850000000000000000000000028 0x252000000000000000000000000000 := by
  exact walk_sound 108 _ _ _ _ 0xe06a120d8d923c8468b1c9c998444111a525080b18d8d94407468e3878a217044706447c6213c40320703888b12b8d96487c80c2e98f3a2c407232ce493632d9d3542551a2122c9b440410251245b182c71a141a98a27303848c1edda9c20392902e8488f68909914c891891a74e924649218202430b6e84a0f3c78f921685b954289b11123860a 0 (by decide +kernel) 117
private theorem h443 : ¬Fits 117 0x1edffffffffffffffffffffffffe40 0x330000000000000000000000000198 0x282800000000000000000000000028 0x256a40000000000000000000000000 := by
  exact walk_sound 108 _ _ _ _ 0x386e7cb363474db7726c90f5a54a195e5c90d0cd91922e8891d606060e6c8c92546346203448e362a4058612dd00e34747133c747233e404953258aa4324430d565cc1b32587a64431b911c84f903ad8b8d44593141ad1c8e121858a 0 (by decide +kernel) 117
private theorem h444 : ¬Fits 117 0x1edffffffffffffffffffffffffec0 0x330000000000000000000000000198 0x282800000000000000000000000028 0x252000000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h442
  · intro e0 e1 bit; exact h443
private theorem h445 : ¬Fits 117 0x1efffffffffffffffffffffffffec0 0x330000000000000000000000000000 0x282800000000000000000000000028 0x252000000000000000000000000000 := by
  apply split (p:=109) (by decide)
  · intro bit; exact h444
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h446 : ¬Fits 117 0x1efffffffffffffffffffffffffec0 0x330000000000000000000000000000 0x280000000000000000000000000028 0x252520000000000000000000000000 := by
  exact walk_sound 110 _ _ _ _ 0x13383450c3a3c5cca65e5d394487913512388b4325572f3650b384e74b0a504cca61c35495307cf0f26dcf963cd880f0e3151d2c55313448cf8c44a8b0e22245383c84390444119b2645311309082030d890e289cca92c391371cd878a123030f6ec4d961ae8c9734d09901cb10974c8c78d4c8c81a5a5c78c1495ca0248cd2a2e3c61e3a44ba82c85b0d203848b 0 (by decide +kernel) 117
private theorem h447 : ¬Fits 117 0x1effffffffffffffffffffffffffc0 0x330000000000000000000000000000 0x280000000000000000000000000028 0x252000000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h441
  · intro e0 bit; exact h445
  · intro e0 e1 bit; exact h446
private theorem h448 : ¬Fits 117 0x1fffffffffffffffffffffffffffc0 0x330000000000000000000000000000 0x280000000000000000000000000000 0x252000000000000000000000000000 := by
  apply split (p:=112) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h447
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h449 : ¬Fits 117 0x1fffffffffffffffffffffffffffe0 0x330000000000000000000000000000 0x280000000000000000000000000000 0x240000000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h422
  · intro e0 bit; exact h437
  · intro e0 e1 bit; exact h448
private theorem h450 : ¬Fits 117 0x1f7ffffffffffffffffffffffffe20 0x30f1e1800000000000000000000000 0x2a8000000000000000000000000000 0x240000000000000000000000000048 := by
  exact walk_sound 109 _ _ _ _ 0x40c911334788a2444428b6c7c8165c508a24a3cd292e3828c38889233ecc78b146db922ca4ab7182c70950609a52479010464529620245a04654f8934485a3424ce0e724060a38905a6462c29d743c49b442c6391e28fa72485d0f2270fa6748080d 0 (by decide +kernel) 117
private theorem h451 : ¬Fits 117 0x1f7ffffffffffffffffffffffffe20 0x30e180000000000000000000000000 0x2aaa80000000000000000000000000 0x240000000000000000000000000048 := by
  exact walk_sound 109 _ _ _ _ 0x70a09171a886194a4873844549a624a0d8c1c293182c8c7251c65c941e88f173ae8990122c935444112242447a01868e943e45b122028799728c9a33cdc9102850f1b5c4c6995655d0c1c2c485 0 (by decide +kernel) 117
private theorem h452 : ¬Fits 117 0x1f7ffffffffffffffffffffffffe20 0x30e180000000000000000000000000 0x2a8000000000000000000000000000 0x242400000000000000000000000048 := by
  exact walk_sound 109 _ _ _ _ 0x1b37384473570a088d6c60b231e84aad284448c7284aa040346393e552b7723c6095258d223a246a34ce088f0a2983474c481848246b44048e3626447243058f0e386498f484d2053ed47921a7cf8e4ad0a8a44787b7723861c3c5921562508382e1448b 0 (by decide +kernel) 117
private theorem h453 : ¬Fits 117 0x1f7fffffffffffffffffffffffff20 0x30e180000000000000000000000000 0x2a8000000000000000000000000000 0x240000000000000000000000000048 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h450
  · intro e0 bit; exact h451
  · intro e0 e1 bit; exact h452
private theorem h454 : ¬Fits 117 0x1f3ffffffffffffffffffffffffe20 0x30f0c0000000000000000000000000 0x2ad500000000000000000000000000 0x2400000000000000000000000000d8 := by
  exact walk_sound 108 _ _ _ _ 0x7044e8e307c98f5e64ba53a3478b6474ba06e5082444392ac264450c6078a304a51222143501c2685d15143132332c498e307cb25265dc8e1895d124c816231434589 0 (by decide +kernel) 117
private theorem h455 : ¬Fits 117 0x1f3ffffffffffffffffffffffffe20 0x30c000000000000000000000000000 0x2affd5000000000000000000000000 0x2400000000000000000000000000d8 := by
  exact walk_sound 108 _ _ _ _ 0xd8e923c84910408c5a53a3c29f2284d12123159628807b54061a151e24fa11885a11203452a56692252a6132346950ad524cbac3050b2670988b94e5929e1a2459d4025325147ceb3244060e 0 (by decide +kernel) 117
private theorem h456 : ¬Fits 117 0x1f3ffffffffffffffffffffffffe20 0x30c000000000000000000000000000 0x2ad500000000000000000000000000 0x2424000000000000000000000000d8 := by
  exact walk_sound 108 _ _ _ _ 0x1c376a8c8855264aa31c35b1f268cc102a2dca430a0cb32625035283478c70dd19268889243e3c6093e8c9213c442a1703c60d5238e9668549a43639c0f1870d9668e0e96341458a 0 (by decide +kernel) 117
private theorem h457 : ¬Fits 117 0x1f3fffffffffffffffffffffffff20 0x30c000000000000000000000000000 0x2ad500000000000000000000000000 0x2400000000000000000000000000d8 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h454
  · intro e0 bit; exact h455
  · intro e0 e1 bit; exact h456
private theorem h458 : ¬Fits 117 0x1f7fffffffffffffffffffffffff20 0x30c000000000000000000000000000 0x2ad500000000000000000000000000 0x240000000000000000000000000048 := by
  apply split (p:=110) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h457
private theorem h459 : ¬Fits 117 0x1f3fffffffffffffffffffffffff00 0x31c600000000000000000000000000 0x2a80000000000000000000000000aa 0x244800000000000000000000000048 := by
  exact walk_sound 108 _ _ _ _ 0x39748c98b709099c403490a4cdd1943e7869b565870f1839c1f482c91c3658fb6262c61b46311221c28baf28d87101a25237207191a4829916288d28e16dcf8f4a7880e18dcf103e8479170809236c4870b6274ca43a4061f3840c37243c5896470a1f4a3c8a648659962841598348518d1290c252e347353e50a20402c4a570487262ccd0b73c3c508 0 (by decide +kernel) 117
private theorem h460 : ¬Fits 117 0x1f3ffffffffffffffffffffffffe00 0x30f0c0000000000000000000000000 0x2a80000000000000000000000000aa 0x256a4000000000000000000000004a := by
  exact walk_sound 107 _ _ _ _ 0xdcf0f6c9488d5e60b9a345c80c7278b20403461a4044f272c5058a4658c24288920a3aacb1118d8c1542e498e4a687371e34589 0 (by decide +kernel) 117
private theorem h461 : ¬Fits 117 0x1f3ffffffffffffffffffffffffe00 0x30c000000000000000000000000000 0x2aaa800000000000000000000000aa 0x256a4000000000000000000000004a := by
  exact walk_sound 107 _ _ _ _ 0x1c37688088e686ca1d385890d6a9491f3e348182478c342c447092e74b2232a4a0d248d30a2ed0a8942cc937183c70b 0 (by decide +kernel) 117
private theorem h462 : ¬Fits 117 0x1f3ffffffffffffffffffffffffe00 0x30c000000000000000000000000000 0x2a80000000000000000000000000aa 0x256f6a40000000000000000000004a := by
  exact walk_sound 107 _ _ _ _ 0x364e91135365d11f143501e2675897142d5b75240f1e203893516707b546485363850ea2262c63734611ba22587363641b20223599e26911111a31b9b2c68c971a8c63a2638589 0 (by decide +kernel) 117
private theorem h463 : ¬Fits 117 0x1f3fffffffffffffffffffffffff00 0x30c000000000000000000000000000 0x2a80000000000000000000000000aa 0x256a4000000000000000000000004a := by
  apply split (p:=8) (by decide)
  · intro bit; exact h460
  · intro e0 bit; exact h461
  · intro e0 e1 bit; exact h462
private theorem h464 : ¬Fits 117 0x1f3fffffffffffffffffffffffff20 0x30c000000000000000000000000000 0x2a80000000000000000000000000aa 0x244800000000000000000000000048 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h459
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h463
private theorem h465 : ¬Fits 117 0x1f7fffffffffffffffffffffffff20 0x30c000000000000000000000000000 0x2a8000000000000000000000000000 0x244800000000000000000000000048 := by
  apply split (p:=110) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h464
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h466 : ¬Fits 117 0x1f7fffffffffffffffffffffffffa0 0x30c000000000000000000000000000 0x2a8000000000000000000000000000 0x240000000000000000000000000048 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h453
  · intro e0 bit; exact h458
  · intro e0 e1 bit; exact h465
private theorem h467 : ¬Fits 117 0x1fffffffffffffffffffffffffffa0 0x30c000000000000000000000000000 0x2a8000000000000000000000000000 0x240000000000000000000000000000 := by
  apply split (p:=111) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h466
private theorem h468 : ¬Fits 117 0x1fdfffffffffffffffffffffffff00 0x31e300000000000000000000000000 0x2aaa00000000000000000000000000 0x240000000000000000000000000120 := by
  exact walk_sound 109 _ _ _ _ 0x70d559e24213182c9478c4add1104854c0f1acd2143c74d0d469518844e89101c29aa42678e142484e184679b111a2ce1f2c852b7222d22548e0892387d5a21028609 0 (by decide +kernel) 117
private theorem h469 : ¬Fits 117 0x1fdfffffffffffffffffffffffff00 0x306000000000000000000000000000 0x2bff50000000000000000000000000 0x240000000000000000000000000120 := by
  exact walk_sound 109 _ _ _ _ 0x131b2c98920384cc3328385a1384548e48605893accab8123c61d6671bb93260d3740496962a8d20f14d8e9030d488f4a75b16122c6b7383cf9b2a41b1a22951091691a9a1435492329521148846965460709464131c1a7dd111c28608 0 (by decide +kernel) 117
private theorem h470 : ¬Fits 117 0x1fdfffffffffffffffffffffffff20 0x306000000000000000000000000000 0x2aaa00000000000000000000000000 0x240000000000000000000000000120 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h468
  · intro e0 bit; exact h469
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h471 : ¬Fits 117 0x1fffffffffffffffffffffffffff20 0x306000000000000000000000000000 0x2aaa00000000000000000000000000 0x240000000000000000000000000000 := by
  apply split (p:=109) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h470
private theorem h472 : ¬Fits 117 0x1fffffffffffffffffffffffffff20 0x300000000000000000000000000000 0x2aff54000000000000000000000000 0x240000000000000000000000000000 := by
  exact walk_sound 111 _ _ _ _ 0xa136c6cf8b2480b2414a57191640f1e24a5b941298c272c3451a3c4502c5479d0f1638fae2e70b2f2e691953c7d31a3a817992a5d7996450b183c7d21d40bca1744586b74a49015466089312b0f944c848133e8089f5e588094424e241e8100e0a6d718324dc8e202050c 0 (by decide +kernel) 117
private theorem h473 : ¬Fits 117 0x1fffffffffffffffffffffffffff20 0x300000000000000000000000000000 0x2aaa00000000000000000000000000 0x244800000000000000000000000000 := by
  exact walk_sound 111 _ _ _ _ 0x42b5c9c6e6c9b3708c80e10a10954a9888a4c5cc254634f982c5d716143c6256c8091d3a51032282872b20692221c88fb7243c60b4ad5092448c81f645458e488520f3a79d132031494305118d4c75b951c9d5953670f3670d4e1118c8996422d0a116206af4449121163500c34a08a170585880a3c509 0 (by decide +kernel) 117
private theorem h474 : ¬Fits 117 0x1fffffffffffffffffffffffffffa0 0x300000000000000000000000000000 0x2aaa00000000000000000000000000 0x240000000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h471
  · intro e0 bit; exact h472
  · intro e0 e1 bit; exact h473
private theorem h475 : ¬Fits 117 0x1f7fffffffffffffffffffffffff80 0x300000000000000000000000000060 0x2bd400000000000000000000000000 0x249000000000000000000000000000 := by
  exact walk_sound 110 _ _ _ _ 0x15a5647cb9e5264aa0423898b5a70999365c8b74048d3028446093edd114448492440786091ed0c1430b4b8f4239b91203452f4048e9e3241b212a88622324068a6678aa33e4069b72413b82238592329caa73ee08134aa8d153c819b3245061a3e350a2181c7b6205900e3c6c69c5e5038f1644488 0 (by decide +kernel) 117
private theorem h476 : ¬Fits 117 0x1f7ffffffffffffffffffffffffe80 0x303000000000000000000000000060 0x2a8000000000000000000000000000 0x25b480000000000000000000000000 := by
  exact walk_sound 109 _ _ _ _ 0xd92a440c8f953e8c50d3a849a1705050b5660b231a7cf0b3ac090c1c41b9c422c71e463509b1a2c7ac325ce1c243d32374e088e1825b241c6061c44486a42e5900c40e4a8d14b8b15487888e3470aa0505469016e500d427c98c3a7c69d585c78a5c849a040352342231a182c81d0d483d09a3cdc70c142c487 0 (by decide +kernel) 117
private theorem h477 : ¬Fits 117 0x1f7ffffffffffffffffffffffffe80 0x300000000000000000000000000060 0x2aaa80000000000000000000000000 0x25b480000000000000000000000000 := by
  exact walk_sound 109 _ _ _ _ 0x1ed94112e38b383e485b544490b32e406ac3a58a9a384109d267169422384b03c50c983a4191634817942231a1e349072134446226854b233089b8b1c34507 0 (by decide +kernel) 117
private theorem h478 : ¬Fits 117 0x1f7ffffffffffffffffffffffffe80 0x300000000000000000000000000060 0x2a8000000000000000000000000000 0x25b5b4800000000000000000000000 := by
  exact walk_sound 109 _ _ _ _ 0x24bda38727ccad2860b0c3648a9a3ee4f124084a903e909a534d4a9218e5b142a39c25242db222ca1c902631b2028909193e48c2c2c445b8484921c222ca26489ca12141c48d 0 (by decide +kernel) 117
private theorem h479 : ¬Fits 117 0x1f7fffffffffffffffffffffffff80 0x300000000000000000000000000060 0x2a8000000000000000000000000000 0x25b480000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h476
  · intro e0 bit; exact h477
  · intro e0 e1 bit; exact h478
private theorem h480 : ¬Fits 117 0x1f7fffffffffffffffffffffffffa0 0x300000000000000000000000000060 0x2a8000000000000000000000000000 0x249000000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h475
  · intro e0 e1 bit; exact h479
private theorem h481 : ¬Fits 117 0x1fffffffffffffffffffffffffffa0 0x300000000000000000000000000000 0x2a8000000000000000000000000000 0x249000000000000000000000000000 := by
  apply split (p:=111) (by decide)
  · intro bit; exact h480
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h482 : ¬Fits 117 0x1fffffffffffffffffffffffffffe0 0x300000000000000000000000000000 0x2a8000000000000000000000000000 0x240000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h467
  · intro e0 bit; exact h474
  · intro e0 e1 bit; exact h481
private theorem h483 : ¬Fits 117 0x1fbfffffffffffffffffffffffff00 0x31e78c000000000000000000000000 0x2800000000000000000000000000a0 0x264000000000000000000000000000 := by
  exact walk_sound 109 _ _ _ _ 0x26728d30a22e4e1332bca8e207dc26248101f1e312202a7d59220344b872751891c74e913ad088e1ec8e933c7470c44e090f14d90913c8460a3c707186a4c7903c709216a507212ad4b8c5ce868a1221617365db1828a4e154a410ba2445039366d6945264b0b 0 (by decide +kernel) 117
private theorem h484 : ¬Fits 117 0x1fbfffffffffffffffffffffffff00 0x31e300000000000000000000000000 0x28a0000000000000000000000000a2 0x264000000000000000000000000000 := by
  exact walk_sound 109 _ _ _ _ 0x6e317212478f0f3ccc9b572d92901ad91133e7cb0d14dd00e427468f468c69d6c5090a18d52132690935325c9a9304861e46411b72428fb81ee080b1a25a182a9110924e11123ee098c146d28e4e7c50944e890f16818a12285b98247921338c489218bce1832b8a113c845b82228fa3147dc90167dd111e6dc943ce89ba3430688 0 (by decide +kernel) 117
private theorem h485 : ¬Fits 117 0x1fbfffffffffffffffffffffffff00 0x31e300000000000000000000000000 0x2800000000000000000000000000a0 0x26d900000000000000000000000000 := by
  exact walk_sound 109 _ _ _ _ 0x3ae50ae74d8f9040e52101859a1a7088a2d2c5d32518205186ea0817246ca90382051f423ceaa2c4060d72e12953860b9d585478e4a787a3745461b3058eb22039220704cd2b28ddd09102868b 0 (by decide +kernel) 117
private theorem h486 : ¬Fits 117 0x1fbfffffffffffffffffffffffff40 0x31e300000000000000000000000000 0x2800000000000000000000000000a0 0x264000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h483
  · intro e0 bit; exact h484
  · intro e0 e1 bit; exact h485
private theorem h487 : ¬Fits 117 0x1f9ffffffffffffffffffffffffe40 0x307060000000000000000000000000 0x2800000000000000000000000001e0 0x277200000000000000000000000000 := by
  exact walk_sound 108 _ _ _ _ 0x72e0f21183999c1c3931a2a4110c368091d464c92b30304a6428851f584880b1ae8f164470893347cb1f3ee098f16e8e933064b8b48e4b0d5a649a32491d121450b184ee88202c715a21430486 0 (by decide +kernel) 117
private theorem h488 : ¬Fits 117 0x1f9ffffffffffffffffffffffffe40 0x306000000000000000000000000000 0x2800000000000000000000000001e0 0x277772000000000000000000000000 := by
  exact walk_sound 108 _ _ _ _ 0xe1b993e75d1c3cdd09d16419993098c921439b162e8ce0b208510b4854a0e142541c2e69214447c5974e6090d1ee159f2234c384440630346509f20487384a5903a263cc9d2e78d18147dc921c24586 0 (by decide +kernel) 117
private theorem h489 : ¬Fits 117 0x1f9fffffffffffffffffffffffff40 0x306000000000000000000000000000 0x2800000000000000000000000001e0 0x277200000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h487
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h488
private theorem h490 : ¬Fits 117 0x1fbfffffffffffffffffffffffff40 0x306000000000000000000000000000 0x2800000000000000000000000000a0 0x277200000000000000000000000000 := by
  apply split (p:=109) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h489
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h491 : ¬Fits 117 0x1fbfffffffffffffffffffffffff60 0x306000000000000000000000000000 0x2800000000000000000000000000a0 0x264000000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h486
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h490
private theorem h492 : ¬Fits 117 0x1fffffffffffffffffffffffffff60 0x306000000000000000000000000000 0x280000000000000000000000000000 0x264000000000000000000000000000 := by
  apply split (p:=110) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h491
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h493 : ¬Fits 117 0x1fbffffffffffffffffffffffffe20 0x3030000000000000000000000000c0 0x28f140000000000000000000000000 0x264000000000000000000000000000 := by
  exact walk_sound 109 _ _ _ _ 0x261e691a91895b15284db226ee4c9a38d92123e8c80b6e80915545c88c1cd5ca046347b6405100d467050c1cdd08d3c7cb0f3c6c9b8724470b1294eb54644c0e6e78a8b66e9190467c70b1ae5113408070c7474b226e5070b129cb183a7c7106c64a9a565c80c3c80a23704449d6a49c0f182c505 0 (by decide +kernel) 117
private theorem h494 : ¬Fits 117 0x1fbffffffffffffffffffffffffe20 0x3000000000000000000000000000c0 0x28f9f1400000000000000000000000 0x264000000000000000000000000000 := by
  exact walk_sound 109 _ _ _ _ 0xad3914280b143a806a45e509103cd8d2556bc99a3cd4f914c952892051b3434247b744585363a4d02222750110a245b43650fa12024f9f2084f101214e992491b14202860e 0 (by decide +kernel) 117
private theorem h495 : ¬Fits 117 0x1fbffffffffffffffffffffffffe20 0x3000000000000000000000000000c0 0x28f140000000000000000000000000 0x266640000000000000000000000000 := by
  exact walk_sound 109 _ _ _ _ 0x8dbab26646a1246921118d10144acca101ea0b1a36a4d1544d899a50551b8163078e 0 (by decide +kernel) 117
private theorem h496 : ¬Fits 117 0x1fbfffffffffffffffffffffffff20 0x3000000000000000000000000000c0 0x28f140000000000000000000000000 0x264000000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h493
  · intro e0 bit; exact h494
  · intro e0 e1 bit; exact h495
private theorem h497 : ¬Fits 117 0x1fbfffffffffffffffffffffffff20 0x3000000000000000000000000000c0 0x285000000000000000000000000000 0x26d900000000000000000000000000 := by
  exact walk_sound 110 _ _ _ _ 0x14a95e54f2034e119048c8b9266d4a941660fa642347b6344cb2d32505114ed8e1d2445b212a659141c3d69c2884d0c1e9123528405094cdda9f2c4199a2879d122239b21207d18c16553224c5488e14c4e934e74a0e345c9a24c5890f428c72264505a16055ba15c7d03a70c4e161a80e8f1828488 0 (by decide +kernel) 117
private theorem h498 : ¬Fits 117 0x1fbfffffffffffffffffffffffff60 0x3000000000000000000000000000c0 0x285000000000000000000000000000 0x264000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h496
  · intro e0 e1 bit; exact h497
private theorem h499 : ¬Fits 117 0x1fffffffffffffffffffffffffff60 0x300000000000000000000000000000 0x285000000000000000000000000000 0x264000000000000000000000000000 := by
  apply split (p:=110) (by decide)
  · intro bit; exact h498
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h500 : ¬Fits 117 0x1ffffffffffffffffffffffffffb60 0x300c00000000000000000000000000 0x280000000000000000000000000000 0x264c80000000000000000000000000 := by
  exact walk_sound 111 _ _ _ _ 0x1b313674d243885d262894f902225b2a2874e912654fa72498fb5204448b6e8c98f468d10e20a061b48411a16a4490b58807a5227d91720653995a608a240e48a1704892b2ee0705182c488 0 (by decide +kernel) 117
private theorem h501 : ¬Fits 117 0x1ffffffffffffffffffffffffffb60 0x300000000000000000000000000000 0x280a00000000000000000000000000 0x264c80000000000000000000000000 := by
  exact walk_sound 111 _ _ _ _ 0x83a48b971752947195e84ba2425468c528cba33c50b2a40906964479a8f1c305a148d8b292a5902a5458a943e949263e404174499b13187900f30b4a104ac87a66c34e211e38fa11e85b0f20750113ed090e1a18589 0 (by decide +kernel) 117
private theorem h502 : ¬Fits 117 0x1ffffffffffffffffffffffffffb60 0x300000000000000000000000000000 0x280000000000000000000000000000 0x264d93200000000000000000000000 := by
  exact walk_sound 111 _ _ _ _ 0xe5c1010dcab362485b46c8043638e0e9f6a814963eacaae4ca1d2e4e9891a30d02b96e54993744d421545532736ad2272a4c914 0 (by decide +kernel) 117
private theorem h503 : ¬Fits 117 0x1fffffffffffffffffffffffffff60 0x300000000000000000000000000000 0x280000000000000000000000000000 0x264c80000000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h500
  · intro e0 bit; exact h501
  · intro e0 e1 bit; exact h502
private theorem h504 : ¬Fits 117 0x1fffffffffffffffffffffffffffe0 0x300000000000000000000000000000 0x280000000000000000000000000000 0x264000000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h492
  · intro e0 bit; exact h499
  · intro e0 e1 bit; exact h503
private theorem h505 : ¬Fits 117 0x1ffffffffffffffffffffffffffff0 0x300000000000000000000000000000 0x280000000000000000000000000000 0x240000000000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h449
  · intro e0 bit; exact h482
  · intro e0 e1 bit; exact h504
private theorem h506 : ¬Fits 117 0x1ffffffffffffffffffffffffffff8 0x300000000000000000000000000000 0x280000000000000000000000000000 0x200000000000000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h326
  · intro e0 bit; exact h411
  · intro e0 e1 bit; exact h505
private theorem h507 : ¬Fits 117 0x1ffffffffffffffffffffffffffffc 0x300000000000000000000000000000 0x200000000000000000000000000000 0x200000000000000000000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h204
  · intro e0 bit; exact h506
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h508 : ¬Fits 117 0x1ffffffffffffffffffffffffffffe 0x200000000000000000000000000000 0x200000000000000000000000000000 0x200000000000000000000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h507
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬TargetSums.Avoidable 117 3 := initial h508
end KG117At117

namespace KB117
theorem forced_117 : ¬TargetSums.Avoidable 117 3 := KG117At117.result
end KB117


theorem TargetSums.composite_117 : TargetSums.composite_117.Statement := KB117.forced_117
