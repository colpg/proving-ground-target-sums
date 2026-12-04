import TargetSums.Statements

namespace KS121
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
end KS121

namespace KS121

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

end KS121

namespace KS121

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
end KS121

namespace KG121At121
open KS121
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 121 0x1fffffffffffffffffffffffeffefb0 0x3fffffffffffe000000000000000000 0x2000000000000000000000000000000 0x2000000000000000000000000000000 := by
  exact walk_sound 115 _ _ _ _ 0x27606941b2cb09923ef06a56c50dac72c97934e684273489c9b4634b2372e088d385852a68104253e10a1b66bd59e 0 (by decide +kernel) 121
private theorem h1 : ¬Fits 121 0x1fffffffffffffffffffffffeffefb0 0x3fffffe000000000000000000000000 0x2000002000000000000000000000000 0x2000000000000000000000000000000 := by
  exact walk_sound 115 _ _ _ _ 0x4a9dd3942a96374a34f8a58d532d2a3929220f090f3c383bc54282057494a264aa9e3808a108e5c2109556809a5784939178514234855e132c9103062c4da55e658994aede1c4ef07b65a7882e6cd160f4c79a8f10489135451016428119c3c9de0f4874f9e3a8d5211a91d1b22cdab45c2c7a5382111c08e07155a3c8a970d0b17 0 (by decide +kernel) 121
private theorem h2 : ¬Fits 121 0x1ffffffffffffffffffffffffffefb0 0x3fffffe000000000000000000000000 0x2000000000000000000000000000000 0x2000000000000000000000000000000 := by
  apply split (p:=24) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h1
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h3 : ¬Fits 121 0x1ffdfffffffffffffffffffffffe3b0 0x3ffffffff0000000000000000000000 0x2002000000000000000000000000000 0x2000000000000000000000000001000 := by
  exact walk_sound 113 _ _ _ _ 0x26388b110dd9ba1c4c425483cb8e4a852275e7891c524532e3a2112b5ae58a01e8149964eca0940b082c2eacb1074dcf2328a5ab842e84a568c542b54bca1656856a558c1015 0 (by decide +kernel) 121
private theorem h4 : ¬Fits 121 0x1ffdfffffffffffffffffffffffe3b0 0x3fffffc000000000000000000000000 0x200a008000000000000000000000000 0x2000000000000000000000000001000 := by
  exact walk_sound 113 _ _ _ _ 0x4a24ca21e79014363c3af628ce9a329de206eadaac4444d26743929e38490a30e9ce9d369549350ec896 0 (by decide +kernel) 121
private theorem h5 : ¬Fits 121 0x1ffdfffffffffffffffffffffffe3b0 0x3fffffc000000000000000000000000 0x2002000000000000000000000000000 0x2008000000000000000000000001004 := by
  exact walk_sound 113 _ _ _ _ 0x2628713a21a75d161e98f3a42e8e117280ba3443c69b4a5551c2441b201a9531052d089e70412b81c4c49d4099399408919440382213069b1c208dc373ac871e4a6989c20350a6528109e282159d3e6cca35484907 0 (by decide +kernel) 121
private theorem h6 : ¬Fits 121 0x1ffdfffffffffffffffffffffffe7b0 0x3fffffc000000000000000000000000 0x2002000000000000000000000000000 0x2000000000000000000000000001000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h3
  · intro e0 bit; exact h4
  · intro e0 e1 bit; exact h5
private theorem h7 : ¬Fits 121 0x1ffdfffffffffffffffffffffffe7b0 0x3ffe000000000000000000000000000 0x2006004000000000000000000000000 0x2000000000000000000000000001000 := by
  exact walk_sound 114 _ _ _ _ 0xd0e91488cc0f547caa42c392133644aa26a4478d4888faa6c8079f4224529288869550349ac486cc3224d143320891996a7889d78387ac6c4149f101d7382434e377438c364ad50b556ed30e76153390e2021e3c7c79e5cb4eb4724c517 0 (by decide +kernel) 121
private theorem h8 : ¬Fits 121 0x1ff9fffffffffffffffffffffffe3b0 0x3fffff8000000000000000000000000 0x2002000000000000000000000000800 0x2004000000000000000000000001002 := by
  exact walk_sound 112 _ _ _ _ 0x8991508455133c8508d129ce9532c8d0f1c144bb263d0903ad0b0e4cd498f0a8130e44987923aa9124424c2076698a2364f091538809286a548a6784d2181ad881412803a3501c23c367480546f0e91428471d343d2b3343821c208d29f64789874a64fa054a11a26084908 0 (by decide +kernel) 121
private theorem h9 : ¬Fits 121 0x1ff9fffffffffffffffffffffffe3b0 0x3ffe000000000000000000000000000 0x200a008000000000000000000000802 0x2004000000000000000000000001002 := by
  exact walk_sound 112 _ _ _ _ 0x1020bcfa02894f202a78a1f30749a772556bc6e85024129471a32dcc0d6edd0a378394236460b96 0 (by decide +kernel) 121
private theorem h10 : ¬Fits 121 0x1ff9fffffffffffffffffffffffe3b0 0x3ffe000000000000000000000000000 0x2002000000000000000000000000800 0x200c010000000000000000000001006 := by
  exact walk_sound 112 _ _ _ _ 0x6e91ba536ccf954415ca4101039326a50251e102944c793100adcda8784c40724dd2913c898962e3d0a12e9191740d090f1c35bb65448c97464c2316af0f20261cf234a3821944e890774bd93b08edab80e40a89 0 (by decide +kernel) 121
private theorem h11 : ¬Fits 121 0x1ff9fffffffffffffffffffffffe7b0 0x3ffe000000000000000000000000000 0x2002000000000000000000000000800 0x2004000000000000000000000001002 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h8
  · intro e0 bit; exact h9
  · intro e0 e1 bit; exact h10
private theorem h12 : ¬Fits 121 0x1ffdfffffffffffffffffffffffe7b0 0x3ffe000000000000000000000000000 0x2002000000000000000000000000000 0x2004000000000000000000000001002 := by
  apply split (p:=110) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h11
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h13 : ¬Fits 121 0x1ffdfffffffffffffffffffffffefb0 0x3ffe000000000000000000000000000 0x2002000000000000000000000000000 0x2000000000000000000000000001000 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h6
  · intro e0 bit; exact h7
  · intro e0 e1 bit; exact h12
private theorem h14 : ¬Fits 121 0x1ffffffffffffffffffffffffffefb0 0x3ffe000000000000000000000000000 0x2002000000000000000000000000000 0x2000000000000000000000000000000 := by
  apply split (p:=109) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h13
private theorem h15 : ¬Fits 121 0x1ffffffffffffffffffffffffffffb0 0x3ffe000000000000000000000000000 0x2000000000000000000000000000000 0x2000000000000000000000000000000 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h2
  · intro e0 bit; exact h14
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h16 : ¬Fits 121 0x1f7fffffffffffffffffffffffffd80 0x3fffffe000000000000000000000000 0x2080000000000000000000000000000 0x2000000000000000000000000000040 := by
  exact walk_sound 113 _ _ _ _ 0x7470b973ae4c114e54525367c40a1a8889e4a38cb6303439c20214962e7ccb178dcd113e90f2322652a44078c0b3a74b235c745ae3a7459b2080fa12e5052b5a20b1f4879a951e99091181cd902ce0a2f3e74bb1261d5942e7d8ab6078d9c4485d114a9d69d222c6ba2e60e971cacbab68509a32a89b1a3c54c347434ca966a168a6e98b136cbd012 0 (by decide +kernel) 121
private theorem h17 : ¬Fits 121 0x1f7fffffffffffffffffffffffffd80 0x3fffc00000000000000000000000000 0x2090400000000000000000000000000 0x2000000000000000000000000000040 := by
  exact walk_sound 113 _ _ _ _ 0x468108a72e040d1c51a143058a1d2c515bb62e1a233e787346ea8d961a288b762412182621c9e2a8518a40d8a0c4ed493920352a05054690307cb9d36c919610ad59d2eace94528d0072e415961aa91ac44d8935647070f 0 (by decide +kernel) 121
private theorem h18 : ¬Fits 121 0x1f6fffffffffffffffffffffffffc80 0x3fffffc000000000000000000000000 0x2080000000000000000000000000208 0x2010000000000000000000000000040 := by
  exact walk_sound 111 _ _ _ _ 0x1ca52ea511d346070b3c708a5685c70a3a8ca21745c51d4cecb100ee51155694ebb2a2c721247910f3ac5d141c1cea02865017204521e568498a28385916ec482422383b14278a9c285cb2b6ce9cb71c84b93508523b2460c9664ecd8d 0 (by decide +kernel) 121
private theorem h19 : ¬Fits 121 0x1f6fffffffffffffffffffffffffc80 0x3fffc00000000000000000000000000 0x20a080000000000000000000000020a 0x2010000000000000000000000000040 := by
  exact walk_sound 111 _ _ _ _ 0x32444501e2e2929d2a3cfa062587a94a7501e423131a16289b7728c79c3c405374e9d61c262c6bb3a4929b163521f188510d161de2220a4c923689939241c5184a410a9222d017785063a58852236c7878e 0 (by decide +kernel) 121
private theorem h20 : ¬Fits 121 0x1f6fffffffffffffffffffffffffc80 0x3fffc00000000000000000000000000 0x2080000000000000000000000000208 0x2030100000000000000000000000040 := by
  exact walk_sound 111 _ _ _ _ 0x1ab44834f9470f128e148510a208120e4e7850b22a8f9e4a7468e40886205a6090b1eccf0a4c44f9d14cce0c702870f3c7479c6e3c7206e4c81e6a3c60a58cc90b665ce2144385334875b161c3d11e209d9951894d0c744450b1ab54953e7091644a8823665870d5a70b1e6a4ca2340e082a4244587 0 (by decide +kernel) 121
private theorem h21 : ¬Fits 121 0x1f6fffffffffffffffffffffffffd80 0x3fffc00000000000000000000000000 0x2080000000000000000000000000208 0x2010000000000000000000000000040 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h18
  · intro e0 bit; exact h19
  · intro e0 e1 bit; exact h20
private theorem h22 : ¬Fits 121 0x1f7fffffffffffffffffffffffffd80 0x3fffc00000000000000000000000000 0x2080000000000000000000000000000 0x2010000000000000000000000000040 := by
  apply split (p:=112) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h21
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h23 : ¬Fits 121 0x1f7ffffffffffffffffffffffffff80 0x3fffc00000000000000000000000000 0x2080000000000000000000000000000 0x2000000000000000000000000000040 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h16
  · intro e0 bit; exact h17
  · intro e0 e1 bit; exact h22
private theorem h24 : ¬Fits 121 0x1d77ffffffffffffffffffffffffb80 0x3fffff0000000000000000000000000 0x2288000000000000000000000000000 0x2000000000000000000000000000450 := by
  exact walk_sound 111 _ _ _ _ 0xed1153c8081a705468e5a5ca154841221505880e129081d76904a534e498c1e4d3944e6869e724860e1098b1c3a80f891c71c981aa499a4a3d32758a4d8c208d0ba44443b14c4cf1e2254e2a2299d112a3d4ba72bc71430d519e423911010a4c220eb1b902495abb3e815aa5e80d2a26b8ea55a84b0b 0 (by decide +kernel) 121
private theorem h25 : ¬Fits 121 0x1d77ffffffffffffffffffffffff380 0x3fffff8000000000000000000000000 0x2288a20000000000000000000000000 0x2000000000000000000000000000450 := by
  exact walk_sound 110 _ _ _ _ 0x8d4136ac48ab4059a9f449cb1e2838fa4326910e4e491116c38a10 0 (by decide +kernel) 121
private theorem h26 : ¬Fits 121 0x1d77ffffffffffffffffffffffff380 0x3ffc000000000000000000000000000 0x228cf31440000000000000000000000 0x2000000000000000000000000000450 := by
  exact walk_sound 110 _ _ _ _ 0x1e23248518c1a7911040c898c128508f44d488c44e8989104d2a468407a16e4c4a51ef09a06461c8d122039e4a99b121e706ba36a51185a88ca36664a0e 0 (by decide +kernel) 121
private theorem h27 : ¬Fits 121 0x1d77ffffffffffffffffffffffff380 0x3ffc000000000000000000000000000 0x2288a20000000000000000000000000 0x2004000000000000000000000000450 := by
  exact walk_sound 110 _ _ _ _ 0xd919242906a0463478e6880ba948351372a44435206d2123274a216c4070c3a7472136307a57641d111aec43b24304b53a7c490449c42522786892478f96443d61d2420e0f3a358bc2824707 0 (by decide +kernel) 121
private theorem h28 : ¬Fits 121 0x1d77ffffffffffffffffffffffffb80 0x3ffc000000000000000000000000000 0x2288a20000000000000000000000000 0x2000000000000000000000000000450 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h25
  · intro e0 bit; exact h26
  · intro e0 e1 bit; exact h27
private theorem h29 : ¬Fits 121 0x1d77fffffffffffffffffffffffff80 0x3ffc000000000000000000000000000 0x2288000000000000000000000000000 0x2000000000000000000000000000450 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h24
  · intro e0 bit; exact h28
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h30 : ¬Fits 121 0x1f77fffffffffffffffffffffffff80 0x3ffc000000000000000000000000000 0x2288000000000000000000000000000 0x2000000000000000000000000000440 := by
  apply split (p:=117) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h29
private theorem h31 : ¬Fits 121 0x1f7ffffffffffffffffffffffffff80 0x3ffc000000000000000000000000000 0x2288000000000000000000000000000 0x2000000000000000000000000000040 := by
  apply split (p:=111) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h30
private theorem h32 : ¬Fits 121 0x1d7ffffffffffffffffffffffffef00 0x3fffffff80000000000000000000000 0x2080000000000000000000000000010 0x2200000000000000000000000000044 := by
  exact walk_sound 111 _ _ _ _ 0x556b15a2881a4640e3724595993cc4e903458f922cbcd142664fa5469d098 0 (by decide +kernel) 121
private theorem h33 : ¬Fits 121 0x1d7ffffffffffffffffffffffffef00 0x3ffff80000000000000000000000000 0x2082080000000000000000000000010 0x2200000000000000000000000000044 := by
  exact walk_sound 111 _ _ _ _ 0x12b178e4da14441197488501a2495e3966bd01c2ea501d48dcb10149cea230d50b3386909b48bcd1856618162028fa53894b1a289cfa54648708 0 (by decide +kernel) 121
private theorem h34 : ¬Fits 121 0x1d7ffffffffffffffffffffffffef00 0x3ffff80000000000000000000000000 0x2080000000000000000000000000010 0x2202200000000000000000000000044 := by
  exact walk_sound 111 _ _ _ _ 0x12ba72d519940dd1103e6d21b347090d26c5a976670d2330910984468814108dd396a9d2163e90ba02c393a15cc888b666c80a 0 (by decide +kernel) 121
private theorem h35 : ¬Fits 121 0x1d7ffffffffffffffffffffffffff00 0x3ffff80000000000000000000000000 0x2080000000000000000000000000010 0x2200000000000000000000000000044 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h32
  · intro e0 bit; exact h33
  · intro e0 e1 bit; exact h34
private theorem h36 : ¬Fits 121 0x1d3fffffffffffffffffffffffffd00 0x3ffffe0000000000000000000000000 0x20c1000000000000000000000000010 0x22000000000000000000000000000cc := by
  exact walk_sound 110 _ _ _ _ 0x5c5c99e3248a224a2d1b02c3c8343a4118a468c8883c91a3b242ce241871c16205d0245688a0d 0 (by decide +kernel) 121
private theorem h37 : ¬Fits 121 0x1d3fffffffffffffffffffffffffd00 0x3ffc000000000000000000000000000 0x20d1608000000000000000000000010 0x22000000000000000000000000000cc := by
  exact walk_sound 110 _ _ _ _ 0x35d2138389373e4513c284062042311b9243901d24699162234537464d114448091f645868c4a75c921c7da8d763878a10e110e3a689083a7071b684840a4488423684478d404d91a1adce1d265d211365520d4c597171c30815728cb28327929e1c4442150390ba2c4860b 0 (by decide +kernel) 121
private theorem h38 : ¬Fits 121 0x1d3fffffffffffffffffffffffffd00 0x3ffc000000000000000000000000000 0x20c1000000000000000000000000010 0x22110000000000000000000000000cc := by
  exact walk_sound 110 _ _ _ _ 0x3a666cc0d6474c1f3a4478c6870aa33e307a436d4a101c2db1f285929e664870f409099144d498f16299a5263121f60586916698a1f44487201ce0b0c14dd10f38f0a10387479b665488c487471f645879f6855e0d1828588 0 (by decide +kernel) 121
private theorem h39 : ¬Fits 121 0x1d3ffffffffffffffffffffffffff00 0x3ffc000000000000000000000000000 0x20c1000000000000000000000000010 0x22000000000000000000000000000cc := by
  apply split (p:=9) (by decide)
  · intro bit; exact h36
  · intro e0 bit; exact h37
  · intro e0 e1 bit; exact h38
private theorem h40 : ¬Fits 121 0x1d7ffffffffffffffffffffffffff00 0x3ffc000000000000000000000000000 0x20c1000000000000000000000000010 0x2200000000000000000000000000044 := by
  apply split (p:=114) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h39
private theorem h41 : ¬Fits 121 0x1d3bffffffffffffffffffffffff700 0x3fffff8000000000000000000000000 0x20800000000000000000000000008b2 0x2244000000000000000000000000044 := by
  exact walk_sound 109 _ _ _ _ 0x5060aa23464b2d2a7d01d2e4048c3c8c9272ecca0d1299b951e21b252cd0c9c3a8488e10d0c1e429078d369cbb530444093a98a1d70506a04e44eb52a3842928d4c8f3e7d2a4202462f30596b7245501e4641b2730d490d108528d3ed4b0f128cb216e88a0a 0 (by decide +kernel) 121
private theorem h42 : ¬Fits 121 0x1d3bffffffffffffffffffffffff700 0x3ffc000000000000000000000000000 0x20800000000000000000000000008b2 0x2244488000000000000000000000044 := by
  exact walk_sound 109 _ _ _ _ 0x199b4848f1f225da2528d8f934a345333c4d1111a7c89f2a28429266d0a51030fa72271c9518288363a9460e6474aa53a3088d1ee9212444559726344323e5d39140886a27244708448489f38347144a5d915222060a6c88a1f425139e22286b6404d2a622294372c40609 0 (by decide +kernel) 121
private theorem h43 : ¬Fits 121 0x1d3bfffffffffffffffffffffffff00 0x3ffc000000000000000000000000000 0x20800000000000000000000000008b2 0x2244000000000000000000000000044 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h41
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h42
private theorem h44 : ¬Fits 121 0x1d7bfffffffffffffffffffffffff00 0x3ffc000000000000000000000000000 0x2080000000000000000000000000830 0x2244000000000000000000000000044 := by
  apply split (p:=114) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h43
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h45 : ¬Fits 121 0x1d7ffffffffffffffffffffffffff00 0x3ffc000000000000000000000000000 0x2080000000000000000000000000010 0x2244000000000000000000000000044 := by
  apply split (p:=110) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h44
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h46 : ¬Fits 121 0x1d7ffffffffffffffffffffffffff80 0x3ffc000000000000000000000000000 0x2080000000000000000000000000010 0x2200000000000000000000000000044 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h35
  · intro e0 bit; exact h40
  · intro e0 e1 bit; exact h45
private theorem h47 : ¬Fits 121 0x1f7ffffffffffffffffffffffffff80 0x3ffc000000000000000000000000000 0x2080000000000000000000000000000 0x2200000000000000000000000000044 := by
  apply split (p:=117) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h46
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h48 : ¬Fits 121 0x1f7ffffffffffffffffffffffffff90 0x3ffc000000000000000000000000000 0x2080000000000000000000000000000 0x2000000000000000000000000000040 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h23
  · intro e0 bit; exact h31
  · intro e0 e1 bit; exact h47
private theorem h49 : ¬Fits 121 0x1e7bffffffffffffffffffffffff780 0x3fffff0000000000000000000000000 0x2184000000000000000000000000000 0x2000000000000000000000000000860 := by
  exact walk_sound 111 _ _ _ _ 0x1d232a7110e4078989186d01444886094adca0e1ad899c3e847903a7c81f684c7894c4da19225da11684868c0ee4e953c70c944a38e222e608231c8ce12181db202085e0f248900f60e898e129881d3e39314684c68c426082c68588874440e934c3d5b3784c72146cd112107591b2880f102ae8d1b4a85b902a3cfa42c95c3b1c49322547440f384d31e703c7095ab4faa607cc9b22d0e265884a0a 0 (by decide +kernel) 121
private theorem h50 : ¬Fits 121 0x1e7bffffffffffffffffffffffff780 0x3f87f00000000000000000000000000 0x239c400000000000000000000000000 0x2000000000000000000000000000860 := by
  exact walk_sound 111 _ _ _ _ 0x394c888b9325d3251c2483c48610231475d921a303a374b8a941cc0e973c6490c22b0d19369c90d42a072232f098a1221d1a2c85d98126599c4aacb0e148100c34b0c8d3aecc2c38a9209141cea22a94d372e4541e5064a1d666073030a19a3122840f 0 (by decide +kernel) 121
private theorem h51 : ¬Fits 121 0x1e7bffffffffffffffffffffffff780 0x3f87f00000000000000000000000000 0x2184000000000000000000000000000 0x22000000000000000000000000008e6 := by
  exact walk_sound 111 _ _ _ _ 0x375448a8e3a6cb1e4a3040f5c60b97384c41b645c8905658d15386c8204640f1a2c4451c306d19c2228e362ae490e1025b20307c89f1e4102240391b4284051f4a3d22726acc0a1c84c3726298bc223041e6cacc1b3844c302e4052046313192029339283849d3cc5e184a7cb397868687 0 (by decide +kernel) 121
private theorem h52 : ¬Fits 121 0x1e7bffffffffffffffffffffffff790 0x3f87f00000000000000000000000000 0x2184000000000000000000000000000 0x2000000000000000000000000000860 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h49
  · intro e0 bit; exact h50
  · intro e0 e1 bit; exact h51
private theorem h53 : ¬Fits 121 0x1e7fffffffffffffffffffffffff790 0x3f87f00000000000000000000000000 0x2184000000000000000000000000000 0x2000000000000000000000000000060 := by
  apply split (p:=110) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h52
private theorem h54 : ¬Fits 121 0x1e7fffffffffffffffffffffffff790 0x3f80000000000000000000000000000 0x2184308000000000000000000000000 0x2000000000000000000000000000060 := by
  exact walk_sound 113 _ _ _ _ 0xe10937498a0a4890c0e4090aa638c4c8f1430f9a2aa0db7303c5256e70a8a723c70d4260b9128d0d156a94faf44684396258a9224e09b74cf109b4c8513778988a158c8e214c9142d7844b10 0 (by decide +kernel) 121
private theorem h55 : ¬Fits 121 0x1e7fffffffffffffffffffffffff790 0x3f80000000000000000000000000000 0x2184000000000000000000000000000 0x2004000000000000000000000000060 := by
  exact walk_sound 113 _ _ _ _ 0xecf9d2ae510e5a3cc3c424dca52280f8d18385384640e252248f9f26950372c3868c1245aa42459191468878e1ac91123e9070d3e8c79f726068c12d12164275c8f1a452974034fb9204460a10edb3b42447173c44fa61c307b7404cfa02438e1f2a79c921e3451c687cc22228880a488461d724c90f10c4f143a80a0f48807a5724889040847226e4461444e890d4ee13a21028487 0 (by decide +kernel) 121
private theorem h56 : ¬Fits 121 0x1e7ffffffffffffffffffffffffff90 0x3f80000000000000000000000000000 0x2184000000000000000000000000000 0x2000000000000000000000000000060 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h53
  · intro e0 bit; exact h54
  · intro e0 e1 bit; exact h55
private theorem h57 : ¬Fits 121 0x1f7ffffffffffffffffffffffffff90 0x3f80000000000000000000000000000 0x2184000000000000000000000000000 0x2000000000000000000000000000040 := by
  apply split (p:=116) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h56
private theorem h58 : ¬Fits 121 0x1e7fffffffffffffffffffffffffb80 0x3ffffe0000000000000000000000000 0x2080000000000000000000000000020 0x2100000000000000000000000000042 := by
  exact walk_sound 112 _ _ _ _ 0x74993937480827423c41d2498d150e3110c428c5a23a404bb4c8d715201d02024693196cd86131034c3676e4da2243d9a63a9cc12289089d402d31530412222a95c941e24f9a40f0d9e447959d2ee04362cf0e0e 0 (by decide +kernel) 121
private theorem h59 : ¬Fits 121 0x1e77ffffffffffffffffffffffff980 0x3ffffc0000000000000000000000000 0x2088200000000000000000000000020 0x2100000000000000000000000000462 := by
  exact walk_sound 110 _ _ _ _ 0x1e24268c7a05020f3c301c6b1425d6293658613389c91f74548ac3874723687880b 0 (by decide +kernel) 121
private theorem h60 : ¬Fits 121 0x1e77ffffffffffffffffffffffff980 0x3ff8000000000000000000000000000 0x2098641000000000000000000000020 0x2100000000000000000000000000462 := by
  exact walk_sound 110 _ _ _ _ 0x45c24289118c2e689082a90d362c2038b40849176a61b8826386a4368839e6e1db08265503850799193488f8e164191f2e8ccb02c386234e41433283858f 0 (by decide +kernel) 121
private theorem h61 : ¬Fits 121 0x1e77ffffffffffffffffffffffff980 0x3ff8000000000000000000000000000 0x2088200000000000000000000000020 0x2110800000000000000000000000462 := by
  exact walk_sound 110 _ _ _ _ 0xdda1e243da9a2c9478d7088aa56a5c78e6a8c9a0365119c2a306a240611bb28487886a9071b2e78b24485d03628407b33e50f242434d243cccb911878f8f3cd4a0c34d0bba1a385b42261123284523b24307084cdcb233c350b12c3071b6c4871a6459b8e202c407 0 (by decide +kernel) 121
private theorem h62 : ¬Fits 121 0x1e77ffffffffffffffffffffffffb80 0x3ff8000000000000000000000000000 0x2088200000000000000000000000020 0x2100000000000000000000000000462 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h59
  · intro e0 bit; exact h60
  · intro e0 e1 bit; exact h61
private theorem h63 : ¬Fits 121 0x1e7fffffffffffffffffffffffffb80 0x3ff8000000000000000000000000000 0x2088200000000000000000000000020 0x2100000000000000000000000000042 := by
  apply split (p:=111) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h62
private theorem h64 : ¬Fits 121 0x1e77ffffffffffffffffffffffff980 0x3ffffc0000000000000000000000000 0x2080000000000000000000000000430 0x2108400000000000000000000000042 := by
  exact walk_sound 110 _ _ _ _ 0x48dd2125e60b9e3e4070b309cbb33039d20207930d109c926304c7076258991526ca274cf080b4a89d1520751334834ebc326cb2544d488b6c6838f 0 (by decide +kernel) 121
private theorem h65 : ¬Fits 121 0x1e77ffffffffffffffffffffffff980 0x3ff8000000000000000000000000000 0x2090400000000000000000000000432 0x2108400000000000000000000000042 := by
  exact walk_sound 110 _ _ _ _ 0xdd993363d995348c88c3a8c9a340d098b2039ba526c0c9646e0710187d0124acca0e1a21a212a8cf20182c838464d29e202d2b62630733364d122202d0231681a151c352a06c4869c6655e0d1c30407 0 (by decide +kernel) 121
private theorem h66 : ¬Fits 121 0x1e77ffffffffffffffffffffffff980 0x3ff8000000000000000000000000000 0x2080000000000000000000000000430 0x2118c42000000000000000000000042 := by
  exact walk_sound 110 _ _ _ _ 0x6ee5e362c60da2401c7bc3250921225d99f26dd0134a346333a55111466dc8d242c43332611904665a15202d01f2681b921a910332e405880eed3183674e271a94d100e2d7193e94f900e9543b243440e 0 (by decide +kernel) 121
private theorem h67 : ¬Fits 121 0x1e77ffffffffffffffffffffffffb80 0x3ff8000000000000000000000000000 0x2080000000000000000000000000430 0x2108400000000000000000000000042 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h64
  · intro e0 bit; exact h65
  · intro e0 e1 bit; exact h66
private theorem h68 : ¬Fits 121 0x1e7fffffffffffffffffffffffffb80 0x3ff8000000000000000000000000000 0x2080000000000000000000000000020 0x2108400000000000000000000000042 := by
  apply split (p:=111) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h67
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h69 : ¬Fits 121 0x1e7ffffffffffffffffffffffffff80 0x3ff8000000000000000000000000000 0x2080000000000000000000000000020 0x2100000000000000000000000000042 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h58
  · intro e0 bit; exact h63
  · intro e0 e1 bit; exact h68
private theorem h70 : ¬Fits 121 0x1c7fffffffffffffffffffffffffb80 0x3f8fe00000000000000000000000000 0x2288000000000000000000000000022 0x2100000000000000000000000000052 := by
  exact walk_sound 111 _ _ _ _ 0x6a9061c1ae50161ee9197485149622248363c610251e44da22875b932238436485991c2c81c151a25a1a267548f12a9e131a20e281a81e0f22793b74440607768491d1adcf901278e923cf0a0c1cdd49436dcb0d2e7cb25785480c1ee921278787956e5c687568843c244129536989294e6d6961840c923a6dc17787088b 0 (by decide +kernel) 121
private theorem h71 : ¬Fits 121 0x1c7fffffffffffffffffffffffffb80 0x3f80000000000000000000000000000 0x2288a20000000000000000000000022 0x2100000000000000000000000000052 := by
  exact walk_sound 111 _ _ _ _ 0x3dcbb46484b2424cc9c2020596422d30f447c8263044389187d212462dc901e9518c48e889210350a12ea9038244cc1b3ce9db94471da62a893891ad0f964c61813123458f547c9a83a30a194054e9f341d22626acc12102ceba425103a2c30d19307de141e2c48e 0 (by decide +kernel) 121
private theorem h72 : ¬Fits 121 0x1c7fffffffffffffffffffffffffb80 0x3f80000000000000000000000000000 0x2288000000000000000000000000022 0x2108400000000000000000000000052 := by
  exact walk_sound 111 _ _ _ _ 0xdd22946dcf904249ca218791901a55b913c3cfa61c41b9b2e81d14262c3b83e411a12045c1f208c61e16486a774908243ee490d18a521b3e486a56e4860b0e21ca0229109724a0d96464909d2461c16203043b407103a284d2994a6099d6e55b8d1820709 0 (by decide +kernel) 121
private theorem h73 : ¬Fits 121 0x1c7ffffffffffffffffffffffffff80 0x3f80000000000000000000000000000 0x2288000000000000000000000000022 0x2100000000000000000000000000052 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h70
  · intro e0 bit; exact h71
  · intro e0 e1 bit; exact h72
private theorem h74 : ¬Fits 121 0x1e7ffffffffffffffffffffffffff80 0x3f80000000000000000000000000000 0x2288000000000000000000000000022 0x2100000000000000000000000000042 := by
  apply split (p:=117) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h73
private theorem h75 : ¬Fits 121 0x1c6fffffffffffffffffffffffff980 0x3f9fe7f000000000000000000000000 0x2080000000000000000000000000238 0x2310000000000000000000000000046 := by
  exact walk_sound 109 _ _ _ _ 0x5cc344c654a750cc78e267da1b26811921e8d1084a55b13101d43624306a37868db83acd010 0 (by decide +kernel) 121
private theorem h76 : ¬Fits 121 0x1c6fffffffffffffffffffffffff980 0x3f9fc00000000000000000000000000 0x2088200000000000000000000000238 0x2310000000000000000000000000046 := by
  exact walk_sound 109 _ _ _ _ 0x363e35c382a587a018712131ca0a1a46492155258a0c16e5196448918f1c8d2933ed890e1821a222ca0a9c428c68e109d0a51a85d931c2d0221ea5c121a8c8a92e35b3c202c607 0 (by decide +kernel) 121
private theorem h77 : ¬Fits 121 0x1c6fffffffffffffffffffffffff980 0x3f9fc00000000000000000000000000 0x2080000000000000000000000000238 0x2318c40000000000000000000000046 := by
  exact walk_sound 109 _ _ _ _ 0x789c99b1cc0b96448838b1e8c71c1cbcd94569c8a7364058d5678b9632688302c79113565480b0e790111eb0b361c4c688 0 (by decide +kernel) 121
private theorem h78 : ¬Fits 121 0x1c6fffffffffffffffffffffffffd80 0x3f9fc00000000000000000000000000 0x2080000000000000000000000000238 0x2310000000000000000000000000046 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h75
  · intro e0 bit; exact h76
  · intro e0 e1 bit; exact h77
private theorem h79 : ¬Fits 121 0x1c7fffffffffffffffffffffffffd80 0x3f9fc00000000000000000000000000 0x2080000000000000000000000000030 0x2310000000000000000000000000046 := by
  apply split (p:=112) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h78
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h80 : ¬Fits 121 0x1c7fffffffffffffffffffffffffd80 0x3f80000000000000000000000000000 0x2090400000000000000000000000030 0x2310000000000000000000000000046 := by
  exact walk_sound 111 _ _ _ _ 0xdd2953039ca42031c9e188910c2235d252048d97483051248795182c345ba4455024203122224851b6282c6b02a5118e485541922312954c607967055c0f1c2ceaf26284373e55194327058e44908a53a9ca901631ca22a88aa734345a2422dc911e2999b288108f167cf8d3edca0e2484f926ee8f104a44c364a58a8b3a84590528d20a46e098b2230407 0 (by decide +kernel) 121
private theorem h81 : ¬Fits 121 0x1c7fffffffffffffffffffffffffd80 0x3f80000000000000000000000000000 0x2080000000000000000000000000030 0x2311880000000000000000000000046 := by
  exact walk_sound 111 _ _ _ _ 0xf1d1e34acc933a7871230e9297323499d42407204e35031364c7ba72c8f9822a4d983690a100edd0923068b0f3c7c91c6c4c787142dca122e0f9420e91914244f101e39c1d2280f8e1e9108b409cc13108120a4adca0f508489f6e447880e35d284848e192e6db1714415163280e162680d1334b4c8f142139a305cd16328ce1042d8a0f1684a934c908186851e0d242038c 0 (by decide +kernel) 121
private theorem h82 : ¬Fits 121 0x1c7ffffffffffffffffffffffffff80 0x3f80000000000000000000000000000 0x2080000000000000000000000000030 0x2310000000000000000000000000046 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h79
  · intro e0 bit; exact h80
  · intro e0 e1 bit; exact h81
private theorem h83 : ¬Fits 121 0x1e7ffffffffffffffffffffffffff80 0x3f80000000000000000000000000000 0x2080000000000000000000000000020 0x2310000000000000000000000000046 := by
  apply split (p:=117) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h82
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h84 : ¬Fits 121 0x1e7ffffffffffffffffffffffffff90 0x3f80000000000000000000000000000 0x2080000000000000000000000000020 0x2100000000000000000000000000042 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h69
  · intro e0 bit; exact h74
  · intro e0 e1 bit; exact h83
private theorem h85 : ¬Fits 121 0x1f7ffffffffffffffffffffffffff90 0x3f80000000000000000000000000000 0x2080000000000000000000000000000 0x2100000000000000000000000000042 := by
  apply split (p:=116) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h84
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h86 : ¬Fits 121 0x1f7ffffffffffffffffffffffffffb0 0x3f80000000000000000000000000000 0x2080000000000000000000000000000 0x2000000000000000000000000000040 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h48
  · intro e0 bit; exact h57
  · intro e0 e1 bit; exact h85
private theorem h87 : ¬Fits 121 0x1ffffffffffffffffffffffffffffb0 0x3f80000000000000000000000000000 0x2080000000000000000000000000000 0x2000000000000000000000000000000 := by
  apply split (p:=115) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h86
private theorem h88 : ¬Fits 121 0x1fffffffffffffffffffffffffffff0 0x3f80000000000000000000000000000 0x2000000000000000000000000000000 0x2000000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h15
  · intro e0 bit; exact h87
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h89 : ¬Fits 121 0x1bffffffffffffffffffffffffff760 0x3ffffff000000000000000000000000 0x2400000000000000000000000000000 0x2000000000000000000000000000008 := by
  exact walk_sound 114 _ _ _ _ 0x819b04035023669882724a0b91341533c3030a2a0c413392a4c721148092b3eb842650ad91c4a5151a785509e36b8a343065b1b52a12926e64c2c1eb8e2748a562f4a698a26c809ae34acf96 0 (by decide +kernel) 121
private theorem h90 : ¬Fits 121 0x1bffffffffffffffffffffffffff760 0x3fff800000000000000000000000000 0x2404800000000000000000000000000 0x2000000000000000000000000000008 := by
  exact walk_sound 114 _ _ _ _ 0xf1b4addb0918344316a15a0610c4c9264d56a20cf1da270a8e22288969f5aa94993845120188cd30284032346e49883ad0a0c129d1b7207541038e48946265a136a3c4a3684d22248c11850c2919636809a6666c81b36318af2e3dba83a78da86c6868e 0 (by decide +kernel) 121
private theorem h91 : ¬Fits 121 0x1bfbffffffffffffffffffffffff660 0x3fffff8000000000000000000000000 0x2400000000000000000000000000900 0x2004000000000000000000000000008 := by
  exact walk_sound 112 _ _ _ _ 0x304c510261c5501d443d1b42e3862a4e7151c3238fa538c1d9422199272c95219685070f4c847224a382ad786068a409071f383832126a4d0f1480e8f5af080d3a74920763dd8e2270c1a4878cb2746c28c38b4c995a708903c8c9a46c547a06ae8b8c4a8d31e5a456995084a09 0 (by decide +kernel) 121
private theorem h92 : ¬Fits 121 0x1bfbffffffffffffffffffffffff660 0x3fff800000000000000000000000000 0x2400000000000000000000000000900 0x2024040000000000000000000000008 := by
  exact walk_sound 112 _ _ _ _ 0x2670ccf892c39e252ec111b3e74a0c1ab509838f0b8f30b4ba25c60a8d1499b2e4054698469d18d268d19b306d19e54cc8b3424c805 0 (by decide +kernel) 121
private theorem h93 : ¬Fits 121 0x1bfbffffffffffffffffffffffff760 0x3fff800000000000000000000000000 0x2400000000000000000000000000900 0x2004000000000000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h91
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h92
private theorem h94 : ¬Fits 121 0x1bffffffffffffffffffffffffff760 0x3fff800000000000000000000000000 0x2400000000000000000000000000000 0x2004000000000000000000000000008 := by
  apply split (p:=110) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h93
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h95 : ¬Fits 121 0x1bfffffffffffffffffffffffffff60 0x3fff800000000000000000000000000 0x2400000000000000000000000000000 0x2000000000000000000000000000008 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h89
  · intro e0 bit; exact h90
  · intro e0 e1 bit; exact h94
private theorem h96 : ¬Fits 121 0x1bbffffffffffffffffffffffffff20 0x3fff000000000000000000000000000 0x2448000000000000000000000000000 0x2000000000000000000000000000088 := by
  exact walk_sound 113 _ _ _ _ 0xdce231e40f25168cd0f18453b12eb929a3c5dc26302d03442511145c6889010c571a7494b98727932550e88941ae91163a9091a744c40d4e34e221e90e922015d9626904206c5c926289040d40e87120a2d10840946a32298e101678d0f744472536791163880bb160f0c8512bd0963c64992349499d664cb0f249448f4a4d6245e48b1f40718b134915af426460a 0 (by decide +kernel) 121
private theorem h97 : ¬Fits 121 0x1b3fffffffffffffffffffffffffd20 0x3fdfe00000000000000000000000000 0x24d9200000000000000000000000000 0x20000000000000000000000000000c8 := by
  exact walk_sound 111 _ _ _ _ 0x60789276ea4a1916cd019148c99b4e44b363a28699325ca2b3a59694486898e467188c7420c27367d4381628690 0 (by decide +kernel) 121
private theorem h98 : ¬Fits 121 0x1b3fffffffffffffffffffffffffd20 0x3fc0000000000000000000000000000 0x24db6c9000000000000000000000000 0x20000000000000000000000000000c8 := by
  exact walk_sound 111 _ _ _ _ 0x54e9111448880b745cb241c512964c6470b10d101848ec88f4a8c69d6e508080a8d09246cdd141095c921aec80b489041c6e5089f724d4a04a9040b0a28fa61aa1a1626a10a354c5bbc6c64f1862ec8214a349a14434faf323c90c 0 (by decide +kernel) 121
private theorem h99 : ¬Fits 121 0x1b3fffffffffffffffffffffffffd20 0x3fc0000000000000000000000000000 0x24d9200000000000000000000000000 0x20100000000000000000000000000c8 := by
  exact walk_sound 111 _ _ _ _ 0x66e50231c4061e464502024287aa2e4d1964459b941879b9414405b73e4d1a11a450a1208db921a2dd1a2c78d131a8dc921894b27323cb2730dc70d162843b3844f21163d0242495d90163902318849ac2c2c5233831c8e20dc6a9306d226143d0a21471b191e312395089d9f3074f9916b8c981a90e961444405 0 (by decide +kernel) 121
private theorem h100 : ¬Fits 121 0x1b3ffffffffffffffffffffffffff20 0x3fc0000000000000000000000000000 0x24d9200000000000000000000000000 0x20000000000000000000000000000c8 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h97
  · intro e0 bit; exact h98
  · intro e0 e1 bit; exact h99
private theorem h101 : ¬Fits 121 0x1bbffffffffffffffffffffffffff20 0x3fc0000000000000000000000000000 0x24d9200000000000000000000000000 0x2000000000000000000000000000088 := by
  apply split (p:=115) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h100
private theorem h102 : ¬Fits 121 0x1b37ffffffffffffffffffffffffb00 0x3fffff8000000000000000000000000 0x2448000000000000000000000000048 0x208000000000000000000000000049a := by
  exact walk_sound 109 _ _ _ _ 0x334a594a32ad0b101a9899e3ad0b102a9ceb42e405895264e9e36406ab4e4551a202509868507296861c891e2c43642550a1464471f4044d352c406aa5e68a34365d91b2669d99245cea55084c0c 0 (by decide +kernel) 121
private theorem h103 : ¬Fits 121 0x1b37ffffffffffffffffffffffffb00 0x3ffe000000000000000000000000000 0x2449120000000000000000000000048 0x208000000000000000000000000049a := by
  exact walk_sound 109 _ _ _ _ 0xe7265292408071a766069c4440f32303c48c6e947a1744c820443913422344233ee46883ad879b62644093ee5d2340ac7145468c21482483b4040fb52c3c40c507cb9f3e2483b48410bb323c4254a54db7225070b 0 (by decide +kernel) 121
private theorem h104 : ¬Fits 121 0x1b37fffffffffffffffffffffffff00 0x3ffe000000000000000000000000000 0x2448000000000000000000000000048 0x208000000000000000000000000049a := by
  apply split (p:=10) (by decide)
  · intro bit; exact h102
  · intro e0 bit; exact h103
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h105 : ¬Fits 121 0x1b3ffffffffffffffffffffffffff00 0x3ffe000000000000000000000000000 0x2448000000000000000000000000048 0x208000000000000000000000000008a := by
  apply split (p:=111) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h104
private theorem h106 : ¬Fits 121 0x1a3fffffffffffffffffffffffffe00 0x3fffc00000000000000000000000000 0x256a40000000000000000000000004a 0x20800000000000000000000000000aa := by
  exact walk_sound 109 _ _ _ _ 0xe959a3a397193c74e17163dda23278e9138a4c121a29da6308100e44e490d168908d36cca8e3af083c143c609 0 (by decide +kernel) 121
private theorem h107 : ¬Fits 121 0x1a3fffffffffffffffffffffffffe00 0x3fc0000000000000000000000000000 0x256f6a400000000000000000000004a 0x20800000000000000000000000000aa := by
  exact walk_sound 109 _ _ _ _ 0xe4c16484d6163884e8c12948a3343058e3e9072170506196e5dd0c1e35a1d2a7d28c1291b95225dc966eecb9536ecf17429848c3a68c20784c48b20e189a2e41021405c8a82668a993849228168d517223848a 0 (by decide +kernel) 121
private theorem h108 : ¬Fits 121 0x1a3fffffffffffffffffffffffffe00 0x3fc0000000000000000000000000000 0x256a40000000000000000000000004a 0x20a08000000000000000000000000aa := by
  exact walk_sound 109 _ _ _ _ 0x395064c0b6e70ba844245363254e282248e8c7070b22462c52572547b71ae8f12387cb10448849a786060a488049a6c648216c5dc8a183511668548226649ab7143078e 0 (by decide +kernel) 121
private theorem h109 : ¬Fits 121 0x1a3ffffffffffffffffffffffffff00 0x3fc0000000000000000000000000000 0x256a40000000000000000000000004a 0x20800000000000000000000000000aa := by
  apply split (p:=8) (by decide)
  · intro bit; exact h106
  · intro e0 bit; exact h107
  · intro e0 e1 bit; exact h108
private theorem h110 : ¬Fits 121 0x1b3ffffffffffffffffffffffffff00 0x3fc0000000000000000000000000000 0x256a40000000000000000000000004a 0x208000000000000000000000000008a := by
  apply split (p:=116) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h109
private theorem h111 : ¬Fits 121 0x1a3fffffffffffffffffffffffffe00 0x3fffc00000000000000000000000000 0x244800000000000000000000000006c 0x218400000000000000000000000008e := by
  exact walk_sound 109 _ _ _ _ 0xc5a097090aa22a98c121e99196685c8196855e0c1e245b84854f9a2671b121834e20188db931a99b131e24ea12e78d9a786458a 0 (by decide +kernel) 121
private theorem h112 : ¬Fits 121 0x1a3fffffffffffffffffffffffffe00 0x3fc0000000000000000000000000000 0x246c48000000000000000000000006c 0x218400000000000000000000000008e := by
  exact walk_sound 109 _ _ _ _ 0xd90a318450202a41c243485d942435ab9484d02020310a51685b1226352a21e91d151a91b27442c48a 0 (by decide +kernel) 121
private theorem h113 : ¬Fits 121 0x1a3fffffffffffffffffffffffffe00 0x3fc0000000000000000000000000000 0x244800000000000000000000000006c 0x21a584000000000000000000000008e := by
  exact walk_sound 109 _ _ _ _ 0xd9128469ca984651a1832a520c3e70d0b24d90944a7c5934478822325460f6a7873a3e487a24830e362a4088a6e78924442c8a92a5c9a31e7101228d8b101629ba116991943e787b824406354068fb92c41221463ceb42640609 0 (by decide +kernel) 121
private theorem h114 : ¬Fits 121 0x1a3ffffffffffffffffffffffffff00 0x3fc0000000000000000000000000000 0x244800000000000000000000000006c 0x218400000000000000000000000008e := by
  apply split (p:=8) (by decide)
  · intro bit; exact h111
  · intro e0 bit; exact h112
  · intro e0 e1 bit; exact h113
private theorem h115 : ¬Fits 121 0x1b3ffffffffffffffffffffffffff00 0x3fc0000000000000000000000000000 0x2448000000000000000000000000048 0x218400000000000000000000000008e := by
  apply split (p:=116) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h114
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h116 : ¬Fits 121 0x1b3ffffffffffffffffffffffffff20 0x3fc0000000000000000000000000000 0x2448000000000000000000000000048 0x208000000000000000000000000008a := by
  apply split (p:=5) (by decide)
  · intro bit; exact h105
  · intro e0 bit; exact h110
  · intro e0 e1 bit; exact h115
private theorem h117 : ¬Fits 121 0x1bbffffffffffffffffffffffffff20 0x3fc0000000000000000000000000000 0x2448000000000000000000000000000 0x208000000000000000000000000008a := by
  apply split (p:=115) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h116
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h118 : ¬Fits 121 0x1bbffffffffffffffffffffffffff60 0x3fc0000000000000000000000000000 0x2448000000000000000000000000000 0x2000000000000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h96
  · intro e0 bit; exact h101
  · intro e0 e1 bit; exact h117
private theorem h119 : ¬Fits 121 0x1bfffffffffffffffffffffffffff60 0x3fc0000000000000000000000000000 0x2448000000000000000000000000000 0x2000000000000000000000000000008 := by
  apply split (p:=114) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h118
private theorem h120 : ¬Fits 121 0x1bbffffffffffffffffffffffffff00 0x3ffff80000000000000000000000000 0x2400000000000000000000000000090 0x2040000000000000000000000000008 := by
  exact walk_sound 112 _ _ _ _ 0x13b8328c7125864b1f34408895248c944e3533a2e406293668e2a2824f212e30cb73480c3046487883441aab305c69c4c508b03e610372454532408c526483c62042f0a0d7470d1b4e253241a69a97123131436c11101c6ca324c5d0b7344db20145520e3ca15b0323c9254064d1d5284b0b 0 (by decide +kernel) 121
private theorem h121 : ¬Fits 121 0x1bbffffffffffffffffffffffffff00 0x3fff000000000000000000000000000 0x2520000000000000000000000000094 0x2040000000000000000000000000008 := by
  exact walk_sound 112 _ _ _ _ 0x214c391ae763c51944e911c4e68ca23c2488c5870c2246287a442986277844709168ca19448cd1c4c4cd2a324852048290bc223103428d9e0b20246b94e491a2442d1996e585891ce0e193a7890b463911b24253a01281a0f222863b2698a9d4a51292525c78a16d8f174ceca0c4af0a8e128501e327c9a22c992a44468688 0 (by decide +kernel) 121
private theorem h122 : ¬Fits 121 0x1bbffffffffffffffffffffffffff00 0x3fff000000000000000000000000000 0x2400000000000000000000000000090 0x2142000000000000000000000000008 := by
  exact walk_sound 112 _ _ _ _ 0x159a4288fa8729490a427ca216a4879d6e94b2122a4c921634eba4861091526898a409c7a3585490d1879a262a8d2941a9530b54e4a8e20f111774689a24c40f202221326685090a44e0f2c4058609 0 (by decide +kernel) 121
private theorem h123 : ¬Fits 121 0x1bbffffffffffffffffffffffffff20 0x3fff000000000000000000000000000 0x2400000000000000000000000000090 0x2040000000000000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h120
  · intro e0 bit; exact h121
  · intro e0 e1 bit; exact h122
private theorem h124 : ¬Fits 121 0x1b2fffffffffffffffffffffffffd00 0x3fffff0000000000000000000000000 0x2490000000000000000000000000092 0x204000000000000000000000000024c := by
  exact walk_sound 109 _ _ _ _ 0xe539242905a12aacb8b14391201c7d10e1084ba634385a53a391b8264050d526ca142e68ab240752994e5880d14c8f9d1c9cb3c263450d4e71e0d1481a951c2c4214071a963280f2f285d4a46a88c0c 0 (by decide +kernel) 121
private theorem h125 : ¬Fits 121 0x1b2fffffffffffffffffffffffffd00 0x3ffe000000000000000000000000000 0x2492480000000000000000000000092 0x204000000000000000000000000024c := by
  exact walk_sound 109 _ _ _ _ 0xf387c724483869d4638e32304050d484118840e0716626840a6cdde3540388a91a5161e2e886a3144108a3e8869e6af088e102d31a3070d152e74e9a44f098d1474e1628a8cad2c345213a39abc242c40c 0 (by decide +kernel) 121
private theorem h126 : ¬Fits 121 0x1b2ffffffffffffffffffffffffff00 0x3ffe000000000000000000000000000 0x2490000000000000000000000000092 0x204000000000000000000000000024c := by
  apply split (p:=9) (by decide)
  · intro bit; exact h124
  · intro e0 bit; exact h125
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h127 : ¬Fits 121 0x1b3ffffffffffffffffffffffffff00 0x3ffe000000000000000000000000000 0x2490000000000000000000000000092 0x2040000000000000000000000000048 := by
  apply split (p:=112) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h126
private theorem h128 : ¬Fits 121 0x1a3fffffffffffffffffffffffffe00 0x3fffc00000000000000000000000000 0x25b4800000000000000000000000096 0x2040000000000000000000000000068 := by
  exact walk_sound 109 _ _ _ _ 0x89a16e5514363161c3a7cf8d143918c3c4551a2e58b9a3aa8b90143d49a3070c1a2e95124187de151a292a314614192490fa5462c709 0 (by decide +kernel) 121
private theorem h129 : ¬Fits 121 0x1a3fffffffffffffffffffffffffe00 0x3fc0000000000000000000000000000 0x25b5b48000000000000000000000096 0x2040000000000000000000000000068 := by
  exact walk_sound 109 _ _ _ _ 0x7880aa046447b7444d23922486204a491944a6078a3c68b103cd878b1c35496369518c1e411b72248cb63ee0f1f266949c267500b28c4c942cb8c151435db032546b23054ea31e3071f3e611192c914961e30809 0 (by decide +kernel) 121
private theorem h130 : ¬Fits 121 0x1a3fffffffffffffffffffffffffe00 0x3fc0000000000000000000000000000 0x25b4800000000000000000000000096 0x2060400000000000000000000000068 := by
  exact walk_sound 109 _ _ _ _ 0x74d8e163c313982e5920e4274b0d6c94a9a4860db3283461e4a58e3c2a345b744453234c8c68e467c924744868b428891e605468a707caa13c388234041138763860d586cd1d38405a52ca0c8b18889253430c2732d860e1a28c26664853c3c9481e60585226059e0a1838589 0 (by decide +kernel) 121
private theorem h131 : ¬Fits 121 0x1a3ffffffffffffffffffffffffff00 0x3fc0000000000000000000000000000 0x25b4800000000000000000000000096 0x2040000000000000000000000000068 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h128
  · intro e0 bit; exact h129
  · intro e0 e1 bit; exact h130
private theorem h132 : ¬Fits 121 0x1b3ffffffffffffffffffffffffff00 0x3fc0000000000000000000000000000 0x25b4800000000000000000000000096 0x2040000000000000000000000000048 := by
  apply split (p:=116) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h131
private theorem h133 : ¬Fits 121 0x1a3fffffffffffffffffffffffffd00 0x3fdfe00000000000000000000000000 0x24900000000000000000000000000b6 0x214200000000000000000000000004a := by
  exact walk_sound 109 _ _ _ _ 0x3572ec90b3a8480d50e90923c7480b14b5d202078d901491e121a3da963468f941c8140e28d4c8f14d099a46451382849329708080c 0 (by decide +kernel) 121
private theorem h134 : ¬Fits 121 0x1a3fffffffffffffffffffffffffd00 0x3fc0000000000000000000000000000 0x24924800000000000000000000000b6 0x214200000000000000000000000004a := by
  exact walk_sound 109 _ _ _ _ 0x3640391231445d1f287989822354193094826486da131c352221c91b161e284333c4119d1c4cf1f2479b931c34fa32091b951e7dc933cd92a4103050b 0 (by decide +kernel) 121
private theorem h135 : ¬Fits 121 0x1a3fffffffffffffffffffffffffd00 0x3fc0000000000000000000000000000 0x24900000000000000000000000000b6 0x2152a1000000000000000000000004a := by
  exact walk_sound 109 _ _ _ _ 0x76e1b9b288473940309a41a55b202c84f8d1c891903c6498d16d91963c88b8b7488ba2784858a1edce903e9080f4c50ca5188c81c243c6b93c5d01f1a50f9c2495b941e30508 0 (by decide +kernel) 121
private theorem h136 : ¬Fits 121 0x1a3ffffffffffffffffffffffffff00 0x3fc0000000000000000000000000000 0x24900000000000000000000000000b6 0x214200000000000000000000000004a := by
  apply split (p:=9) (by decide)
  · intro bit; exact h133
  · intro e0 bit; exact h134
  · intro e0 e1 bit; exact h135
private theorem h137 : ¬Fits 121 0x1b3ffffffffffffffffffffffffff00 0x3fc0000000000000000000000000000 0x2490000000000000000000000000092 0x214200000000000000000000000004a := by
  apply split (p:=116) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h136
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h138 : ¬Fits 121 0x1b3ffffffffffffffffffffffffff20 0x3fc0000000000000000000000000000 0x2490000000000000000000000000092 0x2040000000000000000000000000048 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h127
  · intro e0 bit; exact h132
  · intro e0 e1 bit; exact h137
private theorem h139 : ¬Fits 121 0x1bbffffffffffffffffffffffffff20 0x3fc0000000000000000000000000000 0x2490000000000000000000000000092 0x2040000000000000000000000000008 := by
  apply split (p:=115) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h138
private theorem h140 : ¬Fits 121 0x1b3fffffffffffffffffffffffffb20 0x3fcff00000000000000000000000000 0x24000000000000000000000000000d8 0x20c1000000000000000000000000008 := by
  exact walk_sound 111 _ _ _ _ 0x1ce1e1b243d7132a906294254a27222171d34918912e4149b3c95c8e2894f123e8c81a7248785448881c6838a0b4c79d8f727088d 0 (by decide +kernel) 121
private theorem h141 : ¬Fits 121 0x1b3fffffffffffffffffffffffffb20 0x3fc0000000000000000000000000000 0x24090000000000000000000000000d8 0x20c1000000000000000000000000008 := by
  exact walk_sound 111 _ _ _ _ 0x376c98ab842502897084a8d6c68c22208d1a0243862f3a5d1a23e30a234059035184c80b6a90a2144548b6324120c46e4b0f1cb4b9446454392a3929a706479d6e55b891a30588 0 (by decide +kernel) 121
private theorem h142 : ¬Fits 121 0x1b3fffffffffffffffffffffffffb20 0x3fc0000000000000000000000000000 0x24000000000000000000000000000d8 0x20c9304000000000000000000000008 := by
  exact walk_sound 111 _ _ _ _ 0x31c3b245cda43ad8e9d2e38923308c71154a0a254838b907088a1818e0f911ed8d944894a1116d8b173484a204250dbb1e2c88e7278a18305d3251644f253094fb4284470d 0 (by decide +kernel) 121
private theorem h143 : ¬Fits 121 0x1b3ffffffffffffffffffffffffff20 0x3fc0000000000000000000000000000 0x24000000000000000000000000000d8 0x20c1000000000000000000000000008 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h140
  · intro e0 bit; exact h141
  · intro e0 e1 bit; exact h142
private theorem h144 : ¬Fits 121 0x1bbffffffffffffffffffffffffff20 0x3fc0000000000000000000000000000 0x2400000000000000000000000000090 0x20c1000000000000000000000000008 := by
  apply split (p:=115) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h143
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h145 : ¬Fits 121 0x1bbffffffffffffffffffffffffff60 0x3fc0000000000000000000000000000 0x2400000000000000000000000000090 0x2040000000000000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h123
  · intro e0 bit; exact h139
  · intro e0 e1 bit; exact h144
private theorem h146 : ¬Fits 121 0x1bfffffffffffffffffffffffffff60 0x3fc0000000000000000000000000000 0x2400000000000000000000000000000 0x2040000000000000000000000000008 := by
  apply split (p:=114) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h145
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h147 : ¬Fits 121 0x1bfffffffffffffffffffffffffffe0 0x3fc0000000000000000000000000000 0x2400000000000000000000000000000 0x2000000000000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h95
  · intro e0 bit; exact h119
  · intro e0 e1 bit; exact h146
private theorem h148 : ¬Fits 121 0x1bbffffffffffffffffffffffffff00 0x3dffef0000000000000000000000000 0x2640000000000000000000000000000 0x2000000000000000000000000000088 := by
  exact walk_sound 112 _ _ _ _ 0xe0f1246805103a987a3704868e6288c223e3451748e8911108469e462d0a21c28e241ae88113858b9e4255c3a342049b6c6c9a3463ca1f443d11f723c99042946914c512b22854fa05a7ce102ec0f285a84c0c 0 (by decide +kernel) 121
private theorem h149 : ¬Fits 121 0x1bbffffffffffffffffffffffffff00 0x3dfbc00000000000000000000000000 0x26d9000000000000000000000000000 0x2000000000000000000000000000088 := by
  exact walk_sound 112 _ _ _ _ 0x20768c61c1ad4f181cc0c1736f0a121eb0c194274894427c925605898d1479d2b3098a26345889f364d02f2e4479268711b14028689 0 (by decide +kernel) 121
private theorem h150 : ¬Fits 121 0x1b3fffffffffffffffffffffffffd00 0x3dfffde000000000000000000000000 0x264000000000000000000000000004c 0x208000000000000000000000000008a := by
  exact walk_sound 110 _ _ _ _ 0x3736610271844f9f2095e101628f27208c8a632347224628eb724445885a78c23488c51146804254c292bb2c406a17480fbc30dcf0f 0 (by decide +kernel) 121
private theorem h151 : ¬Fits 121 0x1b3fffffffffffffffffffffffffd00 0x3dfbc00000000000000000000000000 0x265320000000000000000000000004c 0x208000000000000000000000000008a := by
  exact walk_sound 110 _ _ _ _ 0x23669081d1ca48994c387a6266d1251441224109dd8e142c62b3270c3432411212c85b94162132534d088e269ce37184050d 0 (by decide +kernel) 121
private theorem h152 : ¬Fits 121 0x1b3fffffffffffffffffffffffffd00 0x3dfbc00000000000000000000000000 0x264000000000000000000000000004c 0x209040000000000000000000000008a := by
  exact walk_sound 110 _ _ _ _ 0x6e908191ced2971e8879b4441296586868b18e4d99449c60b4a806206e5069014e5096447c69042747234e3851f725868c5444e25147db941c7c8a33639abc1e30588 0 (by decide +kernel) 121
private theorem h153 : ¬Fits 121 0x1b3ffffffffffffffffffffffffff00 0x3dfbc00000000000000000000000000 0x264000000000000000000000000004c 0x208000000000000000000000000008a := by
  apply split (p:=9) (by decide)
  · intro bit; exact h150
  · intro e0 bit; exact h151
  · intro e0 e1 bit; exact h152
private theorem h154 : ¬Fits 121 0x1bbffffffffffffffffffffffffff00 0x3dfbc00000000000000000000000000 0x2640000000000000000000000000000 0x208000000000000000000000000008a := by
  apply split (p:=115) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h153
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h155 : ¬Fits 121 0x1bbffffffffffffffffffffffffff40 0x3dfbc00000000000000000000000000 0x2640000000000000000000000000000 0x2000000000000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h148
  · intro e0 bit; exact h149
  · intro e0 e1 bit; exact h154
private theorem h156 : ¬Fits 121 0x1bbffffffffffffffffffffffffff40 0x3c78000000000000000000000000000 0x2772000000000000000000000000000 0x2000000000000000000000000000088 := by
  exact walk_sound 113 _ _ _ _ 0x1a10367110d2a9430a3a946234430518666c5061694e333228db714e060d1c8dab82a8063776e0e9a2ec5019484121d284879f74888a1464481c34750b722549085aec91b4c589b5445d21f403c68b30e9393489db9328216143061d162494837283d3a22c885a3643c89e6e6cfb332959222820609 0 (by decide +kernel) 121
private theorem h157 : ¬Fits 121 0x1bbfffffffffffffffffffffffffb40 0x3c7f1e0000000000000000000000000 0x2640000000000000000000000000000 0x210000000000000000000000000008c := by
  exact walk_sound 112 _ _ _ _ 0x7080a302e70fa1202472540848134c71b1016211232275b951e246372e690a4123ce9a2261b961c31125187db981e90f0c1cf07891619da328890222a39194348ca9e3c48d2b2e4c5866668a9d3664631305892f2c4c31f3e5d037283c5885860d2150203245684808129983a2a3179a328920c128de151c9d1256e8498d 0 (by decide +kernel) 121
private theorem h158 : ¬Fits 121 0x1bbfffffffffffffffffffffffffb40 0x3c78000000000000000000000000000 0x2649900000000000000000000000000 0x210000000000000000000000000008c := by
  exact walk_sound 112 _ _ _ _ 0x1b2222cca154e887906868c24207ce9344d490c1a219b9484ce1e2081c1110311a3108da1222345b73c6101f202d1262a8ce101a20d1c2a8db10223092734d0c1370dda3c5044ca5205569b309d10c2480f954679595222058e6a8c9ac2c693281035da028792940c94e39282c73740652b728413945c5879c6049e0d2220609 0 (by decide +kernel) 121
private theorem h159 : ¬Fits 121 0x1bb7ffffffffffffffffffffffffb00 0x3cf9e00000000000000000000000000 0x26400000000000000000000000004c8 0x210840000000000000000000000008c := by
  exact walk_sound 110 _ _ _ _ 0xe121f1ee911420f1ca12898a2d2a4060b7284a244a9128b188900c38dca101c25c1c308d00922a92997258624704c48d3a70a1e46384a06c506a07841bbc1e30588 0 (by decide +kernel) 121
private theorem h160 : ¬Fits 121 0x1bb7ffffffffffffffffffffffffb00 0x3c78000000000000000000000000000 0x26400000000000000000000000004c8 0x218c61000000000000000000000008e := by
  exact walk_sound 110 _ _ _ _ 0x6e994a07288ab7384501f18384b8464d4a4508c48c1eedc192645998268c90d6648d27229483334506095060a9f483081a2c7513a223078b68ccd141cccd92367088e18ccb171c58e8f4455a1722306b33c5d3a31e90aaa34446233e30fb3284c7096c7c89f4e389333e5d03c26385993660f9f28250232289b921c34608 0 (by decide +kernel) 121
private theorem h161 : ¬Fits 121 0x1bb7ffffffffffffffffffffffffb40 0x3c78000000000000000000000000000 0x26400000000000000000000000004c8 0x210840000000000000000000000008c := by
  apply split (p:=6) (by decide)
  · intro bit; exact h159
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h160
private theorem h162 : ¬Fits 121 0x1bbfffffffffffffffffffffffffb40 0x3c78000000000000000000000000000 0x2640000000000000000000000000000 0x210840000000000000000000000008c := by
  apply split (p:=111) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h161
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h163 : ¬Fits 121 0x1bbffffffffffffffffffffffffff40 0x3c78000000000000000000000000000 0x2640000000000000000000000000000 0x210000000000000000000000000008c := by
  apply split (p:=10) (by decide)
  · intro bit; exact h157
  · intro e0 bit; exact h158
  · intro e0 e1 bit; exact h162
private theorem h164 : ¬Fits 121 0x1bbffffffffffffffffffffffffff60 0x3c78000000000000000000000000000 0x2640000000000000000000000000000 0x2000000000000000000000000000088 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h155
  · intro e0 bit; exact h156
  · intro e0 e1 bit; exact h163
private theorem h165 : ¬Fits 121 0x1bfffffffffffffffffffffffffff60 0x3c78000000000000000000000000000 0x2640000000000000000000000000000 0x2000000000000000000000000000008 := by
  apply split (p:=114) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h164
private theorem h166 : ¬Fits 121 0x1bffffffffffffffffffffffffff760 0x3c07800000000000000000000000000 0x264c800000000000000000000000000 0x2000000000000000000000000000008 := by
  exact walk_sound 114 _ _ _ _ 0x391835d2e1835d394e406354445d202a186891051d0c42e8c252ea4cbb3a98d8d40dd1155cc4c9814658167034fa32075c13724452070610342464c3248245080a9cc9c6a70d0f42753162640f06741583c64e048614a0ba736450056a41435343460e 0 (by decide +kernel) 121
private theorem h167 : ¬Fits 121 0x1bffffffffffffffffffffffffff760 0x3c00000000000000000000000000000 0x264cc99000000000000000000000000 0x2000000000000000000000000000008 := by
  exact walk_sound 114 _ _ _ _ 0x6172720b5094488d2b44a508a1489c7262851d93249c42c1c89b945035b373a71e393eddd326464c166ee4f9412c1717309470d5eb919c6464b15 0 (by decide +kernel) 121
private theorem h168 : ¬Fits 121 0x1bffffffffffffffffffffffffff760 0x3c00000000000000000000000000000 0x264c800000000000000000000000000 0x2004000000000000000000000000008 := by
  exact walk_sound 114 _ _ _ _ 0xe2a70cd1921ac4b9a42907901c99c2522ed19c5c6c81210dd08e46412914870a12527d2944699c1324204aa3c5cb212a70d174ed07101e94c9b4a492b9224c4173e3962320991ba20493b92e850163c2048a 0 (by decide +kernel) 121
private theorem h169 : ¬Fits 121 0x1bfffffffffffffffffffffffffff60 0x3c00000000000000000000000000000 0x264c800000000000000000000000000 0x2000000000000000000000000000008 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h166
  · intro e0 bit; exact h167
  · intro e0 e1 bit; exact h168
private theorem h170 : ¬Fits 121 0x1bbffffffffffffffffffffffffff00 0x3c000000000000000000000000000f0 0x27ffc80000000000000000000000000 0x2040000000000000000000000000008 := by
  exact walk_sound 112 _ _ _ _ 0x22ed4a220b4f1b447c48a1cb8f1a3ee8a8e3c9c81e585c7091a71a1f308108e447c709188500e44e88901e20a9a30bdd1a2699d1b48847b94e452174e647122ca961c46a50134e4062d3c4d324286901128a8e1010356982a909a7483d49a2421398286161c1081e121e3470b 0 (by decide +kernel) 121
private theorem h171 : ¬Fits 121 0x1bbfffffffffffffffffffffffffd00 0x3c1e0000000000000000000000000f0 0x2772000000000000000000000000000 0x20c1000000000000000000000000008 := by
  exact walk_sound 111 _ _ _ _ 0x645cb12465191f2e6da162029120247da941a7d18e34c4b0f109cd313240f34349069c705852066485b33a611a0442c50f3ef0b206a485106678ca64a3d2b82838c263ac8b8f48819a21a2840c 0 (by decide +kernel) 121
private theorem h172 : ¬Fits 121 0x1bbfffffffffffffffffffffffffd00 0x3c000000000000000000000000000f0 0x2773b90000000000000000000000000 0x20c1000000000000000000000000008 := by
  exact walk_sound 111 _ _ _ _ 0x3a3c4d1a01c5149732908124a793961c3c5323a58eb728393a24e5c88a48f1d923aacaba143460b 0 (by decide +kernel) 121
private theorem h173 : ¬Fits 121 0x1bbfffffffffffffffffffffffffd00 0x3c000000000000000000000000000f0 0x2772000000000000000000000000000 0x20d1608000000000000000000000008 := by
  exact walk_sound 111 _ _ _ _ 0x3778e9da228297172c7508d222d2972c8c99b385d0b9282c6ba6864a0e4e40ba8404c7b3346518f4875a93244050c7688a1a3c4ce99263092d346503b1c44ebb2681d141c30588 0 (by decide +kernel) 121
private theorem h174 : ¬Fits 121 0x1bbffffffffffffffffffffffffff00 0x3c000000000000000000000000000f0 0x2772000000000000000000000000000 0x20c1000000000000000000000000008 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h171
  · intro e0 bit; exact h172
  · intro e0 e1 bit; exact h173
private theorem h175 : ¬Fits 121 0x1bbffffffffffffffffffffffffff40 0x3c000000000000000000000000000f0 0x2772000000000000000000000000000 0x2040000000000000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h170
  · intro e0 e1 bit; exact h174
private theorem h176 : ¬Fits 121 0x1bbffffffffffffffffffffffffff00 0x3c000000000000000000000000000f0 0x26d9000000000000000000000000000 0x2142000000000000000000000000008 := by
  exact walk_sound 112 _ _ _ _ 0x1d375e88a8d5a90a214a24808748492244387a3383c52072789a048406a0405112c2c407a462545a934611943464e221a84d90122d3214a353a11c24aa41ae898b1078f113a7c98e40e0a0d426c79952587257448f2216245342c65225207900e3ccca8f169d2bc2494f33442868c 0 (by decide +kernel) 121
private theorem h177 : ¬Fits 121 0x1bbffffffffffffffffffffffffff00 0x3c000000000000000000000000000f0 0x2640000000000000000000000000000 0x21c7080000000000000000000000008 := by
  exact walk_sound 112 _ _ _ _ 0x373e359395a54d2422e908e2c9c8144ee52164270b146e8d20824dcd14445453a444d13c1c5048f767882244308ad2e58dae324c8a4329cc13103559a2c8899e3c44ebc26384204828f3a1e488096ea0b9318dd1911adcc9538ec9131cdcf173e7c88f38747a26e5c89012b8d1640906103c8489f6a4c70f5044c211e91c141c908ac30310b022d470f142440b 0 (by decide +kernel) 121
private theorem h178 : ¬Fits 121 0x1bbffffffffffffffffffffffffff40 0x3c000000000000000000000000000f0 0x2640000000000000000000000000000 0x2142000000000000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h176
  · intro e0 e1 bit; exact h177
private theorem h179 : ¬Fits 121 0x1bbffffffffffffffffffffffffff60 0x3c000000000000000000000000000f0 0x2640000000000000000000000000000 0x2040000000000000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h175
  · intro e0 e1 bit; exact h178
private theorem h180 : ¬Fits 121 0x1bfffffffffffffffffffffffffff60 0x3c00000000000000000000000000000 0x2640000000000000000000000000000 0x2040000000000000000000000000008 := by
  apply split (p:=114) (by decide)
  · intro bit; exact h179
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h181 : ¬Fits 121 0x1bfffffffffffffffffffffffffffe0 0x3c00000000000000000000000000000 0x2640000000000000000000000000000 0x2000000000000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h165
  · intro e0 bit; exact h169
  · intro e0 e1 bit; exact h180
private theorem h182 : ¬Fits 121 0x1bffffffffffffffffffffffffffec0 0x3dfde00000000000000000000000000 0x2400000000000000000000000000000 0x2200000000000000000000000000008 := by
  exact walk_sound 114 _ _ _ _ 0x266a6120d1e910251a5d2244a243906484a21325899b3c4cf2e2c4838c5870ba7404c7a66e5492542ac61d60647a22aa502b423838b769071b1eecd142c50e0720d4f974c3d21b22385bb7478c1c4054b9530385a03e34e1c222d1b8263c48c7894b24521ce3c282c89f384501c282d238243c626206d1124c69e13185d9a04ae0f8d1218c19345d3bc24592916c94b984aa1e11287512e426de1f7480a8a 0 (by decide +kernel) 121
private theorem h183 : ¬Fits 121 0x1bdfffffffffffffffffffffffffe00 0x3dffef0000000000000000000000000 0x2424000000000000000000000000000 0x2200000000000000000000000000118 := by
  exact walk_sound 111 _ _ _ _ 0x2d385502120455223c85e142224f211a4da191c5923a243c5394640eba2434f241e817161c2891c2689e1128651245084a8b 0 (by decide +kernel) 121
private theorem h184 : ¬Fits 121 0x1bdfffffffffffffffffffffffffe00 0x3dfbc00000000000000000000000000 0x24b4900000000000000000000000000 0x2200000000000000000000000000118 := by
  exact walk_sound 111 _ _ _ _ 0xed6963239b9e266cd17163d31a3048b9a287121330bcb911825da2287111130c8a0f1880f9524acc361c4468a 0 (by decide +kernel) 121
private theorem h185 : ¬Fits 121 0x1bdfffffffffffffffffffffffffe00 0x3dfbc00000000000000000000000000 0x2424000000000000000000000000000 0x228800000000000000000000000011c := by
  exact walk_sound 111 _ _ _ _ 0x1a34227473320650921e25a123488a244c3d39a2431a233075d9218912b9223448b7084aa22098d921ae0f123edca8d2691c921824fa03068d17786458a 0 (by decide +kernel) 121
private theorem h186 : ¬Fits 121 0x1bdfffffffffffffffffffffffffe40 0x3dfbc00000000000000000000000000 0x2424000000000000000000000000000 0x2200000000000000000000000000118 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h183
  · intro e0 bit; exact h184
  · intro e0 e1 bit; exact h185
private theorem h187 : ¬Fits 121 0x1b9fffffffffffffffffffffffffa40 0x3def780000000000000000000000000 0x246c480000000000000000000000000 0x2200000000000000000000000000198 := by
  exact walk_sound 110 _ _ _ _ 0x1d993c5492416811212e3918f368d2173c7899c4c60a0c1291ca126811202835020228d0b41e48706 0 (by decide +kernel) 121
private theorem h188 : ¬Fits 121 0x1b9fffffffffffffffffffffffffa40 0x3de0000000000000000000000000000 0x246d5b1200000000000000000000000 0x2200000000000000000000000000198 := by
  exact walk_sound 110 _ _ _ _ 0x1c25268d10e20811134adc90e0c952104a44f0e0c81e143ed48061e2d120168da951c61cb878acb1822948147680a9e3c585b14068d1c2c30da41c51698201848d 0 (by decide +kernel) 121
private theorem h189 : ¬Fits 121 0x1b9fffffffffffffffffffffffffa40 0x3de0000000000000000000000000000 0x246c480000000000000000000000000 0x2208800000000000000000000000198 := by
  exact walk_sound 110 _ _ _ _ 0x1b1b228118d20d4d9450906a5764860e7078b9f3a488a7463d20c46d8b1016c49066e90aa52698c121c84f9244e098f16f0f123c7490b44e479046cdd1136d4c3716306982c68e342e34309 0 (by decide +kernel) 121
private theorem h190 : ¬Fits 121 0x1b9fffffffffffffffffffffffffe40 0x3de0000000000000000000000000000 0x246c480000000000000000000000000 0x2200000000000000000000000000198 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h187
  · intro e0 bit; exact h188
  · intro e0 e1 bit; exact h189
private theorem h191 : ¬Fits 121 0x1bdfffffffffffffffffffffffffe40 0x3de0000000000000000000000000000 0x246c480000000000000000000000000 0x2200000000000000000000000000118 := by
  apply split (p:=114) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h190
private theorem h192 : ¬Fits 121 0x1bdfffffffffffffffffffffffffe40 0x3de0000000000000000000000000000 0x2424000000000000000000000000000 0x224400000000000000000000000011a := by
  exact walk_sound 112 _ _ _ _ 0x6ee4b15387c79a788caa7468c78d16dd193447c6921a712104a64b121825c1d289508c22e11943ae0a911c7d19146dca0e426db151c6da976e2468c1629ba01ee12941a7d18f3cdc69420d8e93444110e427090d3e849216c4c80918e4f1446747914a7c61d6a4c90e3c807236e446a576506256a9921e1624506 0 (by decide +kernel) 121
private theorem h193 : ¬Fits 121 0x1bdfffffffffffffffffffffffffec0 0x3de0000000000000000000000000000 0x2424000000000000000000000000000 0x2200000000000000000000000000118 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h186
  · intro e0 bit; exact h191
  · intro e0 e1 bit; exact h192
private theorem h194 : ¬Fits 121 0x1bffffffffffffffffffffffffffec0 0x3de0000000000000000000000000000 0x2424000000000000000000000000000 0x2200000000000000000000000000008 := by
  apply split (p:=113) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h193
private theorem h195 : ¬Fits 121 0x1bdfffffffffffffffffffffffffe40 0x3dfbc00000000000000000000000000 0x2400000000000000000000000000120 0x2222000000000000000000000000008 := by
  exact walk_sound 112 _ _ _ _ 0x1d2524706a624652911e8c51d4649320725080e5a60a9c4c408ae3e70f1b284059f42410201e2d2a7744870a0c69d1f3084f0f3c7490e148130e54e8a911a7d19840803234a1852858e090b5440e2c425c609 0 (by decide +kernel) 121
private theorem h196 : ¬Fits 121 0x1b9fffffffffffffffffffffffffe00 0x3df7800000000000000000000000000 0x2448000000000000000000000000122 0x2222000000000000000000000000088 := by
  exact walk_sound 110 _ _ _ _ 0xd1a182e35ba32a2da1f2c91d942039c2526848b42c487274659a142091b121c2c53b3644fa21a2d1b82a3901e1e75e0f1681c1420953344028609 0 (by decide +kernel) 121
private theorem h197 : ¬Fits 121 0x1b9fffffffffffffffffffffffffe00 0x3de0000000000000000000000000000 0x24d9200000000000000000000000126 0x2222000000000000000000000000088 := by
  exact walk_sound 110 _ _ _ _ 0x70a08171ecd117163cea42680f1314393962e888a622d4c10169521e202ceb8263850c6ae519142910901c8109046d4a0f167521248d8b1146e099d6a9920c1629c253288c342a485a42cd0a8b38d0b371440689 0 (by decide +kernel) 121
private theorem h198 : ¬Fits 121 0x1b9fffffffffffffffffffffffffe00 0x3de0000000000000000000000000000 0x2448000000000000000000000000122 0x22aa88000000000000000000000008a := by
  exact walk_sound 110 _ _ _ _ 0x6a95522729492040306b42c6520b468d28b1a4592326753101e8900c3ed8a101c29b20248110c20650943ee480f1ce5113427c80c448083b223c589 0 (by decide +kernel) 121
private theorem h199 : ¬Fits 121 0x1b9fffffffffffffffffffffffffe40 0x3de0000000000000000000000000000 0x2448000000000000000000000000122 0x2222000000000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h196
  · intro e0 bit; exact h197
  · intro e0 e1 bit; exact h198
private theorem h200 : ¬Fits 121 0x1bdfffffffffffffffffffffffffe40 0x3de0000000000000000000000000000 0x2448000000000000000000000000122 0x2222000000000000000000000000008 := by
  apply split (p:=114) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h199
private theorem h201 : ¬Fits 121 0x1bdfffffffffffffffffffffffffe40 0x3de0000000000000000000000000000 0x2400000000000000000000000000120 0x2266440000000000000000000000008 := by
  exact walk_sound 112 _ _ _ _ 0x1a72710984e809383c94998405cd1e2c79c0e0c2c7a73860f182e3900f4670a8d20d9496322db1e2639294308471f424c58d6a8c923384872048451b72c4858a6e749a144407204a412954a5c80d16dcf914a2d1b2744871f3c40eb7224848a0ce51943e78c9016790144a61e121c28d21248d1911a9d33c264048c 0 (by decide +kernel) 121
private theorem h202 : ¬Fits 121 0x1bdfffffffffffffffffffffffffec0 0x3de0000000000000000000000000000 0x2400000000000000000000000000120 0x2222000000000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h195
  · intro e0 bit; exact h200
  · intro e0 e1 bit; exact h201
private theorem h203 : ¬Fits 121 0x1bffffffffffffffffffffffffffec0 0x3de0000000000000000000000000000 0x2400000000000000000000000000000 0x2222000000000000000000000000008 := by
  apply split (p:=113) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h202
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h204 : ¬Fits 121 0x1bfffffffffffffffffffffffffffc0 0x3de0000000000000000000000000000 0x2400000000000000000000000000000 0x2200000000000000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h182
  · intro e0 bit; exact h194
  · intro e0 e1 bit; exact h203
private theorem h205 : ¬Fits 121 0x1bdfffffffffffffffffffffffffe80 0x3cfcf00000000000000000000000000 0x2520000000000000000000000000000 0x2200000000000000000000000000118 := by
  exact walk_sound 112 _ _ _ _ 0x1b1c207d1142275d242c98ab6284048c728491d3e48f39243461f44511bc24304876e68b1d784889f3e38ca0241cfb728344a744516992489b13781c78c14e9c9f3c288224235217565868a22dd31742d8b113268fa078444a13a39e0f141c6313c511250e311a51e85b101c2942232d479040d890e12691974a8880950895952434bbc40e581e787c88b 0 (by decide +kernel) 121
private theorem h206 : ¬Fits 121 0x1bdfffffffffffffffffffffffffe80 0x3c3c000000000000000000000000000 0x25b4800000000000000000000000000 0x2200000000000000000000000000118 := by
  exact walk_sound 112 _ _ _ _ 0xda45c8113b3451da534344aa2c54ca0283d03c383853c3e44ea22a4930d3285197508969524286077888b1b387479f4c4113c2a4472828590974a784a4585088c487461d60546a3784de091c2838b 0 (by decide +kernel) 121
private theorem h207 : ¬Fits 121 0x1bdfffffffffffffffffffffffffe80 0x3c3c000000000000000000000000000 0x2520000000000000000000000000000 0x228800000000000000000000000011c := by
  exact walk_sound 112 _ _ _ _ 0xd9d1b2094d3c4451a153464d161e25b9c30690132235b9b266d0101c9101444d898c1e29b992c8d20e2078e1842d890c1ea081942391bc2431199545861b5651a0c1c3450b6e708a342349374858c9e246db121234639465d00e3c486264631137223c68b4434e222c78f1042dcb121898b96463941e645848d4e950b720353b920245a536d888e56f09392c3c507 0 (by decide +kernel) 121
private theorem h208 : ¬Fits 121 0x1bdfffffffffffffffffffffffffec0 0x3c3c000000000000000000000000000 0x2520000000000000000000000000000 0x2200000000000000000000000000118 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h205
  · intro e0 bit; exact h206
  · intro e0 e1 bit; exact h207
private theorem h209 : ¬Fits 121 0x1bffffffffffffffffffffffffffec0 0x3c3c000000000000000000000000000 0x2520000000000000000000000000000 0x2200000000000000000000000000008 := by
  apply split (p:=113) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h208
private theorem h210 : ¬Fits 121 0x1bffffffffffffffffffffffffffec0 0x3c00000000000000000000000000000 0x2525200000000000000000000000000 0x2200000000000000000000000000008 := by
  exact walk_sound 114 _ _ _ _ 0x3b3e40f9e129858f226cd9a46844a15e5c58a1c8c89b3e4d09c70548233cbca9654787a8704050b18c18165e6cc972ee0c916ec4c96345cd1620a92392250c37767509320f1d91465148f38911910e2d4943480d9126a491b26b4b950ced31344f0a920e29d2326949a4324492614690944a49c931c19c2024718952698c2a283cc272ef0590181c48d 0 (by decide +kernel) 121
private theorem h211 : ¬Fits 121 0x1bdfffffffffffffffffffffffffe40 0x3c000000000000000000000000001e0 0x256a400000000000000000000000000 0x2222000000000000000000000000008 := by
  exact walk_sound 112 _ _ _ _ 0x1d2c32547a4226d1931ac50993cdcb121c81c22288510c3ae8a0920cd09846e890e3e788237858709141949a327d79a2c9910d3ce88901eccf9742eca1040786a05654809429081f52509217459d0c122830b 0 (by decide +kernel) 121
private theorem h212 : ¬Fits 121 0x1bdfffffffffffffffffffffffffe40 0x3c000000000000000000000000001e0 0x2520000000000000000000000000000 0x2266440000000000000000000000008 := by
  exact walk_sound 112 _ _ _ _ 0x3a4854ea2768c91b66689bb44410a5167181a123ca3a7440f2316452922e9081a445c58c6284a193a685a2765880972e900f12dd11016e11123278a911adcc92469849044f0a111829cae3a5473a4850f1f2a246a772889a44634fb2282480c4e78b9d443089b325ccab2c48734425cf3a2c3911d20e9e121a24506 0 (by decide +kernel) 121
private theorem h213 : ¬Fits 121 0x1bdfffffffffffffffffffffffffec0 0x3c000000000000000000000000001e0 0x2520000000000000000000000000000 0x2222000000000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h211
  · intro e0 e1 bit; exact h212
private theorem h214 : ¬Fits 121 0x1bffffffffffffffffffffffffffec0 0x3c00000000000000000000000000000 0x2520000000000000000000000000000 0x2222000000000000000000000000008 := by
  apply split (p:=113) (by decide)
  · intro bit; exact h213
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h215 : ¬Fits 121 0x1bfffffffffffffffffffffffffffc0 0x3c00000000000000000000000000000 0x2520000000000000000000000000000 0x2200000000000000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h209
  · intro e0 bit; exact h210
  · intro e0 e1 bit; exact h214
private theorem h216 : ¬Fits 121 0x1befffffffffffffffffffffffffd00 0x3cfffcf000000000000000000000000 0x2400000000000000000000000000240 0x2310000000000000000000000000008 := by
  exact walk_sound 111 _ _ _ _ 0x13163294a393e5519f22344244e3543728405b64250ea02831a98247ce901a85e10182901f1869b9524909373028d2a2cd850c1a2103a3278d9f34dce0e 0 (by decide +kernel) 121
private theorem h217 : ¬Fits 121 0x1befffffffffffffffffffffffffd00 0x3cfe780000000000000000000000000 0x2448000000000000000000000000244 0x2310000000000000000000000000008 := by
  exact walk_sound 111 _ _ _ _ 0xe109140806123c8499e6e4c80d6e74a9e4c406a04040d302e385a040410b4203c6087294b251ea4c8d1c6d00f3a7878848d090e16d8d154e8518b1c990914ad890b1a8cd3824390a228d890f786060a 0 (by decide +kernel) 121
private theorem h218 : ¬Fits 121 0x1befffffffffffffffffffffffffd00 0x3cfe780000000000000000000000000 0x2400000000000000000000000000240 0x2356200000000000000000000000008 := by
  exact walk_sound 111 _ _ _ _ 0x3c3e451a5204979d3454c9c1489c951c353ba4651123785472224b0b1126a4cb61840688 0 (by decide +kernel) 121
private theorem h219 : ¬Fits 121 0x1befffffffffffffffffffffffffd80 0x3cfe780000000000000000000000000 0x2400000000000000000000000000240 0x2310000000000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h216
  · intro e0 bit; exact h217
  · intro e0 e1 bit; exact h218
private theorem h220 : ¬Fits 121 0x1befffffffffffffffffffffffff580 0x3cf79e0000000000000000000000000 0x2400000000000000000000000000240 0x2311880000000000000000000000008 := by
  exact walk_sound 111 _ _ _ _ 0x2126dd2a32288cb2225481a4444f3528412a4784870f 0 (by decide +kernel) 121
private theorem h221 : ¬Fits 121 0x1befffffffffffffffffffffffff580 0x3cf0000000000000000000000000000 0x2404800000000000000000000000240 0x2311880000000000000000000000008 := by
  exact walk_sound 111 _ _ _ _ 0x1cb44c5443642506b42c64f172635c232a79b961a206354650f9e263da22228d0911e85dba263040a6878a224c84513788c6a3226ce9034d898f1431a12304d1114a3d21b2034f231a89a911881a911e28407 0 (by decide +kernel) 121
private theorem h222 : ¬Fits 121 0x1befffffffffffffffffffffffff580 0x3cf0000000000000000000000000000 0x2400000000000000000000000000240 0x2315ea3100000000000000000000008 := by
  exact walk_sound 111 _ _ _ _ 0x1a20cdd314a49391367cb9972d0a15441c7ac2268b251c9d1a31c1c63a4650f1e263120f36909a1764470710bd196447c6114088d264a3d39a222050d 0 (by decide +kernel) 121
private theorem h223 : ¬Fits 121 0x1befffffffffffffffffffffffffd80 0x3cf0000000000000000000000000000 0x2400000000000000000000000000240 0x2311880000000000000000000000008 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h220
  · intro e0 bit; exact h221
  · intro e0 e1 bit; exact h222
private theorem h224 : ¬Fits 121 0x1beffffffffffffffffffffffffff80 0x3cf0000000000000000000000000000 0x2400000000000000000000000000240 0x2310000000000000000000000000008 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h219
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h223
private theorem h225 : ¬Fits 121 0x1bfffffffffffffffffffffffffff80 0x3cf0000000000000000000000000000 0x2400000000000000000000000000000 0x2310000000000000000000000000008 := by
  apply split (p:=112) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h224
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h226 : ¬Fits 121 0x1beffffffffffffffffffffffffff00 0x3c000000000000000000000000003c0 0x24d9200000000000000000000000000 0x2310000000000000000000000000008 := by
  exact walk_sound 112 _ _ _ _ 0x20d9899283da1d2658c9818393b94855219505890f149ca1946905133474e232e9cb0e1424b8e3891d0e145d6956c3c80c16b8f171498a1c425ccb22a446183c5d1982230c1c26d888f16e920f4aec99250ecb1e44cd4912c947a324acc911854488 0 (by decide +kernel) 121
private theorem h227 : ¬Fits 121 0x1beffffffffffffffffffffffffff00 0x3c000000000000000000000000003c0 0x2490000000000000000000000000000 0x2356200000000000000000000000008 := by
  exact walk_sound 112 _ _ _ _ 0x749942544e929546dca126a7c7a344286a23e2cfba2428713747081d3e348ba4a410a12a345b13850d3a2a44b9a387d6971c2c509747510c20bcb1344407b64050da12c3101c287d6971c246ad305cf1a2c50d9a2e756171e311a32288e0d1e9459c1aa1c0f1c24508 0 (by decide +kernel) 121
private theorem h228 : ¬Fits 121 0x1beffffffffffffffffffffffffff80 0x3c000000000000000000000000003c0 0x2490000000000000000000000000000 0x2310000000000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h226
  · intro e0 e1 bit; exact h227
private theorem h229 : ¬Fits 121 0x1bfffffffffffffffffffffffffff80 0x3c00000000000000000000000000000 0x2490000000000000000000000000000 0x2310000000000000000000000000008 := by
  apply split (p:=112) (by decide)
  · intro bit; exact h228
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h230 : ¬Fits 121 0x1bffffffffffffffffffffffffffe80 0x3c3c000000000000000000000000000 0x2400000000000000000000000000000 0x239c400000000000000000000000008 := by
  exact walk_sound 113 _ _ _ _ 0x525512540e4d94388898e12b91164c9482322acc121c2dca42a850911aa122548351bc263878a747c8a2443490a3870ba426f0a0e1624f232e58c9736a8b8e1a8c8233648fab2ca1c0a1e2c607 0 (by decide +kernel) 121
private theorem h231 : ¬Fits 121 0x1bffffffffffffffffffffffffffe80 0x3c00000000000000000000000000000 0x2424000000000000000000000000000 0x239c400000000000000000000000008 := by
  exact walk_sound 113 _ _ _ _ 0x7694f1d3e44e293055312727caa42e4868c16e921442808117464a2748449244094b91182c53a709091f4040e3528347aa286901c2641126705078a605cca0462c6a42e90c141c849a5365519820a1b8e1a30389 0 (by decide +kernel) 121
private theorem h232 : ¬Fits 121 0x1bffffffffffffffffffffffffffe80 0x3c00000000000000000000000000000 0x2400000000000000000000000000000 0x23bfdc4000000000000000000000008 := by
  exact walk_sound 113 _ _ _ _ 0x131d44a532340b97962a54b9c34bd7965eb8d9530dd49a3028da22e35a1e205d20d4659695202872b2c6528d3e6899d424038a2e9053b2a3c5bc5250b8e4a40c24243d5163284e9026b0b9a2ab4c930e2931a309092230a0b931e79119447db14201c48c 0 (by decide +kernel) 121
private theorem h233 : ¬Fits 121 0x1bfffffffffffffffffffffffffff80 0x3c00000000000000000000000000000 0x2400000000000000000000000000000 0x239c400000000000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h230
  · intro e0 bit; exact h231
  · intro e0 e1 bit; exact h232
private theorem h234 : ¬Fits 121 0x1bfffffffffffffffffffffffffffc0 0x3c00000000000000000000000000000 0x2400000000000000000000000000000 0x2310000000000000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h225
  · intro e0 bit; exact h229
  · intro e0 e1 bit; exact h233
private theorem h235 : ¬Fits 121 0x1bfffffffffffffffffffffffffffe0 0x3c00000000000000000000000000000 0x2400000000000000000000000000000 0x2200000000000000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h204
  · intro e0 bit; exact h215
  · intro e0 e1 bit; exact h234
private theorem h236 : ¬Fits 121 0x1bffffffffffffffffffffffffffff0 0x3c00000000000000000000000000000 0x2400000000000000000000000000000 0x2000000000000000000000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h147
  · intro e0 bit; exact h181
  · intro e0 e1 bit; exact h235
private theorem h237 : ¬Fits 121 0x1fffffffffffffffffffffffffffff0 0x3c00000000000000000000000000000 0x2400000000000000000000000000000 0x2000000000000000000000000000000 := by
  apply split (p:=118) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h236
private theorem h238 : ¬Fits 121 0x1fffffffffffffffffffffffffffff8 0x3c00000000000000000000000000000 0x2000000000000000000000000000000 0x2000000000000000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h88
  · intro e0 bit; exact h237
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h239 : ¬Fits 121 0x1fffffffffffffffffffffffffffbc0 0x37fffec000000000000000000000000 0x2800000000000000000000000000000 0x2000000000000000000000000000000 := by
  exact walk_sound 115 _ _ _ _ 0x4a805b9665500c6a74c9e40399a144bd2103c8110e3abcd871c5cbab6e8129a386cd2036ec62d3c2492a3e6108d3ed4f8d36c579960690ac302c9a5344569c3e846ac6e351a6422cb104c911093641bb83a69c0d66248a36ee5b212ed8f94 0 (by decide +kernel) 121
private theorem h240 : ¬Fits 121 0x1ff5fffffffffffffffffffffffebc0 0x37fb7fb000000000000000000000000 0x280a000000000000000000000000000 0x2000000000000000000000000001400 := by
  exact walk_sound 112 _ _ _ _ 0x1ca72ef0f9432d4b90128509342d8b8e449c7236a58789108901242ec90840e89094895c211a2d21832913163e8869d745070b6464b23442c6955e59d0b242599338d52893a748084e9da97203591e2265d18169ce3a2a2c6a94ee91120c55ba7289c824385493c44988a64495c112625ba01ce128642e881244887a57051a3972348895c74ba1527ca953ac4fad5a84987 0 (by decide +kernel) 121
private theorem h241 : ¬Fits 121 0x1ff5fffffffffffffffffffffffebc0 0x37fb000000000000000000000000000 0x280a80a000000000000000000000000 0x2000000000000000000000000001400 := by
  exact walk_sound 112 _ _ _ _ 0x333c4510746c890d6a90aa43c3c69a3e3cf8642c4a23604db060e344884051b0d0e5909b1a18d351a2441334593985a2dab94aa101b3aed39a6eb531c2074e0f72c51a634a52196a58c0e 0 (by decide +kernel) 121
private theorem h242 : ¬Fits 121 0x1ff5ffffffffffffffffffffffffbc0 0x37fb000000000000000000000000000 0x280a000000000000000000000000000 0x2000000000000000000000000001400 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h240
  · intro e0 bit; exact h241
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h243 : ¬Fits 121 0x1ffdffffffffffffffffffffffffbc0 0x37fb000000000000000000000000000 0x280a000000000000000000000000000 0x2000000000000000000000000001000 := by
  apply split (p:=111) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h242
private theorem h244 : ¬Fits 121 0x1fffffffffffffffffffffffffffbc0 0x37fb000000000000000000000000000 0x280a000000000000000000000000000 0x2000000000000000000000000000000 := by
  apply split (p:=109) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h243
private theorem h245 : ¬Fits 121 0x1ff7ffffffffffffffffffffffffac0 0x37fffb0000000000000000000000000 0x2800000000000000000000000000500 0x2008000000000000000000000000000 := by
  exact walk_sound 113 _ _ _ _ 0xccd154694793608cca638449074868e244c44e1e705498972991925260ca71c1d19f18790110ca1d0e203d2166c5471840d088f76708a61875d92289d28e40709b6361c69d40cd49c247ce313c511ba6aace124269123389030c3a7991a3e7082b3030727525d8195a84b0b 0 (by decide +kernel) 121
private theorem h246 : ¬Fits 121 0x1ff7ffffffffffffffffffffffffac0 0x37fb000000000000000000000000000 0x2800000000000000000000000000500 0x2028080000000000000000000000000 := by
  exact walk_sound 113 _ _ _ _ 0x9d8b52a8cfa35089b230e65b931a9de3b42b0e1d5cc4e1024e5b1c2425a9f281cfa028858971e354bc76a511836692163a8922124a4c161c30e9e1ecd39d3c31b8f5ee56a02c38b99483569c18556943058712368d1255088c21605dda12664da30e48806 0 (by decide +kernel) 121
private theorem h247 : ¬Fits 121 0x1ff7ffffffffffffffffffffffffbc0 0x37fb000000000000000000000000000 0x2800000000000000000000000000500 0x2008000000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h245
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h246
private theorem h248 : ¬Fits 121 0x1fffffffffffffffffffffffffffbc0 0x37fb000000000000000000000000000 0x2800000000000000000000000000000 0x2008000000000000000000000000000 := by
  apply split (p:=111) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h247
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h249 : ¬Fits 121 0x1ffffffffffffffffffffffffffffc0 0x37fb000000000000000000000000000 0x2800000000000000000000000000000 0x2000000000000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h239
  · intro e0 bit; exact h244
  · intro e0 e1 bit; exact h248
private theorem h250 : ¬Fits 121 0x1ebfffffffffffffffffffffffffe40 0x377feec000000000000000000000000 0x2940000000000000000000000000000 0x20000000000000000000000000000a0 := by
  exact walk_sound 112 _ _ _ _ 0x15182e94a28226928a446c88c129110f32bca3818447201e6d18c486099140a47a4704cb09428cb203a55c9b161959b24c13162ed8ca3683c9141c3cab164593136454c1f38ed0a65ad09306eecd0d 0 (by decide +kernel) 121
private theorem h251 : ¬Fits 121 0x1ebfffffffffffffffffffffffffe40 0x376ec00000000000000000000000000 0x2969400000000000000000000000000 0x20000000000000000000000000000a0 := by
  exact walk_sound 112 _ _ _ _ 0xf9b3025bb9647498e6c888223c4c70f5050d184a4c6a532e4a1118990964648e1c323519a4870a3062511b0423478a 0 (by decide +kernel) 121
private theorem h252 : ¬Fits 121 0x1ebfffffffffffffffffffffffffe40 0x376ec00000000000000000000000000 0x2940000000000000000000000000000 0x20200000000000000000000000000a0 := by
  exact walk_sound 112 _ _ _ _ 0xe118a3a394132e9050f4c38d2124951901435113328c921425059d4248e3b242d138203450c505cb27248110b36e4c101e8cf1146e490d42a1c231c304a16c94a8b388462146447093e8471f70446236e4c590525ca9f482893a465943b2c2c4b83e7101c2c25312745050c54890bc364d491367de1228953a64468686 0 (by decide +kernel) 121
private theorem h253 : ¬Fits 121 0x1ebffffffffffffffffffffffffff40 0x376ec00000000000000000000000000 0x2940000000000000000000000000000 0x20000000000000000000000000000a0 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h250
  · intro e0 bit; exact h251
  · intro e0 e1 bit; exact h252
private theorem h254 : ¬Fits 121 0x1ebfffffffffffffffffffffffffe40 0x3777600000000000000000000000000 0x2952800000000000000000000000000 0x20000000000000000000000000000a0 := by
  exact walk_sound 112 _ _ _ _ 0x181b1e7500f2070e12528870c1ab8d185468910369c722605c90c16c539250848903498a98566888e36b091a5a5c8196e812314438609 0 (by decide +kernel) 121
private theorem h255 : ¬Fits 121 0x1ebfffffffffffffffffffffffffe40 0x3760000000000000000000000000000 0x297bd28000000000000000000000000 0x20000000000000000000000000000a0 := by
  exact walk_sound 112 _ _ _ _ 0x6e6caa23e289b7365919d1838ca32675a9718286b232513a51c8dd121894ab53030db62ed860e142d9163474f0f188dd16266dda1708509338f11166068ba74c286ba32506ac44291362c2c60e0cacf973a9858a4659a9a183911c6c606226a59c0b1a3ce323ec52a0669cba53a5ca9046e561430410a21888e1414456933069c1622b12382c34709 0 (by decide +kernel) 121
private theorem h256 : ¬Fits 121 0x1ebfffffffffffffffffffffffffe40 0x3760000000000000000000000000000 0x2952800000000000000000000000000 0x20200000000000000000000000000a0 := by
  exact walk_sound 112 _ _ _ _ 0xe1a9b2839419308888b6a6caa0228892c2c4060d7294a294680d14182cf241a69a9324405353e5912444306a34430f372e447a0403d0391e413196c606176e61b8e1a2c5096ad1e1836586a5207132718810111439d1f2c9120a227cf8e3eb4b8f1a2dcab2e8138a36f0a0d1e8910b46ec90d4a8dda21838486 0 (by decide +kernel) 121
private theorem h257 : ¬Fits 121 0x1ebffffffffffffffffffffffffff40 0x3760000000000000000000000000000 0x2952800000000000000000000000000 0x20000000000000000000000000000a0 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h254
  · intro e0 bit; exact h255
  · intro e0 e1 bit; exact h256
private theorem h258 : ¬Fits 121 0x1ebffffffffffffffffffffffffffc0 0x3760000000000000000000000000000 0x2940000000000000000000000000000 0x20000000000000000000000000000a0 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h253
  · intro e0 bit; exact h257
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h259 : ¬Fits 121 0x1fbffffffffffffffffffffffffffc0 0x3760000000000000000000000000000 0x2940000000000000000000000000000 0x2000000000000000000000000000080 := by
  apply split (p:=116) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h258
private theorem h260 : ¬Fits 121 0x1ffffffffffffffffffffffffffffc0 0x3760000000000000000000000000000 0x2940000000000000000000000000000 0x2000000000000000000000000000000 := by
  apply split (p:=114) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h259
private theorem h261 : ¬Fits 121 0x1effffffffffffffffffffffffff6c0 0x3777eeec00000000000000000000000 0x2800000000000000000000000000028 0x2100000000000000000000000000000 := by
  exact walk_sound 113 _ _ _ _ 0x9883836a091b6264a1f34d132b2a899b62260db33a50cbc38f0f96 0 (by decide +kernel) 121
private theorem h262 : ¬Fits 121 0x1effffffffffffffffffffffffff6c0 0x3777600000000000000000000000000 0x2805000000000000000000000000028 0x2100000000000000000000000000000 := by
  exact walk_sound 113 _ _ _ _ 0x19aa1e648212ce91910cbcd1640887094074a203e40307187db1f2a85015184071d4441136265430a523cd274c40f9d2c6dd981e1d324208598e26311a42899dbc262902240808124e914a4425430d 0 (by decide +kernel) 121
private theorem h263 : ¬Fits 121 0x1effffffffffffffffffffffffff6c0 0x3777600000000000000000000000000 0x2800000000000000000000000000028 0x2104200000000000000000000000000 := by
  exact walk_sound 113 _ _ _ _ 0x768061f1eb4b95543482f3e5d1a1403098a2ee8ba42891223147969718483b14a50f251e292281e5d61c2230c2132a8f134064fa84440709 0 (by decide +kernel) 121
private theorem h264 : ¬Fits 121 0x1effffffffffffffffffffffffffec0 0x3777600000000000000000000000000 0x2800000000000000000000000000028 0x2100000000000000000000000000000 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h261
  · intro e0 bit; exact h262
  · intro e0 e1 bit; exact h263
private theorem h265 : ¬Fits 121 0x1edfffffffffffffffffffffffffe40 0x376ec00000000000000000000000000 0x2828000000000000000000000000028 0x2100000000000000000000000000108 := by
  exact walk_sound 112 _ _ _ _ 0x14375c78a0b6c8ca1d4e4030e3261c25248cd3b26447895c749227444b203645d941e31a1f2a9c9a23e9859f364c689448069d70485a7744dc11123d31b3099296508849b765888f46797b936892a026e9bb3786060a 0 (by decide +kernel) 121
private theorem h266 : ¬Fits 121 0x1edfffffffffffffffffffffffffe40 0x3760000000000000000000000000000 0x2878500000000000000000000000028 0x2100000000000000000000000000108 := by
  exact walk_sound 112 _ _ _ _ 0x362c6ca093e64b115a50d23266d01340d880b12399993091a912c9108b42d8c114aec9b8782c48e18ddc1f2880d961e910892cd4c0e44e08901a80f904884a0644e481228ecbb94c788b6504d49232a1290123959f288139126853104064b0d1c31a2248499992a94d1916350b94c55316526080e12d0d953488a8e44ec9bb1e4460a 0 (by decide +kernel) 121
private theorem h267 : ¬Fits 121 0x1e9fffffffffffffffffffffffffc40 0x377bb00000000000000000000000000 0x28280000000000000000000000000a8 0x214200000000000000000000000010a := by
  exact walk_sound 110 _ _ _ _ 0x68d17447890b468c7226e5858f4469b151ca0ea228e8c0c 0 (by decide +kernel) 121
private theorem h268 : ¬Fits 121 0x1e9fffffffffffffffffffffffffc40 0x3760000000000000000000000000000 0x283c1400000000000000000000000a8 0x214200000000000000000000000010a := by
  exact walk_sound 110 _ _ _ _ 0x354a49c2220347221a84a0f6c5c6a42c90b2b2e5078a4a44ca42088d2a2a3472a4a89a931c9130e763c5063c808b63c8c81916d0c9534ccb122aa4db4284859d3e48e3724350b5263830c 0 (by decide +kernel) 121
private theorem h269 : ¬Fits 121 0x1e9fffffffffffffffffffffffffc40 0x3760000000000000000000000000000 0x28280000000000000000000000000a8 0x2152a1000000000000000000000010a := by
  exact walk_sound 110 _ _ _ _ 0x35469d135324d3a5229061c4438f9f1c2ca37424db172ca118f16e0c13426c88b44e090d1cd8f12429491016792154ae898e1829aa11c686913c946907680b2316786901ed4f15468c68b3a949246a5088f14c908d4c2c7354660e9e2478c8f1a2c52150351361a4c606 0 (by decide +kernel) 121
private theorem h270 : ¬Fits 121 0x1e9fffffffffffffffffffffffffe40 0x3760000000000000000000000000000 0x28280000000000000000000000000a8 0x214200000000000000000000000010a := by
  apply split (p:=9) (by decide)
  · intro bit; exact h267
  · intro e0 bit; exact h268
  · intro e0 e1 bit; exact h269
private theorem h271 : ¬Fits 121 0x1edfffffffffffffffffffffffffe40 0x3760000000000000000000000000000 0x2828000000000000000000000000028 0x214200000000000000000000000010a := by
  apply split (p:=114) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h270
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h272 : ¬Fits 121 0x1edfffffffffffffffffffffffffec0 0x3760000000000000000000000000000 0x2828000000000000000000000000028 0x2100000000000000000000000000108 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h265
  · intro e0 bit; exact h266
  · intro e0 e1 bit; exact h271
private theorem h273 : ¬Fits 121 0x1effffffffffffffffffffffffffec0 0x3760000000000000000000000000000 0x2828000000000000000000000000028 0x2100000000000000000000000000000 := by
  apply split (p:=113) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h272
private theorem h274 : ¬Fits 121 0x1edfffffffffffffffffffffffffe80 0x37fd800000000000000000000000000 0x2800000000000000000000000000168 0x2121000000000000000000000000000 := by
  exact walk_sound 112 _ _ _ _ 0x3c4648d0c186d0151ab0b19448450c508ca2d304838e5874a9d523479d463922b2c408894890b9a4645218764899e425d325429c3af645863c766468b 0 (by decide +kernel) 121
private theorem h275 : ¬Fits 121 0x1edfffffffffffffffffffffffffe80 0x3760000000000000000000000000000 0x2800000000000000000000000000168 0x21a5840000000000000000000000000 := by
  exact walk_sound 112 _ _ _ _ 0x7873964e93903a58a976e849a340249203c411221c1d1253e31037241c48d74acba7385c79172d4f1512e12911ad4e963884b1118d9096408490e3e788a3704449014d92133e8070f4634ca61c7cd1520294993688f891e85b1226303bc424d1a712459a22e908a5303c80a6670aa2443c6a148251b9264460b 0 (by decide +kernel) 121
private theorem h276 : ¬Fits 121 0x1edfffffffffffffffffffffffffec0 0x3760000000000000000000000000000 0x2800000000000000000000000000168 0x2121000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h274
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h275
private theorem h277 : ¬Fits 121 0x1effffffffffffffffffffffffffec0 0x3760000000000000000000000000000 0x2800000000000000000000000000028 0x2121000000000000000000000000000 := by
  apply split (p:=113) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h276
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h278 : ¬Fits 121 0x1efffffffffffffffffffffffffffc0 0x3760000000000000000000000000000 0x2800000000000000000000000000028 0x2100000000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h264
  · intro e0 bit; exact h273
  · intro e0 e1 bit; exact h277
private theorem h279 : ¬Fits 121 0x1ffffffffffffffffffffffffffffc0 0x3760000000000000000000000000000 0x2800000000000000000000000000000 0x2100000000000000000000000000000 := by
  apply split (p:=116) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h278
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h280 : ¬Fits 121 0x1ffffffffffffffffffffffffffffe0 0x3760000000000000000000000000000 0x2800000000000000000000000000000 0x2000000000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h249
  · intro e0 bit; exact h260
  · intro e0 e1 bit; exact h279
private theorem h281 : ¬Fits 121 0x1d7fffffffffffffffffffffffff720 0x36ffffb600000000000000000000000 0x2a80000000000000000000000000000 0x2000000000000000000000000000050 := by
  exact walk_sound 112 _ _ _ _ 0x9529c6aa4a1a2c74d225a80d9e14386154aa17943454f0a189cc2438dc60e20618af3ab8e2544799982c6d0b87668f214aa1aa612e5012 0 (by decide +kernel) 121
private theorem h282 : ¬Fits 121 0x1d7fffffffffffffffffffffffff720 0x36fdb00000000000000000000000000 0x2a85500000000000000000000000000 0x2000000000000000000000000000050 := by
  exact walk_sound 112 _ _ _ _ 0x108818c8f106688b8e6070da6445c6a8446129e38f1b341e21119289103a1e38691 0 (by decide +kernel) 121
private theorem h283 : ¬Fits 121 0x1d7fffffffffffffffffffffffff720 0x36fdb00000000000000000000000000 0x2a80000000000000000000000000000 0x2004000000000000000000000000050 := by
  exact walk_sound 112 _ _ _ _ 0x1e393a9060f388492078485107480a243cec90c1a74d133af098d50eca8c1421d1f30a0b1d268c5083c78520764468c4e911a41481b131081d96762860e1221c14444d18e3c90421764c60a4a8920c40e471220c159a52707915864e1f7248827465108c74385084e75439444c485 0 (by decide +kernel) 121
private theorem h284 : ¬Fits 121 0x1d7ffffffffffffffffffffffffff20 0x36fdb00000000000000000000000000 0x2a80000000000000000000000000000 0x2000000000000000000000000000050 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h281
  · intro e0 bit; exact h282
  · intro e0 e1 bit; exact h283
private theorem h285 : ¬Fits 121 0x1d7ffffffffffffffffffffffffff20 0x36d8000000000000000000000000000 0x2ad5000000000000000000000000000 0x2000000000000000000000000000050 := by
  exact walk_sound 113 _ _ _ _ 0x363654ca426951903ec8a8d1e80f96428080b3ed8a3b223c6353a4509c2849ba3307dd162231c2428810111e9519046391bb2c3c6051078f0e42e8b124471b181a5199c703478c38ccfaf4c81416345d9143240fb94450da1266d69a1a457132c7da9520953b82c3c58a727dc2522605b6345879d3050e2a343c99d6855c903e74c1b76606253eed10b107901e28a9037264139f6e60d37288d6211628689 0 (by decide +kernel) 121
private theorem h286 : ¬Fits 121 0x1d3fffffffffffffffffffffffffe00 0x37fffec000000000000000000000000 0x2a800000000000000000000000000aa 0x2040000000000000000000000000050 := by
  exact walk_sound 110 _ _ _ _ 0x3a46516a6406868a1e7cf8f42f0a9318dd09740844a3462460a429c4a3766051f3e25a3b1e2c69b7669c3a3aed010 0 (by decide +kernel) 121
private theorem h287 : ¬Fits 121 0x1d3fffffffffffffffffffffffffe00 0x37fec00000000000000000000000000 0x2aaa8000000000000000000000000aa 0x2040000000000000000000000000050 := by
  exact walk_sound 110 _ _ _ _ 0x1970d91911ea4d1940a048f148c89b4260e9d3895d8f162462d2e68c3338350a11285d131a2d1a3129dd111a9ceba442860e 0 (by decide +kernel) 121
private theorem h288 : ¬Fits 121 0x1d3fffffffffffffffffffffffffe00 0x37fec00000000000000000000000000 0x2a800000000000000000000000000aa 0x2060400000000000000000000000050 := by
  exact walk_sound 110 _ _ _ _ 0x1c72f1d2d40584ae38651271c246b946451201a24d261c7139820307ba44612a344386a3367090e42eca0c148930a48f090e42ec93a1e3448b 0 (by decide +kernel) 121
private theorem h289 : ¬Fits 121 0x1d3ffffffffffffffffffffffffff00 0x37fec00000000000000000000000000 0x2a800000000000000000000000000aa 0x2040000000000000000000000000050 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h286
  · intro e0 bit; exact h287
  · intro e0 e1 bit; exact h288
private theorem h290 : ¬Fits 121 0x1d3fffffffffffffffffffffffffe00 0x36fed80000000000000000000000000 0x2a800000000000000000000000000aa 0x2142000000000000000000000000052 := by
  exact walk_sound 110 _ _ _ _ 0xe51201c40ea128911211a247a21e6d1904a5d8151c24c1f287159420345b0345d2a3122d23c243cd3c2a89d9c786c60a 0 (by decide +kernel) 121
private theorem h291 : ¬Fits 121 0x1d3fffffffffffffffffffffffffe00 0x36d8000000000000000000000000000 0x2aaa8000000000000000000000000aa 0x2142000000000000000000000000052 := by
  exact walk_sound 110 _ _ _ _ 0x333a5cd973435a9c3485b921a2d2a11689994223da1b309130e4ad898f4a85997207999e48305896e8ca0a 0 (by decide +kernel) 121
private theorem h292 : ¬Fits 121 0x1d3fffffffffffffffffffffffffe00 0x36d8000000000000000000000000000 0x2a800000000000000000000000000aa 0x2163420000000000000000000000052 := by
  exact walk_sound 110 _ _ _ _ 0x1c284689d23228930d18e0f104a3ca376a74590665cb222435b22286da99243dc9d288910c1ecd01736bcc921629bb436487b33c50e9a262c6332a58c9a283d2936c6080b1ce92124a5db1522391244445336263858a708099f3a588b23c5d210486471114e1095407490a38788bb2438589 0 (by decide +kernel) 121
private theorem h293 : ¬Fits 121 0x1d3ffffffffffffffffffffffffff00 0x36d8000000000000000000000000000 0x2a800000000000000000000000000aa 0x2142000000000000000000000000052 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h290
  · intro e0 bit; exact h291
  · intro e0 e1 bit; exact h292
private theorem h294 : ¬Fits 121 0x1d3ffffffffffffffffffffffffff20 0x36d8000000000000000000000000000 0x2a800000000000000000000000000aa 0x2040000000000000000000000000050 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h289
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h293
private theorem h295 : ¬Fits 121 0x1d7ffffffffffffffffffffffffff20 0x36d8000000000000000000000000000 0x2a80000000000000000000000000000 0x2040000000000000000000000000050 := by
  apply split (p:=114) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h294
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h296 : ¬Fits 121 0x1d7ffffffffffffffffffffffffffa0 0x36d8000000000000000000000000000 0x2a80000000000000000000000000000 0x2000000000000000000000000000050 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h284
  · intro e0 bit; exact h285
  · intro e0 e1 bit; exact h295
private theorem h297 : ¬Fits 121 0x1dfffffffffffffffffffffffffffa0 0x36d8000000000000000000000000000 0x2a80000000000000000000000000000 0x2000000000000000000000000000010 := by
  apply split (p:=115) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h296
private theorem h298 : ¬Fits 121 0x1dddfffffffffffffffffffffffeea0 0x3637636000000000000000000000000 0x2aaa000000000000000000000000000 0x2000000000000000000000000001110 := by
  exact walk_sound 111 _ _ _ _ 0x6e7c81e363c69d4434e36304859d4c2ce35283cc3528d480e14795154271c981669c98469cb0b1a1539a685869e3ed110e488dca10a28395728cb9f1a94d131e810155091b951a2d2a1409d51256a98942c8940d64ec9a7568caac705c509 0 (by decide +kernel) 121
private theorem h299 : ¬Fits 121 0x1dddfffffffffffffffffffffffeea0 0x3636000000000000000000000000000 0x2aaaaaa000000000000000000000000 0x2000000000000000000000000001110 := by
  exact walk_sound 111 _ _ _ _ 0xdd59d306191a2a81e1a46e878d16143a120e4a1d1ae1cb54684c1b7494b9d425878b56886b56e7d2123aa13b74048a233cdd4ac2c9d82e3050509 0 (by decide +kernel) 121
private theorem h300 : ¬Fits 121 0x1dddffffffffffffffffffffffffea0 0x3636000000000000000000000000000 0x2aaa000000000000000000000000000 0x2000000000000000000000000001110 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h298
  · intro e0 bit; exact h299
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h301 : ¬Fits 121 0x1dfdffffffffffffffffffffffffea0 0x3636000000000000000000000000000 0x2aaa000000000000000000000000000 0x2000000000000000000000000001010 := by
  apply split (p:=113) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h300
private theorem h302 : ¬Fits 121 0x1dffffffffffffffffffffffffffea0 0x3636000000000000000000000000000 0x2aaa000000000000000000000000000 0x2000000000000000000000000000010 := by
  apply split (p:=109) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h301
private theorem h303 : ¬Fits 121 0x1dffffffffffffffffffffffffffea0 0x3600000000000000000000000000000 0x2aaaaa0000000000000000000000000 0x2000000000000000000000000000010 := by
  exact walk_sound 114 _ _ _ _ 0x266c889ae4048e21282d8a028591194a285a036606896860ca6327079f4e98e0e3a78fa94c8878d18accb068594244075d9a2a6ce0f628c385769d5161424dbb6e65ca5542dab94e8c70b4ee12b64479bba14c499616d1e261ca1319501458742e53935a4d5bb3ed0d1f50a540a1825a8f0a253a94a4ccb6726109974c59af2444a10 0 (by decide +kernel) 121
private theorem h304 : ¬Fits 121 0x1ddfffffffffffffffffffffffffe80 0x36000000000000000000000000001b0 0x2bff500000000000000000000000000 0x2020000000000000000000000000010 := by
  exact walk_sound 112 _ _ _ _ 0x74dd71c3240fa21a7d2121639318325129136a891a566080e12bd01a44986894094820724c58a46694192271d14723c58e18acf17408079346a47a3725ca0c32e4e397460da0729ca2f3254f1f1c484b93a591212a394a736a4c13122c807 0 (by decide +kernel) 121
private theorem h305 : ¬Fits 121 0x1ddfffffffffffffffffffffffffe80 0x36000000000000000000000000001b0 0x2aaa000000000000000000000000000 0x2121000000000000000000000000010 := by
  exact walk_sound 112 _ _ _ _ 0x393e9d1bb3e5122114385ba4444e9c3435820345d599242c62c4650c9a2e49a1d307ce92162901f2c7cf911480f101ee888b1c254385460e0e3e8caa07054590749091f3e4c5a442390392c2c48a6874d233e405a13e452392c2c4a1404943a2a2cf3a2cddd0d1228607 0 (by decide +kernel) 121
private theorem h306 : ¬Fits 121 0x1ddfffffffffffffffffffffffffea0 0x36000000000000000000000000001b0 0x2aaa000000000000000000000000000 0x2020000000000000000000000000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h304
  · intro e0 e1 bit; exact h305
private theorem h307 : ¬Fits 121 0x1dffffffffffffffffffffffffffea0 0x3600000000000000000000000000000 0x2aaa000000000000000000000000000 0x2020000000000000000000000000010 := by
  apply split (p:=113) (by decide)
  · intro bit; exact h306
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h308 : ¬Fits 121 0x1dfffffffffffffffffffffffffffa0 0x3600000000000000000000000000000 0x2aaa000000000000000000000000000 0x2000000000000000000000000000010 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h302
  · intro e0 bit; exact h303
  · intro e0 e1 bit; exact h307
private theorem h309 : ¬Fits 121 0x1d3bffffffffffffffffffffffff700 0x366ecd800000000000000000000006c 0x2bd4000000000000000000000000000 0x20800000000000000000000000008b2 := by
  exact walk_sound 109 _ _ _ _ 0x1aa12871190468880a18e0c1a3cd8a0c4aec90a1ab0d963654d0d443d21c2c4130e30888a27658523448c51e585078c10e4c954a8460e428881b686460a388910c26d0b3c1c4443a3664e9c342119c146d498203113c226ce947868689 0 (by decide +kernel) 121
private theorem h310 : ¬Fits 121 0x1d3bffffffffffffffffffffffff700 0x366c00000000000000000000000006c 0x2bd57a8000000000000000000000000 0x20800000000000000000000000008b2 := by
  exact walk_sound 109 _ _ _ _ 0x39c95484d9993075b141a31a9c2a94624743c889684cc212081d131884f0d46c8a1110656237498f292a690a310357123a698181c247ad4c552a34a247ac2a5cd30305043a3460d9c30213b9223860a 0 (by decide +kernel) 121
private theorem h311 : ¬Fits 121 0x1d3bfffffffffffffffffffffffff00 0x366c00000000000000000000000006c 0x2bd4000000000000000000000000000 0x20800000000000000000000000008b2 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h309
  · intro e0 bit; exact h310
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h312 : ¬Fits 121 0x1d7bfffffffffffffffffffffffff00 0x366c00000000000000000000000006c 0x2bd4000000000000000000000000000 0x2080000000000000000000000000830 := by
  apply split (p:=114) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h311
private theorem h313 : ¬Fits 121 0x1d7ffffffffffffffffffffffffff00 0x366c00000000000000000000000006c 0x2bd4000000000000000000000000000 0x2080000000000000000000000000010 := by
  apply split (p:=110) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h312
private theorem h314 : ¬Fits 121 0x1d7ffffffffffffffffffffffffff00 0x360000000000000000000000000006c 0x2bd7a80000000000000000000000000 0x2080000000000000000000000000010 := by
  exact walk_sound 112 _ _ _ _ 0x74808b13a5cea020287b54254f1c202931a506480b1a9cc194254e1f1671d0f2028ba53ae4a092ab0a391e447083894a2144445234828eac2a2cf38242479a7879c9d3c74b9c78c4e1316e9018447c48b22ed2934a2509e243c40d78c0c141ae8e96487090b20a0b194aa49a64a4d29c24344b63c5121d3044f9d2291e151c252221a88895644da90242050c 0 (by decide +kernel) 121
private theorem h315 : ¬Fits 121 0x1d3fffffffffffffffffffffffffd00 0x361b0000000000000000000000000fc 0x2bd4000000000000000000000000000 0x20c1000000000000000000000000010 := by
  exact walk_sound 110 _ _ _ _ 0x199e3a65a9b247500c1e350252029ca42264d1232d0a0c20e0f8e1c906a46c4c88a707c89f483c52536d0c0f1880e0c46805382e3440b 0 (by decide +kernel) 121
private theorem h316 : ¬Fits 121 0x1d3fffffffffffffffffffffffffd00 0x36000000000000000000000000000fc 0x2bd5ea0000000000000000000000000 0x20c1000000000000000000000000010 := by
  exact walk_sound 110 _ _ _ _ 0x9b7464599c2869c141e39ca3289118f1088f8846aca901629a202478e921e98da632405284c7d5961e7dca7462868c 0 (by decide +kernel) 121
private theorem h317 : ¬Fits 121 0x1d3fffffffffffffffffffffffffd00 0x36000000000000000000000000000fc 0x2bd4000000000000000000000000000 0x20d1608000000000000000000000010 := by
  exact walk_sound 110 _ _ _ _ 0x1cb97878e966c8080e449d10c165571b287d18b2470d9a42dca0c1ae11133264b9d6a4c610149dc9e462c92742886241ea4c0c1639821348518c168dd3b2a38508 0 (by decide +kernel) 121
private theorem h318 : ¬Fits 121 0x1d3ffffffffffffffffffffffffff00 0x36000000000000000000000000000fc 0x2bd4000000000000000000000000000 0x20c1000000000000000000000000010 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h315
  · intro e0 bit; exact h316
  · intro e0 e1 bit; exact h317
private theorem h319 : ¬Fits 121 0x1d7ffffffffffffffffffffffffff00 0x360000000000000000000000000006c 0x2bd4000000000000000000000000000 0x20c1000000000000000000000000010 := by
  apply split (p:=114) (by decide)
  · intro bit; exact h318
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h320 : ¬Fits 121 0x1d7ffffffffffffffffffffffffff80 0x360000000000000000000000000006c 0x2bd4000000000000000000000000000 0x2080000000000000000000000000010 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h313
  · intro e0 bit; exact h314
  · intro e0 e1 bit; exact h319
private theorem h321 : ¬Fits 121 0x1d7ffffffffffffffffffffffffff00 0x366c00000000000000000000000006c 0x2a80000000000000000000000000000 0x2184000000000000000000000000010 := by
  exact walk_sound 112 _ _ _ _ 0x386e5c9a536e1c192a419172c7ce8c2429c1e2c8508a1e359182a987a546619972435d20462899e424d11f24306885868b272885210424dd90183530e30808a43ae898d149130a40ec81218205bc4c49417369441d784850d3e9462176486a06e5078e524cca71c94b26303c6af2e64db52c490996a488276c4840a48590ba4444589 0 (by decide +kernel) 121
private theorem h322 : ¬Fits 121 0x1d7ffffffffffffffffffffffffff00 0x360000000000000000000000000006c 0x2ad5000000000000000000000000000 0x2184000000000000000000000000010 := by
  exact walk_sound 112 _ _ _ _ 0x1e38747898b5664b97327070d4ee50144661516223c62770909224a2cfb92c248204840fa420252226c4090c14e4c94408c690408091e724888c6e88a203e446204431c3c283448c3e888a340384964a5d615243512772e10973a2c508 0 (by decide +kernel) 121
private theorem h323 : ¬Fits 121 0x1d7fffffffffffffffffffffffffd00 0x361b00000000000000000000000006c 0x2a80000000000000000000000000000 0x21c7080000000000000000000000010 := by
  exact walk_sound 111 _ _ _ _ 0xe15163231c241e29ca42474e941e35c9b2474d931e70c163698d11202d5972a70f0e2678e9540dc98e1e7d08f40ec98c407c7382440508 0 (by decide +kernel) 121
private theorem h324 : ¬Fits 121 0x1d7fffffffffffffffffffffffffd00 0x360000000000000000000000000006c 0x2a95400000000000000000000000000 0x21c7080000000000000000000000010 := by
  exact walk_sound 111 _ _ _ _ 0x3c70e8f911c2cea41c70f94183d71c2c60a9c2090aa732507084a64c24247cd8f3ca4b11207d08e3eec90b428073c223c40a 0 (by decide +kernel) 121
private theorem h325 : ¬Fits 121 0x1d7fffffffffffffffffffffffffd00 0x360000000000000000000000000006c 0x2a80000000000000000000000000000 0x21d7eb8400000000000000000000010 := by
  exact walk_sound 111 _ _ _ _ 0x78e9d132e58f9e2ae54134a7869230e51917874a1f463840f787cb1e3e5051e42351b2264440b707918a20e0b9532d09941cdcf954659593224840c 0 (by decide +kernel) 121
private theorem h326 : ¬Fits 121 0x1d7ffffffffffffffffffffffffff00 0x360000000000000000000000000006c 0x2a80000000000000000000000000000 0x21c7080000000000000000000000010 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h323
  · intro e0 bit; exact h324
  · intro e0 e1 bit; exact h325
private theorem h327 : ¬Fits 121 0x1d7ffffffffffffffffffffffffff80 0x360000000000000000000000000006c 0x2a80000000000000000000000000000 0x2184000000000000000000000000010 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h321
  · intro e0 bit; exact h322
  · intro e0 e1 bit; exact h326
private theorem h328 : ¬Fits 121 0x1d7ffffffffffffffffffffffffffa0 0x360000000000000000000000000006c 0x2a80000000000000000000000000000 0x2080000000000000000000000000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h320
  · intro e0 e1 bit; exact h327
private theorem h329 : ¬Fits 121 0x1dfffffffffffffffffffffffffffa0 0x3600000000000000000000000000000 0x2a80000000000000000000000000000 0x2080000000000000000000000000010 := by
  apply split (p:=115) (by decide)
  · intro bit; exact h328
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h330 : ¬Fits 121 0x1dfffffffffffffffffffffffffffe0 0x3600000000000000000000000000000 0x2a80000000000000000000000000000 0x2000000000000000000000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h297
  · intro e0 bit; exact h308
  · intro e0 e1 bit; exact h329
private theorem h331 : ¬Fits 121 0x1ffffffffffffffffffffffffffffe0 0x3600000000000000000000000000000 0x2a80000000000000000000000000000 0x2000000000000000000000000000000 := by
  apply split (p:=117) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h330
private theorem h332 : ¬Fits 121 0x1dffffffffffffffffffffffffffb80 0x37ffffb000000000000000000000000 0x2800000000000000000000000000014 0x2200000000000000000000000000000 := by
  exact walk_sound 113 _ _ _ _ 0x42cd3a430e48a750590a350610b92c493891ad5b9f4060ea04c58f9a38bd10e4e9949624416a750999a24e94c3138d5014 0 (by decide +kernel) 121
private theorem h333 : ¬Fits 121 0x1dffffffffffffffffffffffffffb80 0x37fec00000000000000000000000000 0x280a000000000000000000000000014 0x2200000000000000000000000000000 := by
  exact walk_sound 113 _ _ _ _ 0x5988b1e8560d22d59a54e98c2156b50ac2c6d32340509083ac4b9a6e5d01a3084d26725090e4ef1cb75678c2160dce1a32a0eb03040da05a40a0e4ef1da5245082f4040a185a8d12330dce124e8d1a5425840c 0 (by decide +kernel) 121
private theorem h334 : ¬Fits 121 0x1dffffffffffffffffffffffffffb80 0x37fec00000000000000000000000000 0x2800000000000000000000000000014 0x2208800000000000000000000000000 := by
  exact walk_sound 113 _ _ _ _ 0x11a616359b9623cd8d4e8d31a46985b96a9d61c36a9a9c203908b6ae50b434859a0304d5a43e6159628406235a8d616726ce242464f205adcc142a6512d40590b32868b1056a502724a8f2d4438608 0 (by decide +kernel) 121
private theorem h335 : ¬Fits 121 0x1dfffffffffffffffffffffffffff80 0x37fec00000000000000000000000000 0x2800000000000000000000000000014 0x2200000000000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h332
  · intro e0 bit; exact h333
  · intro e0 e1 bit; exact h334
private theorem h336 : ¬Fits 121 0x1d5fffffffffffffffffffffffffc80 0x37bffbd800000000000000000000000 0x28a0000000000000000000000000014 0x2200000000000000000000000000154 := by
  exact walk_sound 110 _ _ _ _ 0xacd293ac0c232c98a1346918925260a0a3e998a02c7d03b302939848c4910185dbab2ac0d1d5c60e14428d21b349062d40bcb101474da06678fa3406cf1872d8e0e 0 (by decide +kernel) 121
private theorem h337 : ¬Fits 121 0x1d5fffffffffffffffffffffffffc80 0x37b7b00000000000000000000000000 0x28b4500000000000000000000000014 0x2200000000000000000000000000154 := by
  exact walk_sound 110 _ _ _ _ 0xe96932e40f9f245ce18144599b2c74f93148dd141c31720309ce122a8111632cca341e44687 0 (by decide +kernel) 121
private theorem h338 : ¬Fits 121 0x1d5fffffffffffffffffffffffffc80 0x37b7b00000000000000000000000000 0x28a0000000000000000000000000014 0x2211000000000000000000000000154 := by
  exact walk_sound 110 _ _ _ _ 0x72d911822e4d9346f098f1ad0e9546e47923e9863c282873842590a414491a41495c1620311221885e141c852ba4634587 0 (by decide +kernel) 121
private theorem h339 : ¬Fits 121 0x1d5fffffffffffffffffffffffffe80 0x37b7b00000000000000000000000000 0x28a0000000000000000000000000014 0x2200000000000000000000000000154 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h336
  · intro e0 bit; exact h337
  · intro e0 e1 bit; exact h338
private theorem h340 : ¬Fits 121 0x1d5fffffffffffffffffffffffffa80 0x37bdec0000000000000000000000000 0x28a8a00000000000000000000000014 0x2200000000000000000000000000154 := by
  exact walk_sound 110 _ _ _ _ 0x757bc4af063946e9da34c6871d481d01a2494da24e90b2d34e0e1232b8d181ab0faf7830710 0 (by decide +kernel) 121
private theorem h341 : ¬Fits 121 0x1d5fffffffffffffffffffffffffa80 0x37b0000000000000000000000000000 0x28aaaa2800000000000000000000014 0x2200000000000000000000000000154 := by
  exact walk_sound 110 _ _ _ _ 0x36325ce142c34fa12c81b121c2cf1d287dc161c94724343482434d468f1624e191c90a102cac8ba768dd3b42690185af10bc20e50a74c48ea86c68a0c 0 (by decide +kernel) 121
private theorem h342 : ¬Fits 121 0x1d5fffffffffffffffffffffffffa80 0x37b0000000000000000000000000000 0x28a8a00000000000000000000000014 0x2208800000000000000000000000154 := by
  exact walk_sound 110 _ _ _ _ 0x6adce121edcc91423c835404901d24505b62e50a242491024281d09d247da16203142438d090f4841d140e7181820ec7996a59d0e0e34589 0 (by decide +kernel) 121
private theorem h343 : ¬Fits 121 0x1d5fffffffffffffffffffffffffe80 0x37b0000000000000000000000000000 0x28a8a00000000000000000000000014 0x2200000000000000000000000000154 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h340
  · intro e0 bit; exact h341
  · intro e0 e1 bit; exact h342
private theorem h344 : ¬Fits 121 0x1d5ffffffffffffffffffffffffff80 0x37b0000000000000000000000000000 0x28a0000000000000000000000000014 0x2200000000000000000000000000154 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h339
  · intro e0 bit; exact h343
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h345 : ¬Fits 121 0x1ddffffffffffffffffffffffffff80 0x37b0000000000000000000000000000 0x28a0000000000000000000000000014 0x2200000000000000000000000000110 := by
  apply split (p:=115) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h344
private theorem h346 : ¬Fits 121 0x1dfffffffffffffffffffffffffff80 0x37b0000000000000000000000000000 0x28a0000000000000000000000000014 0x2200000000000000000000000000000 := by
  apply split (p:=113) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h345
private theorem h347 : ¬Fits 121 0x1d7fffffffffffffffffffffffffd80 0x37bbd80000000000000000000000000 0x2800000000000000000000000000054 0x2288000000000000000000000000000 := by
  exact walk_sound 112 _ _ _ _ 0x149e1ec519d3c39c8f3a912ae14492b742d0f1f6e80e0c4a8511f28c0f1c4ab8fb34428e9c5e3890c20a5e3b2ab0d2754709183a98f9634b4720625090c3a85133446159c6a9c71424b46105850b230ed13b17668508 0 (by decide +kernel) 121
private theorem h348 : ¬Fits 121 0x1d6fffffffffffffffffffffffffc80 0x37b7b00000000000000000000000000 0x2814000000000000000000000000054 0x2288000000000000000000000000228 := by
  exact walk_sound 110 _ _ _ _ 0x363c41e15268c5916c6ca0c4a3d23c282c6b9424d291566068f443900f4281c0e2430524444911148e480e4e8c9a61a99b14248d2393e28587 0 (by decide +kernel) 121
private theorem h349 : ¬Fits 121 0x1d6fffffffffffffffffffffffffc80 0x37b0000000000000000000000000000 0x283c140000000000000000000000054 0x2288000000000000000000000000228 := by
  exact walk_sound 110 _ _ _ _ 0x353c41c1c302d3224c9461e725458f5c78d243c4c7a26a4d0b6202c88d6e80a1f463c59c3c390b8222c69d3c40db424350b7262c61f4634da020311b6282cc3522dde152269ba32ad8b983070a0e163c507 0 (by decide +kernel) 121
private theorem h350 : ¬Fits 121 0x1d6fffffffffffffffffffffffffc80 0x37b0000000000000000000000000000 0x2814000000000000000000000000054 0x22aa88000000000000000000000022a := by
  exact walk_sound 110 _ _ _ _ 0x689511d206da9d247d094221daa4206d2903a746071a954a40e89b111a3da3a4a595a72ad8d0f1a2da2128851111a7d09440cca101ed4d944c3921b685880d2494fb62234bbb20f088e161d4a536e478d1c91b361c4880a 0 (by decide +kernel) 121
private theorem h351 : ¬Fits 121 0x1d6fffffffffffffffffffffffffd80 0x37b0000000000000000000000000000 0x2814000000000000000000000000054 0x2288000000000000000000000000228 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h348
  · intro e0 bit; exact h349
  · intro e0 e1 bit; exact h350
private theorem h352 : ¬Fits 121 0x1d7fffffffffffffffffffffffffd80 0x37b0000000000000000000000000000 0x2814000000000000000000000000054 0x2288000000000000000000000000000 := by
  apply split (p:=112) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h351
private theorem h353 : ¬Fits 121 0x1d7fffffffffffffffffffffffffd80 0x37b0000000000000000000000000000 0x2800000000000000000000000000054 0x2299440000000000000000000000000 := by
  exact walk_sound 112 _ _ _ _ 0x1e18464d2a232d1013268100e48888881aacb994874c9024e1a192e3473a4644538464cdbc2c406343e48d1f30510a5187da941c3c42f34510a41a48d9b2e7569824385a76eb4b9d1ea489a46886101ad909840d8c90169cd184858e9d26558162428e21248da191499a93222c407 0 (by decide +kernel) 121
private theorem h354 : ¬Fits 121 0x1d7ffffffffffffffffffffffffff80 0x37b0000000000000000000000000000 0x2800000000000000000000000000054 0x2288000000000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h347
  · intro e0 bit; exact h352
  · intro e0 e1 bit; exact h353
private theorem h355 : ¬Fits 121 0x1dfffffffffffffffffffffffffff80 0x37b0000000000000000000000000000 0x2800000000000000000000000000014 0x2288000000000000000000000000000 := by
  apply split (p:=115) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h354
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h356 : ¬Fits 121 0x1dfffffffffffffffffffffffffffc0 0x37b0000000000000000000000000000 0x2800000000000000000000000000014 0x2200000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h335
  · intro e0 bit; exact h346
  · intro e0 e1 bit; exact h355
private theorem h357 : ¬Fits 121 0x1dbffffffffffffffffffffffffff00 0x36fdb00000000000000000000000000 0x2940000000000000000000000000014 0x2200000000000000000000000000088 := by
  exact walk_sound 112 _ _ _ _ 0x1b9e227cf921c9489a463d215704c70a16cd0983ef090e4264825704098b18dd094468090c4494621705898a4888821745052550e508d1621bb42a488b5324cb9a303073a7684ba24ef0a0d169cd164e55327105da161a2d1124e688935461d0e203053642690a5147508d18210241a85a91203d71f2a8d08a1eed397506498e36e90267484909 0 (by decide +kernel) 121
private theorem h358 : ¬Fits 121 0x1dbffffffffffffffffffffffffff00 0x366c000000000000000000000000000 0x29e5000000000000000000000000014 0x2200000000000000000000000000088 := by
  exact walk_sound 112 _ _ _ _ 0x131364649386e7cf9430ed2123c8c822764848e149ce163674811706cb17605888c7860b1a3658822725478a16e121244887133e748a1448450e409c71c2c507891838e2120e10b226e460d12a87994c948a5744c71b425cd982c251ae2cd9d891a28588 0 (by decide +kernel) 121
private theorem h359 : ¬Fits 121 0x1dbffffffffffffffffffffffffff00 0x366c000000000000000000000000000 0x2940000000000000000000000000014 0x228800000000000000000000000008a := by
  exact walk_sound 112 _ _ _ _ 0x374c811373e48f9f242ddb9463d22116308b372888a23ec8a8d26e1092429ca0e3e8cb25329cb8f1a2c4b83a551a3163dd1b306de162031495308c7a52ea4b101890bb922349aa2cec69016245383c4d1241844f212495d92183520f364d20e2c94db924306a24649238243c5895a5cb271a6cf943aecb8c20d509748492992038d113078d92167dc901c250a678e0eb83c3c508 0 (by decide +kernel) 121
private theorem h360 : ¬Fits 121 0x1dbffffffffffffffffffffffffff40 0x366c000000000000000000000000000 0x2940000000000000000000000000014 0x2200000000000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h357
  · intro e0 bit; exact h358
  · intro e0 e1 bit; exact h359
private theorem h361 : ¬Fits 121 0x1dfffffffffffffffffffffffffff40 0x366c000000000000000000000000000 0x2940000000000000000000000000014 0x2200000000000000000000000000000 := by
  apply split (p:=114) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h360
private theorem h362 : ¬Fits 121 0x1dffffffffffffffffffffffffffe40 0x3636000000000000000000000000000 0x2952800000000000000000000000014 0x2200000000000000000000000000000 := by
  exact walk_sound 113 _ _ _ _ 0xa0db43041d3674a88954add2104470a0f1681aa42e80f923e8088a1a813123ebcb911631a292a8d0901c85013448858652f0a0a1a850211a69a17227ce923cb890b4e918a31438609 0 (by decide +kernel) 121
private theorem h363 : ¬Fits 121 0x1dffffffffffffffffffffffffffe40 0x3600000000000000000000000000000 0x297bd28000000000000000000000014 0x2200000000000000000000000000000 := by
  exact walk_sound 113 _ _ _ _ 0x14b8148c99e424911920307313e64e9b282cf211c6dd17202831f464ce392838aa34a8c51f7458586447db1448e0939741850c1a8cab8505909576449a748e0ea242dce18408c8ab2e3c81448c1d3b444c326425c5a51e2923a4e4509d2484f0e0c2c63c3e5511c2e4901f288dd122018689 0 (by decide +kernel) 121
private theorem h364 : ¬Fits 121 0x1dffffffffffffffffffffffffffe40 0x3600000000000000000000000000000 0x2952800000000000000000000000014 0x2222000000000000000000000000000 := by
  exact walk_sound 113 _ _ _ _ 0x3772ed11214c0e16367480f1cc0d953e78893488c5a4725080a1ae519040708936a7caa0385080b6c84aa1404871d3c3d23a284858a0ce5c241e94fb620348b33a513252035229704870a447079e343c523785c6a674e90913a30589 0 (by decide +kernel) 121
private theorem h365 : ¬Fits 121 0x1dfffffffffffffffffffffffffff40 0x3600000000000000000000000000000 0x2952800000000000000000000000014 0x2200000000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h362
  · intro e0 bit; exact h363
  · intro e0 e1 bit; exact h364
private theorem h366 : ¬Fits 121 0x1dbffffffffffffffffffffffffff00 0x36000000000000000000000000000d8 0x29e5000000000000000000000000014 0x2244000000000000000000000000000 := by
  exact walk_sound 112 _ _ _ _ 0x1cb87470b32424c6ae40592a31234f21203161e2e88e931884f114ae080c1a2d4182c68c142264c1726a4c921cecf11427869044ec83a7248709148dc23286ce962ab4b121ee5092447890c3a8091c725080d12d5094468068c569ccae2a447207261db0404520e322c508 0 (by decide +kernel) 121
private theorem h367 : ¬Fits 121 0x1dbffffffffffffffffffffffffff00 0x36000000000000000000000000000d8 0x2940000000000000000000000000014 0x22cd100000000000000000000000000 := by
  exact walk_sound 112 _ _ _ _ 0x1cb87071c173481ca22c8101422851163cd898d18e54147078ba2442440c666cb15468840c466d59626245906e991116480b1c364c6104c58ca328950082e98c92182d2953290922269cb142070c1740e4a8e428479f723880c1025c372e486b648446383260d1a2e445b73258e31324d09f2485c1720247393a5111f1c410a42285c121c31c1d2a88f0f1c85d0f40e078c222440a 0 (by decide +kernel) 121
private theorem h368 : ¬Fits 121 0x1dbffffffffffffffffffffffffff40 0x36000000000000000000000000000d8 0x2940000000000000000000000000014 0x2244000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h366
  · intro e0 e1 bit; exact h367
private theorem h369 : ¬Fits 121 0x1dfffffffffffffffffffffffffff40 0x3600000000000000000000000000000 0x2940000000000000000000000000014 0x2244000000000000000000000000000 := by
  apply split (p:=114) (by decide)
  · intro bit; exact h368
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h370 : ¬Fits 121 0x1dfffffffffffffffffffffffffffc0 0x3600000000000000000000000000000 0x2940000000000000000000000000014 0x2200000000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h361
  · intro e0 bit; exact h365
  · intro e0 e1 bit; exact h369
private theorem h371 : ¬Fits 121 0x1defffffffffffffffffffffffffd40 0x367f360000000000000000000000000 0x2800000000000000000000000000294 0x2310000000000000000000000000000 := by
  exact walk_sound 112 _ _ _ _ 0xad21448688933e8471b605490f2c68ca16c5481d44410b62a1913b223c50b6c7ca1a42447a14230dba223c71f3a452bb22390a31c89b8e1e345a61e6d19144653962431091545c7996c55d8c202cf211c89d12188129042e878d4e85b232818528267119f1641e263aa4b121aacc164a38f1f28193975e5871f744830b4a98fa80c8db16166db1538d888b18295273880a9a7078788 0 (by decide +kernel) 121
private theorem h372 : ¬Fits 121 0x1defffffffffffffffffffffffffd40 0x361b000000000000000000000000000 0x2800000000000000000000000000294 0x2356200000000000000000000000000 := by
  exact walk_sound 112 _ _ _ _ 0x1e2a2c6463c4e485bc405129e1e446b74c551a31a3d41234888253ceca0d1621e26285939f5a58791408881b5a6089b626943b203860a 0 (by decide +kernel) 121
private theorem h373 : ¬Fits 121 0x1defffffffffffffffffffffffffdc0 0x361b000000000000000000000000000 0x2800000000000000000000000000294 0x2310000000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h371
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h372
private theorem h374 : ¬Fits 121 0x1dffffffffffffffffffffffffffdc0 0x361b000000000000000000000000000 0x2800000000000000000000000000014 0x2310000000000000000000000000000 := by
  apply split (p:=112) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h373
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h375 : ¬Fits 121 0x1defffffffffffffffffffffffffd80 0x3600000000000000000000000000360 0x28b4500000000000000000000000014 0x2310000000000000000000000000000 := by
  exact walk_sound 112 _ _ _ _ 0xe9322228118c468858a20e4f123668c0c465179724386b94254e212638f20348cba4304058c429462136487233c38eba224058a0ee52164a80c253ac090d0e30f1d2468f121a85a92202cfa21c6971722a1d1838899a01c6120f42907223e3838c28d9d3746486bb3c3d2a718405b8384cf1e20493a942dca921a38508 0 (by decide +kernel) 121
private theorem h376 : ¬Fits 121 0x1defffffffffffffffffffffffffd80 0x3600000000000000000000000000360 0x2814000000000000000000000000014 0x239c400000000000000000000000000 := by
  exact walk_sound 112 _ _ _ _ 0x3942a5322728479e44308877294aa322a8d0f202dd282a8100d22e8f943ad8a0b4681d961a3c53a46409a34a8c71276749203e4862846f1c921c352992e88a1c4240dac2c4462548290b32430fb928e9c0c1e38388 0 (by decide +kernel) 121
private theorem h377 : ¬Fits 121 0x1defffffffffffffffffffffffffdc0 0x3600000000000000000000000000360 0x2814000000000000000000000000014 0x2310000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h375
  · intro e0 e1 bit; exact h376
private theorem h378 : ¬Fits 121 0x1dffffffffffffffffffffffffffdc0 0x3600000000000000000000000000000 0x2814000000000000000000000000014 0x2310000000000000000000000000000 := by
  apply split (p:=112) (by decide)
  · intro bit; exact h377
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h379 : ¬Fits 121 0x1dffffffffffffffffffffffffffdc0 0x3600000000000000000000000000000 0x2800000000000000000000000000014 0x2311880000000000000000000000000 := by
  exact walk_sound 114 _ _ _ _ 0x284cb89973278e33665d8992e68c3a387cf285464d1b6ab8c1b20d53194e7c60a1e69098388880a4684b20605850c1ae509a2a9c79f4250c2b2e4851834510af2c34d3526e4e2e763450c16f10924474690786c91c6e4c88f727c89e40486a12498d8d2a81792164060e 0 (by decide +kernel) 121
private theorem h380 : ¬Fits 121 0x1dfffffffffffffffffffffffffffc0 0x3600000000000000000000000000000 0x2800000000000000000000000000014 0x2310000000000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h374
  · intro e0 bit; exact h378
  · intro e0 e1 bit; exact h379
private theorem h381 : ¬Fits 121 0x1dfffffffffffffffffffffffffffe0 0x3600000000000000000000000000000 0x2800000000000000000000000000014 0x2200000000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h356
  · intro e0 bit; exact h370
  · intro e0 e1 bit; exact h380
private theorem h382 : ¬Fits 121 0x1ffffffffffffffffffffffffffffe0 0x3600000000000000000000000000000 0x2800000000000000000000000000000 0x2200000000000000000000000000000 := by
  apply split (p:=117) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h381
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h383 : ¬Fits 121 0x1fffffffffffffffffffffffffffff0 0x3600000000000000000000000000000 0x2800000000000000000000000000000 0x2000000000000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h280
  · intro e0 bit; exact h331
  · intro e0 e1 bit; exact h382
private theorem h384 : ¬Fits 121 0x1efffffffffffffffffffffffffff10 0x31e78c0000000000000000000000000 0x2d00000000000000000000000000000 0x2000000000000000000000000000020 := by
  exact walk_sound 114 _ _ _ _ 0x374040fa23e2463a4870c89204d0a9129110c20a11b4264472c42591a11e44d25725091d3e5119c1489c9126c9c3c3224436764982c303501b248159b1a4ce201e7cd0f24b8e8466cc80936d0c286c5868e306d31552e4a94388469f2a50423625c52b4e95ca01825592306da18208d19150e48135c598992ee4d134c79096727070b 0 (by decide +kernel) 121
private theorem h385 : ¬Fits 121 0x1efffffffffffffffffffffffffff10 0x31c6000000000000000000000000000 0x2d5a000000000000000000000000000 0x2000000000000000000000000000020 := by
  exact walk_sound 114 _ _ _ _ 0x3a846a374385176269d8a202939f665471c687920d54ed22108a51973488b8e327ca8f568050d1621225107db951e5173872f13a22cb93163c58c1716d52955074a94483cd241c857182a284b020ecd184a9480e4c6d318283c4045664c24268101428c4a8e1a8d4104649c90262dc1230891934e3dd161a992322a4d59a4295536302848c 0 (by decide +kernel) 121
private theorem h386 : ¬Fits 121 0x1ebfffffffffffffffffffffffffd00 0x33dfef3000000000000000000000000 0x2d000000000000000000000000000b4 0x2040000000000000000000000000020 := by
  exact walk_sound 111 _ _ _ _ 0x6270b27208958c38d098f148100e406490c4e6078f744450b5a68ca8207d28c26a0d0e22e0f9534e8a11446c71d6c4090b108dc1f387d69f2ce8d0d 0 (by decide +kernel) 121
private theorem h387 : ¬Fits 121 0x1ebfffffffffffffffffffffffffd00 0x33de600000000000000000000000000 0x2d168000000000000000000000000b4 0x2040000000000000000000000000020 := by
  exact walk_sound 111 _ _ _ _ 0xecf90348898b76788a2404868f5668c1e4e2c8a236490ba26288085a78a26209120d2e98c901e84ea61e8dd1314a8e3a463858c 0 (by decide +kernel) 121
private theorem h388 : ¬Fits 121 0x1ebfffffffffffffffffffffffffd00 0x33de600000000000000000000000000 0x2d000000000000000000000000000b4 0x2050200000000000000000000000020 := by
  exact walk_sound 111 _ _ _ _ 0x3a3a40da4223979e329118d1c31038425539a56607111071aa632a112c264872324a4c9328b4b3a203868b 0 (by decide +kernel) 121
private theorem h389 : ¬Fits 121 0x1ebffffffffffffffffffffffffff00 0x33de600000000000000000000000000 0x2d000000000000000000000000000b4 0x2040000000000000000000000000020 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h386
  · intro e0 bit; exact h387
  · intro e0 e1 bit; exact h388
private theorem h390 : ¬Fits 121 0x1ebffffffffffffffffffffffffff00 0x31c6000000000000000000000000000 0x2d000000000000000000000000000b4 0x2244000000000000000000000000022 := by
  exact walk_sound 112 _ _ _ _ 0x1c3778dd21416e9015427870f189cd964e4ce9b3484d121c345393c44f9f1848e23226de142034fa21884d0e2488e8e48e88901a284b948454243e7450e208928b46ec88a208db911c3cd1f268cd3926286244829e131a753973ee8c3c382c488 0 (by decide +kernel) 121
private theorem h391 : ¬Fits 121 0x1ebffffffffffffffffffffffffff10 0x31c6000000000000000000000000000 0x2d000000000000000000000000000b4 0x2040000000000000000000000000020 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h389
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h390
private theorem h392 : ¬Fits 121 0x1efffffffffffffffffffffffffff10 0x31c6000000000000000000000000000 0x2d00000000000000000000000000000 0x2040000000000000000000000000020 := by
  apply split (p:=114) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h391
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h393 : ¬Fits 121 0x1efffffffffffffffffffffffffff90 0x31c6000000000000000000000000000 0x2d00000000000000000000000000000 0x2000000000000000000000000000020 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h384
  · intro e0 bit; exact h385
  · intro e0 e1 bit; exact h392
private theorem h394 : ¬Fits 121 0x1e7fffffffffffffffffffffffffe90 0x31b1800000000000000000000000000 0x2db4000000000000000000000000000 0x2000000000000000000000000000060 := by
  exact walk_sound 113 _ _ _ _ 0x3cd4a0458ccfa24c48da41e3451262699a54054db9424c699709ca1f784c88b5458db64c3d0b82ea1e3a1e507363c4d1943a8469d4a34221784060f6c3cd232481d143eccb0c1a1dd9e2e813121e8ce1338f0a8e18ed2933ee8b120e28db94059023223d1a0229991626350a22089e0d149d9941895c250871999188d99678306877694c2364508935e792ad403c589 0 (by decide +kernel) 121
private theorem h395 : ¬Fits 121 0x1e7fffffffffffffffffffffffffe90 0x3180000000000000000000000000000 0x2dbdb40000000000000000000000000 0x2000000000000000000000000000060 := by
  exact walk_sound 113 _ _ _ _ 0x133940884923e6cc1f646878e3cdd114728cea32228da72495c98262c38e3a805203a2882338508094ce498e1e752166cc193470f1c98208c5a230505170e30f21126138a44dcb8b42ad00a1659b9b6e2c80c2c6cb9c1ee942846757ac2c7561d2c5c8ba5e9491d4e4053c4c807205884c127664e36286d810143898d 0 (by decide +kernel) 121
private theorem h396 : ¬Fits 121 0x1e5fffffffffffffffffffffffffe10 0x318000000000000000000000000018c 0x2dff680000000000000000000000000 0x2020000000000000000000000000060 := by
  exact walk_sound 111 _ _ _ _ 0xd50124c34e1f202d0201274eba1a3c8b93869197585080b44a082372e880d0890bb92c41134223448c4658ca324a9c971e9d1b946950394c492a612315b82c44a3972a4d1418e4d11463079f40490352e3483b464cf8f446ca0d4c4149b1c7db121e3058a 0 (by decide +kernel) 121
private theorem h397 : ¬Fits 121 0x1e5fffffffffffffffffffffffffe10 0x318000000000000000000000000018c 0x2db4000000000000000000000000000 0x2060400000000000000000000000060 := by
  exact walk_sound 111 _ _ _ _ 0x374e5519f7684aa1426060b6e6dcba4230ea3163dda538908a1183470478989af3860f9a1c305bb3a551a520a1317545070c1ad9c22223db192e8c98c707cf8e22d8e96488871016dce9742f080e40f099e665068b18104bb4a50fa118616971c48b9e308d28c168521246dcb8c1c1108b3a94895423d39c203501d246939976f058f1c25c2228ccd133cccb3c183458a 0 (by decide +kernel) 121
private theorem h398 : ¬Fits 121 0x1e5fffffffffffffffffffffffffe90 0x318000000000000000000000000018c 0x2db4000000000000000000000000000 0x2020000000000000000000000000060 := by
  apply split (p:=7) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h396
  · intro e0 e1 bit; exact h397
private theorem h399 : ¬Fits 121 0x1e7fffffffffffffffffffffffffe90 0x3180000000000000000000000000000 0x2db4000000000000000000000000000 0x2020000000000000000000000000060 := by
  apply split (p:=113) (by decide)
  · intro bit; exact h398
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h400 : ¬Fits 121 0x1e7ffffffffffffffffffffffffff90 0x3180000000000000000000000000000 0x2db4000000000000000000000000000 0x2000000000000000000000000000060 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h394
  · intro e0 bit; exact h395
  · intro e0 e1 bit; exact h399
private theorem h401 : ¬Fits 121 0x1efffffffffffffffffffffffffff90 0x3180000000000000000000000000000 0x2db4000000000000000000000000000 0x2000000000000000000000000000020 := by
  apply split (p:=115) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h400
private theorem h402 : ¬Fits 121 0x1e7ffffffffffffffffffffffffff00 0x33ff300000000000000000000000000 0x2d0000000000000000000000000005a 0x2080000000000000000000000000020 := by
  exact walk_sound 112 _ _ _ _ 0x1e20424199724906915670c22483481f3e3ceb9283448a6494b24428850f3c8c81f5a5c789249529b1c40c2b34f070f1031c2c34586204244823206939342dde111e3521236909a53694c121edcf96407878c3cc8a391a4040a22711974af0a966880b2544311251a20509526d71a108de171838d3a4679e19787c90b 0 (by decide +kernel) 121
private theorem h403 : ¬Fits 121 0x1e7ffffffffffffffffffffffffff00 0x3398000000000000000000000000000 0x2d5a00000000000000000000000005a 0x2080000000000000000000000000020 := by
  exact walk_sound 112 _ _ _ _ 0x3738512102a88ab52c385a03e410381c446a63c4db1d3e58c3a445908e4e64a0f18e53a52668f934cf098b18e0d9438bcd8f408c71b585880b1a25c3b2aa0a3b44552362e306b130551bc2a44d9b2e696151e344394244cb72c4100e3a8c8a21c9cd101691e1844f090b109cdb2303d295764c73c283048a 0 (by decide +kernel) 121
private theorem h404 : ¬Fits 121 0x1e7fffffffffffffffffffffffffe00 0x33bb980000000000000000000000000 0x2d0000000000000000000000000005a 0x20c1000000000000000000000000020 := by
  exact walk_sound 111 _ _ _ _ 0xe5090369080e5454d15586498f367caa22cb0b8e189100e4ae8b0f12299232c79d141c8d1094ee4a8e186131236b0c0f464cf3a443450b 0 (by decide +kernel) 121
private theorem h405 : ¬Fits 121 0x1e7fffffffffffffffffffffffffe00 0x3398000000000000000000000000000 0x2d2d00000000000000000000000005a 0x20c1000000000000000000000000020 := by
  exact walk_sound 111 _ _ _ _ 0x394a59b213481d931630c98387dc111685b911839ca32229e1b2e9520f1c94eb330405a536d4c903eccfa31a31d8b4e50509 0 (by decide +kernel) 121
private theorem h406 : ¬Fits 121 0x1e7fffffffffffffffffffffffffe00 0x3398000000000000000000000000000 0x2d0000000000000000000000000005a 0x20e1c10000000000000000000000020 := by
  exact walk_sound 111 _ _ _ _ 0x1c9a5085cb3325c4b7364cc9f20245a638591911ed11124688a916648d222288db32c50609747ca1c30685a142390bc282c60d72d4e921cd4c9348387b64a511bb26445ba425d0202c3d09d2265897209133b2230589727ca2344248aa2a5d20e406d811202459b40611a140404a54e25c3c242c60a 0 (by decide +kernel) 121
private theorem h407 : ¬Fits 121 0x1e7ffffffffffffffffffffffffff00 0x3398000000000000000000000000000 0x2d0000000000000000000000000005a 0x20c1000000000000000000000000020 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h404
  · intro e0 bit; exact h405
  · intro e0 e1 bit; exact h406
private theorem h408 : ¬Fits 121 0x1e7ffffffffffffffffffffffffff80 0x3398000000000000000000000000000 0x2d0000000000000000000000000005a 0x2080000000000000000000000000020 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h402
  · intro e0 bit; exact h403
  · intro e0 e1 bit; exact h407
private theorem h409 : ¬Fits 121 0x1e7fffffffffffffffffffffffffb80 0x318c600000000000000000000000000 0x2d0000000000000000000000000005a 0x2288000000000000000000000000022 := by
  exact walk_sound 112 _ _ _ _ 0xe5e1d2a35a972a992911ce4f943660a8e3868c1d5a5c80918e9215448870b346ce1b745c70c7274a19625c81d66588bc1c3c4885260a193c409992a70fba28407343e58eba28412a216f080d127d4903af0a8f6a44da6462461646f07104a8d3b94450407 0 (by decide +kernel) 121
private theorem h410 : ¬Fits 121 0x1e7fffffffffffffffffffffffffb80 0x3180000000000000000000000000000 0x2d0b40000000000000000000000005a 0x2288000000000000000000000000022 := by
  exact walk_sound 112 _ _ _ _ 0x1b3934547b944486a72031b9c2875a16247529442eca8c1039c22248caaa304482148410982c212b62638607706cc1c3e408b73a5d11f624468b0ef1090468458c2c91d911a2102124e5bbc32888a6363c6976a84a383c445a546886241e9cd0d0e41b1f229cf0d1695e121e20709 0 (by decide +kernel) 121
private theorem h411 : ¬Fits 121 0x1e7fffffffffffffffffffffffffb80 0x3180000000000000000000000000000 0x2d0000000000000000000000000005a 0x2288a20000000000000000000000022 := by
  exact walk_sound 112 _ _ _ _ 0x382c5cc204068e37387c61140744261298a17163c9b838844907474c1f764c48f1add2134488492367ca9f20a8b0c2420c1f2a79212109929652608873c7092470443a16a4c4091af139448886103074a9f784888b3a7859e3c2c6204834ebb24203a1442c83c243c48e 0 (by decide +kernel) 121
private theorem h412 : ¬Fits 121 0x1e7ffffffffffffffffffffffffff80 0x3180000000000000000000000000000 0x2d0000000000000000000000000005a 0x2288000000000000000000000000022 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h409
  · intro e0 bit; exact h410
  · intro e0 e1 bit; exact h411
private theorem h413 : ¬Fits 121 0x1e7ffffffffffffffffffffffffff90 0x3180000000000000000000000000000 0x2d0000000000000000000000000005a 0x2080000000000000000000000000020 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h408
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h412
private theorem h414 : ¬Fits 121 0x1efffffffffffffffffffffffffff90 0x3180000000000000000000000000000 0x2d00000000000000000000000000000 0x2080000000000000000000000000020 := by
  apply split (p:=115) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h413
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h415 : ¬Fits 121 0x1efffffffffffffffffffffffffffd0 0x3180000000000000000000000000000 0x2d00000000000000000000000000000 0x2000000000000000000000000000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h393
  · intro e0 bit; exact h401
  · intro e0 e1 bit; exact h414
private theorem h416 : ¬Fits 121 0x1ffffffffffffffffffffffffffffd0 0x3180000000000000000000000000000 0x2d00000000000000000000000000000 0x2000000000000000000000000000000 := by
  apply split (p:=116) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h415
private theorem h417 : ¬Fits 121 0x1f9fffffffffffffffffffffffffc50 0x3078783000000000000000000000000 0x2d68000000000000000000000000000 0x2000000000000000000000000000180 := by
  exact walk_sound 112 _ _ _ _ 0x6084ca2324c923686cf2170487917260b201874d981a95e1a76e470f446159936adc945aed1a56a6488a 0 (by decide +kernel) 121
private theorem h418 : ¬Fits 121 0x1f9fffffffffffffffffffffffffc50 0x3070600000000000000000000000000 0x2d7eb40000000000000000000000000 0x2000000000000000000000000000180 := by
  exact walk_sound 112 _ _ _ _ 0x85d8a742cf28143cdab4cb9db450607aa4670e1c2a4c6184084ca03834c0f3e68fb12630890 0 (by decide +kernel) 121
private theorem h419 : ¬Fits 121 0x1f9fffffffffffffffffffffffffc50 0x3070600000000000000000000000000 0x2d68000000000000000000000000000 0x2010000000000000000000000000180 := by
  exact walk_sound 112 _ _ _ _ 0xe1a202a2db12328c88c6e7c91d46385a632d4b121835d2322e0c97489058c1ad8e98468460d3670a1f685c60b1c11c1f2e8510e187510e3ad0a8c167cf103ad0b0b36d8a371e3068a20e4fa41c49a9b2e7db941c2db9b2e51b162489c141631a9336810101889b151e8dd9142d4b0e3a89a23163453b3c5911a2c44f281c69e12282db9f2a85e131c7130c3cf080d5885a232c28206 0 (by decide +kernel) 121
private theorem h420 : ¬Fits 121 0x1f9fffffffffffffffffffffffffe50 0x3070600000000000000000000000000 0x2d68000000000000000000000000000 0x2000000000000000000000000000180 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h417
  · intro e0 bit; exact h418
  · intro e0 e1 bit; exact h419
private theorem h421 : ¬Fits 121 0x1f9fffffffffffffffffffffffffe50 0x3060000000000000000000000000000 0x2d6d680000000000000000000000000 0x2000000000000000000000000000180 := by
  exact walk_sound 113 _ _ _ _ 0x1a9b22791121cc4c953e8879208dd3944cbdd941e2cd113a94a23269ce8d4ad498b243179c349d20c4869d9026813386e50d9d705cca73e307255095c8c1a79c930c3c8894c80ca41e7d59f262cd3a3281c131a30d283a31d9650e131e68c98953a9d02d5854e1474888b8464503b483c72d3874fa43a545af384cda83a69d8470952b7262c90a 0 (by decide +kernel) 121
private theorem h422 : ¬Fits 121 0x1f9ffffffffffffffffffffffffff50 0x3060000000000000000000000000000 0x2d68000000000000000000000000000 0x2000000000000000000000000000180 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h420
  · intro e0 bit; exact h421
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h423 : ¬Fits 121 0x1fdffffffffffffffffffffffffff50 0x3060000000000000000000000000000 0x2d68000000000000000000000000000 0x2000000000000000000000000000100 := by
  apply split (p:=114) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h422
private theorem h424 : ¬Fits 121 0x1ffffffffffffffffffffffffffff50 0x3060000000000000000000000000000 0x2d68000000000000000000000000000 0x2000000000000000000000000000000 := by
  apply split (p:=113) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h423
private theorem h425 : ¬Fits 121 0x1ffffffffffffffffffffffffffbf50 0x3000c00000000000000000000000000 0x2d7ad00000000000000000000000000 0x2000000000000000000000000000000 := by
  exact walk_sound 115 _ _ _ _ 0xda21a8500b14510b922412b824ad5a446d5da82028432345469b482840c5e6cb284c305863a889a20849088705c528522c339709939a32612976e9cc354460bb33c505096cd888a0c104943a650ba767cf3a3a7ce9652e491d2a25b0456b5dbc744480f 0 (by decide +kernel) 121
private theorem h426 : ¬Fits 121 0x1ffffffffffffffffffffffffffbf50 0x3000000000000000000000000000000 0x2d7af5eb40000000000000000000000 0x2000000000000000000000000000000 := by
  exact walk_sound 115 _ _ _ _ 0xf1a3cca850d8b1a2a211a23ac58133289d9f3c6caaf5248c172cd153250bc79f3c7543a682c3355c3c42d305cb112a690ba2a69e1f4278e9c 0 (by decide +kernel) 121
private theorem h427 : ¬Fits 121 0x1ffffffffffffffffffffffffffbf50 0x3000000000000000000000000000000 0x2d7ad00000000000000000000000000 0x2000800000000000000000000000000 := by
  exact walk_sound 115 _ _ _ _ 0x1b2e64434626cb09608cb8a3e697bc4664fac4c605952cadc1b329d79b341062e5a7979f3aa511c627479e3ee19b84a849a03ec4b2d608d03636693251824922429c314429448a084480d 0 (by decide +kernel) 121
private theorem h428 : ¬Fits 121 0x1ffffffffffffffffffffffffffff50 0x3000000000000000000000000000000 0x2d7ad00000000000000000000000000 0x2000000000000000000000000000000 := by
  apply split (p:=14) (by decide)
  · intro bit; exact h425
  · intro e0 bit; exact h426
  · intro e0 e1 bit; exact h427
private theorem h429 : ¬Fits 121 0x1fbfffffffffffffffffffffffffd10 0x30180000000000000000000000000c0 0x2dfda00000000000000000000000000 0x2040000000000000000000000000000 := by
  exact walk_sound 113 _ _ _ _ 0x1740593a5406ca081ad069b424531a664868b089939052c5d901085d941630fbb32dcf1d2c7162830a54105078a24304c5911ce941440707a33c3880c406081e703c8a444d8a0e1aed1902694b2a2e3c89a3a40db030310b728ddd8b1c3420a 0 (by decide +kernel) 121
private theorem h430 : ¬Fits 121 0x1fbfffffffffffffffffffffffffd10 0x30000000000000000000000000000c0 0x2dfffed000000000000000000000000 0x2040000000000000000000000000000 := by
  exact walk_sound 113 _ _ _ _ 0xa53963a8cb903c89d18228d2263c41b3a4064fb63e9899e445d1262098e8d10105a43c7cb974a690992634612 0 (by decide +kernel) 121
private theorem h431 : ¬Fits 121 0x1fbfffffffffffffffffffffffffd10 0x30000000000000000000000000000c0 0x2dfda00000000000000000000000000 0x2050200000000000000000000000000 := by
  exact walk_sound 113 _ _ _ _ 0x9db2d3a554211a30f1e2a4199a368dd941a98f3a2e3879d6a7cba32094f151c78c9f2c6571a36adcba606488c1640788 0 (by decide +kernel) 121
private theorem h432 : ¬Fits 121 0x1fbffffffffffffffffffffffffff10 0x30000000000000000000000000000c0 0x2dfda00000000000000000000000000 0x2040000000000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h429
  · intro e0 bit; exact h430
  · intro e0 e1 bit; exact h431
private theorem h433 : ¬Fits 121 0x1fbfffffffffffffffffffffffffb10 0x300c0000000000000000000000000c0 0x2d68000000000000000000000000000 0x20c1000000000000000000000000000 := by
  exact walk_sound 113 _ _ _ _ 0x1c373c6101f1c619172220e1d226db11206949d6460888128509242ec88842ec9094cc93a31a31c3a1e9d2906c788274a3cf372e344224a79c0e7234409182dab6225c7b7345120f1ae4f913ad8b151cd0c973c6098d347491c6a448094c89422126da1026305b8662dc0e6c8088f6878a2520d0b1c36d4b8e18aca99483d1362a384b64649037243929b6c608094e91a9d1a2c404 0 (by decide +kernel) 121
private theorem h434 : ¬Fits 121 0x1fbfffffffffffffffffffffffffb10 0x30000000000000000000000000000c0 0x2d6b5a0000000000000000000000000 0x20c1000000000000000000000000000 := by
  exact walk_sound 113 _ _ _ _ 0x42e508d38a4b10465d19048d8c0b2260f1740c0c924e8c9aa625472154ccb1d44859a5442468c 0 (by decide +kernel) 121
private theorem h435 : ¬Fits 121 0x1fbfffffffffffffffffffffffffb10 0x30000000000000000000000000000c0 0x2d68000000000000000000000000000 0x20c9304000000000000000000000000 := by
  exact walk_sound 113 _ _ _ _ 0x20d5e214461a222a8120e2e7dc262688d181ce5b17343871a365c8364244f0c40449081e7dcaa4044fa52840fa62a9cdb82c40789 0 (by decide +kernel) 121
private theorem h436 : ¬Fits 121 0x1fbffffffffffffffffffffffffff10 0x30000000000000000000000000000c0 0x2d68000000000000000000000000000 0x20c1000000000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h433
  · intro e0 bit; exact h434
  · intro e0 e1 bit; exact h435
private theorem h437 : ¬Fits 121 0x1fbffffffffffffffffffffffffff50 0x30000000000000000000000000000c0 0x2d68000000000000000000000000000 0x2040000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h432
  · intro e0 e1 bit; exact h436
private theorem h438 : ¬Fits 121 0x1ffffffffffffffffffffffffffff50 0x3000000000000000000000000000000 0x2d68000000000000000000000000000 0x2040000000000000000000000000000 := by
  apply split (p:=114) (by decide)
  · intro bit; exact h437
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h439 : ¬Fits 121 0x1ffffffffffffffffffffffffffffd0 0x3000000000000000000000000000000 0x2d68000000000000000000000000000 0x2000000000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h424
  · intro e0 bit; exact h428
  · intro e0 e1 bit; exact h438
private theorem h440 : ¬Fits 121 0x1e3fffffffffffffffffffffffffd00 0x30f9f0c000000000000000000000030 0x2fd0000000000000000000000000000 0x21000000000000000000000000000c6 := by
  exact walk_sound 110 _ _ _ _ 0x1c2426dcc17387071016a11956c5888e4835d911631b98287910e1694d362c3862638d498e34d4c3c163c6885478b9b2a5092240610382c2062f2a5c8a43660e2024f0988167d18f427088b3e74612744071a3a50cb136310a4188d7962620fb72861da1766868a 0 (by decide +kernel) 121
private theorem h441 : ¬Fits 121 0x1e3fffffffffffffffffffffffffd00 0x30e1800000000000000000000000030 0x2fd7e80000000000000000000000000 0x21000000000000000000000000000c6 := by
  exact walk_sound 110 _ _ _ _ 0x9a154791ab305922316406b8404539e164142632a4b9314395a72c98f8c22d8d162cbcc91165cf93467868b2cc8ab72048508 0 (by decide +kernel) 121
private theorem h442 : ¬Fits 121 0x1e3fffffffffffffffffffffffffd00 0x30e1800000000000000000000000030 0x2fd0000000000000000000000000000 0x21108000000000000000000000000c6 := by
  exact walk_sound 110 _ _ _ _ 0x6cdcf1616e119018f1191467c6101ad4a17464122042485204430e352c4c58e 0 (by decide +kernel) 121
private theorem h443 : ¬Fits 121 0x1e3ffffffffffffffffffffffffff00 0x30e1800000000000000000000000030 0x2fd0000000000000000000000000000 0x21000000000000000000000000000c6 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h440
  · intro e0 bit; exact h441
  · intro e0 e1 bit; exact h442
private theorem h444 : ¬Fits 121 0x1e3ffffffffffffffffffffffffff00 0x30c0000000000000000000000000030 0x2fdfa00000000000000000000000000 0x21000000000000000000000000000c6 := by
  exact walk_sound 111 _ _ _ _ 0x1bac346c835444d0a626285b53c512a510291a11079c951e2c61b4254aa52cc4a0b1894724167dc951e292221671b151891b28443840d5064c164e451125c5488c408842444486226c4c70d2ee4e38726cd1e70f10241a45d1f228900e1829b9a24b130c465ccba223458f70b4e1514792111e890202485e1118415182c989232694d121aa13125a606915069b0d2030589 0 (by decide +kernel) 121
private theorem h445 : ¬Fits 121 0x1e3ffffffffffffffffffffffffff80 0x30c0000000000000000000000000030 0x2fd0000000000000000000000000000 0x21000000000000000000000000000c6 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h443
  · intro e0 bit; exact h444
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h446 : ¬Fits 121 0x1ebffffffffffffffffffffffffff80 0x30c0000000000000000000000000030 0x2fd0000000000000000000000000000 0x2100000000000000000000000000084 := by
  apply split (p:=115) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h445
private theorem h447 : ¬Fits 121 0x1efffffffffffffffffffffffffff80 0x30c0000000000000000000000000030 0x2fd0000000000000000000000000000 0x2100000000000000000000000000000 := by
  apply split (p:=114) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h446
private theorem h448 : ¬Fits 121 0x1effffffffffffffffffffffffffb80 0x300c000000000000000000000000030 0x2fff400000000000000000000000000 0x2100000000000000000000000000000 := by
  exact walk_sound 113 _ _ _ _ 0xe11973a6899464608892a7881f324c72376446073a9881f783c72532dc80764e888c1065b9e64ed2a52c69c2026a961f1c4918e368489a2e608081ad9290209d39c10348ae245d1a412392964e6478d0e88f114270808504129c1e1d2bc7048cbc26e5d87103460b 0 (by decide +kernel) 121
private theorem h449 : ¬Fits 121 0x1effffffffffffffffffffffffffb80 0x3000000000000000000000000000030 0x2fffffd000000000000000000000000 0x2100000000000000000000000000000 := by
  exact walk_sound 113 _ _ _ _ 0x4a94b272470eb8304d42a483dc3836710344a55196482c7a048312a92c54814 0 (by decide +kernel) 121
private theorem h450 : ¬Fits 121 0x1effffffffffffffffffffffffffb80 0x3000000000000000000000000000030 0x2fff400000000000000000000000000 0x2108400000000000000000000000000 := by
  exact walk_sound 113 _ _ _ _ 0x99e2316707b13c7071e7098d1d3e50d182a4038c40e50943870a8c46848a05c5c90d10ace983a946115494b2e2e4869d445d71826a99154c9d81946e1abc0e3c709 0 (by decide +kernel) 121
private theorem h451 : ¬Fits 121 0x1efffffffffffffffffffffffffff80 0x3000000000000000000000000000030 0x2fff400000000000000000000000000 0x2100000000000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h448
  · intro e0 bit; exact h449
  · intro e0 e1 bit; exact h450
private theorem h452 : ¬Fits 121 0x1e6fffffffffffffffffffffffffd00 0x3078300000000000000000000000070 0x2fd0000000000000000000000000000 0x2184000000000000000000000000218 := by
  exact walk_sound 110 _ _ _ _ 0x6cdcd921cd8b173c8078c149ca18424921a565c78a1ac08114c48ca3188d0111c88bbb2a28e36204468b70f108d22d0c17387490e18d4e16468470a449079d763c50c3e74922724878d686ca26324c69b4a38db92c34623423508d76307373658b392a38f333028ba24078736323c588 0 (by decide +kernel) 121
private theorem h453 : ¬Fits 121 0x1e6fffffffffffffffffffffffffd00 0x3018000000000000000000000000070 0x2fdfa00000000000000000000000000 0x2184000000000000000000000000218 := by
  exact walk_sound 110 _ _ _ _ 0xecf993c80720344c6884264a9f665468f48887a336306a2447d1b7404511f2030b0b 0 (by decide +kernel) 121
private theorem h454 : ¬Fits 121 0x1e6fffffffffffffffffffffffffd00 0x3018000000000000000000000000070 0x2fd0000000000000000000000000000 0x21c708000000000000000000000021c := by
  exact walk_sound 110 _ _ _ _ 0x1aa44c819993069018188d21614d9112448070c20cce943470d937084b21744088a6e809213e486a344491b72e4470b687cc262eacb101e94b362838fb324446364c3cc0d3a8c7926a40ba11e8cd352a3c70c70787a51a808bb263929c2c44614744d9901e28588 0 (by decide +kernel) 121
private theorem h455 : ¬Fits 121 0x1e6fffffffffffffffffffffffffd80 0x3018000000000000000000000000070 0x2fd0000000000000000000000000000 0x2184000000000000000000000000218 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h452
  · intro e0 bit; exact h453
  · intro e0 e1 bit; exact h454
private theorem h456 : ¬Fits 121 0x1e7fffffffffffffffffffffffffd80 0x3018000000000000000000000000070 0x2fd0000000000000000000000000000 0x2184000000000000000000000000000 := by
  apply split (p:=112) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h455
private theorem h457 : ¬Fits 121 0x1e7fffffffffffffffffffffffffd80 0x3000000000000000000000000000070 0x2fd7e80000000000000000000000000 0x2184000000000000000000000000000 := by
  exact walk_sound 112 _ _ _ _ 0x2849c2346308b43c48f3824406a540a082038eca941cd11924e6898e48b1d951e6cda040addb868e939d307058a 0 (by decide +kernel) 121
private theorem h458 : ¬Fits 121 0x1e7fffffffffffffffffffffffffd80 0x3000000000000000000000000000070 0x2fd0000000000000000000000000000 0x2194c20000000000000000000000000 := by
  exact walk_sound 112 _ _ _ _ 0xad2b83c88e3b4669a9d3c392231c488b14a54e9b3040e9e268d9152031c353a5453a4a4c5b8444d2b53a4858e6a8092244388224a28bb530407871ac10114c8520a208459c48451a022286384844eb52e48f9c269d7132828688 0 (by decide +kernel) 121
private theorem h459 : ¬Fits 121 0x1e7ffffffffffffffffffffffffff80 0x3000000000000000000000000000070 0x2fd0000000000000000000000000000 0x2184000000000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h456
  · intro e0 bit; exact h457
  · intro e0 e1 bit; exact h458
private theorem h460 : ¬Fits 121 0x1efffffffffffffffffffffffffff80 0x3000000000000000000000000000030 0x2fd0000000000000000000000000000 0x2184000000000000000000000000000 := by
  apply split (p:=115) (by decide)
  · intro bit; exact h459
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h461 : ¬Fits 121 0x1efffffffffffffffffffffffffffc0 0x3000000000000000000000000000030 0x2fd0000000000000000000000000000 0x2100000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h447
  · intro e0 bit; exact h451
  · intro e0 e1 bit; exact h460
private theorem h462 : ¬Fits 121 0x1eefffffffffffffffffffffffffd80 0x30d8600000000000000000000000030 0x2d000000000000000000000000002d0 0x2310000000000000000000000000000 := by
  exact walk_sound 112 _ _ _ _ 0xe591c2441290369c90e6468c1638607243e38ead2a4450c7268c2044386183450da82e4869d4a30f332834d3326dc80e142d1ba4c50c1d2865915202d0a42a88f8c1089d941e29aa326c8e98388088a18793134629d11182d20e34909a31e94c131491c167848608449459f784c71c4a6103c2a2d19e2459b15722058a50dcf394444687 0 (by decide +kernel) 121
private theorem h463 : ¬Fits 121 0x1eefffffffffffffffffffffffffd80 0x3018000000000000000000000000030 0x2d000000000000000000000000002d0 0x239c400000000000000000000000000 := by
  exact walk_sound 112 _ _ _ _ 0x1e3932791202a69d1f1a34fa516390251a8d0a01a2c7887460f8d22c0d122cbcc131c949184a38f3634351a318850b8223440b0ee5294208d18d2261291408860742f0a901c888193e30f1b203529f1869d141a3d1a51c91e3a20311b724f1d0f1a1c40a 0 (by decide +kernel) 121
private theorem h464 : ¬Fits 121 0x1eefffffffffffffffffffffffffdc0 0x3018000000000000000000000000030 0x2d000000000000000000000000002d0 0x2310000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h462
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h463
private theorem h465 : ¬Fits 121 0x1effffffffffffffffffffffffffdc0 0x3018000000000000000000000000030 0x2d00000000000000000000000000000 0x2310000000000000000000000000000 := by
  apply split (p:=112) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h464
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h466 : ¬Fits 121 0x1effffffffffffffffffffffffffdc0 0x3000000000000000000000000000030 0x2d16800000000000000000000000000 0x2310000000000000000000000000000 := by
  exact walk_sound 114 _ _ _ _ 0x1d56e1a212439695347cd95223551f2e949253aacb121c294102c989a232b0b931e949ae2a44da83891c1120305af5255422184d2a3487458f4a75d951840f203284e9852a5c223c85b27248528720e0c913a8c712185509b40405b83298c38445dba12ca4b8b2439c222888e0f268871a4655419585c70b0ce0e994ae490f48e4b0b0e28688 0 (by decide +kernel) 121
private theorem h467 : ¬Fits 121 0x1effffffffffffffffffffffffffdc0 0x3000000000000000000000000000030 0x2d00000000000000000000000000000 0x2311880000000000000000000000000 := by
  exact walk_sound 114 _ _ _ _ 0x56a5d9d3e54c9b3c78f9c3e8cf19326cb1b565c6112a698a124ed01a1cf12133a60a101e68e903e787123c80a8e764888c7419d0a648cb0e7088a1938412260c3c38b7080b163e5989a22546396e94a0e3e94826468d20c0c29022208d0b6263c5af384902124290192a453a524bcb8c44e480f161c40d 0 (by decide +kernel) 121
private theorem h468 : ¬Fits 121 0x1efffffffffffffffffffffffffffc0 0x3000000000000000000000000000030 0x2d00000000000000000000000000000 0x2310000000000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h465
  · intro e0 bit; exact h466
  · intro e0 e1 bit; exact h467
private theorem h469 : ¬Fits 121 0x1efffffffffffffffffffffffffffd0 0x3000000000000000000000000000030 0x2d00000000000000000000000000000 0x2100000000000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h461
  · intro e0 e1 bit; exact h468
private theorem h470 : ¬Fits 121 0x1ffffffffffffffffffffffffffffd0 0x3000000000000000000000000000000 0x2d00000000000000000000000000000 0x2100000000000000000000000000000 := by
  apply split (p:=116) (by decide)
  · intro bit; exact h469
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h471 : ¬Fits 121 0x1fffffffffffffffffffffffffffff0 0x3000000000000000000000000000000 0x2d00000000000000000000000000000 0x2000000000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h416
  · intro e0 bit; exact h439
  · intro e0 e1 bit; exact h470
private theorem h472 : ¬Fits 121 0x1fffffffffffffffffffffffffffd80 0x33dfef3000000000000000000000000 0x2800000000000000000000000000000 0x2400000000000000000000000000000 := by
  exact walk_sound 114 _ _ _ _ 0x189f2a8910e246141c3c3c623784c7112ce11913a9cb073898b1a687060a36845915870624784878d50592a27284d3c3af1010 0 (by decide +kernel) 121
private theorem h473 : ¬Fits 121 0x1fffffffffffffffffffffffffffd80 0x33de600000000000000000000000000 0x2814000000000000000000000000000 0x2400000000000000000000000000000 := by
  exact walk_sound 114 _ _ _ _ 0x9db3434488292c693a620352953294a2232a0b951a311bc4250f221a79e1314412253ae0a8d42e49901c1d8202a9900c1e7920f44e48900e911251c91e132228e251470d0d1c9dc9218e4f1044d889330810a64450588 0 (by decide +kernel) 121
private theorem h474 : ¬Fits 121 0x1fffffffffffffffffffffffffffd80 0x33de600000000000000000000000000 0x2800000000000000000000000000000 0x2412000000000000000000000000000 := by
  exact walk_sound 114 _ _ _ _ 0x1e26186c71f50488167690aa5785870d46ed2953678b0f3a84926764c88e1095c22287d00e24b0e101e6518f3e589112aa12ab225058838708214a3859d78586a92cc8fb94030507 0 (by decide +kernel) 121
private theorem h475 : ¬Fits 121 0x1ffffffffffffffffffffffffffff80 0x33de600000000000000000000000000 0x2800000000000000000000000000000 0x2400000000000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h472
  · intro e0 bit; exact h473
  · intro e0 e1 bit; exact h474
private theorem h476 : ¬Fits 121 0x1f7ffffffffffffffffffffffffff00 0x33ff300000000000000000000000000 0x28a0000000000000000000000000000 0x2400000000000000000000000000048 := by
  exact walk_sound 113 _ _ _ _ 0x1e22ed69b383959d2c60d1622249b84661214506090c14aca9b3a74a0e5090aa830485292ab898f30acab91c4058d6c88b25483c91e484913a243049f4e3cf90486478938dc8b7203859832e539642845a54240509447c723705049448e490a1870f393671d997268688 0 (by decide +kernel) 121
private theorem h477 : ¬Fits 121 0x1f7ffffffffffffffffffffffffff00 0x3398000000000000000000000000000 0x28f1400000000000000000000000000 0x2400000000000000000000000000048 := by
  exact walk_sound 113 _ _ _ _ 0x373e312a0204d1261689a942238fa61c7120e1090a1e10859941a417392ab529f6ae118f44dcd9024bca94345cc115a4cc12546ca0c5054c9a6460a1c4a390ad2a4c60814dce93347cba43c20510585cb244a48ea71c555181e2859e4a5d039283928d4c649165065c8d1e28609 0 (by decide +kernel) 121
private theorem h478 : ¬Fits 121 0x1f77ffffffffffffffffffffffffe00 0x33bb980000000000000000000000000 0x28a0000000000000000000000000514 0x2448000000000000000000000000048 := by
  exact walk_sound 111 _ _ _ _ 0x767928c1e8900f4661793182482422691924241517242539c74384a46e4878c16d91154e8470b448459b6e5070d68ed11428908a8304069e4640f342c2d1b6223449f2e8082836e898e746060a 0 (by decide +kernel) 121
private theorem h479 : ¬Fits 121 0x1f77ffffffffffffffffffffffffe00 0x3398000000000000000000000000000 0x28a0000000000000000000000000514 0x246c480000000000000000000000048 := by
  exact walk_sound 111 _ _ _ _ 0x365099035484d0a61235c9f1860d171a51a9f208508e24e0f9544d5d102625aa024b0b1a489470d7484b23704c80916d90943e987117688aa1725870d5264aa4229501f262d1a01c91d92203448a 0 (by decide +kernel) 121
private theorem h480 : ¬Fits 121 0x1f77fffffffffffffffffffffffff00 0x3398000000000000000000000000000 0x28a0000000000000000000000000514 0x2448000000000000000000000000048 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h478
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h479
private theorem h481 : ¬Fits 121 0x1f7ffffffffffffffffffffffffff00 0x3398000000000000000000000000000 0x28a0000000000000000000000000000 0x2448000000000000000000000000048 := by
  apply split (p:=111) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h480
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h482 : ¬Fits 121 0x1f7ffffffffffffffffffffffffff80 0x3398000000000000000000000000000 0x28a0000000000000000000000000000 0x2400000000000000000000000000048 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h476
  · intro e0 bit; exact h477
  · intro e0 e1 bit; exact h481
private theorem h483 : ¬Fits 121 0x1ffffffffffffffffffffffffffff80 0x3398000000000000000000000000000 0x28a0000000000000000000000000000 0x2400000000000000000000000000000 := by
  apply split (p:=115) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h482
private theorem h484 : ¬Fits 121 0x1f6ffffffffffffffffffffffffff00 0x33ff300000000000000000000000000 0x28000000000000000000000000002d0 0x2490000000000000000000000000000 := by
  exact walk_sound 112 _ _ _ _ 0x1e25187c897447072e366529f2e38e192a89b111c205a46ea0c1a4454b3128385a44a88724724880d1498f9728949224830f2d2e388b67498b204644db528347a6484530b42493981e2118d3c2cfb51a3c60a4e60e9f7280809 0 (by decide +kernel) 121
private theorem h485 : ¬Fits 121 0x1f6ffffffffffffffffffffffffff00 0x3398000000000000000000000000000 0x28000000000000000000000000002d0 0x24d9200000000000000000000000000 := by
  exact walk_sound 112 _ _ _ _ 0x3c7874f1c7868c9b50ecc9730456153049619283053c404cd222e81b17144120e3684b14489de13182c4b046490221c40f242c90fba26307b93e59010486498c44e4a924c61d8d2038588 0 (by decide +kernel) 121
private theorem h486 : ¬Fits 121 0x1f6ffffffffffffffffffffffffff80 0x3398000000000000000000000000000 0x28000000000000000000000000002d0 0x2490000000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h484
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h485
private theorem h487 : ¬Fits 121 0x1feffffffffffffffffffffffffff80 0x3398000000000000000000000000000 0x2800000000000000000000000000280 0x2490000000000000000000000000000 := by
  apply split (p:=115) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h486
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h488 : ¬Fits 121 0x1ffffffffffffffffffffffffffff80 0x3398000000000000000000000000000 0x2800000000000000000000000000000 0x2490000000000000000000000000000 := by
  apply split (p:=112) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h487
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h489 : ¬Fits 121 0x1ffffffffffffffffffffffffffffc0 0x3398000000000000000000000000000 0x2800000000000000000000000000000 0x2400000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h475
  · intro e0 bit; exact h483
  · intro e0 e1 bit; exact h488
private theorem h490 : ¬Fits 121 0x1ebfffffffffffffffffffffffffe40 0x3377660000000000000000000000000 0x2940000000000000000000000000000 0x24000000000000000000000000000b4 := by
  exact walk_sound 112 _ _ _ _ 0x6e84a2046288b5485d020423c6096278c253c304a7785088b52e9195447879c705c71134889a56c506247044f38202c7090c7182028951a51c40d202c85e13128dc941844e21128110c1ea18372838f241e6ca972469126728498d 0 (by decide +kernel) 121
private theorem h491 : ¬Fits 121 0x1ebfffffffffffffffffffffffffe40 0x3366000000000000000000000000000 0x2969400000000000000000000000000 0x24000000000000000000000000000b4 := by
  exact walk_sound 112 _ _ _ _ 0x76d10121cdd20f46e8894468121248ec90e0c2cd9e26e941c7884a193e68f1c242868b46cd1124464c0e6a74ca1626080b12f14155a5cd1330705894674aa0725848e368491e364c7227045d1f5cf1bbb1a3c50c 0 (by decide +kernel) 121
private theorem h492 : ¬Fits 121 0x1ebfffffffffffffffffffffffffe40 0x3366000000000000000000000000000 0x2940000000000000000000000000000 0x24240000000000000000000000000b4 := by
  exact walk_sound 112 _ _ _ _ 0x374c7523c464833a38512250c405b9425931c7840593147dba32670f1748847861c8d090228dc0f243463730551221848f9c3281c961839b9d309472236406a22cbc98d40e088f1828b9e3070e1138e490a1a8d00d3ee089418751163c78cb9342c309 0 (by decide +kernel) 121
private theorem h493 : ¬Fits 121 0x1ebffffffffffffffffffffffffff40 0x3366000000000000000000000000000 0x2940000000000000000000000000000 0x24000000000000000000000000000b4 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h490
  · intro e0 bit; exact h491
  · intro e0 e1 bit; exact h492
private theorem h494 : ¬Fits 121 0x1efffffffffffffffffffffffffff40 0x3366000000000000000000000000000 0x2940000000000000000000000000000 0x2400000000000000000000000000024 := by
  apply split (p:=114) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h493
private theorem h495 : ¬Fits 121 0x1effffffffffffffffffffffffffd40 0x3319800000000000000000000000000 0x2952800000000000000000000000000 0x2400000000000000000000000000024 := by
  exact walk_sound 113 _ _ _ _ 0xd910cecf39463c6a126651104270a1e385830c1c80abb48452a326a8c9218c4e993cd4a90407881d5a58886102969c2c7501124acc1a1e9cd96108118d46807084cf0a1114e519638c4b9248748a05c5069e3a815211c3030b 0 (by decide +kernel) 121
private theorem h496 : ¬Fits 121 0x1effffffffffffffffffffffffffd40 0x3300000000000000000000000000000 0x2956a94000000000000000000000000 0x2400000000000000000000000000024 := by
  exact walk_sound 113 _ _ _ _ 0x1da4288508c46806061e8d2883c8c8064ae8a0c1a7cd94408478c4a9441b70587864895d9038e09b70c3868a1e692984ccc914348539d427d92e28b8d133059d1e1e7539220a0a164849212585c78a1aacc953874711484939a26355133660d171c99e141e1840b 0 (by decide +kernel) 121
private theorem h497 : ¬Fits 121 0x1effffffffffffffffffffffffffd40 0x3300000000000000000000000000000 0x2952800000000000000000000000000 0x2412000000000000000000000000024 := by
  exact walk_sound 113 _ _ _ _ 0x1b28325c6282e5928f1ced213428479010c5113427890e50a1c1624406b83a58f1c2044f1d2c89d901a29ba02a8d10a1a91d133ee098d1e1901c287d0911ca0f282e4452674c8c213e3040b 0 (by decide +kernel) 121
private theorem h498 : ¬Fits 121 0x1efffffffffffffffffffffffffff40 0x3300000000000000000000000000000 0x2952800000000000000000000000000 0x2400000000000000000000000000024 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h495
  · intro e0 bit; exact h496
  · intro e0 e1 bit; exact h497
private theorem h499 : ¬Fits 121 0x1ebffffffffffffffffffffffffff00 0x33000000000000000000000000000cc 0x29e5000000000000000000000000000 0x2448000000000000000000000000024 := by
  exact walk_sound 112 _ _ _ _ 0xe5da12a2d61c2e810911c35c1e309520d1cb8b9c40ec8131231c1e288d20d22f121244e0a8e16d0f96428478b48e899018214952c4d294429459c745c68e6670b256a587a03c35dba24384204a39238243d2384e89a202c852881a8c734364859412d0f944e8c49048890924a65a171c24622489461f6a5479f7839235322c68a 0 (by decide +kernel) 121
private theorem h500 : ¬Fits 121 0x1ebfffffffffffffffffffffffffd00 0x33198000000000000000000000000cc 0x2940000000000000000000000000000 0x24d9200000000000000000000000024 := by
  exact walk_sound 111 _ _ _ _ 0x3a6e70a0d6e60a9a3a4880e4a48d15444d11d585898f18b0b993c806124ae4b11728091c6c547237831c3a1c4040b 0 (by decide +kernel) 121
private theorem h501 : ¬Fits 121 0x1ebfffffffffffffffffffffffffd00 0x33000000000000000000000000000cc 0x2954a00000000000000000000000000 0x24d9200000000000000000000000024 := by
  exact walk_sound 111 _ _ _ _ 0xeda9e2635ba32e90f8d183d5992e60d962470c143ca0b931a2949d2e9110a248501230b8b9018c8e173ae8a114880739203c588 0 (by decide +kernel) 121
private theorem h502 : ¬Fits 121 0x1ebfffffffffffffffffffffffffd00 0x33000000000000000000000000000cc 0x2940000000000000000000000000000 0x24db6c9000000000000000000000024 := by
  exact walk_sound 111 _ _ _ _ 0x70a13a270b4aa334389394c3d29a1a50b3b3e98511524cb261e8d0941431ca22880f161894d2730507086e7483740586b83e50eba2a307373c60f9d24350271461c191c4440b 0 (by decide +kernel) 121
private theorem h503 : ¬Fits 121 0x1ebffffffffffffffffffffffffff00 0x33000000000000000000000000000cc 0x2940000000000000000000000000000 0x24d9200000000000000000000000024 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h500
  · intro e0 bit; exact h501
  · intro e0 e1 bit; exact h502
private theorem h504 : ¬Fits 121 0x1ebffffffffffffffffffffffffff40 0x33000000000000000000000000000cc 0x2940000000000000000000000000000 0x2448000000000000000000000000024 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h499
  · intro e0 e1 bit; exact h503
private theorem h505 : ¬Fits 121 0x1efffffffffffffffffffffffffff40 0x3300000000000000000000000000000 0x2940000000000000000000000000000 0x2448000000000000000000000000024 := by
  apply split (p:=114) (by decide)
  · intro bit; exact h504
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h506 : ¬Fits 121 0x1efffffffffffffffffffffffffffc0 0x3300000000000000000000000000000 0x2940000000000000000000000000000 0x2400000000000000000000000000024 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h494
  · intro e0 bit; exact h498
  · intro e0 e1 bit; exact h505
private theorem h507 : ¬Fits 121 0x1ffffffffffffffffffffffffffffc0 0x3300000000000000000000000000000 0x2940000000000000000000000000000 0x2400000000000000000000000000000 := by
  apply split (p:=116) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h506
private theorem h508 : ¬Fits 121 0x1edfffffffffffffffffffffffffe80 0x33ffcc0000000000000000000000000 0x2800000000000000000000000000168 0x2520000000000000000000000000000 := by
  exact walk_sound 112 _ _ _ _ 0xb4f934290490408c8a01888d91123d596367dc162284e134ee491016dcf1346987104c48ea31681b141e3551a2c8110d287501248d890e201daa132949b62c387a6448c6956c49c0e202d1232ce0911268cc382a405a24ea1b9f181c4ae2e692362454b1e1a9c81d48f08934e61b207684a0a 0 (by decide +kernel) 121
private theorem h509 : ¬Fits 121 0x1edfffffffffffffffffffffffffe80 0x3333000000000000000000000000000 0x2800000000000000000000000000168 0x25b4800000000000000000000000000 := by
  exact walk_sound 112 _ _ _ _ 0x3c5e70b0c5480aa4222d6182e50a1e1e70f9a1635e24286cd941e61b1c46ec98e2029e1f286101728b0d0e228c59b425ca17345d515203451b40589a534b0a8c1e94d263040e2c2ee9d8b1838487 0 (by decide +kernel) 121
private theorem h510 : ¬Fits 121 0x1edfffffffffffffffffffffffffec0 0x3333000000000000000000000000000 0x2800000000000000000000000000168 0x2520000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h508
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h509
private theorem h511 : ¬Fits 121 0x1effffffffffffffffffffffffffec0 0x3333000000000000000000000000000 0x2800000000000000000000000000028 0x2520000000000000000000000000000 := by
  apply split (p:=113) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h510
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h512 : ¬Fits 121 0x1edfffffffffffffffffffffffffa40 0x330cc00000000000000000000000198 0x2878500000000000000000000000028 0x2520000000000000000000000000000 := by
  exact walk_sound 111 _ _ _ _ 0x36728080e5260ba0462488f6c909a2304cd342c246aa205d3124e948a8304048616d9da02899114545c90b44e5d953ef05b7222470c 0 (by decide +kernel) 121
private theorem h513 : ¬Fits 121 0x1edfffffffffffffffffffffffffa40 0x3300000000000000000000000000198 0x287a5e1400000000000000000000028 0x2520000000000000000000000000000 := by
  exact walk_sound 111 _ _ _ _ 0xc8f96487c80c486089b785880e4a5129a24e8d3878d90154a8d289164dca3202d2264a248b2385903828351211a6db981c2460f 0 (by decide +kernel) 121
private theorem h514 : ¬Fits 121 0x1edfffffffffffffffffffffffffa40 0x3300000000000000000000000000198 0x2878500000000000000000000000028 0x2529480000000000000000000000000 := by
  exact walk_sound 111 _ _ _ _ 0x1a302e508384048f1f1a2c72b3260a1938410250c79c14202c6393e510a4443473a445128d487088e0c7d18c46808062ac4a371c44589 0 (by decide +kernel) 121
private theorem h515 : ¬Fits 121 0x1edfffffffffffffffffffffffffe40 0x3300000000000000000000000000198 0x2878500000000000000000000000028 0x2520000000000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h512
  · intro e0 bit; exact h513
  · intro e0 e1 bit; exact h514
private theorem h516 : ¬Fits 121 0x1edfffffffffffffffffffffffffe40 0x3300000000000000000000000000198 0x2828000000000000000000000000028 0x256a400000000000000000000000000 := by
  exact walk_sound 112 _ _ _ _ 0x1cbb3459d1a3a6dd993e487b13250ebb2e4868676e8fa51a490202485a181839d25248d18d1880f1240eca9016184b842390211c4d51130847223e404973058d28324430d5e70c1f3e587a140406bb223929f2085d171a84d2a2834b282ae078e121858a 0 (by decide +kernel) 121
private theorem h517 : ¬Fits 121 0x1edfffffffffffffffffffffffffec0 0x3300000000000000000000000000198 0x2828000000000000000000000000028 0x2520000000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h515
  · intro e0 e1 bit; exact h516
private theorem h518 : ¬Fits 121 0x1effffffffffffffffffffffffffec0 0x3300000000000000000000000000000 0x2828000000000000000000000000028 0x2520000000000000000000000000000 := by
  apply split (p:=113) (by decide)
  · intro bit; exact h517
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h519 : ¬Fits 121 0x1effffffffffffffffffffffffffec0 0x3300000000000000000000000000000 0x2800000000000000000000000000028 0x2525200000000000000000000000000 := by
  exact walk_sound 114 _ _ _ _ 0x1e152a60c2f2e64bb94e51ca3487863912388a0366ca98606ca166ee109614a8a992ea070d5664c214a3c9bb345910a3c4078718b11963e846134680e07188db961c444b8464d1250e40e211c5949b2645513308c82134a0c121c8128f38e0b0e4aec728703c509181883b6484b0d686cb9e784c80e6094ba33c3c69c4c40f2d2e3c60a5a709a524691123cbcb8f1890b2c3244c2d2c99c8d203848b 0 (by decide +kernel) 121
private theorem h520 : ¬Fits 121 0x1efffffffffffffffffffffffffffc0 0x3300000000000000000000000000000 0x2800000000000000000000000000028 0x2520000000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h511
  · intro e0 bit; exact h518
  · intro e0 e1 bit; exact h519
private theorem h521 : ¬Fits 121 0x1ffffffffffffffffffffffffffffc0 0x3300000000000000000000000000000 0x2800000000000000000000000000000 0x2520000000000000000000000000000 := by
  apply split (p:=116) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h520
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h522 : ¬Fits 121 0x1ffffffffffffffffffffffffffffe0 0x3300000000000000000000000000000 0x2800000000000000000000000000000 0x2400000000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h489
  · intro e0 bit; exact h507
  · intro e0 e1 bit; exact h521
private theorem h523 : ¬Fits 121 0x1f7fffffffffffffffffffffffffe20 0x30f1e18000000000000000000000000 0x2a80000000000000000000000000000 0x2400000000000000000000000000048 := by
  exact walk_sound 113 _ _ _ _ 0xd9013408089d3e4428b3c8481a66508a54a3ce392e3828c483cda4249d2361e2c51f18ec91a7255b0c16384b0504d21f20496152e888292aa4b10122cfa72a81e1216851933ef07101829020168500b0a98927303c4a2328059b6c4478a4490920783c8997469321788080d 0 (by decide +kernel) 121
private theorem h524 : ¬Fits 121 0x1f7fffffffffffffffffffffffffe20 0x30e1800000000000000000000000000 0x2aaa800000000000000000000000000 0x2400000000000000000000000000048 := by
  exact walk_sound 113 _ _ _ _ 0x1d2c365c6a626654121ce93154664996586c60e14b8e163a9450e444d219283cf1d2e85e1320245a972c0d9920bcc9828b0d111e9089a42511a7744880a4850ca1268cd9676488182c78fb22634eaf2ae9c0c1c2c485 0 (by decide +kernel) 121
private theorem h525 : ¬Fits 121 0x1f7fffffffffffffffffffffffffe20 0x30e1800000000000000000000000000 0x2a80000000000000000000000000000 0x2424000000000000000000000000048 := by
  exact walk_sound 113 _ _ _ _ 0x6ae50111c94b1748446b9345938f6268b9b625088918dd2954e912a41a30e232a94a25323c6095a60d2142246a04235e111e1452066611b32e60e1f24246b64849020264473b4a38e9d263d01b2074c100a7dd0f2435694308c7217254524783cf39203862234593211e8199420e59bb2e1448b 0 (by decide +kernel) 121
private theorem h526 : ¬Fits 121 0x1f7ffffffffffffffffffffffffff20 0x30e1800000000000000000000000000 0x2a80000000000000000000000000000 0x2400000000000000000000000000048 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h523
  · intro e0 bit; exact h524
  · intro e0 e1 bit; exact h525
private theorem h527 : ¬Fits 121 0x1f3fffffffffffffffffffffffffe20 0x30f0c00000000000000000000000000 0x2ad5000000000000000000000000000 0x24000000000000000000000000000d8 := by
  exact walk_sound 112 _ _ _ _ 0x74908991ce54131ec4e97508510d1e2d9212e91014207d08e44f09911431922287dd222860f99386cc0a1a810134cf0a8a18d4f153cd898e4684b22783862540dc90f347cea21434589 0 (by decide +kernel) 121
private theorem h528 : ¬Fits 121 0x1f3fffffffffffffffffffffffffe20 0x30c0000000000000000000000000000 0x2affd50000000000000000000000000 0x24000000000000000000000000000d8 := by
  exact walk_sound 112 _ _ _ _ 0xc0d923a9c9105250e134a2d0241e15493526890918bcc94269879f3c50d362a3c4a31e846226c4480d14b8d9a48bca983281d2742d8e933ac0c142cb0f123864a91409cb23229ce0d122c6a14c24a9b38291bc244060e 0 (by decide +kernel) 121
private theorem h529 : ¬Fits 121 0x1f3fffffffffffffffffffffffffe20 0x30c0000000000000000000000000000 0x2ad5000000000000000000000000000 0x24240000000000000000000000000d8 := by
  exact walk_sound 112 _ _ _ _ 0x76dce910ad8e953a9088e1acd013467481516d90964c90c184e78e131299b141a3c63b4aa0919424911f1e304a244491a222152ba1e306ad3074d362a4d2893c38d2630e448f18790967484f16341458a 0 (by decide +kernel) 121
private theorem h530 : ¬Fits 121 0x1f3ffffffffffffffffffffffffff20 0x30c0000000000000000000000000000 0x2ad5000000000000000000000000000 0x24000000000000000000000000000d8 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h527
  · intro e0 bit; exact h528
  · intro e0 e1 bit; exact h529
private theorem h531 : ¬Fits 121 0x1f7ffffffffffffffffffffffffff20 0x30c0000000000000000000000000000 0x2ad5000000000000000000000000000 0x2400000000000000000000000000048 := by
  apply split (p:=114) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h530
private theorem h532 : ¬Fits 121 0x1f3fffffffffffffffffffffffffe00 0x31f7c60000000000000000000000000 0x2a800000000000000000000000000aa 0x2448000000000000000000000000048 := by
  exact walk_sound 111 _ _ _ _ 0x3946412a41e44fa42495d121c2dc263298c2d264061e42411b9243c5896878a244a3c8a04248eb42c5082f3c692251a251a316714971a39ca32868f943ed0c0b128918c66f090e4ae1aa1727878a 0 (by decide +kernel) 121
private theorem h533 : ¬Fits 121 0x1f3fffffffffffffffffffffffffe00 0x31c6000000000000000000000000000 0x2aaa8000000000000000000000000aa 0x2448000000000000000000000000048 := by
  exact walk_sound 111 _ _ _ _ 0x10a11e35d9040d0d2414d0d94428c68e16ddda31e88934344070c 0 (by decide +kernel) 121
private theorem h534 : ¬Fits 121 0x1f3fffffffffffffffffffffffffe00 0x31c6000000000000000000000000000 0x2a800000000000000000000000000aa 0x246c480000000000000000000000048 := by
  exact walk_sound 111 _ _ _ _ 0x11a73c91e22262de21267520d2429da3289518d3eb8b0e1e315162a94f8b247cd9646ec98b187d10c467870a36e8a391c40689 0 (by decide +kernel) 121
private theorem h535 : ¬Fits 121 0x1f3ffffffffffffffffffffffffff00 0x31c6000000000000000000000000000 0x2a800000000000000000000000000aa 0x2448000000000000000000000000048 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h532
  · intro e0 bit; exact h533
  · intro e0 e1 bit; exact h534
private theorem h536 : ¬Fits 121 0x1f3fffffffffffffffffffffffffe00 0x30f0c00000000000000000000000000 0x2a800000000000000000000000000aa 0x256a40000000000000000000000004a := by
  exact walk_sound 111 _ _ _ _ 0xe159d263dd242235c9c2e6cf972031a222c90b9b2c3461f424522b2c5058a4e68c224234a2040290ae2c4463a34552b6263918a7839bba1e34589 0 (by decide +kernel) 121
private theorem h537 : ¬Fits 121 0x1f3fffffffffffffffffffffffffe00 0x30c0000000000000000000000000000 0x2aaa8000000000000000000000000aa 0x256a40000000000000000000000004a := by
  exact walk_sound 111 _ _ _ _ 0x3b709088e6e7ca216c5890d7278923463481a2878e362c447096e84b243ab4a0d248508a36d8a893cd4939183c70b 0 (by decide +kernel) 121
private theorem h538 : ¬Fits 121 0x1f3fffffffffffffffffffffffffe00 0x30c0000000000000000000000000000 0x2a800000000000000000000000000aa 0x256f6a400000000000000000000004a := by
  exact walk_sound 111 _ _ _ _ 0xe142944d8e97427c50d44809a16a5c50b769c82222a0d101c49b313e407b648485353e510a2262c6373e60fb5225873a1c7883a48446ba444d21d22346383e58dba2e3519f14694152638589 0 (by decide +kernel) 121
private theorem h539 : ¬Fits 121 0x1f3ffffffffffffffffffffffffff00 0x30c0000000000000000000000000000 0x2a800000000000000000000000000aa 0x256a40000000000000000000000004a := by
  apply split (p:=8) (by decide)
  · intro bit; exact h536
  · intro e0 bit; exact h537
  · intro e0 e1 bit; exact h538
private theorem h540 : ¬Fits 121 0x1f3ffffffffffffffffffffffffff20 0x30c0000000000000000000000000000 0x2a800000000000000000000000000aa 0x2448000000000000000000000000048 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h535
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h539
private theorem h541 : ¬Fits 121 0x1f7ffffffffffffffffffffffffff20 0x30c0000000000000000000000000000 0x2a80000000000000000000000000000 0x2448000000000000000000000000048 := by
  apply split (p:=114) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h540
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h542 : ¬Fits 121 0x1f7ffffffffffffffffffffffffffa0 0x30c0000000000000000000000000000 0x2a80000000000000000000000000000 0x2400000000000000000000000000048 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h526
  · intro e0 bit; exact h531
  · intro e0 e1 bit; exact h541
private theorem h543 : ¬Fits 121 0x1ffffffffffffffffffffffffffffa0 0x30c0000000000000000000000000000 0x2a80000000000000000000000000000 0x2400000000000000000000000000000 := by
  apply split (p:=115) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h542
private theorem h544 : ¬Fits 121 0x1fdffffffffffffffffffffffffff00 0x31e3000000000000000000000000000 0x2aaa000000000000000000000000000 0x2400000000000000000000000000120 := by
  exact walk_sound 113 _ _ _ _ 0x897b96e8c9085070b251e30c967690821706078d44d4f944680d0d304ce203a4c41d784880e14d52134480a123888c2250e888d16811204258b9930589bb222cd9c2cf0895427d6a21028609 0 (by decide +kernel) 121
private theorem h545 : ¬Fits 121 0x1fdffffffffffffffffffffffffff00 0x3060000000000000000000000000000 0x2bff500000000000000000000000000 0x2400000000000000000000000000120 := by
  exact walk_sound 113 _ _ _ _ 0x1c9f2c75193247131338d4a0e1690d914c3941816250b52a48e35202478c3ee4e3a7689018349dda724ccd153c7898f1461090387888f4a54cbb2c2458d72acb941ee8f1520d8f11508448b4ce0d0a1aacb19406c7113c9469a5c607092e8cc14547069c6c41e111c28608 0 (by decide +kernel) 121
private theorem h546 : ¬Fits 121 0x1fdffffffffffffffffffffffffff20 0x3060000000000000000000000000000 0x2aaa000000000000000000000000000 0x2400000000000000000000000000120 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h544
  · intro e0 bit; exact h545
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h547 : ¬Fits 121 0x1ffffffffffffffffffffffffffff20 0x3060000000000000000000000000000 0x2aaa000000000000000000000000000 0x2400000000000000000000000000000 := by
  apply split (p:=113) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h546
private theorem h548 : ¬Fits 121 0x1ffffffffffffffffffffffffffff20 0x3000000000000000000000000000000 0x2aff540000000000000000000000000 0x2400000000000000000000000000000 := by
  exact walk_sound 115 _ _ _ _ 0xf117474f0b2480c15769051c34645903a8c91e48504a648412b12c3451f24b0e9148bd19f443c58e4aa15b13865897345cca13ea569b3c818ae3254c9f2425b372858c1f6e4dbac40bcc174a90b0d46dd2124a5d398224c4ae4e5131c204cea4228d9962025411385d30f4c90b322a3829c6461e0e202050c 0 (by decide +kernel) 121
private theorem h549 : ¬Fits 121 0x1ffffffffffffffffffffffffffff20 0x3000000000000000000000000000000 0x2aaa000000000000000000000000000 0x2448000000000000000000000000000 := by
  exact walk_sound 115 _ _ _ _ 0x5688ca33eecf936ed51901c214a52a8d016222951b3064e9a1a8d21636c8b0a1e30e97745d1924484a23365050e5e70d1e725c72220e490f182d2394a9891f54412b82a2c7312c6121c243d221724c80c5a6cc2848406a642e4a8e4821b173e70f36686ca88388088c6850b134a2dc202468e9116206bb3e49d1c229538b1a9081a464520c38585880a3c509 0 (by decide +kernel) 121
private theorem h550 : ¬Fits 121 0x1ffffffffffffffffffffffffffffa0 0x3000000000000000000000000000000 0x2aaa000000000000000000000000000 0x2400000000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h547
  · intro e0 bit; exact h548
  · intro e0 e1 bit; exact h549
private theorem h551 : ¬Fits 121 0x1f7ffffffffffffffffffffffffff80 0x3000000000000000000000000000060 0x2bd4000000000000000000000000000 0x2490000000000000000000000000000 := by
  exact walk_sound 114 _ _ _ _ 0x3b44a50c173cc0e953e7871316c50133a7cb91769491e685088c124dc232870e924c49497182479c3850db32e3cdb83095c11203451d728c91d406481d7498aa92298c901a2861b4c551914a6480d3e80823584888e1648e292a98d3a204d4076adcc9e40dda9c283091e3a35023181c7b5285940e4a7c6a2725038f1644488 0 (by decide +kernel) 121
private theorem h552 : ¬Fits 121 0x1f7fffffffffffffffffffffffffe80 0x3030000000000000000000000000060 0x2a80000000000000000000000000000 0x25b4800000000000000000000000000 := by
  exact walk_sound 113 _ _ _ _ 0x1c264a9d0344a55323462869e484d1ba28285aa3858ea31434ea0168da12183883b1a7920b1c8528d447c68b1ee4f17408490f448083c223860972a091818ed2121ab4d16483111c2a3452f3454f9f22390212a6d6151a405aa38588a41a94f13188508d46e8b8f14c11133268b2548352a3704463c385929a4c606aa2694d0f3ce070c142c487 0 (by decide +kernel) 121
private theorem h553 : ¬Fits 121 0x1f7fffffffffffffffffffffffffe80 0x3000000000000000000000000000060 0x2aaa800000000000000000000000000 0x25b4800000000000000000000000000 := by
  exact walk_sound 113 _ _ _ _ 0x143a5854b8e4e64c24242cf394648fb72e4069a6a84b1e6c70824424d09a6e5088e1275ca32864d1d20d8d9a4279d142230c9f348892534446227054d293099d0b1c34507 0 (by decide +kernel) 121
private theorem h554 : ¬Fits 121 0x1f7fffffffffffffffffffffffffe80 0x3000000000000000000000000000060 0x2a80000000000000000000000000000 0x25b5b48000000000000000000000000 := by
  exact walk_sound 113 _ _ _ _ 0x76990bc3c7cc992c61821425c9153445d23248cf952098798444d21e725490c70b8c951ce0f154a485b9525903c204c63848512a02048ba52471816222d10c348c9241c98c91167cf9130aca12141c48d 0 (by decide +kernel) 121
private theorem h555 : ¬Fits 121 0x1f7ffffffffffffffffffffffffff80 0x3000000000000000000000000000060 0x2a80000000000000000000000000000 0x25b4800000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h552
  · intro e0 bit; exact h553
  · intro e0 e1 bit; exact h554
private theorem h556 : ¬Fits 121 0x1f7ffffffffffffffffffffffffffa0 0x3000000000000000000000000000060 0x2a80000000000000000000000000000 0x2490000000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h551
  · intro e0 e1 bit; exact h555
private theorem h557 : ¬Fits 121 0x1ffffffffffffffffffffffffffffa0 0x3000000000000000000000000000000 0x2a80000000000000000000000000000 0x2490000000000000000000000000000 := by
  apply split (p:=115) (by decide)
  · intro bit; exact h556
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h558 : ¬Fits 121 0x1ffffffffffffffffffffffffffffe0 0x3000000000000000000000000000000 0x2a80000000000000000000000000000 0x2400000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h543
  · intro e0 bit; exact h550
  · intro e0 e1 bit; exact h557
private theorem h559 : ¬Fits 121 0x1fbffffffffffffffffffffffffff00 0x31e78c0000000000000000000000000 0x28000000000000000000000000000a0 0x2640000000000000000000000000000 := by
  exact walk_sound 113 _ _ _ _ 0xb4d134698511349c99f6654710444cd262494bac2c3c6273e5502f24406897678823424d0891c7519142e488e1ed9093447870c429073a764878a70848a2463051f3838e37263c81f3c492b8283909d286549718a1022483450910b4e9b2ebcc145668aa720a19b92444eb1366cb947464b0b 0 (by decide +kernel) 121
private theorem h560 : ¬Fits 121 0x1fbffffffffffffffffffffffffff00 0x31e3000000000000000000000000000 0x28a00000000000000000000000000a2 0x2640000000000000000000000000000 := by
  exact walk_sound 113 _ _ _ _ 0x3b5c31aa2248d00f42dc9a64675233748480d6c8099e465868a78e500e428468f44946a1785090a18dcc93428c5926674b975a6090c48890904ae890a46f07b9784058d12d8e954c904923e949223e4c60a4094727488c5092891c921e2daa12289d18247901344f089218e90183ae8a1146845bc2228fa51491e10168db911e7cf945a7c9ba3430688 0 (by decide +kernel) 121
private theorem h561 : ¬Fits 121 0x1fbffffffffffffffffffffffffff00 0x31e3000000000000000000000000000 0x28000000000000000000000000000a0 0x26d9000000000000000000000000000 := by
  exact walk_sound 113 _ _ _ _ 0xb4d99428dd2320edd282030f1c3495da228c4d173068c8c102933b5040c963644a1c10292251e8d69620306ad30592953468ba25e5478e448918f4879c9518e0c9646d880e4499e1336bca1e56e1c89102868b 0 (by decide +kernel) 121
private theorem h562 : ¬Fits 121 0x1fbffffffffffffffffffffffffff40 0x31e3000000000000000000000000000 0x28000000000000000000000000000a0 0x2640000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h559
  · intro e0 bit; exact h560
  · intro e0 e1 bit; exact h561
private theorem h563 : ¬Fits 121 0x1f9fffffffffffffffffffffffffe40 0x3070600000000000000000000000000 0x28000000000000000000000000001e0 0x2772000000000000000000000000000 := by
  exact walk_sound 112 _ _ _ _ 0xe4f8f64609a71839e1e1c5951a2a4131036909263c4cb2f30304a528a8e8a3ad89101635e222c9cfa0224cfa02c8c8bc263c5b9424d39b2e2d49170586b1364cf38204929a645090a3268c175650821267d6231430486 0 (by decide +kernel) 121
private theorem h564 : ¬Fits 121 0x1f9fffffffffffffffffffffffffe40 0x3060000000000000000000000000000 0x28000000000000000000000000001e0 0x2777720000000000000000000000000 := by
  exact walk_sound 112 _ _ _ _ 0x1cb9427cf9b3879c1d3c8c59070a0c20364850e7064ba7482c8224e945a06a5070a12a8f174870914429059c586090d1ef192222354982e9c80c5e74ca43e4090e7690b21208cd931e7cd9736ecc0a4645c121c24586 0 (by decide +kernel) 121
private theorem h565 : ¬Fits 121 0x1f9ffffffffffffffffffffffffff40 0x3060000000000000000000000000000 0x28000000000000000000000000001e0 0x2772000000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h563
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h564
private theorem h566 : ¬Fits 121 0x1fbffffffffffffffffffffffffff40 0x3060000000000000000000000000000 0x28000000000000000000000000000a0 0x2772000000000000000000000000000 := by
  apply split (p:=113) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h565
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h567 : ¬Fits 121 0x1fbffffffffffffffffffffffffff60 0x3060000000000000000000000000000 0x28000000000000000000000000000a0 0x2640000000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h562
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h566
private theorem h568 : ¬Fits 121 0x1ffffffffffffffffffffffffffff60 0x3060000000000000000000000000000 0x2800000000000000000000000000000 0x2640000000000000000000000000000 := by
  apply split (p:=114) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h567
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h569 : ¬Fits 121 0x1fbfffffffffffffffffffffffffe20 0x30300000000000000000000000000c0 0x28f1400000000000000000000000000 0x2640000000000000000000000000000 := by
  exact walk_sound 113 _ _ _ _ 0x15123480f0f18a5c15286dd2270f0f9a38e1412429080b3c949195c5c88c1cdcf0d408868f7488a29484539c143073a769869d6e587a4424cfb7284470b128c7a06e9c9181cdd1951690a184641195725070b1af11136e64ba5483861b40590b628385897068c21463883a3254f372e406223c510bc222523924e9e0f182c505 0 (by decide +kernel) 121
private theorem h570 : ¬Fits 121 0x1fbfffffffffffffffffffffffffe20 0x30000000000000000000000000000c0 0x28f9f14000000000000000000000000 0x2640000000000000000000000000000 := by
  exact walk_sound 113 _ _ _ _ 0x9b64a4529d2c5131f1a859142441a96268971b34a922a5e58d1e72848a540290a20a2481470e12091edd016148cc17424d0232284e910a245b63e50f9f2025022208cf9012150212495d14202860e 0 (by decide +kernel) 121
private theorem h571 : ¬Fits 121 0x1fbfffffffffffffffffffffffffe20 0x30000000000000000000000000000c0 0x28f1400000000000000000000000000 0x2666400000000000000000000000000 := by
  exact walk_sound 113 _ _ _ _ 0x286ea0c191a98a9a464461d48512b928407af3668ead345529a485899f58553b6163078e 0 (by decide +kernel) 121
private theorem h572 : ¬Fits 121 0x1fbffffffffffffffffffffffffff20 0x30000000000000000000000000000c0 0x28f1400000000000000000000000000 0x2640000000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h569
  · intro e0 bit; exact h570
  · intro e0 e1 bit; exact h571
private theorem h573 : ¬Fits 121 0x1fbffffffffffffffffffffffffff20 0x30000000000000000000000000000c0 0x2850000000000000000000000000000 0x26d9000000000000000000000000000 := by
  exact walk_sound 114 _ _ _ _ 0x1aa76e64f2030f1390464ce9724ddb98282dca2167d0851a3dc1c266d81928288ac4449e212445d202a74c941c3da1b28a920c1e5522a725080a12b4d914090b106874a226e4888e4644d23208d18c169910b4cb0a911c28c2126812941c9d2933aa0b121e8d18e4a81c141695a154ed121f78cd0961a8ce0f1828488 0 (by decide +kernel) 121
private theorem h574 : ¬Fits 121 0x1fbffffffffffffffffffffffffff60 0x30000000000000000000000000000c0 0x2850000000000000000000000000000 0x2640000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h572
  · intro e0 e1 bit; exact h573
private theorem h575 : ¬Fits 121 0x1ffffffffffffffffffffffffffff60 0x3000000000000000000000000000000 0x2850000000000000000000000000000 0x2640000000000000000000000000000 := by
  apply split (p:=114) (by decide)
  · intro bit; exact h574
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h576 : ¬Fits 121 0x1fffffffffffffffffffffffffffb60 0x300c000000000000000000000000000 0x2800000000000000000000000000000 0x264c800000000000000000000000000 := by
  exact walk_sound 115 _ _ _ _ 0x6ef191f3a6cc1a38e8f94288ccb72e408893ef13944e4129a224d21a38dd3924ca9714204448b48dd2937888b1f444c7104a4cda5208ca3822485b33e3cc232280fb72e412251e6d518226ce8f4ed88a26a48b2a2ee4705182c488 0 (by decide +kernel) 121
private theorem h577 : ¬Fits 121 0x1fffffffffffffffffffffffffffb60 0x3000000000000000000000000000000 0x280a000000000000000000000000000 0x264c800000000000000000000000000 := by
  exact walk_sound 115 _ _ _ _ 0x14bb785cc304a5cda51c650b6425d2222a3462c5a5d09f2859a9832906a24cc0b0f1c305ab6ea4a9e4ca9e162a5099f4e492925260808468471d5c3898c489479e5e508296c3ceab70350221e39d201e94f8f207dd913ee090e1a18589 0 (by decide +kernel) 121
private theorem h578 : ¬Fits 121 0x1fffffffffffffffffffffffffffb60 0x3000000000000000000000000000000 0x2800000000000000000000000000000 0x264d932000000000000000000000000 := by
  exact walk_sound 115 _ _ _ _ 0x1e2cc5abc0c54b323cdd61d122c6366e85d3840e9e1d3ea0b3c0a8922654553a8749dd95264ce0e56e92aa2a9d395389143c2a4c914 0 (by decide +kernel) 121
private theorem h579 : ¬Fits 121 0x1ffffffffffffffffffffffffffff60 0x3000000000000000000000000000000 0x2800000000000000000000000000000 0x264c800000000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h576
  · intro e0 bit; exact h577
  · intro e0 e1 bit; exact h578
private theorem h580 : ¬Fits 121 0x1ffffffffffffffffffffffffffffe0 0x3000000000000000000000000000000 0x2800000000000000000000000000000 0x2640000000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h568
  · intro e0 bit; exact h575
  · intro e0 e1 bit; exact h579
private theorem h581 : ¬Fits 121 0x1fffffffffffffffffffffffffffff0 0x3000000000000000000000000000000 0x2800000000000000000000000000000 0x2400000000000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h522
  · intro e0 bit; exact h558
  · intro e0 e1 bit; exact h580
private theorem h582 : ¬Fits 121 0x1fffffffffffffffffffffffffffff8 0x3000000000000000000000000000000 0x2800000000000000000000000000000 0x2000000000000000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h383
  · intro e0 bit; exact h471
  · intro e0 e1 bit; exact h581
private theorem h583 : ¬Fits 121 0x1fffffffffffffffffffffffffffffc 0x3000000000000000000000000000000 0x2000000000000000000000000000000 0x2000000000000000000000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h238
  · intro e0 bit; exact h582
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h584 : ¬Fits 121 0x1fffffffffffffffffffffffffffffe 0x2000000000000000000000000000000 0x2000000000000000000000000000000 0x2000000000000000000000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h583
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬TargetSums.Avoidable 121 3 := initial h584
end KG121At121

namespace KB121
theorem forced_121 : ¬TargetSums.Avoidable 121 3 := KG121At121.result
end KB121


theorem TargetSums.composite_121 : TargetSums.composite_121.Statement := KB121.forced_121
