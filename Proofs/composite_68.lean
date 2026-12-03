import TargetSums.Statements

namespace KS68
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
end KS68

namespace KS68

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

end KS68

namespace KS68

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
end KS68

namespace KG68At68
open KS68
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 68 0xfffffffffffffefb0 0x1ffffff00000000000 0x100000000000000000 0x100000000000000000 := by
  exact walk_sound 63 _ _ _ _ 0xd2424d87424869a0a287943a3850a3a1501c2840c84128040f3a5029c2620709224438d38102a012848a13268e8d3e4c7990a2081c2a690152c1028b4270b911084c873e54a18 0 (by decide +kernel) 68
private theorem h1 : ¬Fits 68 0xfffffffffffffefb0 0x1fff00000000000000 0x100100000000000000 0x100000000000000000 := by
  exact walk_sound 63 _ _ _ _ 0x4cd9e2a3ca8f1a3489e3468a892654e9a125cb98441489710707133088b11263c2952614893081ca962248a093844f13424840a1c3cf0f1a3c80f288900e1054e8f324c70f2a2910d207908f1a14f0a0a84b131c544073e24498425cc21224c814262471010849073c5029210389221c608202e586941e4869b1048d093a1c41d1c5c2a13c5450b 0 (by decide +kernel) 68
private theorem h2 : ¬Fits 68 0xfffffffffffffffb0 0x1fff00000000000000 0x100000000000000000 0x100000000000000000 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h1
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h3 : ¬Fits 68 0xfbfffffffffffff80 0x1fffe0000000000000 0x104000000000000000 0x100000000000000040 := by
  exact walk_sound 61 _ _ _ _ 0x1a3884e921e3cf8b268058d2a4ca18222c38f2884e1a1a48a981e3880a201c810244c51014685072e806881644c932050f971074f981a44f08265059134387883c2851616288931c3d08c142070a2858d981e1cd961468909 0 (by decide +kernel) 68
private theorem h4 : ¬Fits 68 0xfbfffffffffffff80 0x1ffe00000000000000 0x114400000000000000 0x100000000000000040 := by
  exact walk_sound 61 _ _ _ _ 0x4c888227c41012488101c1c814227870e202c713123cd8e1048a9038443932a3c691346c58a 0 (by decide +kernel) 68
private theorem h5 : ¬Fits 68 0xfbfffffffffffff80 0x1ffe00000000000000 0x104000000000000000 0x110000000000000044 := by
  exact walk_sound 61 _ _ _ _ 0x3850d9c1e3440f3e305121c4060922388882c40c891854e19142cf0e165898b1444c0a268050b105088a263c508248480f182c6212054d181a247102820b1b2028912144108e10488144260607 0 (by decide +kernel) 68
private theorem h6 : ¬Fits 68 0xfbfffffffffffff90 0x1ffe00000000000000 0x104000000000000000 0x100000000000000040 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h3
  · intro e0 bit; exact h4
  · intro e0 e1 bit; exact h5
private theorem h7 : ¬Fits 68 0xfbfffffffffffff90 0x1fc000000000000000 0x10c200000000000000 0x100000000000000040 := by
  exact walk_sound 62 _ _ _ _ 0x7860e1428c8c1248b09208060a1078b0a2e807881c50f8a121c70a3830e991c34c9a266ca8d3c3449e3a3ce162064a902828a8e1024b151c68608287c6872e60c92346c79e2234b1c181d013404c4911c58908205478e3a50aa0342820b 0 (by decide +kernel) 68
private theorem h8 : ¬Fits 68 0xf3fffffffffffff80 0x1ffc00000000000000 0x104000000000000020 0x108000000000000042 := by
  exact walk_sound 60 _ _ _ _ 0x348081e444441b182c4072e3c40e3a40716243441f20389a1182038e183838e306c81c443c48c263889d1e208911058f201a68890402c407244870e3a8511c1c5079d2a30b112e40589244cb1e10347932840d0f1224c0c3a54b0b388870a 0 (by decide +kernel) 68
private theorem h9 : ¬Fits 68 0xf3fffffffffffff80 0x1fc000000000000000 0x114400000000000022 0x108000000000000042 := by
  exact walk_sound 60 _ _ _ _ 0x1e4478a0b0e7460d2e5858710346082c7c40e1260f8c263478f4274f222650810162471a1e40b911c2088f34406073280a8f2468815304458a 0 (by decide +kernel) 68
private theorem h10 : ¬Fits 68 0xf3fffffffffffff80 0x1fc000000000000000 0x104000000000000020 0x118800000000000046 := by
  exact walk_sound 60 _ _ _ _ 0x36806911e7088a163c78e223838d22484112a48407187498d242ca0e1a4d08b1420a0b2a3c518407840738486921c34420262c8a11820b11382c607263858d3c40509 0 (by decide +kernel) 68
private theorem h11 : ¬Fits 68 0xf3fffffffffffff90 0x1fc000000000000000 0x104000000000000020 0x108000000000000042 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h8
  · intro e0 bit; exact h9
  · intro e0 e1 bit; exact h10
private theorem h12 : ¬Fits 68 0xfbfffffffffffff90 0x1fc000000000000000 0x104000000000000000 0x108000000000000042 := by
  apply split (p:=63) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h11
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h13 : ¬Fits 68 0xfbfffffffffffffb0 0x1fc000000000000000 0x104000000000000000 0x100000000000000040 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h6
  · intro e0 bit; exact h7
  · intro e0 e1 bit; exact h12
private theorem h14 : ¬Fits 68 0xfffffffffffffffb0 0x1fc000000000000000 0x104000000000000000 0x100000000000000000 := by
  apply split (p:=62) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h13
private theorem h15 : ¬Fits 68 0xffffffffffffffff0 0x1fc000000000000000 0x100000000000000000 0x100000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h2
  · intro e0 bit; exact h14
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h16 : ¬Fits 68 0xdffffffffffffff60 0x1fffc0000000000000 0x120000000000000000 0x100000000000000008 := by
  exact walk_sound 62 _ _ _ _ 0xe921a34a8a288109a264028f285cf910c3c78d1484e17425910c223cf0c34504881a34d942e3ce093424a1542289901460d8d1c4098a28850081e747a138486903228a172c60619145ca8b 0 (by decide +kernel) 68
private theorem h17 : ¬Fits 68 0xdffffffffffffff60 0x1fe000000000000000 0x122400000000000000 0x100000000000000008 := by
  exact walk_sound 62 _ _ _ _ 0x1e445c79d2c4451324308a0182459020349a21a2d1091424a0d122c890128458a1040e0d1850e8d303c7131280697407098c225048a2c2c78d2628a1d42304883e506141a7c8911c2cb14208058828406a02c4ce11368860a0a7070f1c7c80b2844e8b142090b38406173c588880a44a8b227c28a22607213e64992186898d26686901244b120a788982834695162ce0e2c842892c7c79136787994230506 0 (by decide +kernel) 68
private theorem h18 : ¬Fits 68 0xddfffffffffffff60 0x1fe000000000000000 0x120000000000000090 0x102000000000000008 := by
  exact walk_sound 61 _ _ _ _ 0x40f21187901f2a44711203869f2830f89202cf141c4500c162091a2e4080f3a3451f28587a22834a0a107460d2620e113a285981a3ca8a2448e1018247943888a1b143d00d267068a146878b125089c1c349203e78b101284b8f2c80709105871b2440e0b103080e203490b2a20e1742304853884a8b1a3089e2048b1c1c7d10c128490b24590891a40a0c22544a1406ce1a443441e203061e1e20892146d00e204c9172c2c286 0 (by decide +kernel) 68
private theorem h19 : ¬Fits 68 0xdffffffffffffff60 0x1fe000000000000000 0x120000000000000000 0x102000000000000008 := by
  apply split (p:=61) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h18
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h20 : ¬Fits 68 0xdffffffffffffffe0 0x1fe000000000000000 0x120000000000000000 0x100000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h16
  · intro e0 bit; exact h17
  · intro e0 e1 bit; exact h19
private theorem h21 : ¬Fits 68 0xdffffffffffffff60 0x1e3c00000000000000 0x132000000000000000 0x100000000000000008 := by
  exact walk_sound 62 _ _ _ _ 0xe1e2a24a8b3e5c69342384912430419222ca09204908b1018e921048f0d164088c385871c223881110304932830c121618b94367c5883e6c922287468a1a7071c2c3c81124208112820a153a206093a4061f2828714288460b103cd91184d00a1a505911040f8d3c3c4951a3ca0f1a2898e30286892a449082451088123878f2068b913a30305 0 (by decide +kernel) 68
private theorem h22 : ¬Fits 68 0xdffffffffffffff60 0x1e0000000000000000 0x132640000000000000 0x100000000000000008 := by
  exact walk_sound 62 _ _ _ _ 0x81e2048417204c908127c814104c81b10245101e749142658e984080b152a64c1f3674d880a3cc89383070b 0 (by decide +kernel) 68
private theorem h23 : ¬Fits 68 0xdffffffffffffff60 0x1e0000000000000000 0x132000000000000000 0x102000000000000008 := by
  exact walk_sound 62 _ _ _ _ 0x44f16225048f4450692324049e2038f8c20249923628488167c89e4084a8b2454998122871f1a3031a2a6c80f162080d146100c1660b18422c79c2038e8a103049d30348201e209a03058d111a3cd8d1c2c305 0 (by decide +kernel) 68
private theorem h24 : ¬Fits 68 0xdffffffffffffffe0 0x1e0000000000000000 0x132000000000000000 0x100000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h21
  · intro e0 bit; exact h22
  · intro e0 e1 bit; exact h23
private theorem h25 : ¬Fits 68 0xdffffffffffffffc0 0x1ef000000000000000 0x120000000000000000 0x110000000000000008 := by
  exact walk_sound 62 _ _ _ _ 0xb9c2e78d8f1a4851426283212844c101230f9f283851d1e389171e2c49e243898c2a54e8b1440d8d128490e2a3058a1c846090c6ca8e26445061a54d9d4230487408488c1288a90303058a4224812184cd8e168048a0c7488e2e40586227068936745963678a8d245048f3e3830a3824a0d122c892128458a163d014126108d144498a2864d8b0c1c7902c30719243cb0e0e2cd15163cf89184898c2c7c6890c48a974250508 0 (by decide +kernel) 68
private theorem h26 : ¬Fits 68 0xdffffffffffffffc0 0x1e0000000000000000 0x129000000000000000 0x110000000000000008 := by
  exact walk_sound 62 _ _ _ _ 0x1e2050e20422c810127cc8c143490c2c4848a0c6480e2658506286c78e402830b0e3c78e363858c2254b94306478b2a28a170c5cc0c0e246a13c4c70f1484a8e303450b3a4c60f3a34592288478a0e7490a1a5860720447121c80507166088c2a58487268060a2834893421c6104424a1e222c308 0 (by decide +kernel) 68
private theorem h27 : ¬Fits 68 0xdffffffffffffffc0 0x1e0000000000000000 0x120000000000000000 0x118800000000000008 := by
  exact walk_sound 62 _ _ _ _ 0x98f404078f3e890213234716162ca0a2a5c389187080b244c58a28445111c303893c48592403c511222c91b1630388404cd8b203090a123c78d267500914207151454e8c166090b3054f09101c89e204840c2234d111820a0a284c60e3a28407267508f1648a0d2a74688363c68f3e304132a48f8c1450a0b3a3441e1c1c486 0 (by decide +kernel) 68
private theorem h28 : ¬Fits 68 0xdffffffffffffffe0 0x1e0000000000000000 0x120000000000000000 0x110000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h25
  · intro e0 bit; exact h26
  · intro e0 e1 bit; exact h27
private theorem h29 : ¬Fits 68 0xdfffffffffffffff0 0x1e0000000000000000 0x120000000000000000 0x100000000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h20
  · intro e0 bit; exact h24
  · intro e0 e1 bit; exact h28
private theorem h30 : ¬Fits 68 0xffffffffffffffff0 0x1e0000000000000000 0x120000000000000000 0x100000000000000000 := by
  apply split (p:=65) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h29
private theorem h31 : ¬Fits 68 0xffffffffffffffff8 0x1e0000000000000000 0x100000000000000000 0x100000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h15
  · intro e0 bit; exact h30
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h32 : ¬Fits 68 0xfffffffffffffffc0 0x1bfd80000000000000 0x140000000000000000 0x100000000000000000 := by
  exact walk_sound 63 _ _ _ _ 0x102c88f20363448e2c30c1240509100c50a1312383901e40b18185d10d24507183c58588245ce89104030f4280f9e2c38696402c90824249173818a9c204d1091640c9c361c61a0c4048d3e7861c242c61e301cda02c3071c1868a0a 0 (by decide +kernel) 68
private theorem h33 : ¬Fits 68 0xfffffffffffffffc0 0x1bb000000000000000 0x14a000000000000000 0x100000000000000000 := by
  exact walk_sound 63 _ _ _ _ 0x7898d1e7080a24807903a2c5093e447153e345973e38486225869140285963e547061c7879c2a40a0d188888e125470d242cb11268070c1220e111a486123080609284cf90245061c3868c9b443430f1c7ca0c2c7078a1e4c717227c5861e70a173254d1f4034407 0 (by decide +kernel) 68
private theorem h34 : ¬Fits 68 0xfffffffffffffffc0 0x1bb000000000000000 0x140000000000000000 0x108000000000000000 := by
  exact walk_sound 63 _ _ _ _ 0x3448f0d2c44e1018889101449012181c992263059a1e3879c2224c13287c68b0c7d0121c4898c147c70f208478a1658521181858f2c3c514382cf131858e8c124098e248470c287069b3e4cb0e18789891e5888c1474a09244878c2434e0f3058b1d4030507345c50e281c9900c807092c4c6151438d8c3c64b210c34c942a70c0c3e58588 0 (by decide +kernel) 68
private theorem h35 : ¬Fits 68 0xfffffffffffffffe0 0x1bb000000000000000 0x140000000000000000 0x100000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h32
  · intro e0 bit; exact h33
  · intro e0 e1 bit; exact h34
private theorem h36 : ¬Fits 68 0xeffffffffffffffa0 0x1b6c00000000000000 0x154000000000000000 0x100000000000000010 := by
  exact walk_sound 62 _ _ _ _ 0x109d3a4079f2828e921c5c60b144890b1240e8f2c6858934289111650e8c142069b283c892144cf8d122d0121848d8c1c3c98c1e2c69d2020295287078c42486161a302882270d111e2c520284c990405c6893c288171034e8e124872220486993a4c485404c68e387469118788143c48587 0 (by decide +kernel) 68
private theorem h37 : ¬Fits 68 0xeffffffffffffffa0 0x1b0000000000000000 0x155500000000000000 0x100000000000000010 := by
  exact walk_sound 62 _ _ _ _ 0x202630aa11c24815144ce8a181c59122249201c30a2022445900e14b0b2c2c48f2e3460a2c1cf9d163d0a01284e091660e1d2840a0538585922c2849a3a2881c141ca95164859c1424608 0 (by decide +kernel) 68
private theorem h38 : ¬Fits 68 0xeffffffffffffffa0 0x1b0000000000000000 0x154000000000000000 0x104000000000000010 := by
  exact walk_sound 62 _ _ _ _ 0x4274898167850e2620616163c988222c9081484f8d242c98d3040508128488c2c3860a225048f402c5082c84f921e4840b22507133a685890e44c1e222c90a103cc0a206468c4028a901448c0d102c48f203480f1c2099c1e20f10262069f2424a0b242050c2244493326c78e18289171a48614105cc1a122c385 0 (by decide +kernel) 68
private theorem h39 : ¬Fits 68 0xeffffffffffffffe0 0x1b0000000000000000 0x154000000000000000 0x100000000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h36
  · intro e0 bit; exact h37
  · intro e0 e1 bit; exact h38
private theorem h40 : ¬Fits 68 0xfffffffffffffffe0 0x1b0000000000000000 0x154000000000000000 0x100000000000000000 := by
  apply split (p:=64) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h39
private theorem h41 : ¬Fits 68 0xeffffffffffffffc0 0x1bd800000000000000 0x140000000000000014 0x110000000000000000 := by
  exact walk_sound 62 _ _ _ _ 0x2c7ce10184088f104480e167890b24445880e74996167088f20485873048520263cd911a5058c347d00a0e6c98d227460a1a50d0a161c4161c307161840a12185900a1024f91164c99d1a2c49436844963c5871418609122c3880a402c68d2438a1436345873c88a0c228068728406143e38488304071618508161c30418242090e244871c3e34597422061a2c64b184250506 0 (by decide +kernel) 68
private theorem h42 : ¬Fits 68 0xeffffffffffffffc0 0x1b0000000000000000 0x14a000000000000014 0x110000000000000000 := by
  exact walk_sound 62 _ _ _ _ 0x19283068b203888b247d1081284a0e2c30f111220520242d0922c4c48a2250490228058a1018e121a508951418b1030305892054b1a1834aa03050f0b18409061a24c211660b8c22506914238609107cb18282490e1840d8b1228f0e1a40f0b1248b1c1e2841c2228991142c9961858c191620e11164c611263508b1030714164cf0c1458a212424307 0 (by decide +kernel) 68
private theorem h43 : ¬Fits 68 0xeffffffffffffffc0 0x1b0000000000000000 0x140000000000000014 0x118800000000000000 := by
  exact walk_sound 62 _ _ _ _ 0x345cc8c1a68e1a1434b0d422860b244878b324060e3c4c593203c5101e34a9e1c1c40f223499e4428392262cfa13e5070a1018d111a40b0b104489d1c305182848e0a165090b2c7059b40185162c7851a1e20389 0 (by decide +kernel) 68
private theorem h44 : ¬Fits 68 0xeffffffffffffffe0 0x1b0000000000000000 0x140000000000000014 0x110000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h41
  · intro e0 bit; exact h42
  · intro e0 e1 bit; exact h43
private theorem h45 : ¬Fits 68 0xfffffffffffffffe0 0x1b0000000000000000 0x140000000000000000 0x110000000000000000 := by
  apply split (p:=64) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h44
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h46 : ¬Fits 68 0xffffffffffffffff0 0x1b0000000000000000 0x140000000000000000 0x100000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h35
  · intro e0 bit; exact h40
  · intro e0 e1 bit; exact h45
private theorem h47 : ¬Fits 68 0xf7fffffffffffff90 0x18e300000000000000 0x168000000000000000 0x100000000000000020 := by
  exact walk_sound 62 _ _ _ _ 0x109e2a28917262849214387963a2c4882a38611105900d165458f405c416422c60f402c88f3c2c4203c344843e78b0b107c88b28545091a44788264858d3c2848c266888e305091b327d009106098f36347122a30f092c849884038587 0 (by decide +kernel) 68
private theorem h48 : ¬Fits 68 0xf7fffffffffffff90 0x18c000000000000000 0x16da00000000000000 0x100000000000000020 := by
  exact walk_sound 62 _ _ _ _ 0xb3c6c78e084880d384890c082498f1e3820f3a3849c1628a8f2258f89185ce9128707901c4060b141cc922e7c587324cf071840d8c325888b404071e26346912c5c7944454a0e1a48a072c5038a42586902460a17442c488 0 (by decide +kernel) 68
private theorem h49 : ¬Fits 68 0xf7fffffffffffff90 0x18c000000000000000 0x168000000000000000 0x104000000000000020 := by
  exact walk_sound 62 _ _ _ _ 0x5c41f4270ea2206480d32506981e247203438812181c417367879026207091e3c61e262ca0f1220a932424a1e362038a2e80fa1282cc211624910182881f1c2889a18605091840b0a207850b1054e9b1e4468926549882c80d89147478a227c40c3a4869318648081458aa1242c384 0 (by decide +kernel) 68
private theorem h50 : ¬Fits 68 0xf7fffffffffffffd0 0x18c000000000000000 0x168000000000000000 0x100000000000000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h47
  · intro e0 bit; exact h48
  · intro e0 e1 bit; exact h49
private theorem h51 : ¬Fits 68 0xfffffffffffffffd0 0x18c000000000000000 0x168000000000000000 0x100000000000000000 := by
  apply split (p:=63) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h50
private theorem h52 : ¬Fits 68 0xfffffffffffffff50 0x183000000000000000 0x16b400000000000000 0x100000000000000000 := by
  exact walk_sound 63 _ _ _ _ 0x31f286490c184cf92222480e1e7880916789113e7059e2674592146890d28447041c7468a284c6103c345103e2d00a081888b2684c9a224090f2250910348889b4228488 0 (by decide +kernel) 68
private theorem h53 : ¬Fits 68 0xfffffffffffffff50 0x180000000000000000 0x16bd68000000000000 0x100000000000000000 := by
  exact walk_sound 63 _ _ _ _ 0x3e850043474a173c5cc8f386079336283173a28c184218a2222406a12064d093e3c69936446103c2890f1a6901e1674e163c84586386c41d2874a0a1234a9f143458d345500a126858b327078e 0 (by decide +kernel) 68
private theorem h54 : ¬Fits 68 0xfffffffffffffff50 0x180000000000000000 0x16b400000000000000 0x102000000000000000 := by
  exact walk_sound 63 _ _ _ _ 0xc173a7880f124069f2248e0d1848f8c2a54419103059c2438922182cf0e1e4c49232345880828e8e1e38f8f10309981078f8d184880b187c8981c4cc141a4100d0828486 0 (by decide +kernel) 68
private theorem h55 : ¬Fits 68 0xfffffffffffffffd0 0x180000000000000000 0x16b400000000000000 0x100000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h52
  · intro e0 bit; exact h53
  · intro e0 e1 bit; exact h54
private theorem h56 : ¬Fits 68 0xf7fffffffffffffc0 0x180000000000000030 0x17e800000000000000 0x108000000000000000 := by
  exact walk_sound 62 _ _ _ _ 0x9202a6c78e345038d2e3c618263441a1e34a8e2a4d00b147c9111470b8e164ce8c44446113c285883654d211684d9038286a0305069232805880e24c11184900d103cf0e124d0151e40a111c70608406098d2e58c211a3058a3a5461542206912834f172c3d0112040e8c1624d981a58720283859626485082454614403440f202c8a11424386 0 (by decide +kernel) 68
private theorem h57 : ¬Fits 68 0xf7fffffffffffffc0 0x180000000000000030 0x168000000000000000 0x118800000000000000 := by
  exact walk_sound 62 _ _ _ _ 0x2cc8c3254d12243ce952230f15188070b34285871034d9e2428991182cb15207c818427878e1e5038a1a2101f183c420262c39f223909220786871028810184899f142c913144c8a21820da01a1c309 0 (by decide +kernel) 68
private theorem h58 : ¬Fits 68 0xf7fffffffffffffd0 0x180000000000000030 0x168000000000000000 0x108000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h56
  · intro e0 e1 bit; exact h57
private theorem h59 : ¬Fits 68 0xfffffffffffffffd0 0x180000000000000000 0x168000000000000000 0x108000000000000000 := by
  apply split (p:=63) (by decide)
  · intro bit; exact h58
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h60 : ¬Fits 68 0xffffffffffffffff0 0x180000000000000000 0x168000000000000000 0x100000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h51
  · intro e0 bit; exact h55
  · intro e0 e1 bit; exact h59
private theorem h61 : ¬Fits 68 0xfffffffffffffffc0 0x19cc00000000000000 0x140000000000000000 0x120000000000000000 := by
  exact walk_sound 63 _ _ _ _ 0x38445122c2c49a263c8991c2c41d242c91c1a28a1124288a020243a02650493167cb0d20786891480b10266c60b1c4ce943a3050828787123e3cc22424cb081448b0b247050c127490a2c6c58d2c7500b32406203c34407384c6953c38410164441638305073c4c61020383912c28fa01e6108b1038d9138309221a7859c4240486 0 (by decide +kernel) 68
private theorem h62 : ¬Fits 68 0xfffffffffffffffc0 0x198000000000000000 0x14a000000000000000 0x120000000000000000 := by
  exact walk_sound 63 _ _ _ _ 0x1f4044888383070c144440b2c2c793145108b108078c2630e10102c49f2630910182078d1c4c41f287448e2a3100d1418620184880d2c50318383040b2c4468e42345101c7cea13c8908f1a54b86102d094145088a24646061624d15144500d184488e208060a267c58612689110c2d0961644a09285cb8f143088f164859c1c243141844f164034407 0 (by decide +kernel) 68
private theorem h63 : ¬Fits 68 0xfffffffffffffffc0 0x198000000000000000 0x140000000000000000 0x129000000000000000 := by
  exact walk_sound 63 _ _ _ _ 0x78c142858f14184ce911268811227048c0c6060e282880d1c245a12a306861a48a86124c78d287c30b143490c2044589204d09d303079c2a2cb1b1c3050736446923a405111e288991c243981a3c69a202ce8e1a3cf100e44f0b307c6071248b192828308 0 (by decide +kernel) 68
private theorem h64 : ¬Fits 68 0xfffffffffffffffe0 0x198000000000000000 0x140000000000000000 0x120000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h61
  · intro e0 bit; exact h62
  · intro e0 e1 bit; exact h63
private theorem h65 : ¬Fits 68 0xfffffffffffffffa0 0x186000000000000000 0x154000000000000000 0x120000000000000000 := by
  exact walk_sound 63 _ _ _ _ 0x60a194084f961c7498c3c505893c406941248e8e167878c2828b8f3a345891044e9618405101a25095185091d1624e94208071e142029b2a2c89c1e308201a3ce8c3a1458a40446103c3451e425078c1c5c88b2a506153a8079a422c4883044614281451c1a389941a3ce8c3c1448b384451520245922028a143a2c4851e546183c3849e1c2c98a3e80f1f4234407 0 (by decide +kernel) 68
private theorem h66 : ¬Fits 68 0xfffffffffffffffa0 0x180000000000000000 0x155500000000000000 0x120000000000000000 := by
  exact walk_sound 63 _ _ _ _ 0x71d2430910182c890186ca9f1424d0b2068d0b1c3cd192a60e8e1a449891250d1310286183e30f121e2c69c2234a1e143042122348911c289181634c0a1824287 0 (by decide +kernel) 68
private theorem h67 : ¬Fits 68 0xfffffffffffffffa0 0x180000000000000000 0x154000000000000000 0x124800000000000000 := by
  exact walk_sound 63 _ _ _ _ 0xa1a3a4891738890922630f1518588071234c901a5880e124cb8c226868a0e6509d164888c127488a4448594327458a121c41b242ca1a1824909208868a3a405103038593367470b2224405 0 (by decide +kernel) 68
private theorem h68 : ¬Fits 68 0xfffffffffffffffe0 0x180000000000000000 0x154000000000000000 0x120000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h65
  · intro e0 bit; exact h66
  · intro e0 e1 bit; exact h67
private theorem h69 : ¬Fits 68 0xfffffffffffffff60 0x183000000000000000 0x140000000000000000 0x132000000000000000 := by
  exact walk_sound 63 _ _ _ _ 0xa1e24408092c3cb8d1c48a09161878e2048e0b1a4c80b2a68e090c2091f2634b93403459f242490e3c3448c24405921c30fa03488688324880e1c3449224289132e745091050a112c2c305 0 (by decide +kernel) 68
private theorem h70 : ¬Fits 68 0xfffffffffffffff60 0x180000000000000000 0x142800000000000000 0x132000000000000000 := by
  exact walk_sound 63 _ _ _ _ 0x8973c6870f2c505092c4071222385172650d15428900a1220e161e6cd0f1c3c6902050d9f148479014307143e5071d1e389941624e8f1a50492267460b1414406 0 (by decide +kernel) 68
private theorem h71 : ¬Fits 68 0xfffffffffffffff60 0x180000000000000000 0x140000000000000000 0x132640000000000000 := by
  exact walk_sound 63 _ _ _ _ 0x586308498b3a7cb191e2431b3a5499d205459e2648a1a2c30b0b2e74a1c287458924749911244991122c9921640a1e162440a 0 (by decide +kernel) 68
private theorem h72 : ¬Fits 68 0xfffffffffffffffe0 0x180000000000000000 0x140000000000000000 0x132000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h69
  · intro e0 bit; exact h70
  · intro e0 e1 bit; exact h71
private theorem h73 : ¬Fits 68 0xffffffffffffffff0 0x180000000000000000 0x140000000000000000 0x120000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h64
  · intro e0 bit; exact h68
  · intro e0 e1 bit; exact h72
private theorem h74 : ¬Fits 68 0xffffffffffffffff8 0x180000000000000000 0x140000000000000000 0x100000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h46
  · intro e0 bit; exact h60
  · intro e0 e1 bit; exact h73
private theorem h75 : ¬Fits 68 0xffffffffffffffffc 0x180000000000000000 0x100000000000000000 0x100000000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h31
  · intro e0 bit; exact h74
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h76 : ¬Fits 68 0xffffffffffffffffe 0x100000000000000000 0x100000000000000000 0x100000000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h75
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬TargetSums.Avoidable 68 3 := initial h76
end KG68At68

namespace KB68
theorem forced_68 : ¬TargetSums.Avoidable 68 3 := KG68At68.result
end KB68


theorem TargetSums.composite_68 : TargetSums.composite_68.Statement := KB68.forced_68
