import TargetSums.Statements

namespace KS92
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
end KS92

namespace KS92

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

end KS92

namespace KS92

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
end KS92

namespace KG92At92
open KS92
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 92 0xffffffffffffffffeffefb0 0x1ffffffffffff00000000000 0x100000000000000000000000 0x100000000000000000000000 := by
  exact walk_sound 86 _ _ _ _ 0x44725167471d247cf0d1c7c888343c91f3cb8710124921b2244f04388898d407c709244888e3cb96ac 0 (by decide +kernel) 92
private theorem h1 : ¬Fits 92 0xffffffffffffffffeffefb0 0x1ffffff00000000000000000 0x100000100000000000000000 0x100000000000000000000000 := by
  exact walk_sound 86 _ _ _ _ 0x3c8139036a8f13348d0122880c895a5529c12a491b4a74e2a146d488328519f1e985934eb86923a5101328551281a7d28b5c58e205044d922668a2c567899f5664a8e2684d135454b133a9568e26acd192074a900e6879c4a79093083540e482d4262cb9697 0 (by decide +kernel) 92
private theorem h2 : ¬Fits 92 0xfffffffffffffffffffefb0 0x1ffffff00000000000000000 0x100000000000000000000000 0x100000000000000000000000 := by
  apply split (p:=24) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h1
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h3 : ¬Fits 92 0xffeffffffffffffffffe7b0 0x1fffffe00000000000000000 0x100100000000000000000000 0x100000000000000000001000 := by
  exact walk_sound 85 _ _ _ _ 0x192c60798367911158646934a4881c34956131258d1644b881c3459214104caa11eb49073a7130e406899e22a8e9622206a348b09a0524889d2070c20565049c0e38d264e8478d4e3d4230898a8a 0 (by decide +kernel) 92
private theorem h4 : ¬Fits 92 0xffeffffffffffffffffe7b0 0x1fff00000000000000000000 0x100300200000000000000000 0x100000000000000000001000 := by
  exact walk_sound 85 _ _ _ _ 0x3848a222c38995204c78d4c3cf8f484c7214434a9d446d1214680a2332691ae263cc1b4ab46a60e691a156455925474517 0 (by decide +kernel) 92
private theorem h5 : ¬Fits 92 0xffeffffffffffffffffe7b0 0x1fff00000000000000000000 0x100100000000000000000000 0x100200000000000000001002 := by
  exact walk_sound 85 _ _ _ _ 0x12a44cb0d9a266c895101c9253844a171e5d0261e3869f30795243c544914c68a992e78b9c2098ba030610a32e589912c109251e382ab2a58f2c1e1519b584c2075468a154070e9e525049c44b48993c9898720811a4584840a 0 (by decide +kernel) 92
private theorem h6 : ¬Fits 92 0xffeffffffffffffffffefb0 0x1fff00000000000000000000 0x100100000000000000000000 0x100000000000000000001000 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h3
  · intro e0 bit; exact h4
  · intro e0 e1 bit; exact h5
private theorem h7 : ¬Fits 92 0xfffffffffffffffffffefb0 0x1fff00000000000000000000 0x100100000000000000000000 0x100000000000000000000000 := by
  apply split (p:=80) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h6
private theorem h8 : ¬Fits 92 0xfffffffffffffffffffffb0 0x1fff00000000000000000000 0x100000000000000000000000 0x100000000000000000000000 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h2
  · intro e0 bit; exact h7
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h9 : ¬Fits 92 0xfbffffffffffffffffffd80 0x1ffffff00000000000000000 0x104000000000000000000000 0x100000000000000000000040 := by
  exact walk_sound 84 _ _ _ _ 0x223a44c0e3234c18263438a2c80a1e4c39518168cea33a8cbab4640427223110b4e205263c38e2d584ca1b4e44bad306cb93488cc9b1c4ca2c0eb4c204a78f92 0 (by decide +kernel) 92
private theorem h10 : ¬Fits 92 0xfbffffffffffffffffffd80 0x1fffe0000000000000000000 0x104820000000000000000000 0x100000000000000000000040 := by
  exact walk_sound 84 _ _ _ _ 0x201c40e1c4098b4cad1942680d8e522c9a940a0f152cad50d2a5d1161068e94464c6a2447070f 0 (by decide +kernel) 92
private theorem h11 : ¬Fits 92 0xfbffffffffffffffffffd80 0x1fffe0000000000000000000 0x104000000000000000000000 0x100800000000000000000040 := by
  exact walk_sound 84 _ _ _ _ 0x152c4854b103e4569b328890b1e5cd9b1c2cc0e502c7952c3cb2918b050b1a7491632b470d3271691161cb151e58d26364cc96382c699301cf9c4a4838a2e68a171858aa33c3c70c2e605943a38519468cb100e2cb9e1c50a0e0e64ba5524c5143280518488cf1926690213a6c688 0 (by decide +kernel) 92
private theorem h12 : ¬Fits 92 0xfbfffffffffffffffffff80 0x1fffe0000000000000000000 0x104000000000000000000000 0x100000000000000000000040 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h9
  · intro e0 bit; exact h10
  · intro e0 e1 bit; exact h11
private theorem h13 : ¬Fits 92 0xfbfffffffffffffffffff80 0x1ffe00000000000000000000 0x114400000000000000000000 0x100000000000000000000040 := by
  exact walk_sound 85 _ _ _ _ 0x48509191c50c9110acb923430d2a1a2139412608283848d991041094123839c3225217582441e24909894cb9489101c92a1ea0d98526ca0e2458d0e3488a1016986153438e9a1c24d201e7938c1c20a1c28606963640e2638888873c314a73454ca92a3ca221030a2a2470ea74c5858a 0 (by decide +kernel) 92
private theorem h14 : ¬Fits 92 0xebfffffffffffffffffff00 0x1ffffc000000000000000000 0x104000000000000000000010 0x110000000000000000000044 := by
  exact walk_sound 83 _ _ _ _ 0x587091a2c504162c38d244040514586891a34405183828d2224384145a58b1e28b4c0c 0 (by decide +kernel) 92
private theorem h15 : ¬Fits 92 0xebfffffffffffffffffff00 0x1ffe00000000000000000000 0x106080000000000000000010 0x110000000000000000000044 := by
  exact walk_sound 83 _ _ _ _ 0x1527343c60c306470b1c58e0f34ac78b14a4e912e587124a5860a32708144a44615523d60c142c4253248f192030d16484468a5a44a185c346195a3c508385528f1a5502b306c6103838b133820ca824305a43e50e131e41219406059a5650689 0 (by decide +kernel) 92
private theorem h16 : ¬Fits 92 0xebfffffffffffffffffff00 0x1ffe00000000000000000000 0x104000000000000000000010 0x112200000000000000000044 := by
  exact walk_sound 83 _ _ _ _ 0x294eb49953228d982a284183028827323539324686884a3c89a1070e8e24908881828e90286c6973cb080c1280a162eb4809344cd951e2128e2c6c41e24948881268a251c20aa520246133654d1920a0789505050b 0 (by decide +kernel) 92
private theorem h17 : ¬Fits 92 0xebfffffffffffffffffff80 0x1ffe00000000000000000000 0x104000000000000000000010 0x110000000000000000000044 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h14
  · intro e0 bit; exact h15
  · intro e0 e1 bit; exact h16
private theorem h18 : ¬Fits 92 0xfbfffffffffffffffffff80 0x1ffe00000000000000000000 0x104000000000000000000000 0x110000000000000000000044 := by
  apply split (p:=88) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h17
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h19 : ¬Fits 92 0xfbfffffffffffffffffff90 0x1ffe00000000000000000000 0x104000000000000000000000 0x100000000000000000000040 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h12
  · intro e0 bit; exact h13
  · intro e0 e1 bit; exact h18
private theorem h20 : ¬Fits 92 0xf3dfffffffffffffffff780 0x1fffff800000000000000000 0x10c200000000000000000000 0x100000000000000000000860 := by
  exact walk_sound 82 _ _ _ _ 0x2a3830eac1c3559b322499950346075474a1932706073464916584c7093270e97221ca1d1cb12a45a484293254da52a3caab2480bad1c25229326d09b40b0a0a 0 (by decide +kernel) 92
private theorem h21 : ¬Fits 92 0xf3dfffffffffffffffff780 0x1fc3f8000000000000000000 0x11ce20000000000000000000 0x100000000000000000000860 := by
  exact walk_sound 82 _ _ _ _ 0xacd903424c1a181ca2b3844b181a68c0a1220e184e385145a3568a0e7461a24b88904250d9d542840f 0 (by decide +kernel) 92
private theorem h22 : ¬Fits 92 0xf3dfffffffffffffffff780 0x1fc3f8000000000000000000 0x10c200000000000000000000 0x1100000000000000000008e6 := by
  exact walk_sound 82 _ _ _ _ 0x5a7479b58448153240b272228e275a38409526881622405192638c2622304191860d8a366968e1238c9b4268687 0 (by decide +kernel) 92
private theorem h23 : ¬Fits 92 0xf3dfffffffffffffffff790 0x1fc3f8000000000000000000 0x10c200000000000000000000 0x100000000000000000000860 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h20
  · intro e0 bit; exact h21
  · intro e0 e1 bit; exact h22
private theorem h24 : ¬Fits 92 0xf3ffffffffffffffffff790 0x1fc3f8000000000000000000 0x10c200000000000000000000 0x100000000000000000000060 := by
  apply split (p:=81) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h23
private theorem h25 : ¬Fits 92 0xf3ffffffffffffffffff790 0x1fc000000000000000000000 0x10c218400000000000000000 0x100000000000000000000060 := by
  exact walk_sound 84 _ _ _ _ 0x114a4498e386450c327452b1c3529222707a15698d95487c6a55420ca7224d39d4844b10 0 (by decide +kernel) 92
private theorem h26 : ¬Fits 92 0xf3ffffffffffffffffff790 0x1fc000000000000000000000 0x10c200000000000000000000 0x100200000000000000000060 := by
  exact walk_sound 84 _ _ _ _ 0x547cf1852449a01c2881b246cd0d1825497245c6992e60609346889d544460a106139a1e5ce0d1460a8a30a490f1064a0f38ac890383950d3ea4ba21028487 0 (by decide +kernel) 92
private theorem h27 : ¬Fits 92 0xf3fffffffffffffffffff90 0x1fc000000000000000000000 0x10c200000000000000000000 0x100000000000000000000060 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h24
  · intro e0 bit; exact h25
  · intro e0 e1 bit; exact h26
private theorem h28 : ¬Fits 92 0xfbfffffffffffffffffff90 0x1fc000000000000000000000 0x10c200000000000000000000 0x100000000000000000000040 := by
  apply split (p:=87) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h27
private theorem h29 : ¬Fits 92 0xf3ffffffffffffffffffb80 0x1fffff000000000000000000 0x104000000000000000000020 0x108000000000000000000042 := by
  exact walk_sound 83 _ _ _ _ 0x2248a93366838c26689a8201cdaa26206985660a153a752141e24da33a9ce0e 0 (by decide +kernel) 92
private theorem h30 : ¬Fits 92 0xf3ffffffffffffffffffb80 0x1ffc00000000000000000000 0x104410000000000000000020 0x108000000000000000000042 := by
  exact walk_sound 83 _ _ _ _ 0xaca0d387478e28786a35248788425cb164c407ab3034c0c2ea870b3841312183840c425941b1c6d510162038d3074c8716595931c555935291719302c81932310931c2c795507469520586153644ea334a4e9e5c40589 0 (by decide +kernel) 92
private theorem h31 : ¬Fits 92 0xf3ffffffffffffffffffb80 0x1ffc00000000000000000000 0x104000000000000000000020 0x108420000000000000000042 := by
  exact walk_sound 83 _ _ _ _ 0x5ab0c9b2ea4d8c2c6c5882c605a11a585880e64798342cb9140486881ca4b8c346c80e1c5ce0c34a870d109cf903840a8c1c5cd0d2eb070c101cf96246458e3070c93303839a2a8480b1c908271a50d9e341c789 0 (by decide +kernel) 92
private theorem h32 : ¬Fits 92 0xf3fffffffffffffffffff80 0x1ffc00000000000000000000 0x104000000000000000000020 0x108000000000000000000042 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h29
  · intro e0 bit; exact h30
  · intro e0 e1 bit; exact h31
private theorem h33 : ¬Fits 92 0xf3fffffffffffffffffff80 0x1fc000000000000000000000 0x114400000000000000000022 0x108000000000000000000042 := by
  exact walk_sound 84 _ _ _ _ 0x149d166caab3c40b97262c3a93444f0d3260619283058710a929230606082cb899a563040e12a898b3830b161e954921034fa726a082b445c69c163d0102868c081668f8c3e9878b12391941e74c892098b9130b488e10986963224e181a20e29203039912a8f0e5a74b2120307942a1cb222440b162074d99384458a 0 (by decide +kernel) 92
private theorem h34 : ¬Fits 92 0xe3ffffffffffffffffffd80 0x1fcfe0000000000000000000 0x104000000000000000000030 0x118800000000000000000046 := by
  exact walk_sound 82 _ _ _ _ 0xa4e0f343d3901635292204cb8b0e593931a215ab3438b8d32305ab3838dad1c304271c58e08364470b3c4869b4e4058c0e5cba21c4c9923c3cc2c1834d1d4e8080a 0 (by decide +kernel) 92
private theorem h35 : ¬Fits 92 0xe3ffffffffffffffffffd80 0x1fc000000000000000000000 0x104820000000000000000030 0x118800000000000000000046 := by
  exact walk_sound 82 _ _ _ _ 0x52c305488d346c5143e5868b52708172c3051a342ccac1e28708566c71e2c2c61c2aa488f1460d2b1c48f293c61719205c98b2230407 0 (by decide +kernel) 92
private theorem h36 : ¬Fits 92 0xe3ffffffffffffffffffd80 0x1fc000000000000000000000 0x104000000000000000000030 0x1188c4000000000000000046 := by
  exact walk_sound 82 _ _ _ _ 0x5278f185478717524c7a02a45211201ca171e6958f0e285ac2240e951e38c1f1e51413105d68f3e7c7880e34a12566c826324caab1e2842c1a64bad1e2ccaa242038c 0 (by decide +kernel) 92
private theorem h37 : ¬Fits 92 0xe3fffffffffffffffffff80 0x1fc000000000000000000000 0x104000000000000000000030 0x118800000000000000000046 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h34
  · intro e0 bit; exact h35
  · intro e0 e1 bit; exact h36
private theorem h38 : ¬Fits 92 0xf3fffffffffffffffffff80 0x1fc000000000000000000000 0x104000000000000000000020 0x118800000000000000000046 := by
  apply split (p:=88) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h37
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h39 : ¬Fits 92 0xf3fffffffffffffffffff90 0x1fc000000000000000000000 0x104000000000000000000020 0x108000000000000000000042 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h32
  · intro e0 bit; exact h33
  · intro e0 e1 bit; exact h38
private theorem h40 : ¬Fits 92 0xfbfffffffffffffffffff90 0x1fc000000000000000000000 0x104000000000000000000000 0x108000000000000000000042 := by
  apply split (p:=87) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h39
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h41 : ¬Fits 92 0xfbfffffffffffffffffffb0 0x1fc000000000000000000000 0x104000000000000000000000 0x100000000000000000000040 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h19
  · intro e0 bit; exact h28
  · intro e0 e1 bit; exact h40
private theorem h42 : ¬Fits 92 0xfffffffffffffffffffffb0 0x1fc000000000000000000000 0x104000000000000000000000 0x100000000000000000000000 := by
  apply split (p:=86) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h41
private theorem h43 : ¬Fits 92 0xffffffffffffffffffffff0 0x1fc000000000000000000000 0x100000000000000000000000 0x100000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h8
  · intro e0 bit; exact h42
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h44 : ¬Fits 92 0xdfffffffffffffffffff760 0x1ffffff80000000000000000 0x120000000000000000000000 0x100000000000000000000008 := by
  exact walk_sound 85 _ _ _ _ 0x11a620949270a84c222a4cf0a4a8521c0a6d69b549949a22b0c9a443450d10a54052aa89a33098a291eb1696 0 (by decide +kernel) 92
private theorem h45 : ¬Fits 92 0xdfffffffffffffffffff760 0x1fffc0000000000000000000 0x120240000000000000000000 0x100000000000000000000008 := by
  exact walk_sound 85 _ _ _ _ 0xa0309189c41b1a994ac3a84f1f289d21c2250ea028304ac34a4a2812a90ad0a18529366c81b18a079d4e6868e 0 (by decide +kernel) 92
private theorem h46 : ¬Fits 92 0xdfffffffffffffffffff760 0x1fffc0000000000000000000 0x120000000000000000000000 0x100200000000000000000008 := by
  exact walk_sound 85 _ _ _ _ 0x30b152d2c6060d2e5c7974a5468a2898d933c989900a84b952c5c70c48712a4284430d2a5c79138596981a2951d4cb46975444e1b506828c3864e113c607ab545c6265a50488 0 (by decide +kernel) 92
private theorem h47 : ¬Fits 92 0xdffffffffffffffffffff60 0x1fffc0000000000000000000 0x120000000000000000000000 0x100000000000000000000008 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h44
  · intro e0 bit; exact h45
  · intro e0 e1 bit; exact h46
private theorem h48 : ¬Fits 92 0xddfffffffffffffffffff20 0x1fff80000000000000000000 0x122400000000000000000000 0x100000000000000000000088 := by
  exact walk_sound 84 _ _ _ _ 0x4c82a3444a8956a0d91302cf11285c8084884b984844a0d547469428402955a48ba52414596342d128223891c4e642894a78913465879324a4b1c486460a 0 (by decide +kernel) 92
private theorem h49 : ¬Fits 92 0xddfffffffffffffffffff20 0x1fe000000000000000000000 0x126c90000000000000000000 0x100000000000000000000088 := by
  exact walk_sound 84 _ _ _ _ 0x149f2054c0a1eb4a96324451016a0d9130b068b3834a8c2ea068b1421193246069a5640899146461338953ae546059e3a288880a60e8b2a585882e7879a5640405306841f5240597524548b0a287912688d984854995503c90c343d2a82c28b2014349a62c5caa81434809 0 (by decide +kernel) 92
private theorem h50 : ¬Fits 92 0xd9fffffffffffffffffff00 0x1fff00000000000000000000 0x122400000000000000000048 0x10400000000000000000008a := by
  exact walk_sound 82 _ _ _ _ 0x12142480a0d369c789185ce903ca06882eb0e944a4481d283c40c444881b10553941c2d40b2c6469f3068589306849a4a3c5881658c8e344c80d28a4b9b546060a 0 (by decide +kernel) 92
private theorem h51 : ¬Fits 92 0xd9fffffffffffffffffff00 0x1fe000000000000000000000 0x12b52000000000000000004a 0x10400000000000000000008a := by
  exact walk_sound 82 _ _ _ _ 0x16981858a8f1a74d0a30a460d3c9078b1c909133638f291e34aad22a162e5690c0c362c81a20acd11585490f4644709145c72b40747ac1c64a25243451e1a60c181a2cda91e30488 0 (by decide +kernel) 92
private theorem h52 : ¬Fits 92 0xd9fffffffffffffffffff00 0x1fe000000000000000000000 0x122400000000000000000048 0x10c20000000000000000008e := by
  exact walk_sound 82 _ _ _ _ 0x5a7159d164949b2664d8c1e98f8f2a5481114a0c112c6858a5aa4a19544880c347c81b5040609546c81c2ab890d3280619544c69c28352ac16245201258b0f32b0789165cc971a8160f1268e29322c508 0 (by decide +kernel) 92
private theorem h53 : ¬Fits 92 0xd9fffffffffffffffffff20 0x1fe000000000000000000000 0x122400000000000000000048 0x10400000000000000000008a := by
  apply split (p:=5) (by decide)
  · intro bit; exact h50
  · intro e0 bit; exact h51
  · intro e0 e1 bit; exact h52
private theorem h54 : ¬Fits 92 0xddfffffffffffffffffff20 0x1fe000000000000000000000 0x122400000000000000000000 0x10400000000000000000008a := by
  apply split (p:=86) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h53
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h55 : ¬Fits 92 0xddfffffffffffffffffff60 0x1fe000000000000000000000 0x122400000000000000000000 0x100000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h48
  · intro e0 bit; exact h49
  · intro e0 e1 bit; exact h54
private theorem h56 : ¬Fits 92 0xdffffffffffffffffffff60 0x1fe000000000000000000000 0x122400000000000000000000 0x100000000000000000000008 := by
  apply split (p:=85) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h55
private theorem h57 : ¬Fits 92 0xddfffffffffffffffffff20 0x1fff80000000000000000000 0x120000000000000000000090 0x102000000000000000000008 := by
  exact walk_sound 84 _ _ _ _ 0x149c1c4851c343cc9e1634b9b14612121a307153034aa81c40da01c8090a585860932a852d465088c4e5479d2a3848b563cd165a4851d544048d464c9133638e9e12655111430f0f2a7ca0a166c5a12a3849e326d61a1a20d952488d892e3cb901848d1618692921e20e252844e122a2959a2cb4a0d345c62c2038a173c68995323d6925458585 0 (by decide +kernel) 92
private theorem h58 : ¬Fits 92 0xd9fffffffffffffffffff00 0x1fff00000000000000000000 0x124800000000000000000092 0x102000000000000000000048 := by
  exact walk_sound 82 _ _ _ _ 0x30586974e4051232acf14525881a303840b4244b9c263451c2e28ba1242c40c524c9143438e16167521014350112a68d0d1474a8a32a070b104ce1a5060609 0 (by decide +kernel) 92
private theorem h59 : ¬Fits 92 0xd9fffffffffffffffffff00 0x1fe000000000000000000000 0x12da40000000000000000096 0x102000000000000000000048 := by
  exact walk_sound 82 _ _ _ _ 0xa8b223060626362c6143c38bac1a2cca51a2931f207960c1a80c0c3aa070d14a050a30a060e162521c1e71692187158e1a695923aa0e9a3e40a13585450d506071d2a9478c20254193a38e9e229080a1e7c617346468a22b092c1638488 0 (by decide +kernel) 92
private theorem h60 : ¬Fits 92 0xd9fffffffffffffffffff00 0x1fe000000000000000000000 0x124800000000000000000092 0x10a10000000000000000004a := by
  exact walk_sound 82 _ _ _ _ 0x149e2e556971c705aa342ce9d16287a8303cc181e3571f286948f182842a2c44f0d347c69b2c3c508325099c5438694523d48c142cb28564cd8f2e685985a3c40a344d48f1458519245ca284040609 0 (by decide +kernel) 92
private theorem h61 : ¬Fits 92 0xd9fffffffffffffffffff20 0x1fe000000000000000000000 0x124800000000000000000092 0x102000000000000000000048 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h58
  · intro e0 bit; exact h59
  · intro e0 e1 bit; exact h60
private theorem h62 : ¬Fits 92 0xddfffffffffffffffffff20 0x1fe000000000000000000000 0x124800000000000000000092 0x102000000000000000000008 := by
  apply split (p:=86) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h61
private theorem h63 : ¬Fits 92 0xddfffffffffffffffffff20 0x1fe000000000000000000000 0x120000000000000000000090 0x106080000000000000000008 := by
  exact walk_sound 84 _ _ _ _ 0xad62e1ea062d28450942e414171e40e911660f2516447263044c1722386aa20586982c3862a2c50b2126405ac3644e2a1e38d181c6558d182c41b54750a12220a242e40d18285ca1f0a85314165512c5a4468a 0 (by decide +kernel) 92
private theorem h64 : ¬Fits 92 0xddfffffffffffffffffff60 0x1fe000000000000000000000 0x120000000000000000000090 0x102000000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h57
  · intro e0 bit; exact h62
  · intro e0 e1 bit; exact h63
private theorem h65 : ¬Fits 92 0xdffffffffffffffffffff60 0x1fe000000000000000000000 0x120000000000000000000000 0x102000000000000000000008 := by
  apply split (p:=85) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h64
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h66 : ¬Fits 92 0xdffffffffffffffffffffe0 0x1fe000000000000000000000 0x120000000000000000000000 0x100000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h47
  · intro e0 bit; exact h56
  · intro e0 e1 bit; exact h65
private theorem h67 : ¬Fits 92 0xddfffffffffffffffffff40 0x1efde0000000000000000000 0x132000000000000000000000 0x100000000000000000000088 := by
  exact walk_sound 84 _ _ _ _ 0x14951e64d0b1864e0b28a4690143cb10344c68c324871e5a3c60b105559c1e6ce8b1858d90325c588389c80a1a90a11345058a38654111620c19225d6101a74d9d3c3c4a22c38a2d243d29928591931a28e0a3040f16224d3912c8caa25a2868942588195a347193c849111074e222044b9d52684095070a174e4c8092250fac2a6ce135260606 0 (by decide +kernel) 92
private theorem h68 : ¬Fits 92 0xddfffffffffffffffffff40 0x1e3c00000000000000000000 0x13b900000000000000000000 0x100000000000000000000088 := by
  exact walk_sound 84 _ _ _ _ 0x70d0b34a068e1c98aa53c5cb18243c8aa3440ca62a48421244c89c1a2cc152820f17385079e4c44e282820609 0 (by decide +kernel) 92
private theorem h69 : ¬Fits 92 0xddffffffffffffffffffb40 0x1e3f8f000000000000000000 0x132000000000000000000000 0x10800000000000000000008c := by
  exact walk_sound 83 _ _ _ _ 0x2a323901d104d20f1230d193230cab1e4548f122c32c36396112a6ce0b0c6cd8638b478b106cbad2a30d151ca098d 0 (by decide +kernel) 92
private theorem h70 : ¬Fits 92 0xddffffffffffffffffffb40 0x1e3c00000000000000000000 0x1324c8000000000000000000 0x10800000000000000000008c := by
  exact walk_sound 83 _ _ _ _ 0x171a205ce8d106cb8c309488d16a8d0b3c20ea92230f2826b0f154a64917342058e4e7c69c262c71c5a40c262220609 0 (by decide +kernel) 92
private theorem h71 : ¬Fits 92 0xddffffffffffffffffffb40 0x1e3c00000000000000000000 0x132000000000000000000000 0x10842000000000000000008c := by
  exact walk_sound 83 _ _ _ _ 0x9559912b4b0c1ea4c8d36b4c0c1280b10367478b546c61a1c5860d1e54e8c2c9c98e1278c92285070b2c6049b463868c10a50102e6c60b32646164c40709484c89a185c48d32486ad182c406 0 (by decide +kernel) 92
private theorem h72 : ¬Fits 92 0xddfffffffffffffffffff40 0x1e3c00000000000000000000 0x132000000000000000000000 0x10800000000000000000008c := by
  apply split (p:=10) (by decide)
  · intro bit; exact h69
  · intro e0 bit; exact h70
  · intro e0 e1 bit; exact h71
private theorem h73 : ¬Fits 92 0xddfffffffffffffffffff60 0x1e3c00000000000000000000 0x132000000000000000000000 0x100000000000000000000088 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h67
  · intro e0 bit; exact h68
  · intro e0 e1 bit; exact h72
private theorem h74 : ¬Fits 92 0xdffffffffffffffffffff60 0x1e3c00000000000000000000 0x132000000000000000000000 0x100000000000000000000008 := by
  apply split (p:=85) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h73
private theorem h75 : ¬Fits 92 0xdffffffffffffffffffff60 0x1e0000000000000000000000 0x132640000000000000000000 0x100000000000000000000008 := by
  exact walk_sound 86 _ _ _ _ 0x6a8383921922709083a4c81b2468a9f2648409385ca9c1e6d613107149250a46163c2048a20408a528a09924c8c524408079c3260510489d42a52355ad5c5041f2e24bad465d6ad328d7162a989262098c8d1220dac4a6c69d2ab099530293965628c2a142029c3a58990209550a346cca71a3070b 0 (by decide +kernel) 92
private theorem h76 : ¬Fits 92 0xddfffffffffffffffffff40 0x1e00000000000000000000f0 0x13b900000000000000000000 0x102000000000000000000008 := by
  exact walk_sound 84 _ _ _ _ 0x1d5a84a11167871338357191e60d901430b29424971b368c70c1620a9828646961e28e0f4244519583460b4854a293428e174c3c40f329869b1498595343cfaa1440e225c389a41ea068a10304994e7c716344d60e1234b9a18616101e20cac26b0b97245931a186cc881a68e082c4d20f1a38586 0 (by decide +kernel) 92
private theorem h77 : ¬Fits 92 0xddfffffffffffffffffff40 0x1e00000000000000000000f0 0x132000000000000000000000 0x10a100000000000000000008 := by
  exact walk_sound 84 _ _ _ _ 0x84aa52240a152458a262a4949a1465694123d199223cd1a1034d1a106d11220255ab244c72a243c92422404ab2640a2b1c3cc991c5928f142440b36b0f9920215171e6c52d3434ca5203d38b3e3ca1d167c79d262c41b5834ba61cb0589145cb8b22989281434606 0 (by decide +kernel) 92
private theorem h78 : ¬Fits 92 0xddfffffffffffffffffff60 0x1e00000000000000000000f0 0x132000000000000000000000 0x102000000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h76
  · intro e0 e1 bit; exact h77
private theorem h79 : ¬Fits 92 0xdffffffffffffffffffff60 0x1e0000000000000000000000 0x132000000000000000000000 0x102000000000000000000008 := by
  apply split (p:=85) (by decide)
  · intro bit; exact h78
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h80 : ¬Fits 92 0xdffffffffffffffffffffe0 0x1e0000000000000000000000 0x132000000000000000000000 0x100000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h74
  · intro e0 bit; exact h75
  · intro e0 e1 bit; exact h79
private theorem h81 : ¬Fits 92 0xdfffffffffffffffffffec0 0x1efef0000000000000000000 0x120000000000000000000000 0x110000000000000000000008 := by
  exact walk_sound 85 _ _ _ _ 0x5d39b205d69338a09071858a8f2c94a9242ac7ae52b470716b4e90325470b3234e0b36b478918a4c1130ac78c3480d0c2ca0f1f1a2431728ad716345c6a4225151352b4a8a 0 (by decide +kernel) 92
private theorem h82 : ¬Fits 92 0xdeffffffffffffffffffe40 0x1efde0000000000000000000 0x121200000000000000000000 0x110000000000000000000118 := by
  exact walk_sound 83 _ _ _ _ 0xacc8f1264c8c3ab46891664d8d363d3121824d1b4e6458a36a4d0f5a44a1550446093864d8c369c88d1488a912c488893a4d2921e28e124e3851c5254586 0 (by decide +kernel) 92
private theorem h83 : ¬Fits 92 0xdeffffffffffffffffffe40 0x1ef000000000000000000000 0x123624000000000000000000 0x110000000000000000000118 := by
  exact walk_sound 83 _ _ _ _ 0xa8c903e6060e526489952405a60c68f0e344c78b3a6881a52306a2361849b3040bac1c18d291e2cf2c1c7cc1c2830a2c3a2c89c3a703091a78a921e7872d1a5c82128304983834d25243830a 0 (by decide +kernel) 92
private theorem h84 : ¬Fits 92 0xdeffffffffffffffffffe40 0x1ef000000000000000000000 0x121200000000000000000000 0x11220000000000000000011a := by
  exact walk_sound 83 _ _ _ _ 0x2750b559f1a2d398247d5121825594224d5911c7cb8e30b468c16286ab3640b991a608901230c1722554921c6482c18a14ad1624506 0 (by decide +kernel) 92
private theorem h85 : ¬Fits 92 0xdeffffffffffffffffffec0 0x1ef000000000000000000000 0x121200000000000000000000 0x110000000000000000000118 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h82
  · intro e0 bit; exact h83
  · intro e0 e1 bit; exact h84
private theorem h86 : ¬Fits 92 0xdfffffffffffffffffffec0 0x1ef000000000000000000000 0x121200000000000000000000 0x110000000000000000000008 := by
  apply split (p:=84) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h85
private theorem h87 : ¬Fits 92 0xdeffffffffffffffffffe40 0x1efde0000000000000000000 0x120000000000000000000120 0x111100000000000000000008 := by
  exact walk_sound 83 _ _ _ _ 0x58607972a407212644f98202cd153e4870a0c6108a344088d3068b0b425c609 0 (by decide +kernel) 92
private theorem h88 : ¬Fits 92 0xdeffffffffffffffffffe40 0x1ef000000000000000000000 0x122400000000000000000122 0x111100000000000000000008 := by
  exact walk_sound 83 _ _ _ _ 0x2c1e5c6aa2c348a8343cb2a20385272840e9b1e38c9818493911e2c4aa2c2cb201438d9b167558e1430c191c6948f16615911a5948c1628b9916713901a256971664d901c30c1c1c6558e1628f151c65590346cda01430486 0 (by decide +kernel) 92
private theorem h89 : ¬Fits 92 0xdeffffffffffffffffffe40 0x1ef000000000000000000000 0x120000000000000000000120 0x113322000000000000000008 := by
  exact walk_sound 83 _ _ _ _ 0x30b152d545499e1e8898e1e60690586cc8b1aa8d8e30a490b1448c0e3e7468b34687191e4848a0c98e102e5070a2670a1e264048c 0 (by decide +kernel) 92
private theorem h90 : ¬Fits 92 0xdeffffffffffffffffffec0 0x1ef000000000000000000000 0x120000000000000000000120 0x111100000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h87
  · intro e0 bit; exact h88
  · intro e0 e1 bit; exact h89
private theorem h91 : ¬Fits 92 0xdfffffffffffffffffffec0 0x1ef000000000000000000000 0x120000000000000000000000 0x111100000000000000000008 := by
  apply split (p:=84) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h90
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h92 : ¬Fits 92 0xdffffffffffffffffffffc0 0x1ef000000000000000000000 0x120000000000000000000000 0x110000000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h81
  · intro e0 bit; exact h86
  · intro e0 e1 bit; exact h91
private theorem h93 : ¬Fits 92 0xdeffffffffffffffffffe80 0x1e7e78000000000000000000 0x129000000000000000000000 0x110000000000000000000118 := by
  exact walk_sound 83 _ _ _ _ 0x14942264e091834c181864696182439a3044b901a24da71e3051b20b0e11366889b3a6d08f141c618206c51a52384972c248232434f1b487c88b 0 (by decide +kernel) 92
private theorem h94 : ¬Fits 92 0xdeffffffffffffffffffe80 0x1e1e00000000000000000000 0x12da40000000000000000000 0x110000000000000000000118 := by
  exact walk_sound 83 _ _ _ _ 0x15a9546c689445479c1c2951e246c72224286075470798244471d36351111864ca71c2838b 0 (by decide +kernel) 92
private theorem h95 : ¬Fits 92 0xdeffffffffffffffffffe80 0x1e1e00000000000000000000 0x129000000000000000000000 0x11440000000000000000011c := by
  exact walk_sound 83 _ _ _ _ 0x2d4838a1812a4b111a54b0e2cb060f14a099036b460f326861a543868a16a4d12386c68c307861c5a3c68b506c8242430d9b1a716891680a2a2c3c507 0 (by decide +kernel) 92
private theorem h96 : ¬Fits 92 0xdeffffffffffffffffffec0 0x1e1e00000000000000000000 0x129000000000000000000000 0x110000000000000000000118 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h93
  · intro e0 bit; exact h94
  · intro e0 e1 bit; exact h95
private theorem h97 : ¬Fits 92 0xdfffffffffffffffffffec0 0x1e1e00000000000000000000 0x129000000000000000000000 0x110000000000000000000008 := by
  apply split (p:=84) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h96
private theorem h98 : ¬Fits 92 0xdfffffffffffffffffffec0 0x1e0000000000000000000000 0x129290000000000000000000 0x110000000000000000000008 := by
  exact walk_sound 85 _ _ _ _ 0xa4c6879a30287193040d1d5c2858c2a54bad52a96272c54a18427481a321c5ad2c4ce0638649071458e923c2ce131c18fa92671110181c48d 0 (by decide +kernel) 92
private theorem h99 : ¬Fits 92 0xdfffffffffffffffffffec0 0x1e0000000000000000000000 0x129000000000000000000000 0x111100000000000000000008 := by
  exact walk_sound 85 _ _ _ _ 0x162e224c9961e510942240e0c366080952a951422354132068c911828caa3234b152031090226872e3658f921a24506546c69b2a4871b1c50c903060716583848a0cacf16344480f2268814464049346496091418587 0 (by decide +kernel) 92
private theorem h100 : ¬Fits 92 0xdffffffffffffffffffffc0 0x1e0000000000000000000000 0x129000000000000000000000 0x110000000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h97
  · intro e0 bit; exact h98
  · intro e0 e1 bit; exact h99
private theorem h101 : ¬Fits 92 0xdffffffffffffffffffff80 0x1e7800000000000000000000 0x120000000000000000000000 0x118800000000000000000008 := by
  exact walk_sound 85 _ _ _ _ 0x89418386482b286c62c3c30e1c1c1c4242e44d1a10286a734348983820614323cc17182052b3c4cc991430d171a6548f142039422acf10384958e1e2d49a2478d181c34d191c756101a2141824688901a5ce8b40b478c1070c8e34b470b2c6471d562c69e36a4c0c1474c9b10595901658f0c3cb460a3ea491d52306883260b223838389 0 (by decide +kernel) 92
private theorem h102 : ¬Fits 92 0xdffffffffffffffffffff80 0x1e0000000000000000000000 0x124800000000000000000000 0x118800000000000000000008 := by
  exact walk_sound 85 _ _ _ _ 0x2c2e5c9272e34d8e26b0c912e5468b28508994e3858a12acc8f365138e1235197285530f186d62a1c24508586071a303c523364cd8936b080c167c7143630d98543c59d5860e8c2a24407 0 (by decide +kernel) 92
private theorem h103 : ¬Fits 92 0xdffffffffffffffffffff80 0x1e0000000000000000000000 0x120000000000000000000000 0x11ce20000000000000000008 := by
  exact walk_sound 85 _ _ _ _ 0x162c2a696942a614981a64c0a1c54c8a2078a8f16a4c8f5a609903a1c5173c3cc925a403891880c9e387079244305953844e9b303058a3e4c91e1e7069e283c5183038d19503460712a16aa323849e2440c0e166951d1a5cc2d1c3c52a3248c161c2cd171a7960f1630388 0 (by decide +kernel) 92
private theorem h104 : ¬Fits 92 0xdffffffffffffffffffffc0 0x1e0000000000000000000000 0x120000000000000000000000 0x118800000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h101
  · intro e0 bit; exact h102
  · intro e0 e1 bit; exact h103
private theorem h105 : ¬Fits 92 0xdffffffffffffffffffffe0 0x1e0000000000000000000000 0x120000000000000000000000 0x110000000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h92
  · intro e0 bit; exact h100
  · intro e0 e1 bit; exact h104
private theorem h106 : ¬Fits 92 0xdfffffffffffffffffffff0 0x1e0000000000000000000000 0x120000000000000000000000 0x100000000000000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h66
  · intro e0 bit; exact h80
  · intro e0 e1 bit; exact h105
private theorem h107 : ¬Fits 92 0xffffffffffffffffffffff0 0x1e0000000000000000000000 0x120000000000000000000000 0x100000000000000000000000 := by
  apply split (p:=89) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h106
private theorem h108 : ¬Fits 92 0xffffffffffffffffffffff8 0x1e0000000000000000000000 0x100000000000000000000000 0x100000000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h43
  · intro e0 bit; exact h107
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h109 : ¬Fits 92 0xffffffffffffffffffffbc0 0x1bffff600000000000000000 0x140000000000000000000000 0x100000000000000000000000 := by
  exact walk_sound 86 _ _ _ _ 0x4a98da4206cf19523059d30655892468c181a9441816550174464b184c911202a74a9230951ab4270f94 0 (by decide +kernel) 92
private theorem h110 : ¬Fits 92 0xffffffffffffffffffffbc0 0x1bfd80000000000000000000 0x140500000000000000000000 0x100000000000000000000000 := by
  exact walk_sound 86 _ _ _ _ 0x64589402cda61a2440d3694488344931a2070d2258607231c5cd09345518f1220e1812b068b566cb18283859c52484972a5c6992a354a756483102a709153ea0989387092250444953a78c06544c38c 0 (by decide +kernel) 92
private theorem h111 : ¬Fits 92 0xffffffffffffffffffffbc0 0x1bfd80000000000000000000 0x140000000000000000000000 0x100400000000000000000000 := by
  exact walk_sound 86 _ _ _ _ 0x6561c1624f125a6839a483c6a030589202c3861750809182ca09100c90c933678907367561526250942460e072a6880f3ca8795545071e406c38d3c78a0c306922e1c5c32a5658588 0 (by decide +kernel) 92
private theorem h112 : ¬Fits 92 0xfffffffffffffffffffffc0 0x1bfd80000000000000000000 0x140000000000000000000000 0x100000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h109
  · intro e0 bit; exact h110
  · intro e0 e1 bit; exact h111
private theorem h113 : ¬Fits 92 0xf5fffffffffffffffffff40 0x1bb760000000000000000000 0x14a000000000000000000000 0x1000000000000000000000a0 := by
  exact walk_sound 84 _ _ _ _ 0x5468798302869b342cb2b1a286212048a25203d09c56386094444a953624b19287498b208489236785893a78892282861838a0d0d0c654191e6c6972230d193c34b9c3ca068f14908143e6860932a888e2c688a1545849640a8d8b0c94c962e8c9142ca0c1c5068688 0 (by decide +kernel) 92
private theorem h114 : ¬Fits 92 0xf5fffffffffffffffffff40 0x1bb000000000000000000000 0x14a940000000000000000000 0x1000000000000000000000a0 := by
  exact walk_sound 84 _ _ _ _ 0x5630b0b2e6860d5474596584880a507069a4a4479d2640d281a2c509486869434287292844aab1e3459a165cd0f2ab46ab1838486505099e2e2869c3030a281c285965a4d02a326d4971a64d0b183831e32a868f3a94d2254b541a2a40b2c3644d8c3a5868e1288a103e746983040aa724305922640ead2238b9a2068e2a1c30488 0 (by decide +kernel) 92
private theorem h115 : ¬Fits 92 0xf5fffffffffffffffffffc0 0x1bb000000000000000000000 0x14a000000000000000000000 0x1000000000000000000000a0 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h113
  · intro e0 bit; exact h114
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h116 : ¬Fits 92 0xfdfffffffffffffffffffc0 0x1bb000000000000000000000 0x14a000000000000000000000 0x100000000000000000000080 := by
  apply split (p:=87) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h115
private theorem h117 : ¬Fits 92 0xfffffffffffffffffffffc0 0x1bb000000000000000000000 0x14a000000000000000000000 0x100000000000000000000000 := by
  apply split (p:=85) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h116
private theorem h118 : ¬Fits 92 0xf7ffffffffffffffffffec0 0x1bbbb0000000000000000000 0x140000000000000000000028 0x108000000000000000000000 := by
  exact walk_sound 85 _ _ _ _ 0x4e7c81a364c51d3250ba7184839e3244e0c365d6901c2561b24443182e1c61640389aa2a18519321cb242630e923028eaa2a1869b2e64a132a504aa30a07a44eb0b0b 0 (by decide +kernel) 92
private theorem h119 : ¬Fits 92 0xf6ffffffffffffffffffe40 0x1bb760000000000000000000 0x141400000000000000000028 0x108000000000000000000108 := by
  exact walk_sound 83 _ _ _ _ 0x5a58718303c4a32258b1f283c625224c91b1294d1158247942858c23223cea0526060a 0 (by decide +kernel) 92
private theorem h120 : ¬Fits 92 0xf6ffffffffffffffffffe40 0x1bb000000000000000000000 0x143c28000000000000000028 0x108000000000000000000108 := by
  exact walk_sound 83 _ _ _ _ 0x16182278aab162471d28587a822a048e1850b0f30ac80d30ac92b4e8079336247202c4ce141a3861852706972c384984038f211e4460a 0 (by decide +kernel) 92
private theorem h121 : ¬Fits 92 0xf6ffffffffffffffffffe40 0x1bb000000000000000000000 0x141400000000000000000028 0x10a10000000000000000010a := by
  exact walk_sound 83 _ _ _ _ 0xa0da83651417166568d1cacc90305870c14a90103c3ca9e16714111e2948f1639498342c5184a4c60616acc0f3638e141e28d1c1c6d68a0c6d51d322cd0e504859c543830c3e6cda8163cea05060609 0 (by decide +kernel) 92
private theorem h122 : ¬Fits 92 0xf6ffffffffffffffffffec0 0x1bb000000000000000000000 0x141400000000000000000028 0x108000000000000000000108 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h119
  · intro e0 bit; exact h120
  · intro e0 e1 bit; exact h121
private theorem h123 : ¬Fits 92 0xf7ffffffffffffffffffec0 0x1bb000000000000000000000 0x141400000000000000000028 0x108000000000000000000000 := by
  apply split (p:=84) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h122
private theorem h124 : ¬Fits 92 0xf7ffffffffffffffffffec0 0x1bb000000000000000000000 0x140000000000000000000028 0x109080000000000000000000 := by
  exact walk_sound 85 _ _ _ _ 0x1c2eb96a74a48d161234c191e4549a1ab0b9118aca0e2e6449014a4c0f2e5c80a3ca498c0e88a91306880a3c79611182d2951a6cc071c90d0f269c81112a8c184a489973a5061e3234586 0 (by decide +kernel) 92
private theorem h125 : ¬Fits 92 0xf7fffffffffffffffffffc0 0x1bb000000000000000000000 0x140000000000000000000028 0x108000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h118
  · intro e0 bit; exact h123
  · intro e0 e1 bit; exact h124
private theorem h126 : ¬Fits 92 0xfffffffffffffffffffffc0 0x1bb000000000000000000000 0x140000000000000000000000 0x108000000000000000000000 := by
  apply split (p:=87) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h125
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h127 : ¬Fits 92 0xfffffffffffffffffffffe0 0x1bb000000000000000000000 0x140000000000000000000000 0x100000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h112
  · intro e0 bit; exact h117
  · intro e0 e1 bit; exact h126
private theorem h128 : ¬Fits 92 0xebfffffffffffffffffff20 0x1b7ed8000000000000000000 0x154000000000000000000000 0x100000000000000000000050 := by
  exact walk_sound 84 _ _ _ _ 0x2d567c8192c34b8e2a30508306061852307094a489953228ca42440d1a224509030b05084cac9890a8081e5a555971a70f9f5c80c295a348964030d2a1c40a2a2c8cf24307912654b890b 0 (by decide +kernel) 92
private theorem h129 : ¬Fits 92 0xebfffffffffffffffffff20 0x1b6c00000000000000000000 0x156a80000000000000000000 0x100000000000000000000050 := by
  exact walk_sound 84 _ _ _ _ 0x1592266c7a12a2d68f18a0c123a5088c567879a543c60510607923eac78c38896ac584cc90205151a22786992c3c58a4c607942c3c9a4586160c542c42022b080f4060f2b1628689 0 (by decide +kernel) 92
private theorem h130 : ¬Fits 92 0xebfffffffffffffffffff20 0x1b6c00000000000000000000 0x154000000000000000000000 0x102000000000000000000050 := by
  exact walk_sound 84 _ _ _ _ 0x291e6c61d28a0d8d2c5c90f5468798304858a525461c1a6058e2c64716583858a526089b34445183828aad24385892e7859c4c4479a583c8a6209860b12947941484e10343d61c2aa480d16acc8d464879738a4d8c14209094c70b8d306060f348069b2830519563922c1a245ac564078a5628c1d382461a36685944e3548a18385973a3caaa2630d0b2e6851a288478b1a84caa4040405 0 (by decide +kernel) 92
private theorem h131 : ¬Fits 92 0xebfffffffffffffffffffa0 0x1b6c00000000000000000000 0x154000000000000000000000 0x100000000000000000000050 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h128
  · intro e0 bit; exact h129
  · intro e0 e1 bit; exact h130
private theorem h132 : ¬Fits 92 0xeffffffffffffffffffffa0 0x1b6c00000000000000000000 0x154000000000000000000000 0x100000000000000000000010 := by
  apply split (p:=86) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h131
private theorem h133 : ¬Fits 92 0xefffffffffffffffffffea0 0x1b1b00000000000000000000 0x155500000000000000000000 0x100000000000000000000010 := by
  exact walk_sound 85 _ _ _ _ 0x11a63454b2c1a2c2871e90a1e32616ac2c3c5a63050e2a28284ad3451192165d40e1490d23583429a5038ca54089705141d69e1e6879a2a345984c58f1e26891a42e2848c 0 (by decide +kernel) 92
private theorem h134 : ¬Fits 92 0xefffffffffffffffffffea0 0x1b0000000000000000000000 0x155555000000000000000000 0x100000000000000000000010 := by
  exact walk_sound 85 _ _ _ _ 0x444898f302cd181a24a18323cf281e346192c6919b5aa1214306511e5814b98161ce11267049118793ad0a9088f4a80a10 0 (by decide +kernel) 92
private theorem h135 : ¬Fits 92 0xefffffffffffffffffffea0 0x1b0000000000000000000000 0x155500000000000000000000 0x101000000000000000000010 := by
  exact walk_sound 85 _ _ _ _ 0x16a536385982c34e0b1878892287051e2e7488b1c24d292c40c981664a0b1228a95166090b126d40b1ab048a181c8aa3a38c955c40709386451a582c70c12550932e90a0c38b0ca03834a133a2471c22849891640385 0 (by decide +kernel) 92
private theorem h136 : ¬Fits 92 0xeffffffffffffffffffffa0 0x1b0000000000000000000000 0x155500000000000000000000 0x100000000000000000000010 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h133
  · intro e0 bit; exact h134
  · intro e0 e1 bit; exact h135
private theorem h137 : ¬Fits 92 0xebfffffffffffffffffff00 0x1b360000000000000000006c 0x15ea00000000000000000000 0x104000000000000000000010 := by
  exact walk_sound 83 _ _ _ _ 0x128e266861758444983830ba5222169a38247a32a3ca9a2820d103a4470c14907143c30c90484850d465c69a206cc0a308c78c1074d8a34908883c450901848c25323448b 0 (by decide +kernel) 92
private theorem h138 : ¬Fits 92 0xebfffffffffffffffffff00 0x1b000000000000000000006c 0x15ebd4000000000000000000 0x104000000000000000000010 := by
  exact walk_sound 83 _ _ _ _ 0xba63e3cd18342c6983828e2c223841838655091e7d61f389ce111258c0f103569c20b481334344962844b951c24fac242050c 0 (by decide +kernel) 92
private theorem h139 : ¬Fits 92 0xebfffffffffffffffffff00 0x1b000000000000000000006c 0x15ea00000000000000000000 0x106080000000000000000010 := by
  exact walk_sound 83 _ _ _ _ 0x2c3a40d8b2a7c9922c6c60d307880a3854917262c71b1870a8e1420bab3838e91464058a3a3d110145900f582868c4a6869f1460e9038a488a3e3cb0c36552171a20589 0 (by decide +kernel) 92
private theorem h140 : ¬Fits 92 0xebfffffffffffffffffff80 0x1b000000000000000000006c 0x15ea00000000000000000000 0x104000000000000000000010 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h137
  · intro e0 bit; exact h138
  · intro e0 e1 bit; exact h139
private theorem h141 : ¬Fits 92 0xebfffffffffffffffffff80 0x1b000000000000000000006c 0x154000000000000000000000 0x10c200000000000000000010 := by
  exact walk_sound 84 _ _ _ _ 0x161c3c68c2c343ce94584440b16aca1c1c60d9210316a93c3d112206c708584c91a206902c1e2052a2c5c78d464c79b34405a3224caaa1c3cd9e1865492202840932acd0d326078c1658b1034a490c1488a90385c88c5c7079d283449d228890d32b509d162842e5660526283c6a530786ab284c91d1a20f92285cb0c1a5cd8a2aa490c102d6ab3434c16563c71a2c356ab247c61710293ac222c487 0 (by decide +kernel) 92
private theorem h142 : ¬Fits 92 0xebfffffffffffffffffffa0 0x1b000000000000000000006c 0x154000000000000000000000 0x104000000000000000000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h140
  · intro e0 e1 bit; exact h141
private theorem h143 : ¬Fits 92 0xeffffffffffffffffffffa0 0x1b0000000000000000000000 0x154000000000000000000000 0x104000000000000000000010 := by
  apply split (p:=86) (by decide)
  · intro bit; exact h142
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h144 : ¬Fits 92 0xeffffffffffffffffffffe0 0x1b0000000000000000000000 0x154000000000000000000000 0x100000000000000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h132
  · intro e0 bit; exact h136
  · intro e0 e1 bit; exact h143
private theorem h145 : ¬Fits 92 0xfffffffffffffffffffffe0 0x1b0000000000000000000000 0x154000000000000000000000 0x100000000000000000000000 := by
  apply split (p:=88) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h144
private theorem h146 : ¬Fits 92 0xeffffffffffffffffffff80 0x1bff60000000000000000000 0x140000000000000000000014 0x110000000000000000000000 := by
  exact walk_sound 85 _ _ _ _ 0xf2c2c6080e3c38c0e3c5080c385891a2860d104e3ceab1c304165aa8aab5c90a121058a16243901034410141c4941830a4b081820c2e2058c202c487122c39292207911c4480a0a 0 (by decide +kernel) 92
private theorem h147 : ¬Fits 92 0xeffffffffffffffffffff80 0x1bd800000000000000000000 0x145000000000000000000014 0x110000000000000000000000 := by
  exact walk_sound 85 _ _ _ _ 0x152020b8c141664d07329c80c30683a956345894e5cc0b304071e4e3c5895450b283860e162470d14186151c2458f1e583880a546489c1a54992209ca0a1c98c1232b480c32b072d1a2c396527089d1a74a0e184cb1534b488d0e78d143c28e2c2030d202860b101478d2d3838488 0 (by decide +kernel) 92
private theorem h148 : ¬Fits 92 0xeffffffffffffffffffff80 0x1bd800000000000000000000 0x140000000000000000000014 0x114400000000000000000000 := by
  exact walk_sound 85 _ _ _ _ 0x38b07aa3a34b1420492255c295172031412285950e1e21117246d6121c2ccad3834c97202cf102c7051c34a488b101cc234cb9418221d41a1a6c79b30345a73634c99203cb961a7138e161ce27202c528342d11e163cd2b2234a991a7158b1868a0b56b4c0b1e283a92e44d9a1634c1a1e613121828b225838e272450aa63e285871080c123830e1840486104848c14484861c2460b223428409 0 (by decide +kernel) 92
private theorem h149 : ¬Fits 92 0xeffffffffffffffffffffc0 0x1bd800000000000000000000 0x140000000000000000000014 0x110000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h146
  · intro e0 bit; exact h147
  · intro e0 e1 bit; exact h148
private theorem h150 : ¬Fits 92 0xedfffffffffffffffffff00 0x1b7ed8000000000000000000 0x14a000000000000000000014 0x110000000000000000000088 := by
  exact walk_sound 83 _ _ _ _ 0x5658718322859b3438928262c6183630aaa2628d0f282952b1a2c4185270719326868b3468599524060a2e6842046407a82a3ca2c2638f1d5084909 0 (by decide +kernel) 92
private theorem h151 : ¬Fits 92 0xedfffffffffffffffffff00 0x1b3600000000000000000000 0x14f280000000000000000014 0x110000000000000000000088 := by
  exact walk_sound 83 _ _ _ _ 0x1e5d297307879238385202444d8c3640e151e285a5364cb1f209478918491281a24e8f3a4c7172a24e2a1a28588 0 (by decide +kernel) 92
private theorem h152 : ¬Fits 92 0xedfffffffffffffffffff00 0x1b3600000000000000000000 0x14a000000000000000000014 0x11440000000000000000008a := by
  exact walk_sound 83 _ _ _ _ 0x26586859b2264a134e707172a345894c6079658406182a30daa202c48a545c89d26306973e34d121e2c4992e40e9b1c6d40e125ca283c3c508 0 (by decide +kernel) 92
private theorem h153 : ¬Fits 92 0xedfffffffffffffffffff40 0x1b3600000000000000000000 0x14a000000000000000000014 0x110000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h150
  · intro e0 bit; exact h151
  · intro e0 e1 bit; exact h152
private theorem h154 : ¬Fits 92 0xeffffffffffffffffffff40 0x1b3600000000000000000000 0x14a000000000000000000014 0x110000000000000000000000 := by
  apply split (p:=85) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h153
private theorem h155 : ¬Fits 92 0xeffffffffffffffffffff40 0x1b0000000000000000000000 0x14a940000000000000000014 0x110000000000000000000000 := by
  exact walk_sound 85 _ _ _ _ 0xa8c0e5a589942a4050d3e5899e1660b0e268490b141951c2268b0e1468a8d2c896ae182c49f244cd8e347459658405063460c8b0c5960a1834d17584d6a856b96a22a40a282c28c9a1630b1524656100c3449552a95ae1c5cb0f16b4f0d34a088b1848d0e366850d4c74e11165918a1c30488 0 (by decide +kernel) 92
private theorem h156 : ¬Fits 92 0xeffffffffffffffffffff40 0x1b0000000000000000000000 0x14a000000000000000000014 0x112200000000000000000000 := by
  exact walk_sound 85 _ _ _ _ 0x1e38650244444b981a3122a3e30c9b122c8174e7481a1eb090c1664d992054e0e3c8080c102552b2a44594384caa8202472d2840c961c30f28584448814b0c171a5462e3230d0d168499128b090e2a7881742487091488694363d71d2c5080d1250d123c4471f5838a991628406 0 (by decide +kernel) 92
private theorem h157 : ¬Fits 92 0xeffffffffffffffffffffc0 0x1b0000000000000000000000 0x14a000000000000000000014 0x110000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h154
  · intro e0 bit; exact h155
  · intro e0 e1 bit; exact h156
private theorem h158 : ¬Fits 92 0xefffffffffffffffffffdc0 0x1b0d80000000000000000000 0x140000000000000000000014 0x118800000000000000000000 := by
  exact walk_sound 85 _ _ _ _ 0x626302d4a2223541b1e70b0d1620f932854e112c648974a4070c148c8132e5490f2a5481c4a3c50b505c7a83e38c1c1c6940f1a2cd971881390166cd27281852c38452921a9cd9f2818590321950c1488e243c3c407 0 (by decide +kernel) 92
private theorem h159 : ¬Fits 92 0xefffffffffffffffffffdc0 0x1b0000000000000000000000 0x140a00000000000000000014 0x118800000000000000000000 := by
  exact walk_sound 85 _ _ _ _ 0x5290c110e54c9016a4c912e30b0d1e2959c2474a1e24386993a30dac1e38388567481d3c6070d4e6c719242c6173038f1f202c5073a6561a1860da8202d01c56b4c0c28a9296202d41b268490d1c28406 0 (by decide +kernel) 92
private theorem h160 : ¬Fits 92 0xefffffffffffffffffffdc0 0x1b0000000000000000000000 0x140000000000000000000014 0x1188c4000000000000000000 := by
  exact walk_sound 85 _ _ _ _ 0xf48348254c5cb9a3079693488cd1b2e9cc8f326860d3650c8a367558a182cf9d2078e111e78ea4164060e 0 (by decide +kernel) 92
private theorem h161 : ¬Fits 92 0xeffffffffffffffffffffc0 0x1b0000000000000000000000 0x140000000000000000000014 0x118800000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h158
  · intro e0 bit; exact h159
  · intro e0 e1 bit; exact h160
private theorem h162 : ¬Fits 92 0xeffffffffffffffffffffe0 0x1b0000000000000000000000 0x140000000000000000000014 0x110000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h149
  · intro e0 bit; exact h157
  · intro e0 e1 bit; exact h161
private theorem h163 : ¬Fits 92 0xfffffffffffffffffffffe0 0x1b0000000000000000000000 0x140000000000000000000000 0x110000000000000000000000 := by
  apply split (p:=88) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h162
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h164 : ¬Fits 92 0xffffffffffffffffffffff0 0x1b0000000000000000000000 0x140000000000000000000000 0x100000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h127
  · intro e0 bit; exact h145
  · intro e0 e1 bit; exact h163
private theorem h165 : ¬Fits 92 0xf7fffffffffffffffffff10 0x18f3c6000000000000000000 0x168000000000000000000000 0x100000000000000000000020 := by
  exact walk_sound 85 _ _ _ _ 0x1420a0e1332a888e4c6cc2a2848b9e5464488303559e2650e922494fa052b868e2a55594226852854304a130491902650b9e507070b 0 (by decide +kernel) 92
private theorem h166 : ¬Fits 92 0xf7fffffffffffffffffff10 0x18e300000000000000000000 0x16ad00000000000000000000 0x100000000000000000000020 := by
  exact walk_sound 85 _ _ _ _ 0x694101c6530d5a115171c6468b106540f506cb263c5c5a93a50f282a284a954587134250788084cc171a74d26262ce1132586904e4cda3302848c 0 (by decide +kernel) 92
private theorem h167 : ¬Fits 92 0xf7fffffffffffffffffff10 0x18e300000000000000000000 0x168000000000000000000000 0x102000000000000000000020 := by
  exact walk_sound 85 _ _ _ _ 0x16aa5c5078c4044997283868a544c91428406942048d2a20345093ca4e1030ac70f3a707202634b9e547058910a8c8e306870c3e609982220b1d1c5d50e1a2d52b286868f423c89b3440418249880f1e7160e163119120705123665111142cc18226cc112e9890b1070e2a3434484 0 (by decide +kernel) 92
private theorem h168 : ¬Fits 92 0xf7fffffffffffffffffff90 0x18e300000000000000000000 0x168000000000000000000000 0x100000000000000000000020 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h165
  · intro e0 bit; exact h166
  · intro e0 e1 bit; exact h167
private theorem h169 : ¬Fits 92 0xf3ffffffffffffffffffe90 0x18d8c0000000000000000000 0x16da00000000000000000000 0x100000000000000000000060 := by
  exact walk_sound 84 _ _ _ _ 0x28114961a295961a4d1111674e21463ca0e4e44a1c1e64b2618343a7223cb951c30996241c5173a3caa52634c16186930d0e615113690aa0583c589 0 (by decide +kernel) 92
private theorem h170 : ¬Fits 92 0xf3ffffffffffffffffffe90 0x18c000000000000000000000 0x16deda000000000000000000 0x100000000000000000000060 := by
  exact walk_sound 84 _ _ _ _ 0x5c64911303c70f2c5851b304c5873c6c82b1c3cb2b3a5c38c3a5c59b5640615169951356a0c17226159b1c60e1e16ad422523898d 0 (by decide +kernel) 92
private theorem h171 : ¬Fits 92 0xf3ffffffffffffffffffe90 0x18c000000000000000000000 0x16da00000000000000000000 0x101000000000000000000060 := by
  exact walk_sound 84 _ _ _ _ 0x162b287060b585c79834347043e4499a1664c8c1aa121a1894b91322d49a486458c0824d0e28709182e2cda9183821c3a34f291e384a338a068b14a890b20748973c2ce921a10faa1a2461b383d32e54b15152e44a2d3c3cd1a1a40b161a8558f182c507 0 (by decide +kernel) 92
private theorem h172 : ¬Fits 92 0xf3fffffffffffffffffff90 0x18c000000000000000000000 0x16da00000000000000000000 0x100000000000000000000060 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h169
  · intro e0 bit; exact h170
  · intro e0 e1 bit; exact h171
private theorem h173 : ¬Fits 92 0xf7fffffffffffffffffff90 0x18c000000000000000000000 0x16da00000000000000000000 0x100000000000000000000020 := by
  apply split (p:=86) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h172
private theorem h174 : ¬Fits 92 0xf3fffffffffffffffffff00 0x19ff98000000000000000000 0x16800000000000000000005a 0x104000000000000000000020 := by
  exact walk_sound 83 _ _ _ _ 0x2a2e4551b207448a308079a4e3c49a503c40c4a6c8152a3c69d34350121e794901028d132c5ca8a30ac60e544542752b890b 0 (by decide +kernel) 92
private theorem h175 : ¬Fits 92 0xf3fffffffffffffffffff00 0x19cc00000000000000000000 0x16ad0000000000000000005a 0x104000000000000000000020 := by
  exact walk_sound 83 _ _ _ _ 0xf1654446935464c1a1658c0f182169a1870aa1202c6894048a1830306943444ba41e3441a2c7459b582c410503cf2c283048a 0 (by decide +kernel) 92
private theorem h176 : ¬Fits 92 0xf3fffffffffffffffffff00 0x19cc00000000000000000000 0x16800000000000000000005a 0x106080000000000000000020 := by
  exact walk_sound 83 _ _ _ _ 0x9d598165c7a93644c961825318167460d54607953c445972c3cdad182c49f2644b19122d61d287c90b18285953c30c161838c0a346458b2cb068c5a284ac56687963230d281e2451d30a870c2c5c7ac1a28588 0 (by decide +kernel) 92
private theorem h177 : ¬Fits 92 0xf3fffffffffffffffffff80 0x19cc00000000000000000000 0x16800000000000000000005a 0x104000000000000000000020 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h174
  · intro e0 bit; exact h175
  · intro e0 e1 bit; exact h176
private theorem h178 : ¬Fits 92 0xf3fffffffffffffffffff80 0x18c000000000000000000000 0x16800000000000000000005a 0x114400000000000000000022 := by
  exact walk_sound 84 _ _ _ _ 0x28a94ad58acf0f12ace0f1ab529230709083874397562048d486c81858445ac3a592121e2472c3230991246968c1038d91246881c288098e181d4132264d0b0e688971a20dab3a5d318167881c1a7c90f10384ad3638d1a1c55390123159a165cc0e187062c1e24420204caa7203961d388080d125cd8f3258829282038a 0 (by decide +kernel) 92
private theorem h179 : ¬Fits 92 0xf3fffffffffffffffffff90 0x18c000000000000000000000 0x16800000000000000000005a 0x104000000000000000000020 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h177
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h178
private theorem h180 : ¬Fits 92 0xf7fffffffffffffffffff90 0x18c000000000000000000000 0x168000000000000000000000 0x104000000000000000000020 := by
  apply split (p:=86) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h179
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h181 : ¬Fits 92 0xf7fffffffffffffffffffd0 0x18c000000000000000000000 0x168000000000000000000000 0x100000000000000000000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h168
  · intro e0 bit; exact h173
  · intro e0 e1 bit; exact h180
private theorem h182 : ¬Fits 92 0xfffffffffffffffffffffd0 0x18c000000000000000000000 0x168000000000000000000000 0x100000000000000000000000 := by
  apply split (p:=87) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h181
private theorem h183 : ¬Fits 92 0xfffffffffffffffffffff50 0x183000000000000000000000 0x16b400000000000000000000 0x100000000000000000000000 := by
  exact walk_sound 87 _ _ _ _ 0x149f1c80d120850f0f166cf2d164861a34509964668ea13260c8f2224696302cd28543461c367d32e348542c22a521c286d41d5a78e0b3874e1a3cb899d5a2c90a4c586192c3068b506869e322c7043468596523068a4c4c9181660827282c61618547a530a858d1458e912caca0b34755961410326263d4971eacd9318a8c9a44b0aa056448193248ca31e44a181aa13ab1e6169b242d4a82228488 0 (by decide +kernel) 92
private theorem h184 : ¬Fits 92 0xfffffffffffffffffffff50 0x180000000000000000000000 0x16bd68000000000000000000 0x100000000000000000000000 := by
  exact walk_sound 87 _ _ _ _ 0x24b4f9b30a88955470c8b36a0d041824f9e3a8ce1d1e88a21408c6212cb571938b49a22854b0422406a74228a9116b84a5585d129362480a0c8cc8b48b150b2aa949e0c40c174cad1943688e9c2c5d310269929a3eb84283630d0b0c509925228a2c4e60e9930ad394142550410252ac322c9a13c74cad224078e 0 (by decide +kernel) 92
private theorem h185 : ¬Fits 92 0xfdfffffffffffffffffff10 0x1800000000000000000000c0 0x16fed0000000000000000000 0x102000000000000000000000 := by
  exact walk_sound 85 _ _ _ _ 0xcad3e40b902e387972e38e962aac80f1088b903288c115490c22225cf243c4cb1d082cf173234612545869d402c2195cac58c32a4b1c5078819344471d2a50c1c2030c92445070d3660d91366548e1a10509 0 (by decide +kernel) 92
private theorem h186 : ¬Fits 92 0xfdfffffffffffffffffff10 0x1800000000000000000000c0 0x16b400000000000000000000 0x106080000000000000000000 := by
  exact walk_sound 85 _ _ _ _ 0x2c2e7922e5a60b0e567c82a344840f2698b10385880f1288e103a6059132649144838f2b5cac48d1894c9a1068827222049c1c644ac1a307ad1a7948d108c8a9102460b50706a7305471a526049a504c60b5a346261e40c0c3a34b0e1260b89529d68d162020a 0 (by decide +kernel) 92
private theorem h187 : ¬Fits 92 0xfdfffffffffffffffffff50 0x1800000000000000000000c0 0x16b400000000000000000000 0x102000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h185
  · intro e0 e1 bit; exact h186
private theorem h188 : ¬Fits 92 0xfffffffffffffffffffff50 0x180000000000000000000000 0x16b400000000000000000000 0x102000000000000000000000 := by
  apply split (p:=85) (by decide)
  · intro bit; exact h187
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h189 : ¬Fits 92 0xfffffffffffffffffffffd0 0x180000000000000000000000 0x16b400000000000000000000 0x100000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h183
  · intro e0 bit; exact h184
  · intro e0 e1 bit; exact h188
private theorem h190 : ¬Fits 92 0xf7fffffffffffffffffff80 0x186000000000000000000030 0x17e800000000000000000000 0x108000000000000000000000 := by
  exact walk_sound 85 _ _ _ _ 0x15aa342cc95146858c2c4c618543c51c583840d386100c36a870d38a8d1e4054899146cb0d163d61e1e64a8c206cc0d389880c162562b507480d2a64518504c58e4eb0d0d58708a326287262a44a19222cc9854485084ab949816692ae1630c19187140f1a210112448e0c1eb4c143e4c40b387d3101c5cc8c208098830a55ae1a28487 0 (by decide +kernel) 92
private theorem h191 : ¬Fits 92 0xf7fffffffffffffffffff80 0x180000000000000000000030 0x17ffa0000000000000000000 0x108000000000000000000000 := by
  exact walk_sound 85 _ _ _ _ 0x9cb0e346838c2a5c61b54486882e4889d1a74c2c1e38498327cc133a7d39b409d18f4a30b152050c1a1274719181d41d2ca088c10793203460e9240588081ab0c112e68c8d0e5cb8752b96881a3058a 0 (by decide +kernel) 92
private theorem h192 : ¬Fits 92 0xf7fffffffffffffffffff80 0x180000000000000000000030 0x17e800000000000000000000 0x10c200000000000000000000 := by
  exact walk_sound 85 _ _ _ _ 0xcad306951b2445217207961018ace1b16393952074e0f0e3521c2054d0a1854c122688a0a1a2101b227469532b0a0e2a64711405479b5238c1c16297163a2889d184161a2659691149cc8d34a088e1650b0f3c9c88c5c589162a386182a38da61e285882a8041c52347a05664b0b4e6451730286a22464d8e2aa488d16b0e0c326c618243c6aa326461f5438d8c2c2950f1620389 0 (by decide +kernel) 92
private theorem h193 : ¬Fits 92 0xf7fffffffffffffffffffc0 0x180000000000000000000030 0x17e800000000000000000000 0x108000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h190
  · intro e0 bit; exact h191
  · intro e0 e1 bit; exact h192
private theorem h194 : ¬Fits 92 0xf7ffffffffffffffffffdc0 0x180c00000000000000000030 0x168000000000000000000000 0x118800000000000000000000 := by
  exact walk_sound 85 _ _ _ _ 0x2a3c60caa2838d8f104151b1c70f0d2a5c688161d59b22707942038d96483479732305ad1a1c40a585c71b386c50c366cd0d32a870a1674794566859c18b078a565c6192a305963428b2724304155638d1c542c5272234386 0 (by decide +kernel) 92
private theorem h195 : ¬Fits 92 0xf7ffffffffffffffffffdc0 0x180000000000000000000030 0x168b40000000000000000000 0x118800000000000000000000 := by
  exact walk_sound 85 _ _ _ _ 0x7549f363500d2468e0e144cb971e708ac20305a32a4cca6543081d36b13a020746154a6102e545c90e5a5099a2c2c31e1c74b0b0e28688 0 (by decide +kernel) 92
private theorem h196 : ¬Fits 92 0xf7ffffffffffffffffffdc0 0x180000000000000000000030 0x168000000000000000000000 0x1188c4000000000000000000 := by
  exact walk_sound 85 _ _ _ _ 0x104e7962c2a6929f1c7479f3c7939222314ab2858c071658d1518686143628bac1e2cd99227d60f161c40d 0 (by decide +kernel) 92
private theorem h197 : ¬Fits 92 0xf7fffffffffffffffffffc0 0x180000000000000000000030 0x168000000000000000000000 0x118800000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h194
  · intro e0 bit; exact h195
  · intro e0 e1 bit; exact h196
private theorem h198 : ¬Fits 92 0xf7fffffffffffffffffffd0 0x180000000000000000000030 0x168000000000000000000000 0x108000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h193
  · intro e0 e1 bit; exact h197
private theorem h199 : ¬Fits 92 0xfffffffffffffffffffffd0 0x180000000000000000000000 0x168000000000000000000000 0x108000000000000000000000 := by
  apply split (p:=87) (by decide)
  · intro bit; exact h198
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h200 : ¬Fits 92 0xffffffffffffffffffffff0 0x180000000000000000000000 0x168000000000000000000000 0x100000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h182
  · intro e0 bit; exact h189
  · intro e0 e1 bit; exact h199
private theorem h201 : ¬Fits 92 0xfffffffffffffffffffff80 0x19ef30000000000000000000 0x140000000000000000000000 0x120000000000000000000000 := by
  exact walk_sound 86 _ _ _ _ 0x28ace90306070d306879d4c447083634a1b1e7089e282c4181e586a744a100c141cca93a34e0f3c5468c145ce1030ac80e0e98a8f2c7880732a888a308d70c34a8a0b10509923890711325c39a3828e18503c69e446109d3c80809 0 (by decide +kernel) 92
private theorem h202 : ¬Fits 92 0xfffffffffffffffffffff80 0x19cc00000000000000000000 0x145000000000000000000000 0x120000000000000000000000 := by
  exact walk_sound 86 _ _ _ _ 0xace1a28b0d12384498954786982e4048b585c899303869d3e2cba8203448a527c79838248163224daa1e3059a3a2cca91c34b181a6550d126cd29303050852689985844719544162828548123e4c89d1878e11444c60814b4d10326450b345871b4a3c50c1290f0e4840889306060a3a6c51e524058d4c6491b36304953ca870b366471e12708212428613546cea93434407 0 (by decide +kernel) 92
private theorem h203 : ¬Fits 92 0xfffffffffffffffffffff80 0x19cc00000000000000000000 0x140000000000000000000000 0x124800000000000000000000 := by
  exact walk_sound 86 _ _ _ _ 0x80714326d2132240d8c1469496206879f2630589445881b303079b3630ca2203858834a8e0e3e70c161c20598322cea5203451a26907112e6479e46b060a5284fa34040487 0 (by decide +kernel) 92
private theorem h204 : ¬Fits 92 0xfffffffffffffffffffffc0 0x19cc00000000000000000000 0x140000000000000000000000 0x120000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h201
  · intro e0 bit; exact h202
  · intro e0 e1 bit; exact h203
private theorem h205 : ¬Fits 92 0xf7fffffffffffffffffff40 0x19b300000000000000000000 0x14a000000000000000000000 0x120000000000000000000024 := by
  exact walk_sound 85 _ _ _ _ 0x54889901654c131460e0e36b090d1884992346060e34606a05a3c60a306c693505061538a0d0b0c254953250d0d2a3830b5a3ca191a2d41a1c508901624c201260c891c74c8e5ab078a1884b1130646092eb088b344d40e2250e2b1c24313286081d34b061138494141c5d512504c688 0 (by decide +kernel) 92
private theorem h206 : ¬Fits 92 0xf7fffffffffffffffffff40 0x198000000000000000000000 0x14a940000000000000000000 0x120000000000000000000024 := by
  exact walk_sound 85 _ _ _ _ 0x2a2a394172020d11564880d325c89d3234513344d18d1e18f0d44445264060f8c102d4161e60c0c1a84d0630b470d14615945aac9982cb4e90346050d5a3c89a1a6ce8d3650786102c9110cad69918386973830b9320552910c205242a488912c20d282228c2b246560e1818589 0 (by decide +kernel) 92
private theorem h207 : ¬Fits 92 0xf7fffffffffffffffffff40 0x198000000000000000000000 0x14a000000000000000000000 0x122400000000000000000024 := by
  exact walk_sound 85 _ _ _ _ 0x567551a2859698223ce8c30546115a50708506869d2c307252c34a251c4440b58acf0f5654915444c68a5c609165a406125a4560f16217191c68c0f18ac9921e70b1136b08081624daa5c4c70d5854714284c48c405489c16715901820f8d285d50d1c58e8f2aac90e1058f0f5a34c9816504ab2e40d971230e291e9552d1634506 0 (by decide +kernel) 92
private theorem h208 : ¬Fits 92 0xf7fffffffffffffffffffc0 0x198000000000000000000000 0x14a000000000000000000000 0x120000000000000000000024 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h205
  · intro e0 bit; exact h206
  · intro e0 e1 bit; exact h207
private theorem h209 : ¬Fits 92 0xfffffffffffffffffffffc0 0x198000000000000000000000 0x14a000000000000000000000 0x120000000000000000000000 := by
  apply split (p:=87) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h208
private theorem h210 : ¬Fits 92 0xf7ffffffffffffffffffec0 0x199980000000000000000000 0x140000000000000000000028 0x129000000000000000000000 := by
  exact walk_sound 85 _ _ _ _ 0xc283660598342c6ad2e3ce271c40514545889f38450901a28d9a1e5cc2d1838487466081e3a3d11d2e8491016a8d90284c78d5a64a1856388072e7079b564059920605ac4ab4607124ce153e5862c267112a5650506 0 (by decide +kernel) 92
private theorem h211 : ¬Fits 92 0xf7ffffffffffffffffffec0 0x198000000000000000000000 0x141400000000000000000028 0x129000000000000000000000 := by
  exact walk_sound 85 _ _ _ _ 0x15963a6d6171eb4a121a1959424787163c30b19202c3091c5c99c3e24b1922186ab38595911c6c90d32ac7090c2c52c3c38d2b342c62b2c38c171c18d26222c4ab30309232038bab225c593486c898302460f4a6c7993a34d1d121859b5c5c58f3c555891c30507 0 (by decide +kernel) 92
private theorem h212 : ¬Fits 92 0xf7ffffffffffffffffffec0 0x198000000000000000000000 0x140000000000000000000028 0x129290000000000000000000 := by
  exact walk_sound 85 _ _ _ _ 0x304d6141e913aa5ab8aab383ca0c1e388953050b2a265c6ac364d0191e1c6272a4cd121c444ac4240b1c2278c8e2a6871a542848c0c646ab4a7872d3434e271e305201a48799186cc2a203848b 0 (by decide +kernel) 92
private theorem h213 : ¬Fits 92 0xf7fffffffffffffffffffc0 0x198000000000000000000000 0x140000000000000000000028 0x129000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h210
  · intro e0 bit; exact h211
  · intro e0 e1 bit; exact h212
private theorem h214 : ¬Fits 92 0xfffffffffffffffffffffc0 0x198000000000000000000000 0x140000000000000000000000 0x129000000000000000000000 := by
  apply split (p:=87) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h213
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h215 : ¬Fits 92 0xfffffffffffffffffffffe0 0x198000000000000000000000 0x140000000000000000000000 0x120000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h204
  · intro e0 bit; exact h209
  · intro e0 e1 bit; exact h214
private theorem h216 : ¬Fits 92 0xfbfffffffffffffffffff20 0x1870c0000000000000000000 0x154000000000000000000000 0x120000000000000000000048 := by
  exact walk_sound 85 _ _ _ _ 0x15981a9090f322460d2a6461a2e30495364d4911e145253634c9722385143e3cc2a2434d18147148e186d01a525c28916a8c8e3634a981c28c181e60baa202459258687981c74910145cb9032b070b1214b2c2e2cc94225d38e0a30f1a146d50b1c25115246cb89165490b344c80c1470c0936a478a40a48ad5240688 0 (by decide +kernel) 92
private theorem h217 : ¬Fits 92 0xfbfffffffffffffffffff20 0x186000000000000000000000 0x156a80000000000000000000 0x120000000000000000000048 := by
  exact walk_sound 85 _ _ _ _ 0x5a586a630545a02660c291a3c62c2048c8936b060d28b499e523c619526cd05162899c206cd091868d093aa480d14452985470b25284491c1668b2b2030720363cb9e1e2d61b206d311143132d3634f0d2c28626347cb8c185d48a1a2c488 0 (by decide +kernel) 92
private theorem h218 : ¬Fits 92 0xfbfffffffffffffffffff20 0x186000000000000000000000 0x154000000000000000000000 0x122400000000000000000048 := by
  exact walk_sound 85 _ _ _ _ 0x9d6ab2c34e0b30707121aad6181630e2d2c3949d1a58d8d1860e0d288098e162472c586490d584c81658447092c68918543c70b52706972c406193630aaa282c52e2a50aad2230bab1ca960d16244291a505ab2e4851e245159b1e311152460c8b18715101a24ba4209852b26385ad34386233044d991c2cd1b186558f1625317225549420608171c64d0920a490e305949e1e28405 0 (by decide +kernel) 92
private theorem h219 : ¬Fits 92 0xfbfffffffffffffffffffa0 0x186000000000000000000000 0x154000000000000000000000 0x120000000000000000000048 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h216
  · intro e0 bit; exact h217
  · intro e0 e1 bit; exact h218
private theorem h220 : ¬Fits 92 0xfffffffffffffffffffffa0 0x186000000000000000000000 0x154000000000000000000000 0x120000000000000000000000 := by
  apply split (p:=86) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h219
private theorem h221 : ¬Fits 92 0xfffffffffffffffffffff20 0x183000000000000000000000 0x155500000000000000000000 0x120000000000000000000000 := by
  exact walk_sound 86 _ _ _ _ 0x13112454a0e167940f1848caa366900f246c51d1c74b09163511d2064c0a1a78e1354384972ea070a18216973230b9d1e3561a1a613901c29498246c7161a2cd103e445943e456881430485 0 (by decide +kernel) 92
private theorem h222 : ¬Fits 92 0xfffffffffffffffffffff20 0x180000000000000000000000 0x157faa000000000000000000 0x120000000000000000000000 := by
  exact walk_sound 86 _ _ _ _ 0x74e9222708203428f251e2c7162e9cd105ab4a1630794a228586a75874989526899d58404923858f8e202050c 0 (by decide +kernel) 92
private theorem h223 : ¬Fits 92 0xfffffffffffffffffffff20 0x180000000000000000000000 0x155500000000000000000000 0x122400000000000000000000 := by
  exact walk_sound 86 _ _ _ _ 0x38a12122228b9a1e30e93247871e34a878c1670a12383909a56406193238f2458596ae5668e081aa0c8d3a545880a3c509 0 (by decide +kernel) 92
private theorem h224 : ¬Fits 92 0xfffffffffffffffffffffa0 0x180000000000000000000000 0x155500000000000000000000 0x120000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h221
  · intro e0 bit; exact h222
  · intro e0 e1 bit; exact h223
private theorem h225 : ¬Fits 92 0xfbfffffffffffffffffff80 0x180000000000000000000060 0x15ea00000000000000000000 0x124800000000000000000000 := by
  exact walk_sound 85 _ _ _ _ 0xca42e611ae5a94d931690c1124b488c126c7143c3cd0e584068a4a5c81b2e345173e34c92223859b5a4d421407d41b1e70a0f1644488 0 (by decide +kernel) 92
private theorem h226 : ¬Fits 92 0xfbfffffffffffffffffff80 0x180000000000000000000060 0x154000000000000000000000 0x12da40000000000000000000 := by
  exact walk_sound 85 _ _ _ _ 0x243aa4895344d51e206ca9218a49191664a1318a4a12325888b3a6c59346485071234cab302cc99203491b20593111c2541a20789111878b0c389070d141d42d4ab95981a68d8a1644b971c4152c423cd983e4470c12a4e0d346068a346ccab1a405993630b991e2941b1a5061652a170a1624388 0 (by decide +kernel) 92
private theorem h227 : ¬Fits 92 0xfbfffffffffffffffffffa0 0x180000000000000000000060 0x154000000000000000000000 0x124800000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h225
  · intro e0 e1 bit; exact h226
private theorem h228 : ¬Fits 92 0xfffffffffffffffffffffa0 0x180000000000000000000000 0x154000000000000000000000 0x124800000000000000000000 := by
  apply split (p:=86) (by decide)
  · intro bit; exact h227
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h229 : ¬Fits 92 0xfffffffffffffffffffffe0 0x180000000000000000000000 0x154000000000000000000000 0x120000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h220
  · intro e0 bit; exact h224
  · intro e0 e1 bit; exact h228
private theorem h230 : ¬Fits 92 0xfdfffffffffffffffffff00 0x18f3c6000000000000000000 0x1400000000000000000000a0 0x132000000000000000000000 := by
  exact walk_sound 84 _ _ _ _ 0x203444e151c40b9c186d2101a255951c6568e1e78e103e4878a3a6ca2a1e40d2a1c5548d142441b2e50a98586088e4cb4b0b 0 (by decide +kernel) 92
private theorem h231 : ¬Fits 92 0xfdfffffffffffffffffff00 0x18f180000000000000000000 0x1450000000000000000000a2 0x132000000000000000000000 := by
  exact walk_sound 84 _ _ _ _ 0x9462730b499a1a28c181e5d39214311942450b121868a0a32a480b1a256142460d8c14689a7243c5ab3c490a92430a1d225d39114694ac1ead6265c30688 0 (by decide +kernel) 92
private theorem h232 : ¬Fits 92 0xfdfffffffffffffffffff00 0x18f180000000000000000000 0x1400000000000000000000a0 0x136c80000000000000000000 := by
  exact walk_sound 84 _ _ _ _ 0x2e64ba25a68d8c286840a2e685164c4060d3e44a914e3c71d5830d0f364cc2a102868b 0 (by decide +kernel) 92
private theorem h233 : ¬Fits 92 0xfdfffffffffffffffffff40 0x18f180000000000000000000 0x1400000000000000000000a0 0x132000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h230
  · intro e0 bit; exact h231
  · intro e0 e1 bit; exact h232
private theorem h234 : ¬Fits 92 0xfdfffffffffffffffffff40 0x183000000000000000000000 0x1400000000000000000000a0 0x13b900000000000000000000 := by
  exact walk_sound 85 _ _ _ _ 0x119f387932b3c39593205cb0e142551528553121a3caa730315962438c991e609a1243848b0c88d8e3a40e1912712101634a9c266c81f263c59c32606a72648a282428b21203568a1824308 0 (by decide +kernel) 92
private theorem h235 : ¬Fits 92 0xfdfffffffffffffffffff60 0x183000000000000000000000 0x1400000000000000000000a0 0x132000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h233
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h234
private theorem h236 : ¬Fits 92 0xfffffffffffffffffffff60 0x183000000000000000000000 0x140000000000000000000000 0x132000000000000000000000 := by
  apply split (p:=85) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h235
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h237 : ¬Fits 92 0xfdfffffffffffffffffff20 0x1800000000000000000000c0 0x1478a0000000000000000000 0x132000000000000000000000 := by
  exact walk_sound 85 _ _ _ _ 0x2aacc0c2e5480f5868a9b2ca860f1c8cb142a949103a5cd0c5248a9028a88161440b96122ca181270296504050c1c6d59434a4b1c5a645972c4460e5254797343071c343cd2a22385895a60e0b1a9d718187960e162569c20614901860b0930a478c1628288 0 (by decide +kernel) 92
private theorem h238 : ¬Fits 92 0xfdfffffffffffffffffff20 0x1800000000000000000000c0 0x142800000000000000000000 0x136c80000000000000000000 := by
  exact walk_sound 85 _ _ _ _ 0x2c7d4173e9572d3264929343ce17282889d3044f0f3644f1420284a12e40a1f2238d9a16511111c295961c451921e6ca0b3298a215ab961c1828488 0 (by decide +kernel) 92
private theorem h239 : ¬Fits 92 0xfdfffffffffffffffffff60 0x1800000000000000000000c0 0x142800000000000000000000 0x132000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h237
  · intro e0 e1 bit; exact h238
private theorem h240 : ¬Fits 92 0xfffffffffffffffffffff60 0x180000000000000000000000 0x142800000000000000000000 0x132000000000000000000000 := by
  apply split (p:=85) (by decide)
  · intro bit; exact h239
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h241 : ¬Fits 92 0xfffffffffffffffffffff60 0x180000000000000000000000 0x140000000000000000000000 0x132640000000000000000000 := by
  exact walk_sound 87 _ _ _ _ 0x992973c4d01d3ea4c162a7940e3a7901526653a526548a32648a16445d0a35ab8b961a311a22c608171c305a83c54b202a5099f307498c3a6c6aa383891f3cb070d0c2c4a83c68e175448c1112a8a133e64e90222459126a9010364ce11242d1192e40b24227d50c162440a 0 (by decide +kernel) 92
private theorem h242 : ¬Fits 92 0xfffffffffffffffffffffe0 0x180000000000000000000000 0x140000000000000000000000 0x132000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h236
  · intro e0 bit; exact h240
  · intro e0 e1 bit; exact h241
private theorem h243 : ¬Fits 92 0xffffffffffffffffffffff0 0x180000000000000000000000 0x140000000000000000000000 0x120000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h215
  · intro e0 bit; exact h229
  · intro e0 e1 bit; exact h242
private theorem h244 : ¬Fits 92 0xffffffffffffffffffffff8 0x180000000000000000000000 0x140000000000000000000000 0x100000000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h164
  · intro e0 bit; exact h200
  · intro e0 e1 bit; exact h243
private theorem h245 : ¬Fits 92 0xffffffffffffffffffffffc 0x180000000000000000000000 0x100000000000000000000000 0x100000000000000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h108
  · intro e0 bit; exact h244
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h246 : ¬Fits 92 0xffffffffffffffffffffffe 0x100000000000000000000000 0x100000000000000000000000 0x100000000000000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h245
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬TargetSums.Avoidable 92 3 := initial h246
end KG92At92

namespace KB92
theorem forced_92 : ¬TargetSums.Avoidable 92 3 := KG92At92.result
end KB92


theorem TargetSums.composite_92 : TargetSums.composite_92.Statement := KB92.forced_92
