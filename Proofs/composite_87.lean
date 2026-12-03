import TargetSums.Statements

namespace KS87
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
end KS87

namespace KS87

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

end KS87

namespace KS87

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
end KS87

namespace KG87At87
open KS87
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 87 0x7fffffffffffffffffefb0 0xffffff8000000000000000 0x8000000000000000000000 0x8000000000000000000000 := by
  exact walk_sound 82 _ _ _ _ 0x447959e2854f2a1c79312364491d224cea922789085491596384cd0a4e9908848804213e4ca0e1a4c715541c5a31a78890328540e2424d114a108133644a2b2644a2b50a89a02458a1654a4b9d16905903620e14121d21c22706884610a8b4a40d241e8c81914882921a8c71b3414404207c2160a1c4103e10a070a2152950ad398 0 (by decide +kernel) 87
private theorem h1 : ¬Fits 87 0x7ff7ffffffffffffffe7b0 0xffffff0000000000000000 0x8008000000000000000000 0x8000000000000000001000 := by
  exact walk_sound 80 _ _ _ _ 0x4268d9e32a88962a5ca902a989895264e1f5240a9d286cb141064d9d4e483a02e707931a54f8d44ad28f3c749a146a8b0f5448eab3880e14124cf891e90f0e548d0a424351a30e88a8a 0 (by decide +kernel) 87
private theorem h2 : ¬Fits 87 0x7ff7ffffffffffffffe7b0 0xfff8000000000000000000 0x8018010000000000000000 0x8000000000000000001000 := by
  exact walk_sound 80 _ _ _ _ 0x194a74b0e225480f1a552a41c1c89d204491e4aa948f304912b1aacfa1344d01542a8517 0 (by decide +kernel) 87
private theorem h3 : ¬Fits 87 0x7ff7ffffffffffffffe7b0 0xfff8000000000000000000 0x8008000000000000000000 0x8010000000000000001002 := by
  exact walk_sound 80 _ _ _ _ 0x2a4e70d91281c911565c79724386a748a511d407539c2a2509a2a550a35648e9840854972ca88953cac78e0aa8a93523c29b464c2072250e955444e252824790504499e3e889873a79090564840a 0 (by decide +kernel) 87
private theorem h4 : ¬Fits 87 0x7ff7ffffffffffffffefb0 0xfff8000000000000000000 0x8008000000000000000000 0x8000000000000000001000 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h1
  · intro e0 bit; exact h2
  · intro e0 e1 bit; exact h3
private theorem h5 : ¬Fits 87 0x7fffffffffffffffffefb0 0xfff8000000000000000000 0x8008000000000000000000 0x8000000000000000000000 := by
  apply split (p:=75) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h4
private theorem h6 : ¬Fits 87 0x7fffffffffffffffffffb0 0xfff8000000000000000000 0x8000000000000000000000 0x8000000000000000000000 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h5
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h7 : ¬Fits 87 0x7dfffffffffffffffffd80 0xffffff8000000000000000 0x8200000000000000000000 0x8000000000000000000040 := by
  exact walk_sound 79 _ _ _ _ 0x88ba52634c93303439b4a3cf21302ce9d405ce8d44446072e74aa43c3c7a1149cc9c4445418302c8a33a54d1b38455874c55012 0 (by decide +kernel) 87
private theorem h8 : ¬Fits 87 0x7dfffffffffffffffffd80 0xffff000000000000000000 0x8241000000000000000000 0x8000000000000000000040 := by
  exact walk_sound 79 _ _ _ _ 0x231038c243c54d281a54e212c20ea62858e1d46ac70f 0 (by decide +kernel) 87
private theorem h9 : ¬Fits 87 0x7dfffffffffffffffffd80 0xffff000000000000000000 0x8200000000000000000000 0x8040000000000000000040 := by
  exact walk_sound 79 _ _ _ _ 0x9ce213068c0b1e3ce8b3028ca21e3938a185ca0f2a9850b1a60716289c70d1c51311161cc181e99220284ce0b1a4cc283028d1d182912b1e3871a1674e8e144cba754403a52a38b9d1c1cbaa2628a98546c688 0 (by decide +kernel) 87
private theorem h10 : ¬Fits 87 0x7dffffffffffffffffff80 0xffff000000000000000000 0x8200000000000000000000 0x8000000000000000000040 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h7
  · intro e0 bit; exact h8
  · intro e0 e1 bit; exact h9
private theorem h11 : ¬Fits 87 0x7dffffffffffffffffff80 0xfff0000000000000000000 0x8a20000000000000000000 0x8000000000000000000040 := by
  exact walk_sound 80 _ _ _ _ 0x98d0e30648882c58618523442228254972464e882e94a091c1ce9a1249389106140912a440732615aa486ca0e2e703a5565cb141c4c90e4a5080b4c607152438493563ca2818384123034b2b20815910e789952290a8f2e60f9010412924274d174a5858a 0 (by decide +kernel) 87
private theorem h12 : ¬Fits 87 0x75ffffffffffffffffff00 0xffffe00000000000000000 0x8200000000000000000010 0x8800000000000000000044 := by
  exact walk_sound 78 _ _ _ _ 0x19549d1993848e8f345c8141024896382d01b564050f429cc9a243c99a324880a2664d1530585152050f921c206912868e16263cb1a2888c0c 0 (by decide +kernel) 87
private theorem h13 : ¬Fits 87 0x75ffffffffffffffffff00 0xfff0000000000000000000 0x8304000000000000000010 0x8800000000000000000044 := by
  exact walk_sound 78 _ _ _ _ 0x1297185cc0e1630b191e5530f162941a2250b8c1450695185508c142c4102850613185068a2854619503c508346118f1aa532b3640b8a2c64416524860b404ca16343c81930ac59a5250689 0 (by decide +kernel) 87
private theorem h14 : ¬Fits 87 0x75ffffffffffffffffff00 0xfff0000000000000000000 0x8200000000000000000010 0x8910000000000000000044 := by
  exact walk_sound 78 _ _ _ _ 0x14a84c6451730284193228822363461632344231c44d08245079410305282e34b12203049b1a58d122024b26563c40d2c5841538204953220d2420246193270b094c5050b 0 (by decide +kernel) 87
private theorem h15 : ¬Fits 87 0x75ffffffffffffffffff80 0xfff0000000000000000000 0x8200000000000000000010 0x8800000000000000000044 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h12
  · intro e0 bit; exact h13
  · intro e0 e1 bit; exact h14
private theorem h16 : ¬Fits 87 0x7dffffffffffffffffff80 0xfff0000000000000000000 0x8200000000000000000000 0x8800000000000000000044 := by
  apply split (p:=83) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h15
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h17 : ¬Fits 87 0x7dffffffffffffffffff90 0xfff0000000000000000000 0x8200000000000000000000 0x8000000000000000000040 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h10
  · intro e0 bit; exact h11
  · intro e0 e1 bit; exact h16
private theorem h18 : ¬Fits 87 0x79fffffffffffffffff790 0xfe1fc00000000000000000 0x8610000000000000000000 0x8000000000000000000060 := by
  exact walk_sound 79 _ _ _ _ 0x23323cf1b20649a22228ca81c204a42a40aa6202891d1c6d58c1060e8a364c7091e60b2034343a82c40a95181d2172270c9a1220d935638510543550a0e6c9911c70a1c4a2840f4a686174e3869b3224ba31a303a72c50994181ca1944ac709385c8970e3cb8e44a49083c50a9b48547954c48ea61c24c9b4c50504 0 (by decide +kernel) 87
private theorem h19 : ¬Fits 87 0x79fffffffffffffffff790 0xfe00000000000000000000 0x8610c20000000000000000 0x8000000000000000000060 := by
  exact walk_sound 79 _ _ _ _ 0x545151c6cc0c369870d1a4888f0e854274c70d9536355204244ca75444b10 0 (by decide +kernel) 87
private theorem h20 : ¬Fits 87 0x79fffffffffffffffff790 0xfe00000000000000000000 0x8610000000000000000000 0x8010000000000000000060 := by
  exact walk_sound 79 _ _ _ _ 0x14275498b8e1440a12385468c1248b8d364c609305c8984e4460a10a8c8f305868a305851850487882e55311206890d2e893aa1028487 0 (by decide +kernel) 87
private theorem h21 : ¬Fits 87 0x79ffffffffffffffffff90 0xfe00000000000000000000 0x8610000000000000000000 0x8000000000000000000060 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h18
  · intro e0 bit; exact h19
  · intro e0 e1 bit; exact h20
private theorem h22 : ¬Fits 87 0x7dffffffffffffffffff90 0xfe00000000000000000000 0x8610000000000000000000 0x8000000000000000000040 := by
  apply split (p:=82) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h21
private theorem h23 : ¬Fits 87 0x79ffffffffffffffffff80 0xffe0000000000000000000 0x8200000000000000000020 0x8400000000000000000042 := by
  exact walk_sound 79 _ _ _ _ 0x149b365d4971870b8b1058c8b32605880e50b8b36486881ca4d0c345480e50646154a3868844688164e3071a2a349251c30407549cd8b3060c0e0e7158b2a88696487c38f1298c0d325478e4c506934c487884a54b1342407962e30e251c2ce2b183842b2c38ba3202c40730445914c4c7204c4cc2928548172a30c291c2c7a33634aa62c30b1a3ea480b1260893446861a20543924a4c40d2e98e943a613ab1e24d9d507070a 0 (by decide +kernel) 87
private theorem h24 : ¬Fits 87 0x79ffffffffffffffffff80 0xfe00000000000000000000 0x8a20000000000000000022 0x8400000000000000000042 := by
  exact walk_sound 79 _ _ _ _ 0x9cd9f345531c2048a13161d39522686a83430aa7182c3885058916303041b4e4c9a618207094a7859b186938f26709081a58a134c74a0d2e2c79f2050e9d102d59b2a8478b1239419208491126a088e105cf8938606882cac80c0e4c4a52a38d91424060f2c893122058b10564458a 0 (by decide +kernel) 87
private theorem h25 : ¬Fits 87 0x79ffffffffffffffffff80 0xfe00000000000000000000 0x8200000000000000000020 0x8c40000000000000000046 := by
  exact walk_sound 79 _ _ _ _ 0x6cf1c30a080e3c6898f52a0b87306038a16a0a1028647132e5c41932a07880e3531520a4d104c3c5085264c9a1665292101c6271e6069a4e6068b5058818144cb0b16a050e1098c0e3430ba81e28c27247131d30a0b1118203a93c3ca95163550e206c39b4a4c6884a94c8e2e6060b4c5c71a4e386081a58b8826a870b346d1ab16303982a4ca9e1e6528c1a94ea74040509 0 (by decide +kernel) 87
private theorem h26 : ¬Fits 87 0x79ffffffffffffffffff90 0xfe00000000000000000000 0x8200000000000000000020 0x8400000000000000000042 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h23
  · intro e0 bit; exact h24
  · intro e0 e1 bit; exact h25
private theorem h27 : ¬Fits 87 0x7dffffffffffffffffff90 0xfe00000000000000000000 0x8200000000000000000000 0x8400000000000000000042 := by
  apply split (p:=82) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h26
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h28 : ¬Fits 87 0x7dffffffffffffffffffb0 0xfe00000000000000000000 0x8200000000000000000000 0x8000000000000000000040 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h17
  · intro e0 bit; exact h22
  · intro e0 e1 bit; exact h27
private theorem h29 : ¬Fits 87 0x7fffffffffffffffffffb0 0xfe00000000000000000000 0x8200000000000000000000 0x8000000000000000000000 := by
  apply split (p:=81) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h28
private theorem h30 : ¬Fits 87 0x7ffffffffffffffffffff0 0xfe00000000000000000000 0x8000000000000000000000 0x8000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h6
  · intro e0 bit; exact h29
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h31 : ¬Fits 87 0x6ffffffffffffffffff760 0xffffffc000000000000000 0x9000000000000000000000 0x8000000000000000000008 := by
  exact walk_sound 80 _ _ _ _ 0x5143869e3c9881c32194142aac9941a6ca983828ba824944254e98c8f208928f208928f2088a2554a490e4698c080aa9416 0 (by decide +kernel) 87
private theorem h32 : ¬Fits 87 0x6ffffffffffffffffff760 0xfffe000000000000000000 0x9012000000000000000000 0x8000000000000000000008 := by
  exact walk_sound 80 _ _ _ _ 0x9830c2a715aa467089728a06094c554143eac30a2c4cd903c8c79d466868e 0 (by decide +kernel) 87
private theorem h33 : ¬Fits 87 0x6ffffffffffffffffff760 0xfffe000000000000000000 0x9000000000000000000000 0x8010000000000000000008 := by
  exact walk_sound 80 _ _ _ _ 0x38a091a1a5090f2074a8d147122b5260a9336889900a45015323c70c2c64e1d284430d2c587962a3451d5034b2a227522136146273868ba0485c6195650488 0 (by decide +kernel) 87
private theorem h34 : ¬Fits 87 0x6fffffffffffffffffff60 0xfffe000000000000000000 0x9000000000000000000000 0x8000000000000000000008 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h31
  · intro e0 bit; exact h32
  · intro e0 e1 bit; exact h33
private theorem h35 : ¬Fits 87 0x6effffffffffffffffff20 0xfffc000000000000000000 0x9120000000000000000000 0x8000000000000000000088 := by
  exact walk_sound 79 _ _ _ _ 0xa0c912ca8c9816689a6284041b2e79011283529d1a515900a652922aa49051654c291c78a2932144a72a4c9253a587892648b1c466460a 0 (by decide +kernel) 87
private theorem h36 : ¬Fits 87 0x6effffffffffffffffff20 0xff00000000000000000000 0x9364800000000000000000 0x8000000000000000000088 := by
  exact walk_sound 79 _ _ _ _ 0x139a1e58aa514405a82e44ea71a2cc92189950b14215141e6c71a543869a3031494262cc0a2220290302ce1a1620d954e40405303548b24988a7161450f4c4d0993070813346490c465c51a1a695271434809 0 (by decide +kernel) 87
private theorem h37 : ¬Fits 87 0x6cffffffffffffffffff00 0xfff8000000000000000000 0x9120000000000000000048 0x820000000000000000008a := by
  exact walk_sound 77 _ _ _ _ 0x100e2454b09189caa22a20e2944a8c191030d1632208a128385a72e34d171624d94128518f16204162838ba42034d994c6060a 0 (by decide +kernel) 87
private theorem h38 : ¬Fits 87 0x6cffffffffffffffffff00 0xff00000000000000000000 0x95a900000000000000004a 0x820000000000000000008a := by
  exact walk_sound 77 _ _ _ _ 0x88b0c286878d2c685165030693463c58e2e6c7194e3c69d5045315362c8263444c0c3c4470914a4c0f526472a243452914609aa1a2cc2b1e30488 0 (by decide +kernel) 87
private theorem h39 : ¬Fits 87 0x6cffffffffffffffffff00 0xff00000000000000000000 0x9120000000000000000048 0x861000000000000000008e := by
  exact walk_sound 77 _ _ _ _ 0x273830c924c549981e90c8f32445252444a1e1628ba82030a962065190182529b205d3121a68a252634e251a9c5891424c1d1e5128f122c9981a6130f125cc23322c508 0 (by decide +kernel) 87
private theorem h40 : ¬Fits 87 0x6cffffffffffffffffff20 0xff00000000000000000000 0x9120000000000000000048 0x820000000000000000008a := by
  apply split (p:=5) (by decide)
  · intro bit; exact h37
  · intro e0 bit; exact h38
  · intro e0 e1 bit; exact h39
private theorem h41 : ¬Fits 87 0x6effffffffffffffffff20 0xff00000000000000000000 0x9120000000000000000000 0x820000000000000000008a := by
  apply split (p:=81) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h40
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h42 : ¬Fits 87 0x6effffffffffffffffff60 0xff00000000000000000000 0x9120000000000000000000 0x8000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h35
  · intro e0 bit; exact h36
  · intro e0 e1 bit; exact h41
private theorem h43 : ¬Fits 87 0x6fffffffffffffffffff60 0xff00000000000000000000 0x9120000000000000000000 0x8000000000000000000008 := by
  apply split (p:=80) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h42
private theorem h44 : ¬Fits 87 0x6effffffffffffffffff20 0xfffc000000000000000000 0x9000000000000000000090 0x8100000000000000000008 := by
  exact walk_sound 79 _ _ _ _ 0x294932a6858d2660515404868c444c692463881840505202c3049d408910e1e7448b52688a12428ca520246892a6071b206c88a1864515362cda356384992694d0d10594171255490184cb8c2c7c90f108cc113070a8a385ca0d368d5901c5ce935064c925658585 0 (by decide +kernel) 87
private theorem h45 : ¬Fits 87 0x6cffffffffffffffffff00 0xfff8000000000000000000 0x9240000000000000000092 0x8100000000000000000048 := by
  exact walk_sound 77 _ _ _ _ 0x1415287c80a408d1211c40d8816a46972e5c68a3455592162060f2a74710348d58a1a6c795345c68a344518e1620c9b4e60609 0 (by decide +kernel) 87
private theorem h46 : ¬Fits 87 0x6cffffffffffffffffff00 0xff00000000000000000000 0x96d2000000000000000096 0x8100000000000000000048 := by
  exact walk_sound 77 _ _ _ _ 0x48a55183430d8b4c6071e4e345981484d10309c60d34a468a4428a2218385894c4c799186548e1a4d3124a9959a165149a14354961c6558c202549b1c6061f20287a9185cc8a1eac92b1638488 0 (by decide +kernel) 87
private theorem h47 : ¬Fits 87 0x6cffffffffffffffffff00 0xff00000000000000000000 0x9240000000000000000092 0x850800000000000000004a := by
  exact walk_sound 77 _ _ _ _ 0x264cac6172e2d2971694d0a1e9490f265478d4e68a154e3c60a1094b9136354981a5938f1421397289470d20907a718285a6363c917165938f1028a9914595925640609 0 (by decide +kernel) 87
private theorem h48 : ¬Fits 87 0x6cffffffffffffffffff20 0xff00000000000000000000 0x9240000000000000000092 0x8100000000000000000048 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h45
  · intro e0 bit; exact h46
  · intro e0 e1 bit; exact h47
private theorem h49 : ¬Fits 87 0x6effffffffffffffffff20 0xff00000000000000000000 0x9240000000000000000092 0x8100000000000000000008 := by
  apply split (p:=81) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h48
private theorem h50 : ¬Fits 87 0x6effffffffffffffffff20 0xff00000000000000000000 0x9000000000000000000090 0x8304000000000000000008 := by
  exact walk_sound 79 _ _ _ _ 0x16a87932238a0e2e41397166c4a822390942288a111c353151a64b0e1894d1422709901698a912e5c78e34607154c3460b1084aa02694b90367ce104a5059b504468a 0 (by decide +kernel) 87
private theorem h51 : ¬Fits 87 0x6effffffffffffffffff60 0xff00000000000000000000 0x9000000000000000000090 0x8100000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h44
  · intro e0 bit; exact h49
  · intro e0 e1 bit; exact h50
private theorem h52 : ¬Fits 87 0x6fffffffffffffffffff60 0xff00000000000000000000 0x9000000000000000000000 0x8100000000000000000008 := by
  apply split (p:=80) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h51
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h53 : ¬Fits 87 0x6fffffffffffffffffffe0 0xff00000000000000000000 0x9000000000000000000000 0x8000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h34
  · intro e0 bit; exact h43
  · intro e0 e1 bit; exact h52
private theorem h54 : ¬Fits 87 0x6effffffffffffffffff40 0xf7ef000000000000000000 0x9900000000000000000000 0x8000000000000000000088 := by
  exact walk_sound 79 _ _ _ _ 0x9ca8f526c6172a986901484890366862b36a460b107ce0f347458c3464d0834a880a1a78c191468aa6222c41828449222034e984c7878932a071c1e80814187c98d1454d111c8c89e5028689384881a1c5d4911074ca9225cea734204a02e50b22264098d2884a9c4860606 0 (by decide +kernel) 87
private theorem h55 : ¬Fits 87 0x6effffffffffffffffff40 0xf1e0000000000000000000 0x9dc8000000000000000000 0x8000000000000000000088 := by
  exact walk_sound 79 _ _ _ _ 0x60b0b368868e305cca3565ca121e8cd102278a921064813382cd902820c1038507a14244da52820609 0 (by decide +kernel) 87
private theorem h56 : ¬Fits 87 0x6effffffffffffffffff40 0xf1e0000000000000000000 0x9900000000000000000000 0x840000000000000000008c := by
  exact walk_sound 79 _ _ _ _ 0x264c544991ea8a8d32506094c448161e2d2981868c0c1aa0d8c248898e1264a124e6459c2c7870d18213132064c8c1660b8c229880e1274c162224698263540c16203253040c9e1a20d13484468b326841c524460c2ea8d15405092b342c71f323479a1c5cb10347c88818248971c607261e246182830ba5562458626587172e2c311387080f1620a941870a8e4c4c68a 0 (by decide +kernel) 87
private theorem h57 : ¬Fits 87 0x6effffffffffffffffff60 0xf1e0000000000000000000 0x9900000000000000000000 0x8000000000000000000088 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h54
  · intro e0 bit; exact h55
  · intro e0 e1 bit; exact h56
private theorem h58 : ¬Fits 87 0x6fffffffffffffffffff60 0xf1e0000000000000000000 0x9900000000000000000000 0x8000000000000000000008 := by
  apply split (p:=80) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h57
private theorem h59 : ¬Fits 87 0x6fffffffffffffffffff60 0xf000000000000000000000 0x9932000000000000000000 0x8000000000000000000008 := by
  exact walk_sound 81 _ _ _ _ 0x2a8ca8e4e50908404481c24554921024b9a1e65413105c99238a501e102450f20307913650628264880f206101f26a46a528a071d5658a9f22908a35424417189d2181a8d51930291915028aa7142029c3440a27146cba51a3070b 0 (by decide +kernel) 87
private theorem h60 : ¬Fits 87 0x6effffffffffffffffff40 0xf0000000000000000000f0 0x9dc8000000000000000000 0x8100000000000000000008 := by
  exact walk_sound 79 _ _ _ _ 0x2b2c2cb971aa0b0f2a4c80a1890f92325508e182c4212650b111e28e99146548d182ca98147469510a8a0a522d5951e6128a206958e1ca47a21a2840c1288c0e306448d2c5861a52407882ea89a9504c916524c61a2e2069f3850f8f1a38586 0 (by decide +kernel) 87
private theorem h61 : ¬Fits 87 0x6effffffffffffffffff40 0xf0000000000000000000f0 0x9900000000000000000000 0x8508000000000000000008 := by
  exact walk_sound 79 _ _ _ _ 0xa0c2956acc144e64512565048f52508982a2069b28749101298c0e2c5c8093a348171e4ca8e28a078a12205a9344c80854607981474c1140407a21658c0b2a34a8b106ca0d2ea4589146898b5634606 0 (by decide +kernel) 87
private theorem h62 : ¬Fits 87 0x6effffffffffffffffff60 0xf0000000000000000000f0 0x9900000000000000000000 0x8100000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h60
  · intro e0 e1 bit; exact h61
private theorem h63 : ¬Fits 87 0x6fffffffffffffffffff60 0xf000000000000000000000 0x9900000000000000000000 0x8100000000000000000008 := by
  apply split (p:=80) (by decide)
  · intro bit; exact h62
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h64 : ¬Fits 87 0x6fffffffffffffffffffe0 0xf000000000000000000000 0x9900000000000000000000 0x8000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h58
  · intro e0 bit; exact h59
  · intro e0 e1 bit; exact h63
private theorem h65 : ¬Fits 87 0x6ffffffffffffffffffec0 0xf7f7800000000000000000 0x9000000000000000000000 0x8800000000000000000008 := by
  exact walk_sound 80 _ _ _ _ 0xb262e40a1d26592120e30b155648e1934a07071674b102e7c70b346059f563c48c48588994e3c61726313ab1a243124e589a928aca8a 0 (by decide +kernel) 87
private theorem h66 : ¬Fits 87 0x6ffffffffffffffffffec0 0xf780000000000000000000 0x9090000000000000000000 0x8800000000000000000008 := by
  exact walk_sound 80 _ _ _ _ 0xa131d1a2d214246d412182539022a8c0e345930d182c52a3e40c121a593901230d114a487184e3140b122832528354971618d9a501858c345c7164a3c5934c407291a603093444d862ca478b2059493289cb8b38603091a494191c60c981824a981a58f921c185263c3c4943a30ca81a245932a34b161824c154a6458a486079b306c609305c619444468a3a408ab3224ba91e28e0e2c28e222a2c307 0 (by decide +kernel) 87
private theorem h67 : ¬Fits 87 0x6ffffffffffffffffffec0 0xf780000000000000000000 0x9000000000000000000000 0x8888000000000000000008 := by
  exact walk_sound 80 _ _ _ _ 0x2956a05a9343ca141a4139c1aa4b0e289090b1494b8e382ce991c4d31212283212c40e2b1c28e13564048c4e6cc131a454151e6870a4850812323c718543c58956a15981c68b0b2c9870a1848d0e329c78b28988a2522c5183a2cd2320344a3282ca952038a971c6538e1628ba91c5939046ac50c12191931e54c101c70711382ca9256385063064515424469c2c4c5a92e30487 0 (by decide +kernel) 87
private theorem h68 : ¬Fits 87 0x6fffffffffffffffffffc0 0xf780000000000000000000 0x9000000000000000000000 0x8800000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h65
  · intro e0 bit; exact h66
  · intro e0 e1 bit; exact h67
private theorem h69 : ¬Fits 87 0x6ffffffffffffffffffec0 0xf0f0000000000000000000 0x9480000000000000000000 0x8800000000000000000008 := by
  exact walk_sound 80 _ _ _ _ 0x2850584a4244469e2838b8f14746902e3cdab1a285a62c48e161a3131a2a9878d1658c8c5468ca8122ca9b4a5878a0ea90161a2549a1c29016246471614303a52e3ca232238b963030a251c2838b4a548972e246152e30d9218243983024aa81e305273844aab225958a0e30a96147d28e1264a8d5644586 0 (by decide +kernel) 87
private theorem h70 : ¬Fits 87 0x6ffffffffffffffffffec0 0xf000000000000000000000 0x9494800000000000000000 0x8800000000000000000008 := by
  exact walk_sound 80 _ _ _ _ 0x1d3c3cd1c1438a19205948a16315954c5d5aa2a44a1854a4a1b1660e062c9090714a09923c4c7061e549ab181c48d 0 (by decide +kernel) 87
private theorem h71 : ¬Fits 87 0x6ffffffffffffffffffec0 0xf000000000000000000000 0x9480000000000000000000 0x8888000000000000000008 := by
  exact walk_sound 80 _ _ _ _ 0x2a36ac88f2870a113430b1620252981a50b1118294961a68a101854a8e38a468914194991a68b121c98d90364520e12283152058ba1203cc0f3c4048d36495091418587 0 (by decide +kernel) 87
private theorem h72 : ¬Fits 87 0x6fffffffffffffffffffc0 0xf000000000000000000000 0x9480000000000000000000 0x8800000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h69
  · intro e0 bit; exact h70
  · intro e0 e1 bit; exact h71
private theorem h73 : ¬Fits 87 0x6fffffffffffffffffff80 0xf3c0000000000000000000 0x9000000000000000000000 0x8c40000000000000000008 := by
  exact walk_sound 80 _ _ _ _ 0x23385cca62c31595185cd8e0e20f922238d0a1aa0a1910308981e68a8c10291962664b0a1868d0d2a9078a101c7123240da81c3c5a02a48d2b1c3491a1c650101a213942498e0d32645944a3c6085270aa31c2cc184a2c6a03094b8c1450b88229880b567861e2c3051b44ac6883260b203838389 0 (by decide +kernel) 87
private theorem h74 : ¬Fits 87 0x6fffffffffffffffffff80 0xf000000000000000000000 0x9240000000000000000000 0x8c40000000000000000008 := by
  exact walk_sound 80 _ _ _ _ 0x15153448a8e2678a11322cc9b302c509205c79b2c246972e30c174a3848a109cc8e286478a2c6c49a524060b306c6194a3c59b52a8c0c2a24407 0 (by decide +kernel) 87
private theorem h75 : ¬Fits 87 0x6fffffffffffffffffff80 0xf000000000000000000000 0x9000000000000000000000 0x8e71000000000000000008 := by
  exact walk_sound 80 _ _ _ _ 0x141c3674d98549cb191c68d171e2d59c1e64b871460a8f34a08071230ba256a8b13182d1972260b0c16294171e6d50f1454d0e28a868c0e25422283849330385942a34c251c3c51f2848a181c2ce151a6cf8f1630388 0 (by decide +kernel) 87
private theorem h76 : ¬Fits 87 0x6fffffffffffffffffffc0 0xf000000000000000000000 0x9000000000000000000000 0x8c40000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h73
  · intro e0 bit; exact h74
  · intro e0 e1 bit; exact h75
private theorem h77 : ¬Fits 87 0x6fffffffffffffffffffe0 0xf000000000000000000000 0x9000000000000000000000 0x8800000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h68
  · intro e0 bit; exact h72
  · intro e0 e1 bit; exact h76
private theorem h78 : ¬Fits 87 0x6ffffffffffffffffffff0 0xf000000000000000000000 0x9000000000000000000000 0x8000000000000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h53
  · intro e0 bit; exact h64
  · intro e0 e1 bit; exact h77
private theorem h79 : ¬Fits 87 0x7ffffffffffffffffffff0 0xf000000000000000000000 0x9000000000000000000000 0x8000000000000000000000 := by
  apply split (p:=84) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h78
private theorem h80 : ¬Fits 87 0x7ffffffffffffffffffff8 0xf000000000000000000000 0x8000000000000000000000 0x8000000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h30
  · intro e0 bit; exact h79
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h81 : ¬Fits 87 0x7ffffffffffffffffffbc0 0xdffffb0000000000000000 0xa000000000000000000000 0x8000000000000000000000 := by
  exact walk_sound 81 _ _ _ _ 0x8c78e424511f4840ea60e9cca912495194668c133a615911298fa82ea8b16207530c2e9518b428cf94 0 (by decide +kernel) 87
private theorem h82 : ¬Fits 87 0x7ffffffffffffffffffbc0 0xdfec000000000000000000 0xa028000000000000000000 0x8000000000000000000000 := by
  exact walk_sound 81 _ _ _ _ 0xb8b126c8291a2440d36ac4882e809a1268ca9c206469a1a90c0e30604973024417542548d1660c99165d3121264b8d285c6a92418a9a2469113126551244a08892a7c79b4a4c38c 0 (by decide +kernel) 87
private theorem h83 : ¬Fits 87 0x7ffffffffffffffffffbc0 0xdfec000000000000000000 0xa000000000000000000000 0x8020000000000000000000 := by
  exact walk_sound 81 _ _ _ _ 0xea354ad4980e5ce12449cb8d2e44c133458d94505870c3a34b0e4664e16243cb184648806285099b384839b249c9894e4839f4840797463cdab28609a4361c6913278a9a304548e4a58588 0 (by decide +kernel) 87
private theorem h84 : ¬Fits 87 0x7fffffffffffffffffffc0 0xdfec000000000000000000 0xa000000000000000000000 0x8000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h81
  · intro e0 bit; exact h82
  · intro e0 e1 bit; exact h83
private theorem h85 : ¬Fits 87 0x7affffffffffffffffff40 0xddbb000000000000000000 0xa500000000000000000000 0x80000000000000000000a0 := by
  exact walk_sound 79 _ _ _ _ 0x14a73634a9a165540d143150b24455901e7140e1824e0c2a584954e2c81c1c48d893238f941430c1c566868628a0c8f2e4888c2a5069c269c68f1458c892eac88e2c7089326584962a78d8b0c64c962e7c9142a88c1c4068688 0 (by decide +kernel) 87
private theorem h86 : ¬Fits 87 0x7affffffffffffffffff40 0xdd80000000000000000000 0xa54a000000000000000000 0x80000000000000000000a0 := by
  exact walk_sound 79 _ _ _ _ 0x12151664b0c1a98c13484880a465c693564479e3040aa51a2c5095270c8e4450890543c68b2a5cd0f1a6130c1c2431d1e4ce1a1a6890c349470a1664913369099c4e486ab343070634306291e610295050995204d3962268e2b1a384a5284081d1a70d0e3c4860b3860e9a1c68ba71c30488 0 (by decide +kernel) 87
private theorem h87 : ¬Fits 87 0x7affffffffffffffffffc0 0xdd80000000000000000000 0xa500000000000000000000 0x80000000000000000000a0 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h85
  · intro e0 bit; exact h86
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h88 : ¬Fits 87 0x7effffffffffffffffffc0 0xdd80000000000000000000 0xa500000000000000000000 0x8000000000000000000080 := by
  apply split (p:=82) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h87
private theorem h89 : ¬Fits 87 0x7fffffffffffffffffffc0 0xdd80000000000000000000 0xa500000000000000000000 0x8000000000000000000000 := by
  apply split (p:=80) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h88
private theorem h90 : ¬Fits 87 0x7bfffffffffffffffffec0 0xdddd800000000000000000 0xa000000000000000000028 0x8400000000000000000000 := by
  exact walk_sound 80 _ _ _ _ 0x11122060f131454a221848397325c6195440709263d49b3230a191c4d2950c28a190e44f93187cc0a3a94a861a48519285551330acb0b 0 (by decide +kernel) 87
private theorem h91 : ¬Fits 87 0x7bfffffffffffffffffec0 0xdd80000000000000000000 0xa0a0000000000000000028 0x8400000000000000000000 := by
  exact walk_sound 80 _ _ _ _ 0x121e3650a12166150d1c98a102e5870c14a4f8f5054595524478a5038a1c1628aa526303064c6079b1c5078a36a871824283184e58c8b3235192165530e0c31519303cb154c606094e5889b20605891c60a16309448e1848f0f2a9c80d369892b226448e36409992c3470c4868696303849a1ea088c1488b0e30647892464b19425078c306449a4e24794324ca111e74aaa3030507 0 (by decide +kernel) 87
private theorem h92 : ¬Fits 87 0x7bfffffffffffffffffec0 0xdd80000000000000000000 0xa000000000000000000028 0x8484000000000000000000 := by
  exact walk_sound 80 _ _ _ _ 0xe2250950923434a181e453a732446092c6480a484c7983440517484c6073a40892264051a544460b405069c1c7ca0f1c7c8111260c134838b213234586 0 (by decide +kernel) 87
private theorem h93 : ¬Fits 87 0x7bffffffffffffffffffc0 0xdd80000000000000000000 0xa000000000000000000028 0x8400000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h90
  · intro e0 bit; exact h91
  · intro e0 e1 bit; exact h92
private theorem h94 : ¬Fits 87 0x7fffffffffffffffffffc0 0xdd80000000000000000000 0xa000000000000000000000 0x8400000000000000000000 := by
  apply split (p:=82) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h93
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h95 : ¬Fits 87 0x7fffffffffffffffffffe0 0xdd80000000000000000000 0xa000000000000000000000 0x8000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h84
  · intro e0 bit; exact h89
  · intro e0 e1 bit; exact h94
private theorem h96 : ¬Fits 87 0x75ffffffffffffffffff20 0xdbf6c00000000000000000 0xaa00000000000000000000 0x8000000000000000000050 := by
  exact walk_sound 79 _ _ _ _ 0x59317205cb0d3c5460a105898c34ac60e12806932a28a282440b1a3230c88524c485264098538a94171a40f9e3a6940d223c9963a6070c3a30e8e203479c3058c1e486d0964ea879e48a490b 0 (by decide +kernel) 87
private theorem h97 : ¬Fits 87 0x75ffffffffffffffffff20 0xdb60000000000000000000 0xab54000000000000000000 0x8000000000000000000050 := by
  exact walk_sound 79 _ _ _ _ 0x896363cc261e31213245ca1118a8a8f2a9878c0a20c9b2c9478c3a9cb2a324129b2270b0f16291191e6cd134e5cc281620ea72060aa61628689 0 (by decide +kernel) 87
private theorem h98 : ¬Fits 87 0x75ffffffffffffffffff20 0xdb60000000000000000000 0xaa00000000000000000000 0x8100000000000000000050 := by
  exact walk_sound 79 _ _ _ _ 0xa07993c511961a6d3121ea0a0f20a890b1490c0c2e5c58e305c71b4a3858a4e4889326445185638589505c5a04a4479c523cba3182c4a252293951e7091d2034599303ca9f526c60a10a498d2e6860f2c6c696303051c543448b4a64c0a2e34d0918744981634b291430725303caaa2630b13146d40b1a68caa4040405 0 (by decide +kernel) 87
private theorem h99 : ¬Fits 87 0x75ffffffffffffffffffa0 0xdb60000000000000000000 0xaa00000000000000000000 0x8000000000000000000050 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h96
  · intro e0 bit; exact h97
  · intro e0 e1 bit; exact h98
private theorem h100 : ¬Fits 87 0x77ffffffffffffffffffa0 0xdb60000000000000000000 0xaa00000000000000000000 0x8000000000000000000010 := by
  apply split (p:=81) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h99
private theorem h101 : ¬Fits 87 0x77fffffffffffffffffea0 0xd8d8000000000000000000 0xaaa8000000000000000000 0x8000000000000000000010 := by
  exact walk_sound 80 _ _ _ _ 0x564ca9556345853260fa0569ce8f165c923427d0142e78c141424d16164928e144d58d0a4940e521450728707952a345934080b0f504cca12e2848c 0 (by decide +kernel) 87
private theorem h102 : ¬Fits 87 0x77fffffffffffffffffea0 0xd800000000000000000000 0xaaaaa80000000000000000 0x8000000000000000000010 := by
  exact walk_sound 80 _ _ _ _ 0x265859530344a230747aa503c68c2470b053424e991aa429f16509a23c70ca7409c4974244a10 0 (by decide +kernel) 87
private theorem h103 : ¬Fits 87 0x77fffffffffffffffffea0 0xd800000000000000000000 0xaaa8000000000000000000 0x8080000000000000000010 := by
  exact walk_sound 80 _ _ _ _ 0x28405470b305c58c3c30919146c6a916384a43240c19122871a30905892aa45a912286072e94b8e32507093274519502c70c405c997525061c506101c1850d09385cc091640385 0 (by decide +kernel) 87
private theorem h104 : ¬Fits 87 0x77ffffffffffffffffffa0 0xd800000000000000000000 0xaaa8000000000000000000 0x8000000000000000000010 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h101
  · intro e0 bit; exact h102
  · intro e0 e1 bit; exact h103
private theorem h105 : ¬Fits 87 0x75ffffffffffffffffff80 0xd80000000000000000006c 0xaf50000000000000000000 0x8200000000000000000010 := by
  exact walk_sound 79 _ _ _ _ 0x283434b95343891b1a60d1014788123238b0b325470a1098e0e325858a365c5144a2868c4c4c69214a0b10329088a326062a1a205894264799342c6953828ba92238419308448f30a4d1c4a60893383c40d4c688182a344a92a44d9a1259592102860d2c6061552444933230922222151736247a0203cc882e4870c1444a8c32a850d2c5481b267878c1074b8a2a8c8883e6062b1a24587 0 (by decide +kernel) 87
private theorem h106 : ¬Fits 87 0x75ffffffffffffffffff80 0xd80000000000000000006c 0xaa00000000000000000000 0x8610000000000000000010 := by
  exact walk_sound 79 _ _ _ _ 0x141d38614171e5cb8816ace0e304c90818a4e8f2e587082e5081d563c40a4a606962a40599184cb8f32ac80a10253951a54e0f18a0c9032a090c14748903030e0c38506892e30a8d32a0b1d16284284c5c521223c6963234e8e26646883438a181a6481c243040b5670698203c71a2a34c9b5220527222c487 0 (by decide +kernel) 87
private theorem h107 : ¬Fits 87 0x75ffffffffffffffffffa0 0xd80000000000000000006c 0xaa00000000000000000000 0x8200000000000000000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h105
  · intro e0 e1 bit; exact h106
private theorem h108 : ¬Fits 87 0x77ffffffffffffffffffa0 0xd800000000000000000000 0xaa00000000000000000000 0x8200000000000000000010 := by
  apply split (p:=81) (by decide)
  · intro bit; exact h107
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h109 : ¬Fits 87 0x77ffffffffffffffffffe0 0xd800000000000000000000 0xaa00000000000000000000 0x8000000000000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h100
  · intro e0 bit; exact h104
  · intro e0 e1 bit; exact h108
private theorem h110 : ¬Fits 87 0x7fffffffffffffffffffe0 0xd800000000000000000000 0xaa00000000000000000000 0x8000000000000000000000 := by
  apply split (p:=83) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h109
private theorem h111 : ¬Fits 87 0x77ffffffffffffffffff80 0xdffb000000000000000000 0xa000000000000000000014 0x8800000000000000000000 := by
  exact walk_sound 80 _ _ _ _ 0x11aa3cad3993a6071b2e6899a4c5080c2e845965264818284c81c329c70c104d0a754a4da85674a121054c0d28487293668f9036507152074c171c48f961030a99303cd232c48fa8569c616423071d2440d894ca07a24ca8a0a 0 (by decide +kernel) 87
private theorem h112 : ¬Fits 87 0x77ffffffffffffffffff80 0xdec0000000000000000000 0xa280000000000000000014 0x8800000000000000000000 := by
  exact walk_sound 80 _ _ _ _ 0x252a41495282ca980e495101844d281a2c497242ca961c3d48b1270d9154a4ba0306d519544948b4a68a0c3a785a54e74d12167cd174e3880a50706a63c2ce941439293245159018a4d271a2c3aa2e44c181c312162a554111a1ca99347d0981474c272030c93344cb143a69210148d096326cc1b3838488 0 (by decide +kernel) 87
private theorem h113 : ¬Fits 87 0x77ffffffffffffffffff80 0xdec0000000000000000000 0xa000000000000000000014 0x8a20000000000000000000 := by
  exact walk_sound 80 _ _ _ _ 0x15253434d9824354a522406241450c8f1074892289890e16514171a58c90165cc0a329088b101d1a94a5c887464c6971e4ce0d1698b8d288c80f365c6995638587269480b1494b0b566479850446993234b261630aa81699417163c5074858896302c6982c3cbaa243051750389a5247d50a161c42154acfa224a549b343089d385c5182430819266949836690121864f982a40c1d3428409 0 (by decide +kernel) 87
private theorem h114 : ¬Fits 87 0x77ffffffffffffffffffc0 0xdec0000000000000000000 0xa000000000000000000014 0x8800000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h111
  · intro e0 bit; exact h112
  · intro e0 e1 bit; exact h113
private theorem h115 : ¬Fits 87 0x77ffffffffffffffffff40 0xd9b0000000000000000000 0xa500000000000000000014 0x8800000000000000000000 := by
  exact walk_sound 80 _ _ _ _ 0x4e3ce0b3644b962698b8e2aac68b129c98f229c80c2c6c619504058914989113634b9d1a5540f1624aab2050d8e2ca8709563c508347d11432385182c6861b2a3c50b405899c1a80789184d18d1264a8e2a9468a162131c1c60c0a1698d0d3e4c58c285c617564c52934a468b1098c8e365068b3654599504060a2e4c41148407972e647285648486 0 (by decide +kernel) 87
private theorem h116 : ¬Fits 87 0x77ffffffffffffffffff40 0xd800000000000000000000 0xa54a000000000000000014 0x8800000000000000000000 := by
  exact walk_sound 80 _ _ _ _ 0x14951c5cd8a1a68813527059b1a7890b1419295227550e145480d54a460b1250b8e3448b8a0c64c8614a860d2a9c9a9545c8144ca94951630d1524653900c3449d5240b0f16a098d2a8c88b189ca8e2c4450d244c8ab1c30488 0 (by decide +kernel) 87
private theorem h117 : ¬Fits 87 0x77ffffffffffffffffff40 0xd800000000000000000000 0xa500000000000000000014 0x8910000000000000000000 := by
  exact walk_sound 80 _ _ _ _ 0x149d32815922274d8d18acc0c326c48b2098c90366460b325881c50a46081294c8b56695991239091205158e186551112205233088c1d1a2c596185c71950a47091474594323ce913c406892c74a8e42a0e991628406 0 (by decide +kernel) 87
private theorem h118 : ¬Fits 87 0x77ffffffffffffffffffc0 0xd800000000000000000000 0xa500000000000000000014 0x8800000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h115
  · intro e0 bit; exact h116
  · intro e0 e1 bit; exact h117
private theorem h119 : ¬Fits 87 0x77fffffffffffffffffdc0 0xd86c000000000000000000 0xa000000000000000000014 0x8c40000000000000000000 := by
  exact walk_sound 80 _ _ _ _ 0xda8284c88d4e5c79734345882c4c89a369870c1464613303cd19206d00f142d42a3438fab1a2cb191865290166ce2528185162c34c99167528c1498d253e3c407 0 (by decide +kernel) 87
private theorem h120 : ¬Fits 87 0x77fffffffffffffffffdc0 0xd800000000000000000000 0xa050000000000000000014 0x8c40000000000000000000 := by
  exact walk_sound 80 _ _ _ _ 0xa0f13221ca97202d414226130d1e29418246d58e1a58c0c2aac78e0e214982078c0e1aa8c181864ca0202c5072e68615264059a5060a8c289d5981664c8d1c28406 0 (by decide +kernel) 87
private theorem h121 : ¬Fits 87 0x77fffffffffffffffffdc0 0xd800000000000000000000 0xa000000000000000000014 0x8c46200000000000000000 := by
  exact walk_sound 80 _ _ _ _ 0x65280b932e60f993678d0f306460d30685141a9850c1678910383cd92544060e 0 (by decide +kernel) 87
private theorem h122 : ¬Fits 87 0x77ffffffffffffffffffc0 0xd800000000000000000000 0xa000000000000000000014 0x8c40000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h119
  · intro e0 bit; exact h120
  · intro e0 e1 bit; exact h121
private theorem h123 : ¬Fits 87 0x77ffffffffffffffffffe0 0xd800000000000000000000 0xa000000000000000000014 0x8800000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h114
  · intro e0 bit; exact h118
  · intro e0 e1 bit; exact h122
private theorem h124 : ¬Fits 87 0x7fffffffffffffffffffe0 0xd800000000000000000000 0xa000000000000000000000 0x8800000000000000000000 := by
  apply split (p:=83) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h123
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h125 : ¬Fits 87 0x7ffffffffffffffffffff0 0xd800000000000000000000 0xa000000000000000000000 0x8000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h95
  · intro e0 bit; exact h110
  · intro e0 e1 bit; exact h124
private theorem h126 : ¬Fits 87 0x7bffffffffffffffffff10 0xc79e300000000000000000 0xb400000000000000000000 0x8000000000000000000020 := by
  exact walk_sound 80 _ _ _ _ 0xa233c4ce2a2238b1b4650914368cc89106131b26552924c655a91a38c15286920c1244c234c4cda43a882295050fa44eac70b 0 (by decide +kernel) 87
private theorem h127 : ¬Fits 87 0x7bffffffffffffffffff10 0xc718000000000000000000 0xb568000000000000000000 0x8000000000000000000020 := by
  exact walk_sound 80 _ _ _ _ 0x5911034906aa08a8a0d1620e9c3e955a1245c5a32a50d242a2849f544472b303c4042664696444c5962c34ba4422848c 0 (by decide +kernel) 87
private theorem h128 : ¬Fits 87 0x7bffffffffffffffffff10 0xc718000000000000000000 0xb400000000000000000000 0x8100000000000000000020 := by
  exact walk_sound 80 _ _ _ _ 0x52a488f186c613303451b1c48c0d526158d1425215207130e1e7061a2634b97527058910a941c1860a111050d8e36a070d16a4b0f2e608083658795523858c2c7051956a450b264c89d287890b1078fa93434484 0 (by decide +kernel) 87
private theorem h129 : ¬Fits 87 0x7bffffffffffffffffff90 0xc718000000000000000000 0xb400000000000000000000 0x8000000000000000000020 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h126
  · intro e0 bit; exact h127
  · intro e0 e1 bit; exact h128
private theorem h130 : ¬Fits 87 0x79fffffffffffffffffe90 0xc6c6000000000000000000 0xb6d0000000000000000000 0x8000000000000000000060 := by
  exact walk_sound 79 _ _ _ _ 0x4e10f1b1a290161aa8f9116707a7283910d28547992c343aa203d49a1838b120e292961e552931a7150c2e88687325489b4c3c589 0 (by decide +kernel) 87
private theorem h131 : ¬Fits 87 0x79fffffffffffffffffe90 0xc600000000000000000000 0xb6f6d00000000000000000 0x8000000000000000000060 := by
  exact walk_sound 79 _ _ _ _ 0x242a48c0e2850528322c3962e3958f2ca0e970e30c1c369880c302542650a4b913098d8e3088824463898d 0 (by decide +kernel) 87
private theorem h132 : ¬Fits 87 0x79fffffffffffffffffe90 0xc600000000000000000000 0xb6d0000000000000000000 0x8080000000000000000060 := by
  exact walk_sound 79 _ _ _ _ 0xa9496182c7a734382123c2ce911835397189cd0b345c58c0824a942460c8b4c607042e70698503c709268868b14a0a0b3244d1a086518d123089c1ea9512225151d34409991a5530f182c507 0 (by decide +kernel) 87
private theorem h133 : ¬Fits 87 0x79ffffffffffffffffff90 0xc600000000000000000000 0xb6d0000000000000000000 0x8000000000000000000060 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h130
  · intro e0 bit; exact h131
  · intro e0 e1 bit; exact h132
private theorem h134 : ¬Fits 87 0x7bffffffffffffffffff90 0xc600000000000000000000 0xb6d0000000000000000000 0x8000000000000000000020 := by
  apply split (p:=81) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h133
private theorem h135 : ¬Fits 87 0x79ffffffffffffffffff80 0xce60000000000000000000 0xb40000000000000000005a 0x8200000000000000000020 := by
  exact walk_sound 79 _ _ _ _ 0x13a65698b112a5c6092a6460d4a5c7982a445902c3ceaa182c4a11c44b8b3c3cf1216305102a30cab1838a0a2a6459a4e3462a14255a6383d41b2a9078914749a81c30717523450b1064e242234c95445898f189d51e186891c202c6893638a1a3a34d1b247c78d106149d2c9c588389110c122881b2258b891464aab1e24ba31e206232c40e941e34b151e6d2901028b932c5480a405c7285448587 0 (by decide +kernel) 87
private theorem h136 : ¬Fits 87 0x79ffffffffffffffffff80 0xc600000000000000000000 0xb40000000000000000005a 0x8a20000000000000000022 := by
  exact walk_sound 79 _ _ _ _ 0x284c747a6323c69c2048b90242099c2ea04091aa0a90344c88b3aac7891ca8d0c1e6541a103941f206d38e181d398361cb921a20d263a5d3952070a8f10384a83438e1a322462a322cc9a186540f1220d972e38c26563449b2aa0829282038a 0 (by decide +kernel) 87
private theorem h137 : ¬Fits 87 0x79ffffffffffffffffff90 0xc600000000000000000000 0xb40000000000000000005a 0x8200000000000000000020 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h135
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h136
private theorem h138 : ¬Fits 87 0x7bffffffffffffffffff90 0xc600000000000000000000 0xb400000000000000000000 0x8200000000000000000020 := by
  apply split (p:=81) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h137
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h139 : ¬Fits 87 0x7bffffffffffffffffffd0 0xc600000000000000000000 0xb400000000000000000000 0x8000000000000000000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h129
  · intro e0 bit; exact h134
  · intro e0 e1 bit; exact h138
private theorem h140 : ¬Fits 87 0x7fffffffffffffffffffd0 0xc600000000000000000000 0xb400000000000000000000 0x8000000000000000000000 := by
  apply split (p:=82) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h139
private theorem h141 : ¬Fits 87 0x7fffffffffffffffffff50 0xc180000000000000000000 0xb5a0000000000000000000 0x8000000000000000000000 := by
  exact walk_sound 82 _ _ _ _ 0x48a4d952410b161e2caa1524861234689aa447522b48807161e444962060591329468c1a84eaa529d3923e98e143e40daa327459e3a5952816485253430a1818351981a5d50b1c10c97166520c1a286932c2cb2b1630d181e2d58d1450c1122a0a0b346559614103264e3ce281ea0e0c326118a4c9c89044649193e3c89430353251e64ca32228488 0 (by decide +kernel) 87
private theorem h142 : ¬Fits 87 0x7fffffffffffffffffff50 0xc000000000000000000000 0xb5eb400000000000000000 0x8000000000000000000000 := by
  exact walk_sound 82 _ _ _ _ 0x61299302c217328949a083079c36784a0244cda9307d5142c108901a191282888d132e11011469921b444022b487c823205d206085cd1e3a70ba820694884a5461716189904e29119306139914252841025418406d51c3c5d0123221427224078e 0 (by decide +kernel) 87
private theorem h143 : ¬Fits 87 0x7fffffffffffffffffff50 0xc000000000000000000000 0xb5a0000000000000000000 0x8100000000000000000000 := by
  exact walk_sound 82 _ _ _ _ 0xa9e5054b8e4e60814304840f42608162c407893a5c82632449a5245101d54346143420d991024c29129468c2c349171a2120812305a434354122a38a161251193182d28d1858d0c3044709365c4a91a2c404144d3982078b8e1e34a151c5d4901e21410305ce182274b9f3c8d497167d58d18494993064218282c6194c78e0f2e6088e3ea8f8c285140e1aac99136a470d0828486 0 (by decide +kernel) 87
private theorem h144 : ¬Fits 87 0x7fffffffffffffffffffd0 0xc000000000000000000000 0xb5a0000000000000000000 0x8000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h141
  · intro e0 bit; exact h142
  · intro e0 e1 bit; exact h143
private theorem h145 : ¬Fits 87 0x7bffffffffffffffffff80 0xc300000000000000000030 0xbf40000000000000000000 0x8400000000000000000000 := by
  exact walk_sound 80 _ _ _ _ 0x612951660a8b1894d12543c517503840d306c62150386975064f163428b151a2c79f263cc941840d981a59590182c4a64a6069a2a9498b1c9ca0d2eacb8a1c7c79154685974c48508246459a522c613303158d1020b9a1868d8f344c40b2ea071b166c988509d5291a28487 0 (by decide +kernel) 87
private theorem h146 : ¬Fits 87 0x7bffffffffffffffffff80 0xc000000000000000000030 0xbffd000000000000000000 0x8400000000000000000000 := by
  exact walk_sound 80 _ _ _ _ 0x222c38c980e3131718592921a20d183a34c14483c7093274c1324a0ea24ca90951e3cf962a40a133424c11181cea152304194280d263848c1520206a62a449971a1cc170e484291a3058a 0 (by decide +kernel) 87
private theorem h147 : ¬Fits 87 0x7bffffffffffffffffff80 0xc000000000000000000030 0xbf40000000000000000000 0x8610000000000000000000 := by
  exact walk_sound 80 _ _ _ _ 0x44612212444f91206c62622647242440b8f0e34f9a2050d0c267871b282868822493981a54a941c5889b2a3cda33a7058a5058c0a26608262a4ceaa22291171a50d111c2cc1d1e5d111189c9923c6870c2e60718443c50b1090c964c347954c64b0b4e6051b1a6c9192438ca422345a72a31416185158f1a64d8c2a5c7172a2928f1620389 0 (by decide +kernel) 87
private theorem h148 : ¬Fits 87 0x7bffffffffffffffffffc0 0xc000000000000000000030 0xbf40000000000000000000 0x8400000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h145
  · intro e0 bit; exact h146
  · intro e0 e1 bit; exact h147
private theorem h149 : ¬Fits 87 0x7bffffffffffffffffffc0 0xc000000000000000000030 0xb400000000000000000000 0x8c40000000000000000000 := by
  exact walk_sound 81 _ _ _ _ 0x6273258b153484d0e3a3ce1d30a888c3698c0b3268a8c266c5154e3c5993044d271e2c3881a5d4191a54b0e1464e8f2e8880c1688a1330486103a84b161854e294aa490e4c64991302c3171894b0b0e286885078a99505c788526871a3298688161d49622512901c6889f1a3cc0f4e3438814acf0e385850c36546994a3850b2a6c596503c5262430ca9182cd134c486083e68f0828294911a1c309 0 (by decide +kernel) 87
private theorem h150 : ¬Fits 87 0x7bffffffffffffffffffd0 0xc000000000000000000030 0xb400000000000000000000 0x8400000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h148
  · intro e0 e1 bit; exact h149
private theorem h151 : ¬Fits 87 0x7fffffffffffffffffffd0 0xc000000000000000000000 0xb400000000000000000000 0x8400000000000000000000 := by
  apply split (p:=82) (by decide)
  · intro bit; exact h150
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h152 : ¬Fits 87 0x7ffffffffffffffffffff0 0xc000000000000000000000 0xb400000000000000000000 0x8000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h140
  · intro e0 bit; exact h144
  · intro e0 e1 bit; exact h151
private theorem h153 : ¬Fits 87 0x7fffffffffffffffffff80 0xcf79800000000000000000 0xa000000000000000000000 0x9000000000000000000000 := by
  exact walk_sound 81 _ _ _ _ 0x445c81824386a7303cda4223842a363cc0c3a50588345469a48a550c141d5981a50a8d18a0b903c8c80e0e8480f361ca162228d1718695941621094247158e2258e0a444558f1a70f1d3880809 0 (by decide +kernel) 87
private theorem h154 : ¬Fits 87 0x7fffffffffffffffffff80 0xce60000000000000000000 0xa280000000000000000000 0x9000000000000000000000 := by
  exact walk_sound 81 _ _ _ _ 0x131c3a5119424654131294c8d2c68809169c9112ca470d307c593544068914a0d10506cb281e30595344930e1a60d0d2e946892c6531818284242a4c9a82238a2720a4c92343889a186cb9818205212c40c14142cd171c6cf8f14304964e6849330305183628e9e202c6a12848a291824da61c2cc14126898a1874ca13434407 0 (by decide +kernel) 87
private theorem h155 : ¬Fits 87 0x7fffffffffffffffffff80 0xce60000000000000000000 0xa000000000000000000000 0x9240000000000000000000 := by
  exact walk_sound 81 _ _ _ _ 0x80c222ca8b0c1490c90385460b1274c90426c7923630d20203858844607172e20594322cb1f20345142e449171e6d38c1490c9f4040487 0 (by decide +kernel) 87
private theorem h156 : ¬Fits 87 0x7fffffffffffffffffffc0 0xce60000000000000000000 0xa000000000000000000000 0x9000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h153
  · intro e0 bit; exact h154
  · intro e0 e1 bit; exact h155
private theorem h157 : ¬Fits 87 0x7bffffffffffffffffff40 0xcd98000000000000000000 0xa500000000000000000000 0x9000000000000000000024 := by
  exact walk_sound 80 _ _ _ _ 0x252e2d3982628a171c595921a3148d246471a2e34aa71e3051b3438e941854ba7342c30948914942a6070616692aa1e5068b466871c28405894e684983238d974c3c50c38488942e3049a4e445952844f271c2430f2840c921844fa81c58a92504c688 0 (by decide +kernel) 87
private theorem h158 : ¬Fits 87 0x7bffffffffffffffffff40 0xcc00000000000000000000 0xa54a000000000000000000 0x9000000000000000000024 := by
  exact walk_sound 80 _ _ _ _ 0xa0d8e46488082a30d122035415229cd0a2ca948f0c5c71414550aa18205a3323c9a71834e180c5d38e1a2891928ac99d3058d982044b0a1a60e8d2e5c786102cf283238a1f1860c190c205183220aa32228b15246510e1818589 0 (by decide +kernel) 87
private theorem h159 : ¬Fits 87 0x7bffffffffffffffffff40 0xcc00000000000000000000 0xa500000000000000000000 0x9120000000000000000024 := by
  exact walk_sound 80 _ _ _ _ 0x273a40c9654746172c3842a50707162c4440b525c79a346068a3660d8c329c78b1094a0e286c78c2a5489d4e4040b12a4d151a70c8d362461b2044d8b38ac80c1068b9b1c6932a1c20ca92c64594129c9102cac48c30907a81634506 0 (by decide +kernel) 87
private theorem h160 : ¬Fits 87 0x7bffffffffffffffffffc0 0xcc00000000000000000000 0xa500000000000000000000 0x9000000000000000000024 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h157
  · intro e0 bit; exact h158
  · intro e0 e1 bit; exact h159
private theorem h161 : ¬Fits 87 0x7fffffffffffffffffffc0 0xcc00000000000000000000 0xa500000000000000000000 0x9000000000000000000000 := by
  apply split (p:=82) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h160
private theorem h162 : ¬Fits 87 0x7bfffffffffffffffffec0 0xcccc000000000000000000 0xa000000000000000000028 0x9480000000000000000000 := by
  exact walk_sound 80 _ _ _ _ 0xaca0b286058d564c796443880a4a6089c2e34516563c9a11838487365481d1e6092a202d2962050c8f1aacc934a388072e487964c40596262d40c0e249292a58b135450506 0 (by decide +kernel) 87
private theorem h163 : ¬Fits 87 0x7bfffffffffffffffffec0 0xcc00000000000000000000 0xa0a0000000000000000028 0x9480000000000000000000 := by
  exact walk_sound 80 _ _ _ _ 0x1396306d4181a195171ca8b8c228c80b0c255122658b861a5d2aa1c5158d54a448616293981c74a8b189cd123a383151e44589524462b2e38b9a28549a62444d9912307a82a3ca171a64c090c2cd95165d3091c30507 0 (by decide +kernel) 87
private theorem h164 : ¬Fits 87 0x7bfffffffffffffffffec0 0xcc00000000000000000000 0xa000000000000000000028 0x9494800000000000000000 := by
  exact walk_sound 80 _ _ _ _ 0x3d12a48989942a4c8955250b272634c180e31412265510e22255182268c8e329c5091818c263838d1832305172e30b21203848b 0 (by decide +kernel) 87
private theorem h165 : ¬Fits 87 0x7bffffffffffffffffffc0 0xcc00000000000000000000 0xa000000000000000000028 0x9480000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h162
  · intro e0 bit; exact h163
  · intro e0 e1 bit; exact h164
private theorem h166 : ¬Fits 87 0x7fffffffffffffffffffc0 0xcc00000000000000000000 0xa000000000000000000000 0x9480000000000000000000 := by
  apply split (p:=82) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h165
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h167 : ¬Fits 87 0x7fffffffffffffffffffe0 0xcc00000000000000000000 0xa000000000000000000000 0x9000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h156
  · intro e0 bit; exact h161
  · intro e0 e1 bit; exact h166
private theorem h168 : ¬Fits 87 0x7dffffffffffffffffff20 0xc386000000000000000000 0xaa00000000000000000000 0x9000000000000000000048 := by
  exact walk_sound 80 _ _ _ _ 0x15111a9c68f2e246272e30aab1824dab1e145294e70727303c99f2434e0d5230b1d505c289169898e286070a265479a4a4048b2e9ce8f3a5c80a36ac81856385890a4488b165cb85188ce1d543849d204959b166558c14647aa14811915640688 0 (by decide +kernel) 87
private theorem h169 : ¬Fits 87 0x7dffffffffffffffffff20 0xc300000000000000000000 0xab54000000000000000000 0x9000000000000000000048 := by
  exact walk_sound 80 _ _ _ _ 0xa0c8d5250a8b5434c16503478c1850c8938a460d36a46144a64d05162901320489091870d184a4068a2288c293a5908f22645972a4060e366c7972a3c5943640a2122286212e5469c302861a5668d271a2c488 0 (by decide +kernel) 87
private theorem h170 : ¬Fits 87 0x7dffffffffffffffffff20 0xc300000000000000000000 0xaa00000000000000000000 0x9120000000000000000048 := by
  exact walk_sound 80 _ _ _ _ 0x1295382cb1c1c49497186c6961ca4c8c3460b8e16253991a9869050647091e549184a3c70b5268616383082a282c5281c508282230e281a2c4884c78992145ca8f189c8123430c2b20344a92e2d4191c313932258c8e165cf8c2ca078b128c911269ca10324871a56392ab1e28405 0 (by decide +kernel) 87
private theorem h171 : ¬Fits 87 0x7dffffffffffffffffffa0 0xc300000000000000000000 0xaa00000000000000000000 0x9000000000000000000048 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h168
  · intro e0 bit; exact h169
  · intro e0 e1 bit; exact h170
private theorem h172 : ¬Fits 87 0x7fffffffffffffffffffa0 0xc300000000000000000000 0xaa00000000000000000000 0x9000000000000000000000 := by
  apply split (p:=81) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h171
private theorem h173 : ¬Fits 87 0x7fffffffffffffffffffa0 0xc000000000000000000000 0xaaa8000000000000000000 0x9000000000000000000000 := by
  exact walk_sound 82 _ _ _ _ 0xbaa383888a245478c54587164a3c60b1a50c0e389880c384871a486502950586a32834e1b162028f1424daa3840a991478f0f1638e1e34354a62658c263434a94262501b2654a901258693504040a185cc0b369c78c3a84b9a526c5182a2458d3e608152c286983624dab1c28608424c61a303c6a72a349a220385222648ca91a2cc882c2d58a1824287 0 (by decide +kernel) 87
private theorem h174 : ¬Fits 87 0x7fffffffffffffffffffa0 0xc000000000000000000000 0xaa00000000000000000000 0x9240000000000000000000 := by
  exact walk_sound 82 _ _ _ _ 0x1f3e40a9b3494f90345490c4c4c598344c6272049418166471d24283891a4d31416a4a101a90b10248488e128ca902e9488c2e606173e3868a0ea52141a6859430388272a3ce2b1c304a738354161a28a97202c89c1848c8f148cb27184d5a9142c48710a499e5080a931688991384888c12a8d0f3a553901a290162044e0d143cc94404470b2aa89963e9cd22549cc0f325078b2224405 0 (by decide +kernel) 87
private theorem h175 : ¬Fits 87 0x7fffffffffffffffffffe0 0xc000000000000000000000 0xaa00000000000000000000 0x9000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h172
  · intro e0 bit; exact h173
  · intro e0 e1 bit; exact h174
private theorem h176 : ¬Fits 87 0x7effffffffffffffffff40 0xc78c000000000000000000 0xa0000000000000000000a0 0x9900000000000000000000 := by
  exact walk_sound 80 _ _ _ _ 0xda828a8d081438d11424060d2e607174c30e9b502868b5288a2b509ca8d14ac98f2aa490a18707923030ca9163449c1e48c8a2ea478b485c91556486185628dab1ea460d1078b111c648173a30b9f20344a25264797563c516228c790329872552284882a74a1e20a488c5058586 0 (by decide +kernel) 87
private theorem h177 : ¬Fits 87 0x7effffffffffffffffff40 0xc180000000000000000000 0xa0000000000000000000a0 0x9dc8000000000000000000 := by
  exact walk_sound 80 _ _ _ _ 0x109f38793151c64c8a12ac814385090d1e8950c367c90e266479a503848b0c694182074c89328080b1a58b932c9c78b38ac6951c58511384150a1824308 0 (by decide +kernel) 87
private theorem h178 : ¬Fits 87 0x7effffffffffffffffff60 0xc180000000000000000000 0xa0000000000000000000a0 0x9900000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h176
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h177
private theorem h179 : ¬Fits 87 0x7fffffffffffffffffff60 0xc180000000000000000000 0xa000000000000000000000 0x9900000000000000000000 := by
  apply split (p:=80) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h178
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h180 : ¬Fits 87 0x7fffffffffffffffffff60 0xc000000000000000000000 0xa140000000000000000000 0x9900000000000000000000 := by
  exact walk_sound 82 _ _ _ _ 0x6512b54409262e3c81228288a22644b8f3630c94202849f2c4069c1c78d8f3e4470a2e40e121e5d40b349ca8c142442a38aca95203ca252a5d29c563c70d225089e2440e1a40a0f10289d48a325c48b3470298444050c1c694142c9ca1b505c5a92e30726546c718289888e1624da83435396186538e1625093209cd0c36a460b1414406 0 (by decide +kernel) 87
private theorem h181 : ¬Fits 87 0x7fffffffffffffffffff60 0xc000000000000000000000 0xa000000000000000000000 0x9932000000000000000000 := by
  exact walk_sound 82 _ _ _ _ 0x202ea8798187c8282c84bab2e58a9630a8b9d3a8cd992a4d29c4a4ca962a2cd1d3c4c9145640f292c6868c4254b152c3860b34a930d3254a17248498c2a554961c694aa1a18589447939c266088950449934e4448b4a4c8134e485992440a20227528c162440a 0 (by decide +kernel) 87
private theorem h182 : ¬Fits 87 0x7fffffffffffffffffffe0 0xc000000000000000000000 0xa000000000000000000000 0x9900000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h179
  · intro e0 bit; exact h180
  · intro e0 e1 bit; exact h181
private theorem h183 : ¬Fits 87 0x7ffffffffffffffffffff0 0xc000000000000000000000 0xa000000000000000000000 0x9000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h167
  · intro e0 bit; exact h175
  · intro e0 e1 bit; exact h182
private theorem h184 : ¬Fits 87 0x7ffffffffffffffffffff8 0xc000000000000000000000 0xa000000000000000000000 0x8000000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h125
  · intro e0 bit; exact h152
  · intro e0 e1 bit; exact h183
private theorem h185 : ¬Fits 87 0x7ffffffffffffffffffffc 0xc000000000000000000000 0x8000000000000000000000 0x8000000000000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h80
  · intro e0 bit; exact h184
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h186 : ¬Fits 87 0x7ffffffffffffffffffffe 0x8000000000000000000000 0x8000000000000000000000 0x8000000000000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h185
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬TargetSums.Avoidable 87 3 := initial h186
end KG87At87

namespace KB87
theorem forced_87 : ¬TargetSums.Avoidable 87 3 := KG87At87.result
end KB87


theorem TargetSums.composite_87 : TargetSums.composite_87.Statement := KB87.forced_87
