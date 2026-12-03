import TargetSums.Statements

namespace KS86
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
end KS86

namespace KS86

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

end KS86

namespace KS86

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
end KS86

namespace KG86At86
open KS86
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 86 0x3fffffffffffffffffefb0 0x7fffffc000000000000000 0x4000000000000000000000 0x4000000000000000000000 := by
  exact walk_sound 81 _ _ _ _ 0x84a1e2454f29368121b384c7a32048ea8246c88852689aa2c3c709403c38826688a010494850e807902285227164481b461481228a949c245891652a0b8d445828f1c88faa0e4081910102901c88d1e147440454a070d2c6448e1238d8f32242aa2a2079f124038f42254a21034f89201c71910254aa509d318 0 (by decide +kernel) 86
private theorem h1 : ¬Fits 86 0x3ffbffffffffffffffe7b0 0x7fffff8000000000000000 0x4004000000000000000000 0x4000000000000000001000 := by
  exact walk_sound 79 _ _ _ _ 0xc9b4aa88972a40815464c49c3ca081a4c50408443d5120e414201c78d17546899246854962e64ea036391922274b0e444501a282499c3aa068840a52212e24b945478721088ca8a 0 (by decide +kernel) 86
private theorem h2 : ¬Fits 86 0x3ffbffffffffffffffe7b0 0x7ffc000000000000000000 0x400c008000000000000000 0x4000000000000000001000 := by
  exact walk_sound 79 _ _ _ _ 0x2490a961c4ca911e34ea22a788902444e2652a0718388950d2a7ce211e78a932ca4517 0 (by decide +kernel) 86
private theorem h3 : ¬Fits 86 0x3ffbffffffffffffffe7b0 0x7ffc000000000000000000 0x4004000000000000000000 0x4008000000000000001002 := by
  exact walk_sound 79 _ _ _ _ 0x26364ce930e4888e2e3cb921c3470f508879f3884d95126d0182a80aa0429d50f1c602924288b965444a9a1c153152ca47853c889840e9d2122a488a62824e28224c9871a9481b4c4840a 0 (by decide +kernel) 86
private theorem h4 : ¬Fits 86 0x3ffbffffffffffffffefb0 0x7ffc000000000000000000 0x4004000000000000000000 0x4000000000000000001000 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h1
  · intro e0 bit; exact h2
  · intro e0 e1 bit; exact h3
private theorem h5 : ¬Fits 86 0x3fffffffffffffffffefb0 0x7ffc000000000000000000 0x4004000000000000000000 0x4000000000000000000000 := by
  apply split (p:=74) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h4
private theorem h6 : ¬Fits 86 0x3fffffffffffffffffffb0 0x7ffc000000000000000000 0x4000000000000000000000 0x4000000000000000000000 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h5
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h7 : ¬Fits 86 0x3efffffffffffffffffd80 0x7fffffc000000000000000 0x4100000000000000000000 0x4000000000000000000040 := by
  exact walk_sound 78 _ _ _ _ 0x11282e4c7131a6498d0e288205498f0b1674ea92e28421223070820390144c34721382d1a73090a1c3c685143c915084c75012 0 (by decide +kernel) 86
private theorem h8 : ¬Fits 86 0x3efffffffffffffffffd80 0x7fff800000000000000000 0x4120800000000000000000 0x4000000000000000000040 := by
  exact walk_sound 78 _ _ _ _ 0x8081c885880e3530e3028429168cc9a4678c152c40695227cb083a94a17226c68746a870f 0 (by decide +kernel) 86
private theorem h9 : ¬Fits 86 0x3efffffffffffffffffd80 0x7fff800000000000000000 0x4100000000000000000000 0x4020000000000000000040 := by
  exact walk_sound 78 _ _ _ _ 0x1e3084c10364858f4874598146140f4c2861c383ca29142c69f1c589a71c34caa222c396383d321405898b1a64c17201c51a2a31121543c7163c2cd961c2899654403a42838d931c1c8262628f9a3074f1c2e68f18326c688 0 (by decide +kernel) 86
private theorem h10 : ¬Fits 86 0x3effffffffffffffffff80 0x7fff800000000000000000 0x4100000000000000000000 0x4000000000000000000040 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h7
  · intro e0 bit; exact h8
  · intro e0 e1 bit; exact h9
private theorem h11 : ¬Fits 86 0x3effffffffffffffffff80 0x7ff8000000000000000000 0x4510000000000000000000 0x4000000000000000000040 := by
  exact walk_sound 79 _ _ _ _ 0x252a38c992220b16186d20d1088a09446090f3260d14123839d38249261220d9212a0407287952946a4a0e4850718405080b4a5c71a543849d326920c1c20a122e5869a2a410a254443a83254ca62a3cf0e5448d184c5858a 0 (by decide +kernel) 86
private theorem h12 : ¬Fits 86 0x3affffffffffffffffff00 0x7ffff00000000000000000 0x4100000000000000000010 0x4400000000000000000044 := by
  exact walk_sound 77 _ _ _ _ 0x98b122c38a08287122a202951424515101448e0a288890e104151634a8c0c 0 (by decide +kernel) 86
private theorem h13 : ¬Fits 86 0x3affffffffffffffffff00 0x7ff8000000000000000000 0x4182000000000000000010 0x4400000000000000000044 := by
  exact walk_sound 77 _ _ _ _ 0x29303089e1c2d3961e6888f1629199224cb8c145c717185530c142c4292e30b161a28a15186928f1420c281a513a85694d103858e082a8890c167c7942a5079030a859a5050689 0 (by decide +kernel) 86
private theorem h14 : ¬Fits 86 0x3affffffffffffffffff00 0x7ff8000000000000000000 0x4100000000000000000010 0x4488000000000000000044 := by
  exact walk_sound 77 _ _ _ _ 0x554a74a585132c284123228825243491a1a2110d226c40f2834a8818287143c34aa8203049a1a587122024c9e543c40d2c604142a204982a20e2220246183a3c989545050b 0 (by decide +kernel) 86
private theorem h15 : ¬Fits 86 0x3affffffffffffffffff80 0x7ff8000000000000000000 0x4100000000000000000010 0x4400000000000000000044 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h12
  · intro e0 bit; exact h13
  · intro e0 e1 bit; exact h14
private theorem h16 : ¬Fits 86 0x3effffffffffffffffff80 0x7ff8000000000000000000 0x4100000000000000000000 0x4400000000000000000044 := by
  apply split (p:=82) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h15
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h17 : ¬Fits 86 0x3effffffffffffffffff90 0x7ff8000000000000000000 0x4100000000000000000000 0x4000000000000000000040 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h10
  · intro e0 bit; exact h11
  · intro e0 e1 bit; exact h16
private theorem h18 : ¬Fits 86 0x3cfffffffffffffffff790 0x7f0fe00000000000000000 0x4308000000000000000000 0x4000000000000000000060 := by
  exact walk_sound 78 _ _ _ _ 0x546079a3640c183428d271c204a32840c25202949d54304173828d921c24a992c8cd0d0ea0b102864607464c89a3268488344900e145ccaa141cd0e2264f2414207a43230ba61c34d93124110d181d3952848b8c0e6532a1c24b9a2c1cc9d1c8549210514272854da02a3cc2a245d00e126491d4650504 0 (by decide +kernel) 86
private theorem h19 : ¬Fits 86 0x3cfffffffffffffffff790 0x7f00000000000000000000 0x4308610000000000000000 0x4000000000000000000060 := by
  exact walk_sound 78 _ _ _ _ 0x15144c71c18690a64a3868d24448a14c6ca9f3ca49154a988975244b10 0 (by decide +kernel) 86
private theorem h20 : ¬Fits 86 0x3cfffffffffffffffff790 0x7f00000000000000000000 0x4308000000000000000000 0x4008000000000000000060 := by
  exact walk_sound 78 _ _ _ _ 0x2754a52971c28f142460a8d18252171a4898c1260b91329c88c14210981e5cd8d144cc9850487883251311206088d2e893a91028487 0 (by decide +kernel) 86
private theorem h21 : ¬Fits 86 0x3cffffffffffffffffff90 0x7f00000000000000000000 0x4308000000000000000000 0x4000000000000000000060 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h18
  · intro e0 bit; exact h19
  · intro e0 e1 bit; exact h20
private theorem h22 : ¬Fits 86 0x3effffffffffffffffff90 0x7f00000000000000000000 0x4308000000000000000000 0x4000000000000000000040 := by
  apply split (p:=81) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h21
private theorem h23 : ¬Fits 86 0x3cfffffffffffffffffb80 0x7ffffc0000000000000000 0x4100000000000000000020 0x4200000000000000000042 := by
  exact walk_sound 77 _ _ _ _ 0x1211266c623366cf9310352171e94c142860d1a283c49b2e68e0e 0 (by decide +kernel) 86
private theorem h24 : ¬Fits 86 0x3cfffffffffffffffffb80 0x7ff0000000000000000000 0x4110400000000000000020 0x4200000000000000000042 := by
  exact walk_sound 77 _ _ _ _ 0x94c0d2a6478e4a7068e4a48788365cb134c407982e309a41c2ccaa183842a2a38b24202c4073044592444c71e224d214205ca0c2e9070b1e88b8d2e98b0c2c692a45240589 0 (by decide +kernel) 86
private theorem h25 : ¬Fits 86 0x3cfffffffffffffffffb80 0x7ff0000000000000000000 0x4100000000000000000020 0x4210800000000000000042 := by
  exact walk_sound 77 _ _ _ _ 0x2240f283660ba33030e1f1620b9d166480b101cc16165890d103929518a0a101c4cb0c2a9070d10acb903a4060e2e686964a386080e5131b165cc0d263839a2ca45944234ba4421c789 0 (by decide +kernel) 86
private theorem h26 : ¬Fits 86 0x3cffffffffffffffffff80 0x7ff0000000000000000000 0x4100000000000000000020 0x4200000000000000000042 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h23
  · intro e0 bit; exact h24
  · intro e0 e1 bit; exact h25
private theorem h27 : ¬Fits 86 0x3cffffffffffffffffff80 0x7f00000000000000000000 0x4510000000000000000022 0x4200000000000000000042 := by
  exact walk_sound 78 _ _ _ _ 0x263c6caa63640914262c3a72844c8d226c6144c305871044a12247060832ac99b4e3040e123ce8b4030c9a229c9081a5c89326351265650b8b1e78794386040b546ca1f1e2c48e4e64825264492422384163e24eaa1a20d232030396505071d2a6c80c1e54b0e464881a2e413a5544458a 0 (by decide +kernel) 86
private theorem h28 : ¬Fits 86 0x3cffffffffffffffffff80 0x7f00000000000000000000 0x4100000000000000000020 0x4620000000000000000046 := by
  exact walk_sound 78 _ _ _ _ 0x131e366152952607a94e58397341c50b46a4a991c48b171065528101c6a93640c9a3228418306859748484071898d0d345c68b4c5cc0a24585a714384263638c8c343538f14553123698e184e6888c101d49e1e50a8b1aa861052703924e4c6884a90b0e345c60b4a587194e386084e58414503859724351aa1630397284cb1a1e7138c1a90b9b4040509 0 (by decide +kernel) 86
private theorem h29 : ¬Fits 86 0x3cffffffffffffffffff90 0x7f00000000000000000000 0x4100000000000000000020 0x4200000000000000000042 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h26
  · intro e0 bit; exact h27
  · intro e0 e1 bit; exact h28
private theorem h30 : ¬Fits 86 0x3effffffffffffffffff90 0x7f00000000000000000000 0x4100000000000000000000 0x4200000000000000000042 := by
  apply split (p:=81) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h29
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h31 : ¬Fits 86 0x3effffffffffffffffffb0 0x7f00000000000000000000 0x4100000000000000000000 0x4000000000000000000040 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h17
  · intro e0 bit; exact h22
  · intro e0 e1 bit; exact h30
private theorem h32 : ¬Fits 86 0x3fffffffffffffffffffb0 0x7f00000000000000000000 0x4100000000000000000000 0x4000000000000000000000 := by
  apply split (p:=80) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h31
private theorem h33 : ¬Fits 86 0x3ffffffffffffffffffff0 0x7f00000000000000000000 0x4000000000000000000000 0x4000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h6
  · intro e0 bit; exact h32
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h34 : ¬Fits 86 0x37ffffffffffffffffff60 0x7fff000000000000000000 0x4800000000000000000000 0x4000000000000000000008 := by
  exact walk_sound 80 _ _ _ _ 0x653aa3434c151e48f951a28a20304cc2326402a13654ba81c30b994ea48864a54795265468a34a869d50451934a6c28c3270d8f2e5502b188ca09109449a2a5078a3c2949d364cf213844b1350304a42a98a1e541851b30414a41e80e98343470d3a8d3101c646272a51513143889e385d39e48348a632508a1484072148a4a8a0a9cb0b 0 (by decide +kernel) 86
private theorem h35 : ¬Fits 86 0x377fffffffffffffffff20 0x7ffe000000000000000000 0x4890000000000000000000 0x4000000000000000000088 := by
  exact walk_sound 78 _ _ _ _ 0x910485c8955254597285c8082e79091283521a1a58a900a613922888905166148e2c5ce990a249932464d161e3c9a02c84f1c426460a 0 (by decide +kernel) 86
private theorem h36 : ¬Fits 86 0x377fffffffffffffffff20 0x7f80000000000000000000 0x49b2400000000000000000 0x4000000000000000000088 := by
  exact walk_sound 78 _ _ _ _ 0x20acd0f2c28a901688a912e9868b2a3c60e522c508544479b1c6d48e1a64c0c5038c171444405506c5923420d144e404052ea940b24988a816145164e4cf9930846932088792182131314a4c8d4068a231434809 0 (by decide +kernel) 86
private theorem h37 : ¬Fits 86 0x367fffffffffffffffff00 0x7ffc000000000000000000 0x4890000000000000000048 0x410000000000000000008a := by
  exact walk_sound 76 _ _ _ _ 0x28305848c3c54994104d2a656a8c181030c962a20f1f28385963034c141624d1a1268f8f16207931c591901a6cb994e6060a 0 (by decide +kernel) 86
private theorem h38 : ¬Fits 86 0x367fffffffffffffffff00 0x7f80000000000000000000 0x4ad480000000000000004a 0x410000000000000000008a := by
  exact walk_sound 76 _ _ _ _ 0x1393185cd0f1a64a0a309460d2e8078b1c5cd8e308c78d28ac8aa2e5c5905458897167488e122951b1e60c981a29498362cb261e30488 0 (by decide +kernel) 86
private theorem h39 : ¬Fits 86 0x367fffffffffffffffff00 0x7f80000000000000000000 0x4890000000000000000048 0x430800000000000000008e := by
  exact walk_sound 76 _ _ _ _ 0x26282cc924c509981e94c0f32445262444b941628ba72030a942061290182549520552921a649272634e2b1aa45891424a9d1e5920f122ca181a5d30f1258ca6302c508 0 (by decide +kernel) 86
private theorem h40 : ¬Fits 86 0x367fffffffffffffffff20 0x7f80000000000000000000 0x4890000000000000000048 0x410000000000000000008a := by
  apply split (p:=5) (by decide)
  · intro bit; exact h37
  · intro e0 bit; exact h38
  · intro e0 e1 bit; exact h39
private theorem h41 : ¬Fits 86 0x377fffffffffffffffff20 0x7f80000000000000000000 0x4890000000000000000000 0x410000000000000000008a := by
  apply split (p:=80) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h40
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h42 : ¬Fits 86 0x377fffffffffffffffff60 0x7f80000000000000000000 0x4890000000000000000000 0x4000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h35
  · intro e0 bit; exact h36
  · intro e0 e1 bit; exact h41
private theorem h43 : ¬Fits 86 0x37ffffffffffffffffff60 0x7f80000000000000000000 0x4890000000000000000000 0x4000000000000000000008 := by
  apply split (p:=79) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h42
private theorem h44 : ¬Fits 86 0x377fffffffffffffffff20 0x7ffe000000000000000000 0x4800000000000000000090 0x4080000000000000000008 := by
  exact walk_sound 78 _ _ _ _ 0x1514a0992382c6933228a2224346212a348a31c40f9024445292c304a0508551834245993464519524048d1654e8e2e4d3911430c0c2a6c59e16a870936714991a20aa72260494524061a2e30ca2243c41f3044c292a28ba91a5cda920388272664c924e58585 0 (by decide +kernel) 86
private theorem h45 : ¬Fits 86 0x367fffffffffffffffff00 0x7ffc000000000000000000 0x4920000000000000000092 0x4080000000000000000048 := by
  exact walk_sound 76 _ _ _ _ 0x4e5092b2028ea34480910227840b502cb9b342941d227090b10305953a38b1742a850d342caa83a2941d264870b1068b1a4a60609 0 (by decide +kernel) 86
private theorem h46 : ¬Fits 86 0x367fffffffffffffffff00 0x7f80000000000000000000 0x4b69000000000000000096 0x4080000000000000000048 := by
  exact walk_sound 76 _ _ _ _ 0x44a94973430d8b4a5c71c30345981480d1038ac60d32a068a4228da118385893c50799187928e1a508924aa15191850c8a1a9cd8e34a861012a0d8e2e60b8a1ea0c19145cca91638488 0 (by decide +kernel) 86
private theorem h47 : ¬Fits 86 0x367fffffffffffffffff00 0x7f80000000000000000000 0x4920000000000000000092 0x428400000000000000004a := by
  exact walk_sound 76 _ _ _ _ 0x11a65458d8b485859a143d2941e4ca8f1aa8894269878c142129622606973234a261e284112c54f0e1a40ba618285aa2e3cc96165128f1028d1514595125440609 0 (by decide +kernel) 86
private theorem h48 : ¬Fits 86 0x367fffffffffffffffff20 0x7f80000000000000000000 0x4920000000000000000092 0x4080000000000000000048 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h45
  · intro e0 bit; exact h46
  · intro e0 e1 bit; exact h47
private theorem h49 : ¬Fits 86 0x377fffffffffffffffff20 0x7f80000000000000000000 0x4920000000000000000092 0x4080000000000000000008 := by
  apply split (p:=80) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h48
private theorem h50 : ¬Fits 86 0x377fffffffffffffffff20 0x7f80000000000000000000 0x4800000000000000000090 0x4182000000000000000008 := by
  exact walk_sound 78 _ _ _ _ 0x1ea948f28450912e4131a165cdaa22393122260a111c352961a48a8e1894c14226c9901694a11389078e32a07154a3460b1078aa13678b903c6ca1c208ca0b4e4468a 0 (by decide +kernel) 86
private theorem h51 : ¬Fits 86 0x377fffffffffffffffff60 0x7f80000000000000000000 0x4800000000000000000090 0x4080000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h44
  · intro e0 bit; exact h49
  · intro e0 e1 bit; exact h50
private theorem h52 : ¬Fits 86 0x37ffffffffffffffffff60 0x7f80000000000000000000 0x4800000000000000000000 0x4080000000000000000008 := by
  apply split (p:=79) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h51
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h53 : ¬Fits 86 0x37ffffffffffffffffffe0 0x7f80000000000000000000 0x4800000000000000000000 0x4000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h34
  · intro e0 bit; exact h43
  · intro e0 e1 bit; exact h52
private theorem h54 : ¬Fits 86 0x377fffffffffffffffff40 0x7bf7800000000000000000 0x4c80000000000000000000 0x4000000000000000000088 := by
  exact walk_sound 78 _ _ _ _ 0x26363d41b1858c172029313205d30d186530e4ca060b1078e0f346858c324c98b10690901434b9a146481b222c4222644a232034d9832787893a393991e94994207498d145cb91205c89e369c50d126c8903438ba0504441d5244b214c684091e4ca16424c80f2498a9b4860606 0 (by decide +kernel) 86
private theorem h55 : ¬Fits 86 0x377fffffffffffffffff40 0x78f0000000000000000000 0x4ee4000000000000000000 0x4000000000000000000088 := by
  exact walk_sound 78 _ _ _ _ 0x1c349468e305cca3549ca121e88b90207ca921070893362c88f2820e0d36507a04a44ea32820609 0 (by decide +kernel) 86
private theorem h56 : ¬Fits 86 0x377fffffffffffffffff40 0x78f0000000000000000000 0x4c80000000000000000000 0x420000000000000000008c := by
  exact walk_sound 78 _ _ _ _ 0x4e94a89323d4161a68c0c12688902a3c5a42e30c15183539918412131c24c1324645972a7470d1821312204cc8c16acc123e407092e6869b50305880c90b902e7868834493111a2cb1810713111834baa325549324649881638f181a44d0e3264819544440c1290c8e2a38a89185cb0c2ea048b0c98a8e2a54586385d50f1620c2a185550e544c68a 0 (by decide +kernel) 86
private theorem h57 : ¬Fits 86 0x377fffffffffffffffff60 0x78f0000000000000000000 0x4c80000000000000000000 0x4000000000000000000088 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h54
  · intro e0 bit; exact h55
  · intro e0 e1 bit; exact h56
private theorem h58 : ¬Fits 86 0x37ffffffffffffffffff60 0x78f0000000000000000000 0x4c80000000000000000000 0x4000000000000000000008 := by
  apply split (p:=79) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h57
private theorem h59 : ¬Fits 86 0x37ffffffffffffffffff60 0x7800000000000000000000 0x4c99000000000000000000 0x4000000000000000000008 := by
  exact walk_sound 80 _ _ _ _ 0xa22283931b242139424554121024b191e5139310611924c98b1e10245232084a0f2844d144e4c90f2860e192c606244c4d3aa564c80d52a941d0a51510309c6121e98ea432acb153c451911aa44883c551981a893181488814149520a1014d9a202120a2e4d2221a3070b 0 (by decide +kernel) 86
private theorem h60 : ¬Fits 86 0x377fffffffffffffffff40 0x78000000000000000000f0 0x4ee4000000000000000000 0x4080000000000000000008 := by
  exact walk_sound 78 _ _ _ _ 0x292e2cb1e1aa0b8f505c80a188cd123228a8c162101a285490f1460c0a30a468c1654b8a305c429262908b445479348288185039094423450818250961c64d091a68a0c32a480f10714a73248b29345840d384cf0f1a38586 0 (by decide +kernel) 86
private theorem h61 : ¬Fits 86 0x377fffffffffffffffff40 0x78000000000000000000f0 0x4c80000000000000000000 0x4284000000000000000008 := by
  exact walk_sound 78 _ _ _ _ 0x50613295454c144c5c512505048f52508982a2069928749101294b8e2a548093658b0f2854713503c509102d48d28212201e5c518205c7a0165ce0b2e34a0b107548d2ea4589145c98b5434606 0 (by decide +kernel) 86
private theorem h62 : ¬Fits 86 0x377fffffffffffffffff60 0x78000000000000000000f0 0x4c80000000000000000000 0x4080000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h60
  · intro e0 e1 bit; exact h61
private theorem h63 : ¬Fits 86 0x37ffffffffffffffffff60 0x7800000000000000000000 0x4c80000000000000000000 0x4080000000000000000008 := by
  apply split (p:=79) (by decide)
  · intro bit; exact h62
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h64 : ¬Fits 86 0x37ffffffffffffffffffe0 0x7800000000000000000000 0x4c80000000000000000000 0x4000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h58
  · intro e0 bit; exact h59
  · intro e0 e1 bit; exact h63
private theorem h65 : ¬Fits 86 0x37fffffffffffffffffec0 0x7bfbc00000000000000000 0x4800000000000000000000 0x4400000000000000000008 := by
  exact walk_sound 79 _ _ _ _ 0xf212c408922658c920e30c9b5448c271c1c59c2240a9b1c2cd15165510f1231195226128f185cb0c4e8950d1218ba72c5d49418a8a8a 0 (by decide +kernel) 86
private theorem h66 : ¬Fits 86 0x37fffffffffffffffffec0 0x7bc0000000000000000000 0x4848000000000000000000 0x4400000000000000000008 := by
  exact walk_sound 79 _ _ _ _ 0x244e50d8d169c9922a5090c1294691506071c2c9c68c16292942054b8d2e9880918647a62438ea6189c589141921b1a48a8b0c60b0b1854a8e2a9078b206940d281849b3618c281e2caa026513161660c061234aa73438b9730304982c348a0243830a506c789284c6184c3448b2a6c69952304962a90c8b145119e1e5cb8c124cd0c307c88d14707913224b931e28f9a2c28ca42a2c307 0 (by decide +kernel) 86
private theorem h67 : ¬Fits 86 0x37fffffffffffffffffec0 0x7bc0000000000000000000 0x4800000000000000000000 0x4444000000000000000008 := by
  exact walk_sound 79 _ _ _ _ 0x6502714a0c0f3060690545c6a42838e1916292181c7059b22989091419015206d50e145cc21264048c4c6c719229098f323852526409261e38d0c523c589509d5171c64a8b288870a189cc0e28a478b34ac8a81628c1d164d1901a254932a407143038ba81c2c5165438aa520a850c121911d1e714901c6c6912e2cba454385064e60514424469424585a12e30487 0 (by decide +kernel) 86
private theorem h68 : ¬Fits 86 0x37ffffffffffffffffffc0 0x7bc0000000000000000000 0x4800000000000000000000 0x4400000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h65
  · intro e0 bit; exact h66
  · intro e0 e1 bit; exact h67
private theorem h69 : ¬Fits 86 0x37fffffffffffffffffec0 0x7878000000000000000000 0x4a40000000000000000000 0x4400000000000000000008 := by
  exact walk_sound 79 _ _ _ _ 0x2326544a63034e931c6478a3458d8f32a868a16a4a12367068c305138f1a2cc1518a8d1924245a74cac78a0e98f951a254191c28f98246ca8a181d2161e4d0911c58c0c389070a0e2d29322646142c30b9118243a930604974c3c60a2c4131a2270b9132487a9141c6173c28e291c24c961a9d32a5244586 0 (by decide +kernel) 86
private theorem h70 : ¬Fits 86 0x37fffffffffffffffffec0 0x7800000000000000000000 0x4a4a400000000000000000 0x4400000000000000000008 := by
  exact walk_sound 79 _ _ _ _ 0x29383cb181438a172058825142c6232a6cbaa4ca4b112860c9056605963218b16241c5272a48c131c18797263d090181c48d 0 (by decide +kernel) 86
private theorem h71 : ¬Fits 86 0x37fffffffffffffffffec0 0x7800000000000000000000 0x4a40000000000000000000 0x4444000000000000000008 := by
  exact walk_sound 79 _ _ _ _ 0x9ce15203ca1150586182a404a4343499922305273634c182030b9b1c68c281a24506525c69c1c94c10384100e12283251858b1d203cb8e3a4048c34494891418587 0 (by decide +kernel) 86
private theorem h72 : ¬Fits 86 0x37ffffffffffffffffffc0 0x7800000000000000000000 0x4a40000000000000000000 0x4400000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h69
  · intro e0 bit; exact h70
  · intro e0 e1 bit; exact h71
private theorem h73 : ¬Fits 86 0x37ffffffffffffffffff80 0x79e0000000000000000000 0x4800000000000000000000 0x4620000000000000000008 := by
  exact walk_sound 79 _ _ _ _ 0x3c44b194a6062a2830a1b1c1c41e2844d0a1a9c69918a8b0f2e546081494d93305c50c2c5c6964e3c5080e50c10325d30e1e2cf97245d48e1a58e8e327c80d1094a122aa080d2e64593523c6082a48714503859c2e9058d2e65318182899b10511901658c0c2ea060a347d48d1064c1f3838389 0 (by decide +kernel) 86
private theorem h74 : ¬Fits 86 0x37ffffffffffffffffff80 0x7800000000000000000000 0x4920000000000000000000 0x4620000000000000000008 := by
  exact walk_sound 79 _ _ _ _ 0x149b226071354a4c8b345c58a12a4c8f2c5848d2e5c6194e3848a1098e8e326478a2c6c498524060b2e5c61a4e3c59c5250a0c2a24407 0 (by decide +kernel) 86
private theorem h75 : ¬Fits 86 0x37ffffffffffffffffff80 0x7800000000000000000000 0x4800000000000000000000 0x4738800000000000000008 := by
  exact walk_sound 79 _ _ _ _ 0xa4d9a3a68c174c747172e3c5aa363cc160e294981e653900e2462754a4a95182d1152260a8c1628a161e68a0f1468c0e34a468c0e25421263849232385a42834ba41c3c51e28489921c2ce931a64f0f1630388 0 (by decide +kernel) 86
private theorem h76 : ¬Fits 86 0x37ffffffffffffffffffc0 0x7800000000000000000000 0x4800000000000000000000 0x4620000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h73
  · intro e0 bit; exact h74
  · intro e0 e1 bit; exact h75
private theorem h77 : ¬Fits 86 0x37ffffffffffffffffffe0 0x7800000000000000000000 0x4800000000000000000000 0x4400000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h68
  · intro e0 bit; exact h72
  · intro e0 e1 bit; exact h76
private theorem h78 : ¬Fits 86 0x37fffffffffffffffffff0 0x7800000000000000000000 0x4800000000000000000000 0x4000000000000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h53
  · intro e0 bit; exact h64
  · intro e0 e1 bit; exact h77
private theorem h79 : ¬Fits 86 0x3ffffffffffffffffffff0 0x7800000000000000000000 0x4800000000000000000000 0x4000000000000000000000 := by
  apply split (p:=83) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h78
private theorem h80 : ¬Fits 86 0x3ffffffffffffffffffff8 0x7800000000000000000000 0x4000000000000000000000 0x4000000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h33
  · intro e0 bit; exact h79
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h81 : ¬Fits 86 0x3ffffffffffffffffffbc0 0x6ffffd8000000000000000 0x5000000000000000000000 0x4000000000000000000000 := by
  exact walk_sound 80 _ _ _ _ 0x810242064d8c4420e9722944922670c2a18410a34a9c9952ea4b07263532518449152c9d2a31684d1f3440e96208d09f38a5594 0 (by decide +kernel) 86
private theorem h82 : ¬Fits 86 0x3ffffffffffffffffffbc0 0x6ff6000000000000000000 0x5014000000000000000000 0x4000000000000000000000 := by
  exact walk_sound 80 _ _ _ _ 0x64589345900d1220a1a522442a3040d243038b9a12687201e24415309468b5220b1c322cc2224249942e34e252418a1024692131238d184a444a82e54f984c4c38c 0 (by decide +kernel) 86
private theorem h83 : ¬Fits 86 0x3ffffffffffffffffffbc0 0x6ff6000000000000000000 0x5000000000000000000000 0x4010000000000000000000 := by
  exact walk_sound 80 _ _ _ _ 0x9a6281cc124c3898d3440b1a303861154589182c889100c78a932a7090736a09892048e0720607963e3cb272860897361c68e3078c0c50383244e58588 0 (by decide +kernel) 86
private theorem h84 : ¬Fits 86 0x3fffffffffffffffffffc0 0x6ff6000000000000000000 0x5000000000000000000000 0x4000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h81
  · intro e0 bit; exact h82
  · intro e0 e1 bit; exact h83
private theorem h85 : ¬Fits 86 0x3d7fffffffffffffffff40 0x6edd800000000000000000 0x5280000000000000000000 0x40000000000000000000a0 := by
  exact walk_sound 78 _ _ _ _ 0xa53283234c9c165140d1430f152a3cb281c3048a2a5849e522c81b1648d892e792141430d994a68686269cd8f305c88c28706944c3478a2e68c89489488e2260a272c24a224e6c5863a84b174048a114a60a214a68688 0 (by decide +kernel) 86
private theorem h86 : ¬Fits 86 0x3d7fffffffffffffffff40 0x6ec0000000000000000000 0x52a5000000000000000000 0x40000000000000000000a0 := by
  exact walk_sound 78 _ _ _ _ 0x50686984a5c80a54606a8303cba520a858a1298c8e52648a11e345962a3cc2818384864a3899a1a70a8c389470a1664813309c99c4e4469b3430706302d40f2e7c8a7525c9952084a912e5868e125c8293235498205490c1674c181c54fa61c30488 0 (by decide +kernel) 86
private theorem h87 : ¬Fits 86 0x3d7fffffffffffffffffc0 0x6ec0000000000000000000 0x5280000000000000000000 0x40000000000000000000a0 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h85
  · intro e0 bit; exact h86
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h88 : ¬Fits 86 0x3f7fffffffffffffffffc0 0x6ec0000000000000000000 0x5280000000000000000000 0x4000000000000000000080 := by
  apply split (p:=81) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h87
private theorem h89 : ¬Fits 86 0x3fffffffffffffffffffc0 0x6ec0000000000000000000 0x5280000000000000000000 0x4000000000000000000000 := by
  apply split (p:=79) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h88
private theorem h90 : ¬Fits 86 0x3dfffffffffffffffffec0 0x6eeec00000000000000000 0x5000000000000000000028 0x4200000000000000000000 := by
  exact walk_sound 79 _ _ _ _ 0x84a102a4898a2e649073c64c8c328c80e123d3191854c0e2e90a861460d07227898c303c5174e5430d2e48d94264cc0e12a0b0b 0 (by decide +kernel) 86
private theorem h91 : ¬Fits 86 0x3dfffffffffffffffffec0 0x6ec0000000000000000000 0x5050000000000000000028 0x4200000000000000000000 := by
  exact walk_sound 79 _ _ _ _ 0x26386ca273a2cd9a1a39213206ca0e1828728303d4982c7088f1484597302c517444c6064a78794243c51c369c506349ca991650b8b2c947061850ba2163c9994a6060942548982a4c48e38614891c30c911e694101a44e921ea14181238d0f2668d8e1894d8d2e6070932a888c147c80e4e60789546cba0283c61526644984c247a03250e911e6d11c3030507 0 (by decide +kernel) 86
private theorem h92 : ¬Fits 86 0x3dfffffffffffffffffec0 0x6ec0000000000000000000 0x5000000000000000000028 0x4242000000000000000000 := by
  exact walk_sound 79 _ _ _ _ 0x307d3a61c48d8d28607914c9cc8c2a5480a4c4879334405184a4c607383c8923428e13524460b329ce0e3858c111260a932e50b233234586 0 (by decide +kernel) 86
private theorem h93 : ¬Fits 86 0x3dffffffffffffffffffc0 0x6ec0000000000000000000 0x5000000000000000000028 0x4200000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h90
  · intro e0 bit; exact h91
  · intro e0 e1 bit; exact h92
private theorem h94 : ¬Fits 86 0x3fffffffffffffffffffc0 0x6ec0000000000000000000 0x5000000000000000000000 0x4200000000000000000000 := by
  apply split (p:=81) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h93
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h95 : ¬Fits 86 0x3fffffffffffffffffffe0 0x6ec0000000000000000000 0x5000000000000000000000 0x4000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h84
  · intro e0 bit; exact h89
  · intro e0 e1 bit; exact h94
private theorem h96 : ¬Fits 86 0x3affffffffffffffffff20 0x6dfb600000000000000000 0x5500000000000000000000 0x4000000000000000000050 := by
  exact walk_sound 78 _ _ _ _ 0x3694c104c54698503050832686174c30709184cb8a2a889103468d9f32212131214c1c525c69a32a0691307061e4c388145458e2228a090b 0 (by decide +kernel) 86
private theorem h97 : ¬Fits 86 0x3affffffffffffffffff20 0x6db0000000000000000000 0x55aa000000000000000000 0x4000000000000000000050 := by
  exact walk_sound 78 _ _ _ _ 0x3499a1e5928f18a49921e9c88c1c587944e3c6051071592329478c3a9899332406943444aa81e2c5202c3ca16269cb291620ca720606281628689 0 (by decide +kernel) 86
private theorem h98 : ¬Fits 86 0x3affffffffffffffffff20 0x6db0000000000000000000 0x5500000000000000000000 0x4080000000000000000050 := by
  exact walk_sound 78 _ _ _ _ 0x273e64d94485469c1ea098f22ac90b148ca8c345858e325471a483858a384889426445191e6c90e162481b16512111e5930f542c4a814513141e6479c20345971c507952c98d8c14213961a48c0c1e84d154c3051a4c3448b50585162c24614282cb241430713383ca2626314941460b0b1a78ca74040405 0 (by decide +kernel) 86
private theorem h99 : ¬Fits 86 0x3affffffffffffffffffa0 0x6db0000000000000000000 0x5500000000000000000000 0x4000000000000000000050 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h96
  · intro e0 bit; exact h97
  · intro e0 e1 bit; exact h98
private theorem h100 : ¬Fits 86 0x3bffffffffffffffffffa0 0x6db0000000000000000000 0x5500000000000000000000 0x4000000000000000000010 := by
  apply split (p:=80) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h99
private theorem h101 : ¬Fits 86 0x3bfffffffffffffffffea0 0x6c6c000000000000000000 0x5554000000000000000000 0x4000000000000000000010 := by
  exact walk_sound 79 _ _ _ _ 0x1e1454a141a2c2923c691aa4c6c78b4860a0e3050509386059548385124c3429a4c392a80a283a7343cb0f2a345944058e22404cba1562848c 0 (by decide +kernel) 86
private theorem h102 : ¬Fits 86 0x3bfffffffffffffffffea0 0x6c00000000000000000000 0x5555540000000000000000 0x4000000000000000000010 := by
  exact walk_sound 79 _ _ _ _ 0x7899816545981a24e291e7948f1a3119b3860792447939a0ea929c12a0b9f4280a10 0 (by decide +kernel) 86
private theorem h103 : ¬Fits 86 0x3bfffffffffffffffffea0 0x6c00000000000000000000 0x5554000000000000000000 0x4040000000000000000010 := by
  exact walk_sound 79 _ _ _ _ 0xa4f931c2cb1c1630c0b246c51b542c709466081c2658589145cc251624ca9169848a181cc243438b141c24e17522c70c3e6c997525061d52710231a50c89365cc091640385 0 (by decide +kernel) 86
private theorem h104 : ¬Fits 86 0x3bffffffffffffffffffa0 0x6c00000000000000000000 0x5554000000000000000000 0x4000000000000000000010 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h101
  · intro e0 bit; exact h102
  · intro e0 e1 bit; exact h103
private theorem h105 : ¬Fits 86 0x3affffffffffffffffff80 0x6c0000000000000000006c 0x57a8000000000000000000 0x4100000000000000000010 := by
  exact walk_sound 78 _ _ _ _ 0x14981858a991848d0d504c80a2aa0c0e2e2ca8e142089c1c5cc0b145cc8a54a468c4a4c691149ca10328c88a2c506291a20589406c79a282c6953828b1f223841b368848f2644fa5469d5a432454961e206aa3440c141a24ca93424b25242050c1a4cd8c2e6088924a86104444427346848f3a4479c106140e1829316185c90a1aa8e103048f0f1820c1314610911064a0c4c611aa1a24587 0 (by decide +kernel) 86
private theorem h106 : ¬Fits 86 0x3affffffffffffffffff80 0x6c0000000000000000006c 0x5500000000000000000000 0x4308000000000000000010 := by
  exact walk_sound 78 _ _ _ _ 0xa4d9c30a8b8f305840b546c7172e4840c566479536384172840d2a1e205292e34a9a202cc0b266079950405081298b0d2e6478c4e588191c4860a383c8171860599283449a48a86995454e8b14214253228b8d28706a01e4ce8d10645143834c0f4c4860816aca0d309478e346069a465c527222c487 0 (by decide +kernel) 86
private theorem h107 : ¬Fits 86 0x3affffffffffffffffffa0 0x6c0000000000000000006c 0x5500000000000000000000 0x4100000000000000000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h105
  · intro e0 e1 bit; exact h106
private theorem h108 : ¬Fits 86 0x3bffffffffffffffffffa0 0x6c00000000000000000000 0x5500000000000000000000 0x4100000000000000000010 := by
  apply split (p:=80) (by decide)
  · intro bit; exact h107
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h109 : ¬Fits 86 0x3bffffffffffffffffffe0 0x6c00000000000000000000 0x5500000000000000000000 0x4000000000000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h100
  · intro e0 bit; exact h104
  · intro e0 e1 bit; exact h108
private theorem h110 : ¬Fits 86 0x3fffffffffffffffffffe0 0x6c00000000000000000000 0x5500000000000000000000 0x4000000000000000000000 := by
  apply split (p:=82) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h109
private theorem h111 : ¬Fits 86 0x3bffffffffffffffffff80 0x6ffd800000000000000000 0x5000000000000000000014 0x4400000000000000000000 := by
  exact walk_sound 79 _ _ _ _ 0x693181c6871828406162c50c1854386084c914162048410544871234410141c412183098b081860b16246061648a8910263910c4ca8a0a 0 (by decide +kernel) 86
private theorem h112 : ¬Fits 86 0x3bffffffffffffffffff80 0x6f60000000000000000000 0x5140000000000000000014 0x4400000000000000000000 := by
  exact walk_sound 79 _ _ _ _ 0x484c8131e50594305cc0c2e9468b1260c8b309540b1244ca63858f0e2458a0c4c7091a503880a529ce0d343521414390142455510184d30e4e34587425889728386182254b2a22343943028b24203111028491101458c2a3838488 0 (by decide +kernel) 86
private theorem h113 : ¬Fits 86 0x3bffffffffffffffffff80 0x6f60000000000000000000 0x5000000000000000000014 0x4510000000000000000000 := by
  exact walk_sound 79 _ _ _ _ 0x212913234d92504ca1018a471448647883840913284870b2a9cb0d2c5c80b2c6851844445880ea1212221c6162a3ca981a2d2951a90c8f326069942385872c8480b14a53161e6d2911aa4c8d385058c2a485a34e5c58f141d195226cd0b1a5cd0f208c90c145938e28849235228587105941a1868b281840f0e30391121860e203428409 0 (by decide +kernel) 86
private theorem h114 : ¬Fits 86 0x3bffffffffffffffffffc0 0x6f60000000000000000000 0x5000000000000000000014 0x4400000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h111
  · intro e0 bit; exact h112
  · intro e0 e1 bit; exact h113
private theorem h115 : ¬Fits 86 0x3bffffffffffffffffff40 0x6cd8000000000000000000 0x5280000000000000000014 0x4400000000000000000000 := by
  exact walk_sound 79 _ _ _ _ 0x5050b8b36453a82684b0e365868b129090f2ea480c506cda5202c48a4a4c8a9323551b289c78b124cb904668aa31c25425543c5083079128363850e2c68619263c50b425899b3024615443449b2e38a2a1a285884a6c728322ce0e364c58c30586144e4c50f309868b10a0f0e2e6068b28605954c4060a525040e40407952654717506d1255448486 0 (by decide +kernel) 86
private theorem h116 : ¬Fits 86 0x3bffffffffffffffffff40 0x6c00000000000000000000 0x52a5000000000000000014 0x4400000000000000000000 := by
  exact walk_sound 79 _ _ _ _ 0x262a38c961434e8f266c5a93230e92162830d3244ca91c28c101aa54a8182c492303881932283172818da71834b1526a0a982050f27505058c2a5c9182c4030d12610a82c5878b2e5c69f464458c4c5071534286942a44caa1c30488 0 (by decide +kernel) 86
private theorem h117 : ¬Fits 86 0x3bffffffffffffffffff40 0x6c00000000000000000000 0x5280000000000000000014 0x4488000000000000000000 := by
  exact walk_sound 79 _ _ _ _ 0x650264ead512225cb8d1844b8c384c48b20a8b10285460b2c5881c228480c102541916615191239591204d50e186939112205233484c1c1a2ca971c64aa81c245292e3cd1136406893a30a8e2aa4e191628406 0 (by decide +kernel) 86
private theorem h118 : ¬Fits 86 0x3bffffffffffffffffffc0 0x6c00000000000000000000 0x5280000000000000000014 0x4400000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h115
  · intro e0 bit; exact h116
  · intro e0 e1 bit; exact h117
private theorem h119 : ¬Fits 86 0x3bfffffffffffffffffdc0 0x6c36000000000000000000 0x5000000000000000000014 0x4620000000000000000000 := by
  exact walk_sound 79 _ _ _ _ 0xd27285c88d4c547985234588525489a2c9870c1470513383cc942068f0f142d2131e6871b246c78d165088c269080b305d2140c28e122c34a15166528c146511a3ea0b29563c407 0 (by decide +kernel) 86
private theorem h120 : ¬Fits 86 0x3bfffffffffffffffffdc0 0x6c00000000000000000000 0x5028000000000000000014 0x4620000000000000000000 := by
  exact walk_sound 79 _ _ _ _ 0x2a3c488874a6480b3e4c8971c3478a4c5091854386962e309a11e38388527481a54386973630c923e4058a0e4cb8c328880b30a139218512181664b8d1c28406 0 (by decide +kernel) 86
private theorem h121 : ¬Fits 86 0x3bfffffffffffffffffdc0 0x6c00000000000000000000 0x5000000000000000000014 0x4623100000000000000000 := by
  exact walk_sound 79 _ _ _ _ 0x1d39e3e6489a3898d0f3834c171458a2514305a22440e9c1e6c6a1164060e 0 (by decide +kernel) 86
private theorem h122 : ¬Fits 86 0x3bffffffffffffffffffc0 0x6c00000000000000000000 0x5000000000000000000014 0x4620000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h119
  · intro e0 bit; exact h120
  · intro e0 e1 bit; exact h121
private theorem h123 : ¬Fits 86 0x3bffffffffffffffffffe0 0x6c00000000000000000000 0x5000000000000000000014 0x4400000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h114
  · intro e0 bit; exact h118
  · intro e0 e1 bit; exact h122
private theorem h124 : ¬Fits 86 0x3fffffffffffffffffffe0 0x6c00000000000000000000 0x5000000000000000000000 0x4400000000000000000000 := by
  apply split (p:=82) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h123
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h125 : ¬Fits 86 0x3ffffffffffffffffffff0 0x6c00000000000000000000 0x5000000000000000000000 0x4000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h95
  · intro e0 bit; exact h110
  · intro e0 e1 bit; exact h124
private theorem h126 : ¬Fits 86 0x3dffffffffffffffffff10 0x63cf180000000000000000 0x5a00000000000000000000 0x4000000000000000000020 := by
  exact walk_sound 79 _ _ _ _ 0x4511426592111c34b0f4e50915349cc0910345254e6c99b307140d1c74b9430a06093048e102670b9c429958d40948a752a870b 0 (by decide +kernel) 86
private theorem h127 : ¬Fits 86 0x3dffffffffffffffffff10 0x638c000000000000000000 0x5ab4000000000000000000 0x4000000000000000000020 := by
  exact walk_sound 79 _ _ _ _ 0x1a44409a51a9c2172634588267cca5548c817168ca9430a0a8a12786985460788085cf0d3a9498b34a06994880a9f562848c 0 (by decide +kernel) 86
private theorem h128 : ¬Fits 86 0x3dffffffffffffffffff10 0x638c000000000000000000 0x5a00000000000000000000 0x4080000000000000000020 := by
  exact walk_sound 79 _ _ _ _ 0x28504078c562c9971a28d0c245c697286880d14253972058a0e1e5c51a2634c964e7058910a93971860c911058d8e26a470d16a0c0f305c808245879c543858c2a6851710a450b286889b207890b1060ea73434484 0 (by decide +kernel) 86
private theorem h129 : ¬Fits 86 0x3dffffffffffffffffff90 0x638c000000000000000000 0x5a00000000000000000000 0x4000000000000000000020 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h126
  · intro e0 bit; exact h127
  · intro e0 e1 bit; exact h128
private theorem h130 : ¬Fits 86 0x3cfffffffffffffffffe90 0x6363000000000000000000 0x5b68000000000000000000 0x4000000000000000000060 := by
  exact walk_sound 78 _ _ _ _ 0x1184542921b1a8cd111658ca728391ab283cb951a1cc973230826241c5242a3cb1f2634ca4186930d0e48d1b4c3c589 0 (by decide +kernel) 86
private theorem h131 : ¬Fits 86 0x3cfffffffffffffffffe90 0x6300000000000000000000 0x5b7b680000000000000000 0x4000000000000000000060 := by
  exact walk_sound 78 _ _ _ _ 0x749923038998302c39c503c5915070b871870da82030e8a4c9d4122e451a44238c18443898d 0 (by decide +kernel) 86
private theorem h132 : ¬Fits 86 0x3cfffffffffffffffffe90 0x6300000000000000000000 0x5b68000000000000000000 0x4040000000000000000060 := by
  exact walk_sound 78 _ _ _ _ 0xa5415182c7a63638212362ca1118351161898d8b305c58c0824593364949730382153a3512a1c24a211a2c5174e6089a5068210443448c38707a81848d1128954963640b181a6d00f182c507 0 (by decide +kernel) 86
private theorem h133 : ¬Fits 86 0x3cffffffffffffffffff90 0x6300000000000000000000 0x5b68000000000000000000 0x4000000000000000000060 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h130
  · intro e0 bit; exact h131
  · intro e0 e1 bit; exact h132
private theorem h134 : ¬Fits 86 0x3dffffffffffffffffff90 0x6300000000000000000000 0x5b68000000000000000000 0x4000000000000000000020 := by
  apply split (p:=80) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h133
private theorem h135 : ¬Fits 86 0x3cffffffffffffffffff80 0x6730000000000000000000 0x5a0000000000000000005a 0x4100000000000000000020 := by
  exact walk_sound 78 _ _ _ _ 0x13ab5494a9132586091650a0c1a90f0f2e5888b4e5479a54305893e3489b1680719242c60a4c6c6184a307141468a8b543138a12652981e44c944e3c48a3468b8c349c68a1620c8b5434aa84a9958b2c6078c5468619325858d12747943035518227c78d105c9192a9c5882a61494182451e3044d181228b8e2e24c221e206213240aa91e34a981e6d1901028ba52c5ca8e5248587 0 (by decide +kernel) 86
private theorem h136 : ¬Fits 86 0x3cffffffffffffffffff80 0x6300000000000000000000 0x5a0000000000000000005a 0x4510000000000000000022 := by
  exact walk_sound 78 _ _ _ _ 0x2a2ca53a5323c913243c69b1e4849a107089410246a82840797222ce9042487891ca0b8c366440e104cb10389870c0e60e072c606883090e174c68813283c40e12a4d8e3060c891894a0b3430da71e244172c38c2854344992a9c829282038a 0 (by decide +kernel) 86
private theorem h137 : ¬Fits 86 0x3cffffffffffffffffff90 0x6300000000000000000000 0x5a0000000000000000005a 0x4100000000000000000020 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h135
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h136
private theorem h138 : ¬Fits 86 0x3dffffffffffffffffff90 0x6300000000000000000000 0x5a00000000000000000000 0x4100000000000000000020 := by
  apply split (p:=80) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h137
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h139 : ¬Fits 86 0x3dffffffffffffffffffd0 0x6300000000000000000000 0x5a00000000000000000000 0x4000000000000000000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h129
  · intro e0 bit; exact h134
  · intro e0 e1 bit; exact h138
private theorem h140 : ¬Fits 86 0x3fffffffffffffffffffd0 0x6300000000000000000000 0x5a00000000000000000000 0x4000000000000000000000 := by
  apply split (p:=81) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h139
private theorem h141 : ¬Fits 86 0x3fffffffffffffffffff50 0x60c0000000000000000000 0x5ad0000000000000000000 0x4000000000000000000000 := by
  exact walk_sound 81 _ _ _ _ 0x27507cb04225c78b2aad492186cd2a267502a2464c0f2224b90322cc19503461f40702284c74a9c288139c1688d162ea05921498b8c266060d445c694202c7043c685994c3068a2a685992a2c6161c3d2291a2899a22454141668c282c28206469c7974e94a931860b8b4a9889024650a71e44b9e1a9472b1e6cda22228488 0 (by decide +kernel) 86
private theorem h142 : ¬Fits 86 0x3fffffffffffffffffff50 0x6000000000000000000000 0x5af5a00000000000000000 0x4000000000000000000000 := by
  exact walk_sound 81 _ _ _ _ 0x4d224322cd95426541a0830e04406cd1e4280b9236a0caa245821120349211454b20224cb843e3cfa6486ca0f2e6d3241e552063e30b224a28c040818d19486041f5064f1b3a709a5209d4084e54616161899446291943464c182e505094e204a80c60f9e1260c9d242d325224078e 0 (by decide +kernel) 86
private theorem h143 : ¬Fits 86 0x3fffffffffffffffffff50 0x6000000000000000000000 0x5ad0000000000000000000 0x4080000000000000000000 := by
  exact walk_sound 81 _ _ _ _ 0x2a793972e392182090992103d02020688901e2519620608934c490a03aa468c267041b302049032a068c54348951a2118812305a85048a8e2a68492444c60b44346163230b111c24e97129c68b101052630408971c3ca971c7d0901e20f183278c112c7c8163a90c1f4a7152b42a0b0b306098d1848b9c3210ca81630ca62a70d98344472052586161680a0e1a5cb912a8c70d0828486 0 (by decide +kernel) 86
private theorem h144 : ¬Fits 86 0x3fffffffffffffffffffd0 0x6000000000000000000000 0x5ad0000000000000000000 0x4000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h141
  · intro e0 bit; exact h142
  · intro e0 e1 bit; exact h143
private theorem h145 : ¬Fits 86 0x3dffffffffffffffffff80 0x6180000000000000000030 0x5fa0000000000000000000 0x4200000000000000000000 := by
  exact walk_sound 79 _ _ _ _ 0x29342cb95163131a228078a369c7081a60a0c3a9c70d3a9cc9e2a645152a3458f4050799323081b2e34b2020305894a5c699249c98b1ca498d2ca8b0a1c7871154685964a485082e58597522c61e3230d231e344182e686191c68988166138e342cd1310911a81a28487 0 (by decide +kernel) 86
private theorem h146 : ¬Fits 86 0x3dffffffffffffffffff80 0x6000000000000000000030 0x5ffe800000000000000000 0x4200000000000000000000 := by
  exact walk_sound 79 _ _ _ _ 0x109c1c8cd8c1c586163048688345cc0d304d20f1c24c16304c91c42954a7463d01f2c5481424644981e3038e3a9550c1078e963490d922c588081a94d912e5868750615271a3058a 0 (by decide +kernel) 86
private theorem h147 : ¬Fits 86 0x3dffffffffffffffffff80 0x6000000000000000000030 0x5fa0000000000000000000 0x4308000000000000000000 := by
  exact walk_sound 79 _ _ _ _ 0x109346809113c4481b18945171c8c8902c3c38d3c5081b1840e8b385050d10593171a652141c648151e6cf13307058a4c28c1d2e413142675491149898d326870b2e587954844626264929b1854b0e2aa878a16214992c9c68f3098f961698c8a3434f122670718464468b4c706272a309aa1e34c181838c16302950f1620389 0 (by decide +kernel) 86
private theorem h148 : ¬Fits 86 0x3dffffffffffffffffffc0 0x6000000000000000000030 0x5fa0000000000000000000 0x4200000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h145
  · intro e0 bit; exact h146
  · intro e0 e1 bit; exact h147
private theorem h149 : ¬Fits 86 0x3dffffffffffffffffffc0 0x6000000000000000000030 0x5a00000000000000000000 0x4620000000000000000000 := by
  exact walk_sound 80 _ _ _ _ 0x3c88c962254d195248e8f3474b124e4461a4a6458e28546283428a271e2cd15226138f161c40d2c9cb0d2e6070a3250798424060b3a509964e308184044b0c2a894242e487272a4cd191618ca42c2c38a1a2139b2e693961e214991c65599102c3a82c449a42038d163c34799509868710293131c60b8a185cb8d34a470a1630a17167530f1494b0c4c6859a209490c1078d1a24294111a1c309 0 (by decide +kernel) 86
private theorem h150 : ¬Fits 86 0x3dffffffffffffffffffd0 0x6000000000000000000030 0x5a00000000000000000000 0x4200000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h148
  · intro e0 e1 bit; exact h149
private theorem h151 : ¬Fits 86 0x3fffffffffffffffffffd0 0x6000000000000000000000 0x5a00000000000000000000 0x4200000000000000000000 := by
  apply split (p:=81) (by decide)
  · intro bit; exact h150
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h152 : ¬Fits 86 0x3ffffffffffffffffffff0 0x6000000000000000000000 0x5a00000000000000000000 0x4000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h140
  · intro e0 bit; exact h144
  · intro e0 e1 bit; exact h151
private theorem h153 : ¬Fits 86 0x3fffffffffffffffffff80 0x67bcc00000000000000000 0x5000000000000000000000 0x4800000000000000000000 := by
  exact walk_sound 80 _ _ _ _ 0x425c81228386a62c3cd1f2238416383cb8c405058830a06a7207548c141d51c1a5cb8d189cb10349880e0e60b90361cb272228aa718693141621013248520e2264d0a389c78d2484c9d3880809 0 (by decide +kernel) 86
private theorem h154 : ¬Fits 86 0x3fffffffffffffffffff80 0x6730000000000000000000 0x5140000000000000000000 0x4800000000000000000000 := by
  exact walk_sound 80 _ _ _ _ 0x4c4cd144c50915284c4a42c34da920245a42044a961c34d154a4068914a53982098c93483c60b2e4520e1a6088d2c906892a59318182842a284c92522389a620a8e1254686162c3040a405481b26285992c38ca21e286093498a89244c60a284c5183c4058d4e64919125920e1654c89349c50c1e50e223234407 0 (by decide +kernel) 86
private theorem h155 : ¬Fits 86 0x3fffffffffffffffffff80 0x6730000000000000000000 0x5000000000000000000000 0x4920000000000000000000 := by
  exact walk_sound 80 _ _ _ _ 0x154ea4ba156348a92a305232c40d98182c49c2e40a95183ce1818651901c2c4212e38b99102c99a1668f901a28a0e28449971e6d30c149cba54040487 0 (by decide +kernel) 86
private theorem h156 : ¬Fits 86 0x3fffffffffffffffffffc0 0x6730000000000000000000 0x5000000000000000000000 0x4800000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h153
  · intro e0 bit; exact h154
  · intro e0 e1 bit; exact h155
private theorem h157 : ¬Fits 86 0x3dffffffffffffffffff40 0x66cc000000000000000000 0x5280000000000000000000 0x4800000000000000000024 := by
  exact walk_sound 79 _ _ _ _ 0x212e2d59226293991c555121a30d8d24607132c34ca51e3052934412941858ca5342c30946a4f1428a0706169d2931a2d1191c7cd8b125cc8e2ea478a186c811506049526445943244e251c2430f2640b141844a111c5d392524c688 0 (by decide +kernel) 86
private theorem h158 : ¬Fits 86 0x3dffffffffffffffffff40 0x6600000000000000000000 0x52a5000000000000000000 0x4800000000000000000024 := by
  exact walk_sound 79 _ _ _ _ 0x282a391112020a8c2c406a8326851a503c31f1c5052444a148c102d1171e64a0c1a5cd061ca068a3064a2a486cb2a3434b9d1a4ca0f0c205aa3838a9c1860c861028d183820a232228898245508e1818589 0 (by decide +kernel) 86
private theorem h159 : ¬Fits 86 0x3dffffffffffffffffff40 0x6600000000000000000000 0x5280000000000000000000 0x4890000000000000000024 := by
  exact walk_sound 79 _ _ _ _ 0x50713982c9949a1854c8e109cd0e2e5888816a0c8f2e5c68a2e6c614483c5884e68714263c6143044ca6202058952a8a8d306048c343c89616555101820b9a1c5879c24384195054b0b2825291209cd0c2e9c7a71634506 0 (by decide +kernel) 86
private theorem h160 : ¬Fits 86 0x3dffffffffffffffffffc0 0x6600000000000000000000 0x5280000000000000000000 0x4800000000000000000024 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h157
  · intro e0 bit; exact h158
  · intro e0 e1 bit; exact h159
private theorem h161 : ¬Fits 86 0x3fffffffffffffffffffc0 0x6600000000000000000000 0x5280000000000000000000 0x4800000000000000000000 := by
  apply split (p:=81) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h160
private theorem h162 : ¬Fits 86 0x3dfffffffffffffffffec0 0x6666000000000000000000 0x5000000000000000000028 0x4a40000000000000000000 := by
  exact walk_sound 79 _ _ _ _ 0x44585962e2c6a2223caa21c405242844a0b2a3451c2c3cc201838487345081a1e74b28202d31520a4e0d2e4940e201ca931e49490165540b503038938a4a952c5898b5250506 0 (by decide +kernel) 86
private theorem h163 : ¬Fits 86 0x3dfffffffffffffffffec0 0x6600000000000000000000 0x5050000000000000000028 0x4a40000000000000000000 := by
  exact walk_sound 79 _ _ _ _ 0x5058b9b547068648a4c8e50648aa202c309424099632186981a507132e354090c2c5103438d161630c952838319564458926406171c495172694b112e6c48c1e98d8f3258c090c2cb9416614891c30507 0 (by decide +kernel) 86
private theorem h164 : ¬Fits 86 0x3dfffffffffffffffffec0 0x6600000000000000000000 0x5000000000000000000028 0x4a4a400000000000000000 := by
  exact walk_sound 79 _ _ _ _ 0x6470950955172660b9118547a828595171a64c0718707932684711122949c2258c0e2ea85091818ba52e38b991828c192c30b20203848b 0 (by decide +kernel) 86
private theorem h165 : ¬Fits 86 0x3dffffffffffffffffffc0 0x6600000000000000000000 0x5000000000000000000028 0x4a40000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h162
  · intro e0 bit; exact h163
  · intro e0 e1 bit; exact h164
private theorem h166 : ¬Fits 86 0x3fffffffffffffffffffc0 0x6600000000000000000000 0x5000000000000000000000 0x4a40000000000000000000 := by
  apply split (p:=81) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h165
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h167 : ¬Fits 86 0x3fffffffffffffffffffe0 0x6600000000000000000000 0x5000000000000000000000 0x4800000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h156
  · intro e0 bit; exact h161
  · intro e0 e1 bit; exact h166
private theorem h168 : ¬Fits 86 0x3effffffffffffffffff20 0x61c3000000000000000000 0x5500000000000000000000 0x4800000000000000000048 := by
  exact walk_sound 79 _ _ _ _ 0x14141a9870f32246182a3139b12506141e1452a524888e4c5c7953e4869936a06153698b85122d3931c50b8e145890f324480916a8e8f345c80a2c548134c385890a389981664c851868ca416384aa1e4881b1670a1b2030516328c78a2c3c8a85440688 0 (by decide +kernel) 86
private theorem h169 : ¬Fits 86 0x3effffffffffffffffff20 0x6180000000000000000000 0x55aa000000000000000000 0x4800000000000000000048 := by
  exact walk_sound 79 _ _ _ _ 0x14151a8ca151670c95283478c2c4c4924c3069b5430a26306828b1488a90226861e349d50d14411184e70b1e545c59a244060e36a4b141e2ca9a204d01114311982834f281430b972830da61a2c488 0 (by decide +kernel) 86
private theorem h170 : ¬Fits 86 0x3effffffffffffffffff20 0x6180000000000000000000 0x5500000000000000000000 0x4890000000000000000048 := by
  exact walk_sound 79 _ _ _ _ 0x4e58e0b2e58712505861b4a5872a506461620ac98e16253191a68b971c24b19246d50f1c2d5283230b18183cf1416294183030ba61a2c4885074892145cd8f18647923430ca920344aa522d39a1c31392226898e16689a71e2c4a524454192060b8e2c30c121c593a91e28405 0 (by decide +kernel) 86
private theorem h171 : ¬Fits 86 0x3effffffffffffffffffa0 0x6180000000000000000000 0x5500000000000000000000 0x4800000000000000000048 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h168
  · intro e0 bit; exact h169
  · intro e0 e1 bit; exact h170
private theorem h172 : ¬Fits 86 0x3fffffffffffffffffffa0 0x6180000000000000000000 0x5500000000000000000000 0x4800000000000000000000 := by
  apply split (p:=80) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h171
private theorem h173 : ¬Fits 86 0x3fffffffffffffffffffa0 0x6000000000000000000000 0x5554000000000000000000 0x4800000000000000000000 := by
  exact walk_sound 81 _ _ _ _ 0xc253258529283c6133038f241e3058d2a7071d4a4061c225471740a929d1a90c8d342028f1424d0f24708143228f2a1638e1d342d52a2a58c2732349112625517265cb10125ca27202050c2c7059b4e3c61c4e5cd283828c94122c6a02c40e191434c9b126910e143042a2a5c78d5050692424070a425091850345982c2c719229c40a1824287 0 (by decide +kernel) 86
private theorem h174 : ¬Fits 86 0x3fffffffffffffffffffa0 0x6000000000000000000000 0x5500000000000000000000 0x4920000000000000000000 := by
  exact walk_sound 81 _ _ _ _ 0x10992460d132a40d0f2431319169ce931898712545c59d1c7090a0e246a3322c99d203519520410111c2511420592111878d0c38a868a0ea94262434d0b30607104c50798246488e18253191a98d0a3628a101658c0c226478a4454c0c26a940a1624388389d114262d09422693911824a9d1e74a2a203451f2a40e0a2464c2a1c2caa726acc205294c0f384078b2224405 0 (by decide +kernel) 86
private theorem h175 : ¬Fits 86 0x3fffffffffffffffffffe0 0x6000000000000000000000 0x5500000000000000000000 0x4800000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h172
  · intro e0 bit; exact h173
  · intro e0 e1 bit; exact h174
private theorem h176 : ¬Fits 86 0x3f7fffffffffffffffff40 0x63c6000000000000000000 0x50000000000000000000a0 0x4c80000000000000000000 := by
  exact walk_sound 79 _ _ _ _ 0x389ca293e205183a6060d2c587174c30e9a502868b4e849225298a0d14a890f229890a18ac7123430c26502c6893c38918145d38f1694c122e8c90c3449211147550f4ca460d1074991304071c2a7880d12ad51d1e70627243c51736588184a39328142441b306088f4e58586 0 (by decide +kernel) 86
private theorem h177 : ¬Fits 86 0x3f7fffffffffffffffff40 0x60c0000000000000000000 0x50000000000000000000a0 0x4ee4000000000000000000 := by
  exact walk_sound 79 _ _ _ _ 0x80f9e3a94a8e1c68c1a14251902870c121a3cda93670716303cca61c245861c9cc9038544923e4058d46509954c3c5983034a0e282889b205538a1824308 0 (by decide +kernel) 86
private theorem h178 : ¬Fits 86 0x3f7fffffffffffffffff60 0x60c0000000000000000000 0x50000000000000000000a0 0x4c80000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h176
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h177
private theorem h179 : ¬Fits 86 0x3fffffffffffffffffff60 0x60c0000000000000000000 0x5000000000000000000000 0x4c80000000000000000000 := by
  apply split (p:=79) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h178
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h180 : ¬Fits 86 0x3fffffffffffffffffff60 0x6000000000000000000000 0x50a0000000000000000000 0x4c80000000000000000000 := by
  exact walk_sound 81 _ _ _ _ 0x2c793a928491971ea0a9414449283c3caaa202849e507071a1e7088e145cb0f2a58599505060a1220b1d2a715aa226480f2874a9b543c71d1e50b1d244149646a09102895416342ca1b2e8480a18389aa28a14a25658b9818393151e6c718269888e16253274c6c6a82a30bab1c2c4aa3034c0c329c60b1414406 0 (by decide +kernel) 86
private theorem h181 : ¬Fits 86 0x3fffffffffffffffffff60 0x6000000000000000000000 0x5000000000000000000000 0x4c99000000000000000000 := by
  exact walk_sound 81 _ _ _ _ 0xe1956811292654b1522490a334842a84ea55aa2c54b18505c78c2c60d152668b152c5459b387499228651163e554aa56a15181a310142c5128e182cc294e84a942c7d50c28555161c64f271c3430b1294da5389cd11129ce9324508891690c903a4c90b28648172c3d20c162440a 0 (by decide +kernel) 86
private theorem h182 : ¬Fits 86 0x3fffffffffffffffffffe0 0x6000000000000000000000 0x5000000000000000000000 0x4c80000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h179
  · intro e0 bit; exact h180
  · intro e0 e1 bit; exact h181
private theorem h183 : ¬Fits 86 0x3ffffffffffffffffffff0 0x6000000000000000000000 0x5000000000000000000000 0x4800000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h167
  · intro e0 bit; exact h175
  · intro e0 e1 bit; exact h182
private theorem h184 : ¬Fits 86 0x3ffffffffffffffffffff8 0x6000000000000000000000 0x5000000000000000000000 0x4000000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h125
  · intro e0 bit; exact h152
  · intro e0 e1 bit; exact h183
private theorem h185 : ¬Fits 86 0x3ffffffffffffffffffffc 0x6000000000000000000000 0x4000000000000000000000 0x4000000000000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h80
  · intro e0 bit; exact h184
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h186 : ¬Fits 86 0x3ffffffffffffffffffffe 0x4000000000000000000000 0x4000000000000000000000 0x4000000000000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h185
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬TargetSums.Avoidable 86 3 := initial h186
end KG86At86

namespace KB86
theorem forced_86 : ¬TargetSums.Avoidable 86 3 := KG86At86.result
end KB86


theorem TargetSums.composite_86 : TargetSums.composite_86.Statement := KB86.forced_86
