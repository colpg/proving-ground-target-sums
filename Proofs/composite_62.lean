import TargetSums.Statements

namespace KS62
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
end KS62

namespace KS62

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

end KS62

namespace KS62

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
end KS62

namespace KG62At62
open KS62
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 62 0x3fffffffffffefb0 0x7fffffc000000000 0x4000000000000000 0x4000000000000000 := by
  exact walk_sound 57 _ _ _ _ 0x3879b287090b285468a267889e2438d891a3851e1048e0e167480424585952c44f0b22343961220485281028b0e244043c7079d28408972274718 0 (by decide +kernel) 62
private theorem h1 : ¬Fits 62 0x3fffffffffffefb0 0x7ffc000000000000 0x4004000000000000 0x4000000000000000 := by
  exact walk_sound 57 _ _ _ _ 0x6952e78a042870a891c4c91b2e708922a788902474b1d1e387993a103942278a09225039024205143a4c88e1e7c7932420787384029d36349893c5c79222648162678490286090720209043c70e961e408901a50f12206428910546953c7450b 0 (by decide +kernel) 62
private theorem h2 : ¬Fits 62 0x3fffffffffffffb0 0x7ffc000000000000 0x4000000000000000 0x4000000000000000 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h1
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h3 : ¬Fits 62 0x3effffffffffff80 0x7fff800000000000 0x4100000000000000 0x4000000000000040 := by
  exact walk_sound 55 _ _ _ _ 0x7890f207c58e342c68d1a785870e5061c1854a0e14288072040e8a1e1c517343440d1c4c5941654c082e5cf0a364c78a102071e103c38b3a3038a10384143a6041a3e54909 0 (by decide +kernel) 62
private theorem h4 : ¬Fits 62 0x3effffffffffff80 0x7ff8000000000000 0x4510000000000000 0x4000000000000040 := by
  exact walk_sound 55 _ _ _ _ 0x8921a248101c1c8153434a1f1c5080b243c7981c20912301cd111e20c0c2c7858a 0 (by decide +kernel) 62
private theorem h5 : ¬Fits 62 0x3effffffffffff80 0x7ff8000000000000 0x4100000000000000 0x4400000000000044 := by
  exact walk_sound 55 _ _ _ _ 0x1e64e9f343441132305102c30493222081c1860f0a167470b2e7058a385c50f342858828505143c28414387490b2060f0d12387081c4880a30488181c2091a2060607 0 (by decide +kernel) 62
private theorem h6 : ¬Fits 62 0x3effffffffffff90 0x7ff8000000000000 0x4100000000000000 0x4000000000000040 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h3
  · intro e0 bit; exact h4
  · intro e0 e1 bit; exact h5
private theorem h7 : ¬Fits 62 0x3effffffffffff90 0x7f00000000000000 0x4308000000000000 0x4000000000000040 := by
  exact walk_sound 56 _ _ _ _ 0xe9b224860924444921420891144441134785090e4c716182099b1a688882a7848d3c6069d22109172c40c0a203c6081254f0824706871060893227879422589071c4c4932e744102a3c9122e44c943e2820b 0 (by decide +kernel) 62
private theorem h8 : ¬Fits 62 0x3effffffffffff90 0x7f00000000000000 0x4100000000000000 0x4200000000000042 := by
  exact walk_sound 56 _ _ _ _ 0x132a68c0e2234810103c7080e30791164c68d1c28411163851c342039b18348931a20d0d166c98820786072644f101424e0c1c1c58d201c41036747093478e8d3230e1320247091e40411383039e183c90c264458a3a20590161c98e323c716343441e1a3891b18203931c747893060711223c4151c54d8c18745880e7098e1c74e0e1e448112440589244ce8d1a5080f122cc983a38504 0 (by decide +kernel) 62
private theorem h9 : ¬Fits 62 0x3effffffffffffb0 0x7f00000000000000 0x4100000000000000 0x4000000000000040 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h6
  · intro e0 bit; exact h7
  · intro e0 e1 bit; exact h8
private theorem h10 : ¬Fits 62 0x3fffffffffffffb0 0x7f00000000000000 0x4100000000000000 0x4000000000000000 := by
  apply split (p:=56) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h9
private theorem h11 : ¬Fits 62 0x3ffffffffffffff0 0x7f00000000000000 0x4000000000000000 0x4000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h2
  · intro e0 bit; exact h10
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h12 : ¬Fits 62 0x37ffffffffffff60 0x7fff000000000000 0x4800000000000000 0x4000000000000008 := by
  exact walk_sound 56 _ _ _ _ 0xc1a7098a36788051e44311145489e186c61b28347971c70f8910509112254d89304c618144029e1a38c0d2054a931440c0d14786113248b0b 0 (by decide +kernel) 62
private theorem h13 : ¬Fits 62 0x37ffffffffffff60 0x7f80000000000000 0x4890000000000000 0x4000000000000008 := by
  exact walk_sound 56 _ _ _ _ 0x143c647931850989164868e322450e24445913a2c50838586113234a0f1c4cd0d326ce91202450b1e4451234304882630c19347c89b1c2c7941e20793367460a0a2878d1658e0a104068c3644d080a3c59b1448c92185050d1450690123081d2e506972448f091e4c7183630506 0 (by decide +kernel) 62
private theorem h14 : ¬Fits 62 0x37ffffffffffff60 0x7f80000000000000 0x4800000000000000 0x4080000000000008 := by
  exact walk_sound 56 _ _ _ _ 0x50d0f2238a1d1c34c97184859f263869a182c41a22409952e3451b344498a1040788226850b1e7088a3c78c8c125ce9c1c2880f1430a8e162461b1a64918347cc132024c111e44e8e122071e203c40c224c6942a20a9d18242973678d9d2030a903a304961c2c89b123480a18547093a344192448d8f1050a912074f0e1e487132a2c286 0 (by decide +kernel) 62
private theorem h15 : ¬Fits 62 0x37ffffffffffffe0 0x7f80000000000000 0x4800000000000000 0x4000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h12
  · intro e0 bit; exact h13
  · intro e0 e1 bit; exact h14
private theorem h16 : ¬Fits 62 0x37ffffffffffff60 0x78f0000000000000 0x4c80000000000000 0x4000000000000008 := by
  exact walk_sound 56 _ _ _ _ 0x1b3a6460d2424892182098c165c495382c406225c70b2444c911c4c4111824991185078b0c50a083c345133038b901e68e121044a081a7840c122c7901450d1c1620c101838c0a1a548923c3c493183cb0a224cc8d12449082260409266c8102e44a9c3c30305 0 (by decide +kernel) 62
private theorem h17 : ¬Fits 62 0x37ffffffffffff60 0x7800000000000000 0x4c99000000000000 0x4000000000000008 := by
  exact walk_sound 56 _ _ _ _ 0x2860c121040a081244a1a3a245101e5ce921224a080a50b9d1434c962a2469c3018619305870b 0 (by decide +kernel) 62
private theorem h18 : ¬Fits 62 0x37ffffffffffff60 0x7800000000000000 0x4c80000000000000 0x4080000000000008 := by
  exact walk_sound 56 _ _ _ _ 0x182058d0a223c8891a40495242440b3038492143c59e1478606303ca91202c415224ce8c1648f0b227840c126490e3a3c4143c74e111a24a8d1c2c305 0 (by decide +kernel) 62
private theorem h19 : ¬Fits 62 0x37ffffffffffffe0 0x7800000000000000 0x4c80000000000000 0x4000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h16
  · intro e0 bit; exact h17
  · intro e0 e1 bit; exact h18
private theorem h20 : ¬Fits 62 0x37ffffffffffffc0 0x7bc0000000000000 0x4800000000000000 0x4400000000000008 := by
  exact walk_sound 56 _ _ _ _ 0x4c71d3874f9b32289911418a101230e9420288911624e8f184459e1428b8d126460e184851d38304862a3070e2a2830d2a6c6090e789091e24d0c1628e93184c81a12283131638910161888c3a184942a687111254e8e0c286101640d8b142c8891e6068a1e4cd9a3c2c30732586111c7038b123c78c245c98d12188902650508 0 (by decide +kernel) 62
private theorem h21 : ¬Fits 62 0x37ffffffffffffc0 0x7800000000000000 0x4a40000000000000 0x4400000000000008 := by
  exact walk_sound 56 _ _ _ _ 0xd133630689323c60a32546133a2450632307112828315243ce8a0c2c3972c3851a16308952c50c101c289903c1c48d3e405113c285901a2c89e302839a282890f181c50d1c44c0a0e2cc8f201cc1818288901854a13222c308 0 (by decide +kernel) 62
private theorem h22 : ¬Fits 62 0x37ffffffffffffc0 0x7800000000000000 0x4800000000000000 0x4620000000000008 := by
  exact walk_sound 56 _ _ _ _ 0xf1d363cb0b303c50f123059c1e44512242889a181c499262cf0c1e2888f2a2c6071078e8e2028497203479a12284182828717182c70a1670e89101cc0c2874d94143c8080e40e0f167888d18606883e48808207050f243441e1c1c486 0 (by decide +kernel) 62
private theorem h23 : ¬Fits 62 0x37ffffffffffffe0 0x7800000000000000 0x4800000000000000 0x4400000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h20
  · intro e0 bit; exact h21
  · intro e0 e1 bit; exact h22
private theorem h24 : ¬Fits 62 0x37fffffffffffff0 0x7800000000000000 0x4800000000000000 0x4000000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h15
  · intro e0 bit; exact h19
  · intro e0 e1 bit; exact h23
private theorem h25 : ¬Fits 62 0x3ffffffffffffff0 0x7800000000000000 0x4800000000000000 0x4000000000000000 := by
  apply split (p:=59) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h24
private theorem h26 : ¬Fits 62 0x3ffffffffffffff8 0x7800000000000000 0x4000000000000000 0x4000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h11
  · intro e0 bit; exact h25
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h27 : ¬Fits 62 0x3fffffffffffffc0 0x6ff6000000000000 0x5000000000000000 0x4000000000000000 := by
  exact walk_sound 57 _ _ _ _ 0x79a1c1c80c3848e100c50893127ca8e1e60a9c1a38b1c1a54d9d3e785880e34898246070e3a2c8101244c11267c3112624a932254f991054a163c1c60e2064a98242031010485972c30d181058a0a 0 (by decide +kernel) 62
private theorem h28 : ¬Fits 62 0x3fffffffffffffc0 0x6ec0000000000000 0x5280000000000000 0x4000000000000000 := by
  exact walk_sound 57 _ _ _ _ 0x6460d2028791322c5093078a8b26707090c4c80e164c99c0c445862064b1a3e7078e1230812164469a182441b2e3091d1824999203850c383431922308991e285991c44e0b0c58a143634407 0 (by decide +kernel) 62
private theorem h29 : ¬Fits 62 0x3fffffffffffffc0 0x6ec0000000000000 0x5000000000000000 0x4200000000000000 := by
  exact walk_sound 57 _ _ _ _ 0x203cb1e34405133c30392263058f1838d11124c61c1a2c31e3a6458f223c50b2228f0c0c4478a2c705931840d0c126890e266870c28746991e3088f1e3051e1e30a191e3c799182838a203838c303849a1e28a11361868a1a6c7112058588 0 (by decide +kernel) 62
private theorem h30 : ¬Fits 62 0x3fffffffffffffe0 0x6ec0000000000000 0x5000000000000000 0x4000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h27
  · intro e0 bit; exact h28
  · intro e0 e1 bit; exact h29
private theorem h31 : ¬Fits 62 0x3bffffffffffffa0 0x6db0000000000000 0x5500000000000000 0x4000000000000010 := by
  exact walk_sound 56 _ _ _ _ 0xd132e5c78e287858a1e48589207479d122890f1648d0c1420a941e3c6891658a0c305860e184491b20202912230f1224144151e58f1d2c2c515384ca123e38b9e1a24810103cd0e1238c90344ca1a327c4852078e1114687143448587 0 (by decide +kernel) 62
private theorem h32 : ¬Fits 62 0x3bffffffffffffa0 0x6c00000000000000 0x5554000000000000 0x4000000000000010 := by
  exact walk_sound 56 _ _ _ _ 0x2a486113638490282889d14303911e2459d1c3079d3a3c5900e14c8b124c68f3c30e0d2e74d073c1cb94204829a1c2ca0920605102c283981a2c8171424608 0 (by decide +kernel) 62
private theorem h33 : ¬Fits 62 0x3bffffffffffffa0 0x6c00000000000000 0x5500000000000000 0x4100000000000010 := by
  exact walk_sound 56 _ _ _ _ 0xe082440a881868908282c40a323c58f20284093a406133a30514187858a106cf1f1c4040b267071a327c5890e4cf0d1c284132460f0c34288922a3440b122ca0d1a747082e60f1e202470e102860f227870d182870c1a4c6082a64d9f122c385 0 (by decide +kernel) 62
private theorem h34 : ¬Fits 62 0x3bffffffffffffe0 0x6c00000000000000 0x5500000000000000 0x4000000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h31
  · intro e0 bit; exact h32
  · intro e0 e1 bit; exact h33
private theorem h35 : ¬Fits 62 0x3fffffffffffffe0 0x6c00000000000000 0x5500000000000000 0x4000000000000000 := by
  apply split (p:=58) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h34
private theorem h36 : ¬Fits 62 0x3bffffffffffffc0 0x6f60000000000000 0x5000000000000014 0x4400000000000000 := by
  exact walk_sound 56 _ _ _ _ 0x91d383c411166060b223c5880e40e103248395242899e1a5081c141cc111e6060a3a7ce0b0e2050a204081e14204992040d0b1238589344860e3c40510283891e161c88e1844f0d0e6080c2478709105880e283081c18204182c3881c10309123c50506 0 (by decide +kernel) 62
private theorem h37 : ¬Fits 62 0x3bffffffffffffc0 0x6c00000000000000 0x5280000000000014 0x4400000000000000 := by
  exact walk_sound 56 _ _ _ _ 0x1d265081d322ca0c1024f0c1c4c8891028e901654589145091a16284062c446912a283133a30e0b124861b1a4479b1c78f9136486892e2cd951854a1e1824410384490914387091e64b8a106cf0a364c5932830b1e1620e931844f0b104088b1a5c60a103ca962424307 0 (by decide +kernel) 62
private theorem h38 : ¬Fits 62 0x3bffffffffffffc0 0x6c00000000000000 0x5000000000000014 0x4620000000000000 := by
  exact walk_sound 56 _ _ _ _ 0x1664d0b3878c191a58b8c163ca101838d16167468f144878d2860707107470d222c5071848f1d323470a1018a0b1a3c417163860a204458d182cc103c1851222605171e20389 0 (by decide +kernel) 62
private theorem h39 : ¬Fits 62 0x3bffffffffffffe0 0x6c00000000000000 0x5000000000000014 0x4400000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h36
  · intro e0 bit; exact h37
  · intro e0 e1 bit; exact h38
private theorem h40 : ¬Fits 62 0x3fffffffffffffe0 0x6c00000000000000 0x5000000000000000 0x4400000000000000 := by
  apply split (p:=58) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h39
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h41 : ¬Fits 62 0x3ffffffffffffff0 0x6c00000000000000 0x5000000000000000 0x4000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h30
  · intro e0 bit; exact h35
  · intro e0 e1 bit; exact h40
private theorem h42 : ¬Fits 62 0x3dffffffffffff90 0x638c000000000000 0x5a00000000000000 0x4000000000000020 := by
  exact walk_sound 56 _ _ _ _ 0x6090a1c3c5091c38792362c488363c413363458f3c3c4172e2c60f2438e8838344843278419222c711142478816487991424614224471236244133a5868e24704903238587 0 (by decide +kernel) 62
private theorem h43 : ¬Fits 62 0x3dffffffffffff90 0x6300000000000000 0x5b68000000000000 0x4000000000000020 := by
  exact walk_sound 56 _ _ _ _ 0x70a8b1c10a112c4888c082480f0850d0e125460a364488c2e4c9143c3880d383058a0e4c98b0e3cf071858b982a68f1b324c68f3850712241ca921444a943a2c488 0 (by decide +kernel) 62
private theorem h44 : ¬Fits 62 0x3dffffffffffff90 0x6300000000000000 0x5a00000000000000 0x4100000000000020 := by
  exact walk_sound 56 _ _ _ _ 0x3a70e9e1a3c7891c7480e2a48607306cc131c24f8e184488910489093668f880e28e1e3e6c78b222470f18289991c28f0a124070a207050b1040b99347cf111a247131060e8914408952230c8c1a4cd881440a9d242c384 0 (by decide +kernel) 62
private theorem h45 : ¬Fits 62 0x3dffffffffffffd0 0x6300000000000000 0x5a00000000000000 0x4000000000000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h42
  · intro e0 bit; exact h43
  · intro e0 e1 bit; exact h44
private theorem h46 : ¬Fits 62 0x3fffffffffffffd0 0x6300000000000000 0x5a00000000000000 0x4000000000000000 := by
  apply split (p:=57) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h45
private theorem h47 : ¬Fits 62 0x3fffffffffffff50 0x60c0000000000000 0x5ad0000000000000 0x4000000000000000 := by
  exact walk_sound 57 _ _ _ _ 0xf2e7ca121840c8e222498d186871c2824e1a2428d0c1a34884226868a262c60e30345113628206186cd0d3a44f9036449133828488 0 (by decide +kernel) 62
private theorem h48 : ¬Fits 62 0x3fffffffffffff50 0x6000000000000000 0x5af5a00000000000 0x4000000000000000 := by
  exact walk_sound 57 _ _ _ _ 0xe88182cc9d1010d8a30282111e4891516708901a64d972c2c61d3844816203ca943a18c973c7c584247031d2a40b0a1a7c89e1a243081848e9f0c4078e 0 (by decide +kernel) 62
private theorem h49 : ¬Fits 62 0x3fffffffffffff50 0x6000000000000000 0x5ad0000000000000 0x4080000000000000 := by
  exact walk_sound 57 _ _ _ _ 0x1d1e44c1f3c60b0f1240892263461238307151030598183890b2a3881d162020a2e5c7902e3c4102254c931848a1c1e38e8e1a3cc8d0828486 0 (by decide +kernel) 62
private theorem h50 : ¬Fits 62 0x3fffffffffffffd0 0x6000000000000000 0x5ad0000000000000 0x4000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h47
  · intro e0 bit; exact h48
  · intro e0 e1 bit; exact h49
private theorem h51 : ¬Fits 62 0x3fffffffffffffd0 0x6000000000000000 0x5a00000000000000 0x4200000000000000 := by
  exact walk_sound 58 _ _ _ _ 0x1644a9a3a6c9101874f1f1e4861c143080f1e2c3881a6078a326460b2054717366058e263838a1a20d92107870b0e44a0e2230388146c78c1e3050b26407083634386123c99c143c70d1040f0e1e6858a3c4c78b1c4488f202c40f362cc983c2cf8a1a68c8f1a6c5880e24b8d18349081e747092658b152860b992c40d0d182c5172030b1b10349143a4479d1e40798182c49a2638e901c3470a104c9191a2078f1670e8a121c304 0 (by decide +kernel) 62
private theorem h52 : ¬Fits 62 0x3ffffffffffffff0 0x6000000000000000 0x5a00000000000000 0x4000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h46
  · intro e0 bit; exact h50
  · intro e0 e1 bit; exact h51
private theorem h53 : ¬Fits 62 0x3fffffffffffffc0 0x6730000000000000 0x5000000000000000 0x4800000000000000 := by
  exact walk_sound 57 _ _ _ _ 0xb1474810162488d28385882e3058f2c345141a68519202439d3c68812122880d242c890362840b343891c204040a2664a8a18249902a40690362c99d1a2039624348111c20a133230507304c61134383902240d8b105070e223ce0d2c40486 0 (by decide +kernel) 62
private theorem h54 : ¬Fits 62 0x3fffffffffffffc0 0x6600000000000000 0x5280000000000000 0x4800000000000000 := by
  exact walk_sound 57 _ _ _ _ 0x1d3a4c40a1c4040b183c50f362c4171c3071d102c496223098d182081210784923634506103880d2844f0c102ca0f383450c3a34f1c183c808166ca0a2244b8c0c2c49d2228694184c58f1450e8b0c2470b1c68889224868a1848a0b1c704863c6489b3a34407 0 (by decide +kernel) 62
private theorem h55 : ¬Fits 62 0x3fffffffffffffc0 0x6600000000000000 0x5000000000000000 0x4a40000000000000 := by
  exact walk_sound 57 _ _ _ _ 0x30a92345c9942c4c90c2424510285848c0c38a0a18607091660e1320184892240d861628e0e1864909286ca0f3a485912c3860a0e5458d1e4850f2a285941c2438f242c7900e3881c0e24a103828308 0 (by decide +kernel) 62
private theorem h56 : ¬Fits 62 0x3fffffffffffffe0 0x6600000000000000 0x5000000000000000 0x4800000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h53
  · intro e0 bit; exact h54
  · intro e0 e1 bit; exact h55
private theorem h57 : ¬Fits 62 0x3fffffffffffffa0 0x6180000000000000 0x5500000000000000 0x4800000000000000 := by
  exact walk_sound 57 _ _ _ _ 0xe193c7098e143478b126c8091e5c70b183470a246c5891068a0c24746893a28710126c69036685080a34e94185091b3c2c510164451c3a3c90c1c7088c2248d8b1220d13184080514786910a7048b303c50d262c7921440c0b121490f343848f1e284993634407 0 (by decide +kernel) 62
private theorem h58 : ¬Fits 62 0x3fffffffffffffa0 0x6000000000000000 0x5554000000000000 0x4800000000000000 := by
  exact walk_sound 57 _ _ _ _ 0x2e34614363058b20309953a40f1f1424e911a5858e202cc1a383ce903c7cd13123869310286103230e111a5058d1e6050c107878d163470a2c2cc0a1824287 0 (by decide +kernel) 62
private theorem h59 : ¬Fits 62 0x3fffffffffffffa0 0x6000000000000000 0x5500000000000000 0x4920000000000000 := by
  exact walk_sound 57 _ _ _ _ 0x1e54d9c2030c16184848d262869412505981a2839c344880c123078b1c34d8a121c41134484922234511242cc143224405 0 (by decide +kernel) 62
private theorem h60 : ¬Fits 62 0x3fffffffffffffe0 0x6000000000000000 0x5500000000000000 0x4800000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h57
  · intro e0 bit; exact h58
  · intro e0 e1 bit; exact h59
private theorem h61 : ¬Fits 62 0x3fffffffffffffe0 0x6000000000000000 0x5000000000000000 0x4c80000000000000 := by
  exact walk_sound 58 _ _ _ _ 0x209952c34c16304c7931834b982648a142e30f0e182ca133c2c4931e5ce952824591282c90d305c5891028d912e4490a1238811144469c1424415203cb941e38a05146cc923a5c68c1c70d121e2c49c282471b16282880c6cf1112507951838a911618490243c69322587152074f890c2071c20347913c345903a505103634494202ca1d1868e8d1040690124c90a2868488245ca9e1618287 0 (by decide +kernel) 62
private theorem h62 : ¬Fits 62 0x3ffffffffffffff0 0x6000000000000000 0x5000000000000000 0x4800000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h56
  · intro e0 bit; exact h60
  · intro e0 e1 bit; exact h61
private theorem h63 : ¬Fits 62 0x3ffffffffffffff8 0x6000000000000000 0x5000000000000000 0x4000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h41
  · intro e0 bit; exact h52
  · intro e0 e1 bit; exact h62
private theorem h64 : ¬Fits 62 0x3ffffffffffffffc 0x6000000000000000 0x4000000000000000 0x4000000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h26
  · intro e0 bit; exact h63
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h65 : ¬Fits 62 0x3ffffffffffffffe 0x4000000000000000 0x4000000000000000 0x4000000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h64
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬TargetSums.Avoidable 62 3 := initial h65
end KG62At62

namespace KB62
theorem forced_62 : ¬TargetSums.Avoidable 62 3 := KG62At62.result
end KB62


theorem TargetSums.composite_62 : TargetSums.composite_62.Statement := KB62.forced_62
