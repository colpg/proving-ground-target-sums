import TargetSums.Statements

namespace KS111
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
end KS111

namespace KS111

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

end KS111

namespace KS111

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
end KS111

namespace KG111At111
open KS111
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 111 0x7ffffffffffffffffffffeffefb0 0xffffffffffff8000000000000000 0x8000000000000000000000000000 0x8000000000000000000000000000 := by
  exact walk_sound 105 _ _ _ _ 0x50b1a4a5099f643561d4e9958940c420d6088faf407c83614507b25c44d2248a509e 0 (by decide +kernel) 111
private theorem h1 : ¬Fits 111 0x7ffffffffffffffffffffeffefb0 0xffffff8000000000000000000000 0x8000008000000000000000000000 0x8000000000000000000000000000 := by
  exact walk_sound 105 _ _ _ _ 0x22b5a810a156716951c949236c99b9b0add7200e3c48a34d911f26748a93ea892c4eaca1e3e41b932cad20d4ac932722998a828bccb21c707a51c919040a80da63610885284d4915470f1b08948a82858aa16c54e321e98d9d66350904cc4d853ea48ab28b84b36a4d79456a8b17 0 (by decide +kernel) 111
private theorem h2 : ¬Fits 111 0x7fffffffffffffffffffffffefb0 0xffffff8000000000000000000000 0x8000000000000000000000000000 0x8000000000000000000000000000 := by
  apply split (p:=24) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h1
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h3 : ¬Fits 111 0x7ff7ffffffffffffffffffffe7b0 0xffffff0000000000000000000000 0x8008000000000000000000000000 0x8000000000000000000000001000 := by
  exact walk_sound 104 _ _ _ _ 0x312c6069d6a587a142d4e115858ba31a95b92207d3106ea08a042d8713128cfa066851043a6959c2095835427899a38407a1387d3213c5041d3e951a7424839236807902e85107425ce1a6498fad46808a664390a84ad83975a6d2a912c4896367951e247482b5ea102550c4a091e616a668983ae4274b9c50c4a1b2478b896e8d22c6280a8a 0 (by decide +kernel) 111
private theorem h4 : ¬Fits 111 0x7ff7ffffffffffffffffffffe7b0 0xfff8000000000000000000000000 0x8018010000000000000000000000 0x8000000000000000000000001000 := by
  exact walk_sound 104 _ _ _ _ 0x9905c607b76a8cb0e404c895465888f1a89621386c5144434aab5688e8844d0a1268a14b344448353ca55324664c1a323d0ac20757121a596955885a301cd96340e202313e794a5684c517 0 (by decide +kernel) 111
private theorem h5 : ¬Fits 111 0x7fe7ffffffffffffffffffffe3b0 0xfffffe0000000000000000000000 0x8008000000000000000000000800 0x8010000000000000000000001002 := by
  exact walk_sound 102 _ _ _ _ 0x61495084531f32646893a99b8f1c155132a8929e1c99a931e14d2624a12aa424c2076a6ca1a4ec89153a94e913c9c99632b48141269ba108a518546dce9142d10a51c1129a3cdc9871e7d025488d0224884908 0 (by decide +kernel) 111
private theorem h6 : ¬Fits 111 0x7fe7ffffffffffffffffffffe3b0 0xfff8000000000000000000000000 0x8028020000000000000000000802 0x8010000000000000000000001002 := by
  exact walk_sound 102 _ _ _ _ 0x4cf943679015287d1372eb4ba036947256e606b742dcb96 0 (by decide +kernel) 111
private theorem h7 : ¬Fits 111 0x7fe7ffffffffffffffffffffe3b0 0xfff8000000000000000000000000 0x8008000000000000000000000800 0x8030040000000000000000001006 := by
  exact walk_sound 102 _ _ _ _ 0x1ba44a6d9162a7489c0e4cea03c3c2054650d100a78f13101c93740450202c5c7a2405d0b01e386b73c48897324c23224789875279a8e08d51b5241d22b6e40a89 0 (by decide +kernel) 111
private theorem h8 : ¬Fits 111 0x7fe7ffffffffffffffffffffe7b0 0xfff8000000000000000000000000 0x8008000000000000000000000800 0x8010000000000000000000001002 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h5
  · intro e0 bit; exact h6
  · intro e0 e1 bit; exact h7
private theorem h9 : ¬Fits 111 0x7ff7ffffffffffffffffffffe7b0 0xfff8000000000000000000000000 0x8008000000000000000000000000 0x8010000000000000000000001002 := by
  apply split (p:=100) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h8
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h10 : ¬Fits 111 0x7ff7ffffffffffffffffffffefb0 0xfff8000000000000000000000000 0x8008000000000000000000000000 0x8000000000000000000000001000 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h3
  · intro e0 bit; exact h4
  · intro e0 e1 bit; exact h9
private theorem h11 : ¬Fits 111 0x7fffffffffffffffffffffffefb0 0xfff8000000000000000000000000 0x8008000000000000000000000000 0x8000000000000000000000000000 := by
  apply split (p:=99) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h10
private theorem h12 : ¬Fits 111 0x7fffffffffffffffffffffffffb0 0xfff8000000000000000000000000 0x8000000000000000000000000000 0x8000000000000000000000000000 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h2
  · intro e0 bit; exact h11
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h13 : ¬Fits 111 0x7dfffffffffffffffffffffffd80 0xffffff8000000000000000000000 0x8200000000000000000000000000 0x8000000000000000000000000040 := by
  exact walk_sound 103 _ _ _ _ 0xa4c173a44f0a3e2869e3e38cad303438d1e6d9953c74ab33cd0c0b5e8ce8b1e6cf243e75ba86a5d296389c8163e8888c2264d8f42cd3b03c5910d5e44ea9625cc2742d1a9316dcd1f3cdd91034bc79d46a55a616c5012 0 (by decide +kernel) 111
private theorem h14 : ¬Fits 111 0x7dfffffffffffffffffffffffd80 0xffff000000000000000000000000 0x8241000000000000000000000000 0x8000000000000000000000000040 := by
  exact walk_sound 103 _ _ _ _ 0x46657ae103472d5a6151e369169e2a74d8c2a5d8901a78c1e20712975ad4b0852698363a9949d288cd2346586a2607070f 0 (by decide +kernel) 111
private theorem h15 : ¬Fits 111 0x7dbffffffffffffffffffffffc80 0xffffff0000000000000000000000 0x8200000000000000000000000208 0x8040000000000000000000000040 := by
  exact walk_sound 101 _ _ _ _ 0x4c6cb9c423859b4444eab2e3852b32513262e28eb62c403a83054da41638e181e757941c1cca620a9a2b424c5184854ab630c0d8d 0 (by decide +kernel) 111
private theorem h16 : ¬Fits 111 0x7dbffffffffffffffffffffffc80 0xffff000000000000000000000000 0x828200000000000000000000020a 0x8040000000000000000000000040 := by
  exact walk_sound 101 _ _ _ _ 0x179c2259917148da951e7ca1c1e7cd3336805136a6c7a332405196e4c58d388c69e3c88587445c9226a4838a5664814422ce9d283109d627878e 0 (by decide +kernel) 111
private theorem h17 : ¬Fits 111 0x7dbffffffffffffffffffffffc80 0xffff000000000000000000000000 0x8200000000000000000000000208 0x80c0400000000000000000000040 := by
  exact walk_sound 101 _ _ _ _ 0x1e64d1bb73e290903c845914028f1d383472266d890b1ecd0115884db4143879e4a3cd341e3902d26d060a3aac90b5e38e33402918a6c387a12eb8a8c44b888a1634ab04659b223ca4b0e1a70d144838fab4244587 0 (by decide +kernel) 111
private theorem h18 : ¬Fits 111 0x7dbffffffffffffffffffffffd80 0xffff000000000000000000000000 0x8200000000000000000000000208 0x8040000000000000000000000040 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h15
  · intro e0 bit; exact h16
  · intro e0 e1 bit; exact h17
private theorem h19 : ¬Fits 111 0x7dfffffffffffffffffffffffd80 0xffff000000000000000000000000 0x8200000000000000000000000000 0x8040000000000000000000000040 := by
  apply split (p:=102) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h18
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h20 : ¬Fits 111 0x7dffffffffffffffffffffffff80 0xffff000000000000000000000000 0x8200000000000000000000000000 0x8000000000000000000000000040 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h13
  · intro e0 bit; exact h14
  · intro e0 e1 bit; exact h19
private theorem h21 : ¬Fits 111 0x75dffffffffffffffffffffffb80 0xfffffc0000000000000000000000 0x8a20000000000000000000000000 0x8000000000000000000000000450 := by
  exact walk_sound 101 _ _ _ _ 0x31385501c1a38d1920899901c24ea4127900c1e80d0d2ed090c1c2139c4a392b5303471a343d1a16e308232ed51110eb501334808953290e2b22547991e810903044ba4442129838a1890245ce9e3a70d2c26a4ea53a84b0b 0 (by decide +kernel) 111
private theorem h22 : ¬Fits 111 0x75dffffffffffffffffffffffb80 0xfff0000000000000000000000000 0x8a22880000000000000000000000 0x8000000000000000000000000450 := by
  exact walk_sound 101 _ _ _ _ 0xcce92407478e1868f0d3ec4a911038da32478e312038620383d0b0223598852509095e7d1104c88db51a2491f4a592b62420ba2685048e0e7d18d4059713182512d3c31035262441f3c3cfad262522e265969864344880e789331e7daa3308cc1936a4c941c6d3ad4280b1f466079e2838d9a446ce2f1c5080b 0 (by decide +kernel) 111
private theorem h23 : ¬Fits 111 0x75dfffffffffffffffffffffff80 0xfff0000000000000000000000000 0x8a20000000000000000000000000 0x8000000000000000000000000450 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h21
  · intro e0 bit; exact h22
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h24 : ¬Fits 111 0x7ddfffffffffffffffffffffff80 0xfff0000000000000000000000000 0x8a20000000000000000000000000 0x8000000000000000000000000440 := by
  apply split (p:=107) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h23
private theorem h25 : ¬Fits 111 0x7dffffffffffffffffffffffff80 0xfff0000000000000000000000000 0x8a20000000000000000000000000 0x8000000000000000000000000040 := by
  apply split (p:=101) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h24
private theorem h26 : ¬Fits 111 0x75ffffffffffffffffffffffff00 0xffffe00000000000000000000000 0x8200000000000000000000000010 0x8800000000000000000000000044 := by
  exact walk_sound 102 _ _ _ _ 0x229da351a651103690b1c245d3b142cc91a3eb4c32205042964dd4982c5cf14665871f3a54b8b526c80a2ea579d2e8881b4860d1236697b13680e094e60d1620289b156a4e1a4275121247080a1e84b19345118962d490e10bc8233e2881a4e2882924597924e4d0102c84b253451094343cf224680c0c 0 (by decide +kernel) 111
private theorem h27 : ¬Fits 111 0x75ffffffffffffffffffffffff00 0xfff0000000000000000000000000 0x8304000000000000000000000010 0x8800000000000000000000000044 := by
  exact walk_sound 102 _ _ _ _ 0x1aad24606ad2660e8f18ccf0f466c80e16c10944a8070f3e8499c624c78b14b5293447c6915a64a1e1c85a16182902020899111884aad2c3cb2e2ac868c142c4304048e2f3a4061f4239131223451d3850f955c5868c367071136c070f1420d9f1090f88147990f1a7d88d6488b8e36886a63a386106a84b243c88888367c7214c5890c16dcf942888ca92c3c81f4228e9d2221231242ce9d2098f294450689 0 (by decide +kernel) 111
private theorem h28 : ¬Fits 111 0x75ffffffffffffffffffffffff00 0xfff0000000000000000000000000 0x8200000000000000000000000010 0x8910000000000000000000000044 := by
  exact walk_sound 102 _ _ _ _ 0x181d3048f222eb90943c9068a6a8489a64545083e3cd913e312203e3051060b8d8c1c48d22223581d2478d931a21a272278bb5223842036bc68e4ac4888182982328d8d94407888a1a7cf8a42a8b101824eb33a5918e3e5549720258192488f0d127d9151e21b242c90f1f1c2129f22806a36e44409404d8141a856371c210351ed4809186d01b2a78f90406468846c1b8f127122a445050b 0 (by decide +kernel) 111
private theorem h29 : ¬Fits 111 0x75ffffffffffffffffffffffff80 0xfff0000000000000000000000000 0x8200000000000000000000000010 0x8800000000000000000000000044 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h26
  · intro e0 bit; exact h27
  · intro e0 e1 bit; exact h28
private theorem h30 : ¬Fits 111 0x7dffffffffffffffffffffffff80 0xfff0000000000000000000000000 0x8200000000000000000000000000 0x8800000000000000000000000044 := by
  apply split (p:=107) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h29
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h31 : ¬Fits 111 0x7dffffffffffffffffffffffff90 0xfff0000000000000000000000000 0x8200000000000000000000000000 0x8000000000000000000000000040 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h20
  · intro e0 bit; exact h25
  · intro e0 e1 bit; exact h30
private theorem h32 : ¬Fits 111 0x79effffffffffffffffffffff780 0xfffffc0000000000000000000000 0x8610000000000000000000000000 0x8000000000000000000000000860 := by
  exact walk_sound 101 _ _ _ _ 0x2f3a5509f422461d4224e2f28386af38848232abc98f127cb913ebc90d181d99c2a91194387c8216a4860758508146a3c91e644c709388c7203a3461d3c55796221ce991e80e931c98f1f44484284a5103720550246cc08151e7ce9640c8712448878d2679b0f1c24f253e64baf38713a66484a0a 0 (by decide +kernel) 111
private theorem h33 : ¬Fits 111 0x79effffffffffffffffffffff780 0xfe1fc00000000000000000000000 0x8e71000000000000000000000000 0x8000000000000000000000000860 := by
  exact walk_sound 101 _ _ _ _ 0x1a18228100920b4f98404db121a303996c6471c40308a6226510d348c7183c4c5091068e1632b8c092058e371c2911050646934c61b09141cea32a6d617228c8332871398309cda66c65434122840f 0 (by decide +kernel) 111
private theorem h34 : ¬Fits 111 0x79effffffffffffffffffffff780 0xfe1fc00000000000000000000000 0x8610000000000000000000000000 0x88000000000000000000000008e6 := by
  exact walk_sound 101 _ _ _ _ 0x6c70720482079e4220b262e4482118687173641014485888a2c44d983444524624870812c0a98366c7903e8471e645080a407479e6e2871b3829a111821b223070e10147910a3ab0a0e1290ab4305cd966868687 0 (by decide +kernel) 111
private theorem h35 : ¬Fits 111 0x79effffffffffffffffffffff790 0xfe1fc00000000000000000000000 0x8610000000000000000000000000 0x8000000000000000000000000860 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h32
  · intro e0 bit; exact h33
  · intro e0 e1 bit; exact h34
private theorem h36 : ¬Fits 111 0x79fffffffffffffffffffffff790 0xfe1fc00000000000000000000000 0x8610000000000000000000000000 0x8000000000000000000000000060 := by
  apply split (p:=100) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h35
private theorem h37 : ¬Fits 111 0x79fffffffffffffffffffffff790 0xfe00000000000000000000000000 0x8610c20000000000000000000000 0x8000000000000000000000000060 := by
  exact walk_sound 103 _ _ _ _ 0x797203c50523366071f2e54e181e286204854c331e28f343831a8f1c3529a4a81a15305868868389ae1cccca85c386af6684d9c648489c34290b36444b10 0 (by decide +kernel) 111
private theorem h38 : ¬Fits 111 0x79fffffffffffffffffffffff790 0xfe00000000000000000000000000 0x8610000000000000000000000000 0x8010000000000000000000000060 := by
  exact walk_sound 103 _ _ _ _ 0x1a223a68798667899f3a3070a667c8232470d934629a0e1a304b2484903738386a83048f8d3c551181a304aa3e58d971a44e9a1a3da9118284344038e23183d2962674721286c78d14a8f183e6880a466c634243c4273a5100f46cc8903278f0c30d090d42cd1a21028487 0 (by decide +kernel) 111
private theorem h39 : ¬Fits 111 0x79ffffffffffffffffffffffff90 0xfe00000000000000000000000000 0x8610000000000000000000000000 0x8000000000000000000000000060 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h36
  · intro e0 bit; exact h37
  · intro e0 e1 bit; exact h38
private theorem h40 : ¬Fits 111 0x7dffffffffffffffffffffffff90 0xfe00000000000000000000000000 0x8610000000000000000000000000 0x8000000000000000000000000040 := by
  apply split (p:=106) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h39
private theorem h41 : ¬Fits 111 0x79fffffffffffffffffffffffb80 0xfffff80000000000000000000000 0x8200000000000000000000000020 0x8400000000000000000000000042 := by
  exact walk_sound 102 _ _ _ _ 0x68d50934a810883468a871880f0b3e708093c6db900e6d034262069e16d57953c3d3352450ea5167d19046d0a0f126999b2860c1d2ecce0e 0 (by decide +kernel) 111
private theorem h42 : ¬Fits 111 0x79fffffffffffffffffffffffb80 0xffe0000000000000000000000000 0x8220800000000000000000000020 0x8400000000000000000000000042 := by
  exact walk_sound 102 _ _ _ _ 0x179e1e60e8f1ab911538c4b8f1cc91133c6c60d465d814243c40c6878b2336bca101ea4a9446351b7664461e2abca0c20b8bb01a3859d305123424307083eb4b212eb0b0c1c456121c516965e3880b101d99c28491233e2038b4244cb3104c72124d099e28cd9375050d15442c8282a5cf1b1c30ca12078c941c2c7ae344cf1f108438d4e88ba1446cb0c588891a58548983a38ca43c40589 0 (by decide +kernel) 111
private theorem h43 : ¬Fits 111 0x79fffffffffffffffffffffffb80 0xffe0000000000000000000000000 0x8200000000000000000000000020 0x8421000000000000000000000042 := by
  exact walk_sound 102 _ _ _ _ 0x3464c56183a3cf9d225d71e268120d18d1211407890b106d090446c80b44846a162405880ed4f182c3ce1e6e4038b483cfa240403a062486881cc0f0f647888c5c789a31a685901cc9213428880c40789226e5070d10bcf9542785903c745a0644c60e5e78f8b48517151c35391363479b643470c101d924248cf1f1c2d0924a6072b3c41aa21071b131c1d01a2871910166db103a695a41a7909b2e6c5ae341c789 0 (by decide +kernel) 111
private theorem h44 : ¬Fits 111 0x79ffffffffffffffffffffffff80 0xffe0000000000000000000000000 0x8200000000000000000000000020 0x8400000000000000000000000042 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h41
  · intro e0 bit; exact h42
  · intro e0 e1 bit; exact h43
private theorem h45 : ¬Fits 111 0x71fffffffffffffffffffffffb80 0xfe3f800000000000000000000000 0x8a20000000000000000000000022 0x8400000000000000000000000052 := by
  exact walk_sound 101 _ _ _ _ 0x366c60b0f6090b9e6c444904250c1242449213a989911c2189a2c78f8d127cf104025332263441d2c7089932b1190181db34627c8096e4c918625060e6e64a1b6e586a56e4060f608491a38343a46e4883242490974e58610366cea26e7088b 0 (by decide +kernel) 111
private theorem h46 : ¬Fits 111 0x71fffffffffffffffffffffffb80 0xfe00000000000000000000000000 0x8a22880000000000000000000022 0x8400000000000000000000000052 := by
  exact walk_sound 101 _ _ _ _ 0x1a123624fa4102cea31e6ca902e7c38918cce923ecc80f484da121034fa12e75912265cf342e84e2328d4b9f123551b2c74e891a2c7a4667ca363054997341d2b724205b03a50d302c3109a308d2141e2c48e 0 (by decide +kernel) 111
private theorem h47 : ¬Fits 111 0x71fffffffffffffffffffffffb80 0xfe00000000000000000000000000 0x8a20000000000000000000000022 0x8421000000000000000000000052 := by
  exact walk_sound 101 _ _ _ _ 0x199e3849a22188469522d10221c412922e91013161d9202290fa06e2c90d6a7481e463461e4635033243058710d8f913670b92368891f166c80c106cb9c40d0a1346609924a5598d1820709 0 (by decide +kernel) 111
private theorem h48 : ¬Fits 111 0x71ffffffffffffffffffffffff80 0xfe00000000000000000000000000 0x8a20000000000000000000000022 0x8400000000000000000000000052 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h45
  · intro e0 bit; exact h46
  · intro e0 e1 bit; exact h47
private theorem h49 : ¬Fits 111 0x79ffffffffffffffffffffffff80 0xfe00000000000000000000000000 0x8a20000000000000000000000022 0x8400000000000000000000000042 := by
  apply split (p:=107) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h48
private theorem h50 : ¬Fits 111 0x71fffffffffffffffffffffffd80 0xfe7f000000000000000000000000 0x8200000000000000000000000030 0x8c40000000000000000000000046 := by
  exact walk_sound 101 _ _ _ _ 0x32363911e462c7b5425110c3e6c80b1a84a1742413113c70e10161cf20227598e26344302a3599a1ec8f931cc91923cdca0c16c8c96386078e3a7c99d624870c10c8e9638887083e84697624c70b366c79b624869b6e35b1016303aa38651336c389aa444d136243c9a3428840746c490c1a8d3a2628080a 0 (by decide +kernel) 111
private theorem h51 : ¬Fits 111 0x71fffffffffffffffffffffffd80 0xfe00000000000000000000000000 0x8241000000000000000000000030 0x8c40000000000000000000000046 := by
  exact walk_sound 101 _ _ _ _ 0x335e7c80c66946233e3088d68848243c3051f645868b6474a9f364061e3848eb4282c69a3e3903122311971e71a0f1c2d0aa26284323e5511e163901e228d91016319a02a88e0d1689a911e29495288059d623891b66499b43644c3644414a332b898b2230407 0 (by decide +kernel) 111
private theorem h52 : ¬Fits 111 0x71fffffffffffffffffffffffd80 0xfe00000000000000000000000000 0x8200000000000000000000000030 0x8c46200000000000000000000046 := by
  exact walk_sound 101 _ _ _ _ 0xc9a9b3468b123045a323a40720667898f5e788a322611900ea4b924a3d2a122b498f0e285b2646ca103e6489f224078e66548a01e84aa3304c41f4428c26283d0321e2038d6280916225cc2c2e288201a64f9346411991e2843130651242ea4a0f166cd103a7d88d242038c 0 (by decide +kernel) 111
private theorem h53 : ¬Fits 111 0x71ffffffffffffffffffffffff80 0xfe00000000000000000000000000 0x8200000000000000000000000030 0x8c40000000000000000000000046 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h50
  · intro e0 bit; exact h51
  · intro e0 e1 bit; exact h52
private theorem h54 : ¬Fits 111 0x79ffffffffffffffffffffffff80 0xfe00000000000000000000000000 0x8200000000000000000000000020 0x8c40000000000000000000000046 := by
  apply split (p:=107) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h53
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h55 : ¬Fits 111 0x79ffffffffffffffffffffffff90 0xfe00000000000000000000000000 0x8200000000000000000000000020 0x8400000000000000000000000042 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h44
  · intro e0 bit; exact h49
  · intro e0 e1 bit; exact h54
private theorem h56 : ¬Fits 111 0x7dffffffffffffffffffffffff90 0xfe00000000000000000000000000 0x8200000000000000000000000000 0x8400000000000000000000000042 := by
  apply split (p:=106) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h55
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h57 : ¬Fits 111 0x7dffffffffffffffffffffffffb0 0xfe00000000000000000000000000 0x8200000000000000000000000000 0x8000000000000000000000000040 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h31
  · intro e0 bit; exact h40
  · intro e0 e1 bit; exact h56
private theorem h58 : ¬Fits 111 0x7fffffffffffffffffffffffffb0 0xfe00000000000000000000000000 0x8200000000000000000000000000 0x8000000000000000000000000000 := by
  apply split (p:=105) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h57
private theorem h59 : ¬Fits 111 0x7ffffffffffffffffffffffffff0 0xfe00000000000000000000000000 0x8000000000000000000000000000 0x8000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h12
  · intro e0 bit; exact h58
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h60 : ¬Fits 111 0x6ffffffffffffffffffffffff760 0xffffffc000000000000000000000 0x9000000000000000000000000000 0x8000000000000000000000000008 := by
  exact walk_sound 104 _ _ _ _ 0x116c8c6ae40988255078dae303989526397aa429d23742c8e2a565531b5660ca44278d995670f1b4ab95a74490f96 0 (by decide +kernel) 111
private theorem h61 : ¬Fits 111 0x6ffffffffffffffffffffffff760 0xfffe000000000000000000000000 0x9012000000000000000000000000 0x8000000000000000000000000008 := by
  exact walk_sound 104 _ _ _ _ 0x2848cb21834430561570610b111720318975c8cea04450aa36e7cc3538451a71e748064280413565060946b88225cdca2c42bc78946bc9a548ad1850c2989b267971b2060b9e4cb0b8f60957145e6868e 0 (by decide +kernel) 111
private theorem h62 : ¬Fits 111 0x6ffffffffffffffffffffffff760 0xfffe000000000000000000000000 0x9000000000000000000000000000 0x8010000000000000000000000008 := by
  exact walk_sound 104 _ _ _ _ 0xdae30390174c60da2305060d4650c252a5c7a026d4a8d14687ac686c69d5a80693366cc324aa91132014e94688ca993e3cfa82e386143450e1f443942f28443283e58d9f1c3d097323829b606068a4045206387478a38d07b42034c3624d88a348b4d85189cb1c4a6522f3844f9e403cc205a5c62b367922e4250488 0 (by decide +kernel) 111
private theorem h63 : ¬Fits 111 0x6fffffffffffffffffffffffff60 0xfffe000000000000000000000000 0x9000000000000000000000000000 0x8000000000000000000000000008 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h60
  · intro e0 bit; exact h61
  · intro e0 e1 bit; exact h62
private theorem h64 : ¬Fits 111 0x6effffffffffffffffffffffff20 0xfffc000000000000000000000000 0x9120000000000000000000000000 0x8000000000000000000000000088 := by
  exact walk_sound 103 _ _ _ _ 0x169b205d099343c6114ab8bab4468bb63c605b14e50c1a224041a18c19a52e9523122506b0305911e10358211e75892201501c1055297245522d6e4828b308069e2a405a2624471b1e58a332ec4c8512a4e164a4901f3ad4b0f36a092d4a4db8b4a48b29227d19c1eac8aa6a6460a 0 (by decide +kernel) 111
private theorem h65 : ¬Fits 111 0x6cfffffffffffffffffffffffd20 0xff7f800000000000000000000000 0x9364800000000000000000000000 0x80000000000000000000000000c8 := by
  exact walk_sound 101 _ _ _ _ 0xf1d3ad1111322d4a33229a24228db1d1434e143c74b1c624da8e3c6d2331628690 0 (by decide +kernel) 111
private theorem h66 : ¬Fits 111 0x6cfffffffffffffffffffffffd20 0xff00000000000000000000000000 0x936db24000000000000000000000 0x80000000000000000000000000c8 := by
  exact walk_sound 101 _ _ _ _ 0xd5091367880b3a807241e6870b10d8e984ac488f466d914202029a3848e33282072062405a132c8a1136c49b4102c28a485c6aa685898e2c3443564d9b9e303da1f2688fa2323c90c 0 (by decide +kernel) 111
private theorem h67 : ¬Fits 111 0x6cfffffffffffffffffffffffd20 0xff00000000000000000000000000 0x9364800000000000000000000000 0x80400000000000000000000000c8 := by
  exact walk_sound 101 _ _ _ _ 0x688081d3844f3724287b3365921c186589414405b1384cc9c1a44d9d20819921a2cf211a79912188198f62d468b1421598229079b3a48db4202c72a447cf0b142cf321c4160d4c7500f40490991e312343c8929330d0919166cd161444405 0 (by decide +kernel) 111
private theorem h68 : ¬Fits 111 0x6cffffffffffffffffffffffff20 0xff00000000000000000000000000 0x9364800000000000000000000000 0x80000000000000000000000000c8 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h65
  · intro e0 bit; exact h66
  · intro e0 e1 bit; exact h67
private theorem h69 : ¬Fits 111 0x6effffffffffffffffffffffff20 0xff00000000000000000000000000 0x9364800000000000000000000000 0x8000000000000000000000000088 := by
  apply split (p:=105) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h68
private theorem h70 : ¬Fits 111 0x6cffffffffffffffffffffffff00 0xfff8000000000000000000000000 0x9120000000000000000000000048 0x820000000000000000000000008a := by
  exact walk_sound 101 _ _ _ _ 0xbd1925a80bb130350935860789187d71d2098d0e3ac488d107cc88406840948ccd9c1c51011308081b2c40aaa2c3c40c68d5090447c89f1e21b2546dca0e16dcd96386480d3c6c8216a40589487918d4434f9a202519e1cb1b8f1621b1d2a791911c751914c98b101a68d9732649306e6060a 0 (by decide +kernel) 111
private theorem h71 : ¬Fits 111 0x6cffffffffffffffffffffffff00 0xff00000000000000000000000000 0x95a900000000000000000000004a 0x820000000000000000000000008a := by
  exact walk_sound 101 _ _ _ _ 0x1ab0626c48a2264f9252312112c8451c68547ad1a8ce9d208493230305226a40c312ec850c1a7cd906edc60f1cc4f93387c4a0663058e2a80b2b28309a52ecc60f1a7908940c8a914c81a9d446d1942e806161e60db7262459062748206c5c89e1668f1244dc88e1229821187472418788182e2c7b14a6503724345313860e221c616921a2d11150547205841a0a1e30488 0 (by decide +kernel) 111
private theorem h72 : ¬Fits 111 0x6cffffffffffffffffffffffff00 0xff00000000000000000000000000 0x9120000000000000000000000048 0x861000000000000000000000008e := by
  exact walk_sound 101 _ _ _ _ 0x3164dda9c28c8e0c28c8d0b24c4f133a68817645460f66c0d121e890925054811142daa2227110f3e6c80b146d11444c49101898b1a38bcb1034787965e4c80c12b0f114080a905c90d1c6e5090d6a8099c3e40620664c69c403cf322a34e313c8858914b15095c68aa168487a03641031183c48b5c70aa526bc90c1a88d8d44bc98f1269a172ac4d32322c508 0 (by decide +kernel) 111
private theorem h73 : ¬Fits 111 0x6cffffffffffffffffffffffff20 0xff00000000000000000000000000 0x9120000000000000000000000048 0x820000000000000000000000008a := by
  apply split (p:=5) (by decide)
  · intro bit; exact h70
  · intro e0 bit; exact h71
  · intro e0 e1 bit; exact h72
private theorem h74 : ¬Fits 111 0x6effffffffffffffffffffffff20 0xff00000000000000000000000000 0x9120000000000000000000000000 0x820000000000000000000000008a := by
  apply split (p:=105) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h73
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h75 : ¬Fits 111 0x6effffffffffffffffffffffff60 0xff00000000000000000000000000 0x9120000000000000000000000000 0x8000000000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h64
  · intro e0 bit; exact h69
  · intro e0 e1 bit; exact h74
private theorem h76 : ¬Fits 111 0x6fffffffffffffffffffffffff60 0xff00000000000000000000000000 0x9120000000000000000000000000 0x8000000000000000000000000008 := by
  apply split (p:=104) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h75
private theorem h77 : ¬Fits 111 0x6effffffffffffffffffffffff00 0xffffe00000000000000000000000 0x9000000000000000000000000090 0x8100000000000000000000000008 := by
  exact walk_sound 102 _ _ _ _ 0xe353e491122c8c889368869b545c80c3e44d173e24b342e30bb034bdb921e21b1c1a78e142298e184ec491514990124230c2f2834e1e12809a72e246233e793222038d94525cf2e344db191c5cf321e492a45084b0b 0 (by decide +kernel) 111
private theorem h78 : ¬Fits 111 0x6effffffffffffffffffffffff00 0xfffc000000000000000000000000 0x9480000000000000000000000094 0x8100000000000000000000000008 := by
  exact walk_sound 102 _ _ _ _ 0xe161c7d70f1461a9e38d92911888918463cf1c1858e911c245b240692a22080c921480a9d2230b2a28c45901234eaf4448ea41680d8b12390a41681a12125513722286364054e1c2874d8f142db942e70b1418818951c24c373264e966e68688 0 (by decide +kernel) 111
private theorem h79 : ¬Fits 111 0x6effffffffffffffffffffffff00 0xfffc000000000000000000000000 0x9000000000000000000000000090 0x8508000000000000000000000008 := by
  exact walk_sound 102 _ _ _ _ 0xcb568dd0b440485202ecc90f5a70b1a324858d5678c1a304c515448131524346253a54b21283519a5054710306099e3840f2022210b124298b26e58609 0 (by decide +kernel) 111
private theorem h80 : ¬Fits 111 0x6effffffffffffffffffffffff20 0xfffc000000000000000000000000 0x9000000000000000000000000090 0x8100000000000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h77
  · intro e0 bit; exact h78
  · intro e0 e1 bit; exact h79
private theorem h81 : ¬Fits 111 0x6cffffffffffffffffffffffff00 0xfff8000000000000000000000000 0x9240000000000000000000000092 0x8100000000000000000000000048 := by
  exact walk_sound 101 _ _ _ _ 0x181d1c70e0e1a7492c304051e4020f9632205306480e8d2888a174640d9a1a699111c2059030d0e172e48d1b5a4c68a6454b1e1e88b0d1485992162061d5e88933467db8b143909f1094b8e16819901435b212aa079d40d080d14a079d427468a427051e485470b105ce193c68bb26e60609 0 (by decide +kernel) 111
private theorem h82 : ¬Fits 111 0x68fffffffffffffffffffffffe00 0xffff000000000000000000000000 0x96d2000000000000000000000096 0x8100000000000000000000000068 := by
  exact walk_sound 99 _ _ _ _ 0x6a8051b188861d462871a425d03720287b73a5cfa018595951a28f372494e26462c709 0 (by decide +kernel) 111
private theorem h83 : ¬Fits 111 0x68fffffffffffffffffffffffe00 0xff00000000000000000000000000 0x96d6d20000000000000000000096 0x8100000000000000000000000068 := by
  exact walk_sound 99 _ _ _ _ 0x18a22a6108f4269911243109d247198f1451996662c70d38787a0644491b667d89b384cd354850e9d3e5450d62987951aa0895463071a3660f371e30809 0 (by decide +kernel) 111
private theorem h84 : ¬Fits 111 0x68fffffffffffffffffffffffe00 0xff00000000000000000000000000 0x96d2000000000000000000000096 0x8181000000000000000000000068 := by
  exact walk_sound 99 _ _ _ _ 0x5ed9ab438399922c34a1a2a7908d18b502044345953844e201a38d1d24899921a2caa038b8a8d1490d154a5c710327881e623860d42745a21e6c58c48d46331c3451138b090a5e491145658518565998a1838589 0 (by decide +kernel) 111
private theorem h85 : ¬Fits 111 0x68ffffffffffffffffffffffff00 0xff00000000000000000000000000 0x96d2000000000000000000000096 0x8100000000000000000000000068 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h82
  · intro e0 bit; exact h83
  · intro e0 e1 bit; exact h84
private theorem h86 : ¬Fits 111 0x6cffffffffffffffffffffffff00 0xff00000000000000000000000000 0x96d2000000000000000000000096 0x8100000000000000000000000048 := by
  apply split (p:=106) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h85
private theorem h87 : ¬Fits 111 0x6cffffffffffffffffffffffff00 0xff00000000000000000000000000 0x9240000000000000000000000092 0x850800000000000000000000004a := by
  exact walk_sound 101 _ _ _ _ 0xccb9d1c38e211a558972c5908e2488a3226345b03658c982e2db962e7599216287b4388880f2e8461b664878d4654b9f2894f1232c4a0f182843246808b62a5092730446b14240e9f1c34d9f1c698961e2841c18749a334c498e1a8cd312a3cdb326c5b8818285b15c6c80d566c91d324058a6a58811442903724347a11e6918e42350991e2999f2275794247d3334040609 0 (by decide +kernel) 111
private theorem h88 : ¬Fits 111 0x6cffffffffffffffffffffffff20 0xff00000000000000000000000000 0x9240000000000000000000000092 0x8100000000000000000000000048 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h81
  · intro e0 bit; exact h86
  · intro e0 e1 bit; exact h87
private theorem h89 : ¬Fits 111 0x6effffffffffffffffffffffff20 0xff00000000000000000000000000 0x9240000000000000000000000092 0x8100000000000000000000000008 := by
  apply split (p:=105) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h88
private theorem h90 : ¬Fits 111 0x6effffffffffffffffffffffff20 0xff00000000000000000000000000 0x9000000000000000000000000090 0x8304000000000000000000000008 := by
  exact walk_sound 103 _ _ _ _ 0x6860fa43accf8e3c6c71128d0e9720dd83538447b33250c9f222d99b28787b5164472b4c50e9b1644f1b309149422386b36c88b940a25a1e2a358a12071b121c313182e94f14443db93202d91c288c89d42311322c3c71b4244cac2a392316e3dab61a305883ad0f8f388461b68848883c75baa225c8252a792af1c51237247c9af243c29f68505a32c7c7a9384468a 0 (by decide +kernel) 111
private theorem h91 : ¬Fits 111 0x6effffffffffffffffffffffff60 0xff00000000000000000000000000 0x9000000000000000000000000090 0x8100000000000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h80
  · intro e0 bit; exact h89
  · intro e0 e1 bit; exact h90
private theorem h92 : ¬Fits 111 0x6fffffffffffffffffffffffff60 0xff00000000000000000000000000 0x9000000000000000000000000000 0x8100000000000000000000000008 := by
  apply split (p:=104) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h91
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h93 : ¬Fits 111 0x6fffffffffffffffffffffffffe0 0xff00000000000000000000000000 0x9000000000000000000000000000 0x8000000000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h63
  · intro e0 bit; exact h76
  · intro e0 e1 bit; exact h92
private theorem h94 : ¬Fits 111 0x6effffffffffffffffffffffff00 0xf7ffbc0000000000000000000000 0x9900000000000000000000000000 0x8000000000000000000000000088 := by
  exact walk_sound 102 _ _ _ _ 0x191a24590106888cad2434716326118a36bc911107120b328852162408a330d4aaf34204a8404cd9c1e50da31e6d70f264128d54512ad2855a1b38594b028496b068dcc0c 0 (by decide +kernel) 111
private theorem h95 : ¬Fits 111 0x6effffffffffffffffffffffff00 0xf7ef000000000000000000000000 0x9b64000000000000000000000000 0x8000000000000000000000000088 := by
  exact walk_sound 102 _ _ _ _ 0x6b65050c0e4c38b9f404879f20650144041296263452c4460fb12c4511a445c8995c6d12e3e28689 0 (by decide +kernel) 111
private theorem h96 : ¬Fits 111 0x6effffffffffffffffffffffff00 0xf7ef000000000000000000000000 0x9900000000000000000000000000 0x820000000000000000000000008a := by
  exact walk_sound 102 _ _ _ _ 0x336a6cb8f668c824363458c4844c9b423059e3830c25283480a665cb23207908a30c8b0d187530a34c8a0e3a5c7321e3058832c98b7368070f3e38da2205521d623850b188471c42888153258bae282c421403879d38d8610143529230848994a40db4202c5373240db51a391b4222c423246101f1444e1d146929620351b440659186478789 0 (by decide +kernel) 111
private theorem h97 : ¬Fits 111 0x6effffffffffffffffffffffff40 0xf7ef000000000000000000000000 0x9900000000000000000000000000 0x8000000000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h94
  · intro e0 bit; exact h95
  · intro e0 e1 bit; exact h96
private theorem h98 : ¬Fits 111 0x6effffffffffffffffffffffff40 0xf1e0000000000000000000000000 0x9dc8000000000000000000000000 0x8000000000000000000000000088 := by
  exact walk_sound 103 _ _ _ _ 0x61b3c8030a3e8050d362830b4849719145990a5c3068e4ac8a906a60c1a2e9cb1936c0a121eacd11368889042616912a484236c8c9ab305cd371e345b0384d1ad265041f3e4919968507a0422ce301e44b9936714342820609 0 (by decide +kernel) 111
private theorem h99 : ¬Fits 111 0x6efffffffffffffffffffffffb40 0xf1fc780000000000000000000000 0x9900000000000000000000000000 0x840000000000000000000000008c := by
  exact walk_sound 102 _ _ _ _ 0x1a9b28810091c7d110426c58842dc789188881a443d1914c5870c2c88732303cd3518cc7891619b202874b951c30d1c2a89b9316194902a8928c4270986426cba34a5078b10c90a348204985a5461e4624c322a392a7648098d 0 (by decide +kernel) 111
private theorem h100 : ¬Fits 111 0x6efffffffffffffffffffffffb40 0xf1e0000000000000000000000000 0x9926400000000000000000000000 0x840000000000000000000000008c := by
  exact walk_sound 102 _ _ _ _ 0x181e2280f8f20cce90427860d10d1013487840c4831a911a2d89330713101668e1532c080d107c8153cbc811187d53426d8d1f205501130311123474aa2684440b1ca12133a8c40d4080320625058e5a58c9d5a5081a3c3d9372220609 0 (by decide +kernel) 111
private theorem h101 : ¬Fits 111 0x6efffffffffffffffffffffffb40 0xf1e0000000000000000000000000 0x9900000000000000000000000000 0x842100000000000000000000008c := by
  exact walk_sound 102 _ _ _ _ 0xc8b9c40b8e95347c709646499c462460f608489c3e486b53c44eb428304b34240a093a61711183c5af3a3971b249070c166918f3e6088c1adce0f3e7088c42d898e12dd1126e6cb9b364c70b6484c173a504a146dc70d1821bb43678a106870a1d384060b6468a1d442c612485d91420384a42860f913c8c61a684c48d4480496645069b6441a0f182c406 0 (by decide +kernel) 111
private theorem h102 : ¬Fits 111 0x6effffffffffffffffffffffff40 0xf1e0000000000000000000000000 0x9900000000000000000000000000 0x840000000000000000000000008c := by
  apply split (p:=10) (by decide)
  · intro bit; exact h99
  · intro e0 bit; exact h100
  · intro e0 e1 bit; exact h101
private theorem h103 : ¬Fits 111 0x6effffffffffffffffffffffff60 0xf1e0000000000000000000000000 0x9900000000000000000000000000 0x8000000000000000000000000088 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h97
  · intro e0 bit; exact h98
  · intro e0 e1 bit; exact h102
private theorem h104 : ¬Fits 111 0x6fffffffffffffffffffffffff60 0xf1e0000000000000000000000000 0x9900000000000000000000000000 0x8000000000000000000000000008 := by
  apply split (p:=104) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h103
private theorem h105 : ¬Fits 111 0x6ffffffffffffffffffffffff760 0xf01e000000000000000000000000 0x9932000000000000000000000000 0x8000000000000000000000000008 := by
  exact walk_sound 104 _ _ _ _ 0x178c1ad060d60d5a1822910861a2443318bcd175064e1b1aa8f954898c9814415965c3562436b488a32ccc245a49989142029a363ceb02640e8660155b70c28d976c44fad2078dab343460e 0 (by decide +kernel) 111
private theorem h106 : ¬Fits 111 0x6ffffffffffffffffffffffff760 0xf000000000000000000000000000 0x9933264000000000000000000000 0x8000000000000000000000000008 := by
  exact walk_sound 104 _ _ _ _ 0x234651b2422913946a4c9244e416942e497b756d181c3260b345eb0a09585db304a3558c5664b15 0 (by decide +kernel) 111
private theorem h107 : ¬Fits 111 0x6ffffffffffffffffffffffff760 0xf000000000000000000000000000 0x9932000000000000000000000000 0x8010000000000000000000000008 := by
  exact walk_sound 104 _ _ _ _ 0xd949b2434f8f3468d8f2038cae304529136409084445825207ca94247d2144ad49921024b9a2a88daa1c4079c48492b5224c415329481b6c4091d6ac0b963c2048a 0 (by decide +kernel) 111
private theorem h108 : ¬Fits 111 0x6fffffffffffffffffffffffff60 0xf000000000000000000000000000 0x9932000000000000000000000000 0x8000000000000000000000000008 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h105
  · intro e0 bit; exact h106
  · intro e0 e1 bit; exact h107
private theorem h109 : ¬Fits 111 0x6effffffffffffffffffffffff00 0xf0000000000000000000000000f0 0x9fff200000000000000000000000 0x8100000000000000000000000008 := by
  exact walk_sound 102 _ _ _ _ 0x6a6c81e3e287263e8c71f2888b8e123551c308889f1230ea01c65a91203c4272e60f2e344cfb54885aa12265b0e24595af6cd8e1018cce9438708081a64e1344689083a744371e3470b 0 (by decide +kernel) 111
private theorem h110 : ¬Fits 111 0x6effffffffffffffffffffffff00 0xf0000000000000000000000000f0 0x9dc8000000000000000000000000 0x8304000000000000000000000008 := by
  exact walk_sound 102 _ _ _ _ 0x365878a0a3ad109116818a12651097565058d606c734404c7b2403cf36244050c6a68a203c309231e650112085bb61c30588586c9a14038a1b4240f361c3c51e42391166e4451f6249bb61a305b7445101d2028c1d24558141a8da8f10859106a347312c28f2f242d814307d08a1e6191640b490a207910f40b8a0e40dc79a30b910d1420609 0 (by decide +kernel) 111
private theorem h111 : ¬Fits 111 0x6effffffffffffffffffffffff40 0xf0000000000000000000000000f0 0x9dc8000000000000000000000000 0x8100000000000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h109
  · intro e0 e1 bit; exact h110
private theorem h112 : ¬Fits 111 0x6effffffffffffffffffffffff00 0xf0000000000000000000000000f0 0x9b64000000000000000000000000 0x8508000000000000000000000008 := by
  exact walk_sound 102 _ _ _ _ 0x6a94c151a7592020215a42470c0e1e75a8f14a0f933a9880d4461316203cd2c2a2d924285469c3ac8809167900d3c7c70948d898b107ce0e44c8a0d4a8da8e3e9d222162451d42411b71e2d1b02460cae442868c 0 (by decide +kernel) 111
private theorem h113 : ¬Fits 111 0x6effffffffffffffffffffffff00 0xf0000000000000000000000000f0 0x9900000000000000000000000000 0x871c200000000000000000000008 := by
  exact walk_sound 102 _ _ _ _ 0x6ed592222a19a120514242c68d9628c8f12306ca8a645c99c6a38a091ed8f903e6c61134849a0364c40d648099f383842344c891012d9918223520f2a8098e4850ba41e91b912025aa2204521d544c70f3e8079960507203231b8f142440b 0 (by decide +kernel) 111
private theorem h114 : ¬Fits 111 0x6effffffffffffffffffffffff40 0xf0000000000000000000000000f0 0x9900000000000000000000000000 0x8508000000000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h112
  · intro e0 e1 bit; exact h113
private theorem h115 : ¬Fits 111 0x6effffffffffffffffffffffff60 0xf0000000000000000000000000f0 0x9900000000000000000000000000 0x8100000000000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h111
  · intro e0 e1 bit; exact h114
private theorem h116 : ¬Fits 111 0x6fffffffffffffffffffffffff60 0xf000000000000000000000000000 0x9900000000000000000000000000 0x8100000000000000000000000008 := by
  apply split (p:=104) (by decide)
  · intro bit; exact h115
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h117 : ¬Fits 111 0x6fffffffffffffffffffffffffe0 0xf000000000000000000000000000 0x9900000000000000000000000000 0x8000000000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h104
  · intro e0 bit; exact h108
  · intro e0 e1 bit; exact h116
private theorem h118 : ¬Fits 111 0x6ffffffffffffffffffffffffec0 0xf7f7800000000000000000000000 0x9000000000000000000000000000 0x8800000000000000000000000008 := by
  exact walk_sound 104 _ _ _ _ 0x1b6a6c7993634f9a121c8282e51120269d0a248589071888717483cfb22a48f2818595991e79229423838b6cd4f210e415982e6db911c2d81730846a2303859e3e2d029263c48c4c70b203e2c8a2422cfb3243c6194648fb32630aa03cccf8d12194ac2e65a922cb16174ad48944880d9e6a7ca8a 0 (by decide +kernel) 111
private theorem h119 : ¬Fits 111 0x6f7ffffffffffffffffffffffe40 0xf7ef000000000000000000000000 0x9090000000000000000000000000 0x8800000000000000000000000118 := by
  exact walk_sound 102 _ _ _ _ 0x333638ea0243c48d3484a226e4862e404d71218897111a245b63454d982434f1f1a898921824f1d3070e97646458a6e8c6191cd8a13449058f24d13943e3919722304b13c50e9d3c3c6233254fb71c4468a6cd53114038f176e508896c7528e34c490f14dcf9f1a916b71c28d9d288d0a94454586 0 (by decide +kernel) 111
private theorem h120 : ¬Fits 111 0x6f7ffffffffffffffffffffffe40 0xf780000000000000000000000000 0x91b1200000000000000000000000 0x8800000000000000000000000118 := by
  exact walk_sound 102 _ _ _ _ 0x34428c690327c69d624860e6c58b9a3a4889e3e30cb02c405a72e1989a2a75a121c78e124ac098f1660f8b3ec87903ac08b06a306a024b4b8d0c25817268481e3e4ce3024383173a40f341c18f3028cc30f168d0b02a3991a3440a363a54d9b2c2d3903470b96187c72430403091ad91123c78b8e6880ba46a506092e7c99d6c5069748459b7243830a 0 (by decide +kernel) 111
private theorem h121 : ¬Fits 111 0x6f7ffffffffffffffffffffffe40 0xf780000000000000000000000000 0x9090000000000000000000000000 0x891000000000000000000000011a := by
  exact walk_sound 102 _ _ _ _ 0x31409909a6074a9e423c68b60949954448c9a2065b1624304b44645113605488e6e6889b605071c3239b0d182c5315464a0d3e6ca102e8481d664869c3c491b1264048c6658a21228da121c7cf0d3ec4a0c42c121e1624506 0 (by decide +kernel) 111
private theorem h122 : ¬Fits 111 0x6f7ffffffffffffffffffffffec0 0xf780000000000000000000000000 0x9090000000000000000000000000 0x8800000000000000000000000118 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h119
  · intro e0 bit; exact h120
  · intro e0 e1 bit; exact h121
private theorem h123 : ¬Fits 111 0x6ffffffffffffffffffffffffec0 0xf780000000000000000000000000 0x9090000000000000000000000000 0x8800000000000000000000000008 := by
  apply split (p:=103) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h122
private theorem h124 : ¬Fits 111 0x6f7ffffffffffffffffffffffe40 0xf7ef000000000000000000000000 0x9000000000000000000000000120 0x8888000000000000000000000008 := by
  exact walk_sound 102 _ _ _ _ 0x343834d9d223cca1246cc1420393922a8c8a41870aac28405b52e40e1f1e2d1b524385065054c1d3c3853044652952234cb33070f0a52bc90b6a5c609 0 (by decide +kernel) 111
private theorem h125 : ¬Fits 111 0x6f7ffffffffffffffffffffffe40 0xf780000000000000000000000000 0x9120000000000000000000000122 0x8888000000000000000000000008 := by
  exact walk_sound 102 _ _ _ _ 0xc0d1c44c4d92443591c169110b1a4582526711101e7cf0c2aa4a101c29a2120cce1432c880f1cdcf9338d480c3ec488f16246b56254b8b627499c284c50e688489e38405a3462ccb1263850c5e7889c404071b3a40fb2283c59a3048d312c44f3126b9a8c16297223279b921680e0b6e4068964bc8171ab4c9516c8a9634d4a101cb8f134cdc90e38648235e4870b148cfa216658951c78e8b3ad4a1042797a01430486 0 (by decide +kernel) 111
private theorem h126 : ¬Fits 111 0x6f7ffffffffffffffffffffffe40 0xf780000000000000000000000000 0x9000000000000000000000000120 0x8999100000000000000000000008 := by
  exact walk_sound 102 _ _ _ _ 0x90ca14881a9e26c89973078f86163c8986a787176a5469062c0d931cccf8e4a7898b1ac4e922e7490e4065916242c530464ce9a2039aa020699101a2ce20166d9921c907b524245064a60a141e648354450f15243851d3448e1c2235335264048c 0 (by decide +kernel) 111
private theorem h127 : ¬Fits 111 0x6f7ffffffffffffffffffffffec0 0xf780000000000000000000000000 0x9000000000000000000000000120 0x8888000000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h124
  · intro e0 bit; exact h125
  · intro e0 e1 bit; exact h126
private theorem h128 : ¬Fits 111 0x6ffffffffffffffffffffffffec0 0xf780000000000000000000000000 0x9000000000000000000000000000 0x8888000000000000000000000008 := by
  apply split (p:=103) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h127
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h129 : ¬Fits 111 0x6fffffffffffffffffffffffffc0 0xf780000000000000000000000000 0x9000000000000000000000000000 0x8800000000000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h118
  · intro e0 bit; exact h123
  · intro e0 e1 bit; exact h128
private theorem h130 : ¬Fits 111 0x6f7ffffffffffffffffffffffe80 0xf3f3c00000000000000000000000 0x9480000000000000000000000000 0x8800000000000000000000000118 := by
  exact walk_sound 102 _ _ _ _ 0x6c848b43458f9b202462f4048f9f1a3101a287589218243a42058f913e7c39a625068934dc921624d9071e3051e687c8203a34d361a288b7385cbad2c44a133e75b91127d90f141c62b2a5118c4080f0e1470f1048c490e12a4c97288c809446da121a610226e7c88b 0 (by decide +kernel) 111
private theorem h131 : ¬Fits 111 0x6f7ffffffffffffffffffffffe80 0xf0f0000000000000000000000000 0x96d2000000000000000000000000 0x8800000000000000000000000118 := by
  exact walk_sound 102 _ _ _ _ 0x4ea4fa34880a1722686896474796607070a4e5c8982e5491e405d23724286074e60b132c747a13040ba52a44737405d03722313124c54699524d8891c2838b 0 (by decide +kernel) 111
private theorem h132 : ¬Fits 111 0x6f7ffffffffffffffffffffffe80 0xf0f0000000000000000000000000 0x9480000000000000000000000000 0x8a2000000000000000000000011c := by
  exact walk_sound 102 _ _ _ _ 0x188f428cd304050e1d1e25212308c88d62809a34238d1a2861613183c5326a908162860fae24307a03c38cb12430fb718d470d142d923424969b2c7cf891a31b992e68f1218891b71e3459b4a58fb72431a9f1c90d891a8500d36c48091675b0e34c89372c3c507 0 (by decide +kernel) 111
private theorem h133 : ¬Fits 111 0x6f7ffffffffffffffffffffffec0 0xf0f0000000000000000000000000 0x9480000000000000000000000000 0x8800000000000000000000000118 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h130
  · intro e0 bit; exact h131
  · intro e0 e1 bit; exact h132
private theorem h134 : ¬Fits 111 0x6ffffffffffffffffffffffffec0 0xf0f0000000000000000000000000 0x9480000000000000000000000000 0x8800000000000000000000000008 := by
  apply split (p:=103) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h133
private theorem h135 : ¬Fits 111 0x6ffffffffffffffffffffffffec0 0xf000000000000000000000000000 0x9494800000000000000000000000 0x8800000000000000000000000008 := by
  exact walk_sound 104 _ _ _ _ 0xd9a90349c58f5c74d2530a0b8b1438b1a266189520859163acc80a163151d3258da7325ceb3328d6142c694152c5979128611313c689906c78a19324438b5cd9193406ca86307099d4e5490714dcc9336cc8923a88a1e624c7064680b292a4cdb41e91a10181c48d 0 (by decide +kernel) 111
private theorem h136 : ¬Fits 111 0x6ffffffffffffffffffffffffec0 0xf000000000000000000000000000 0x9480000000000000000000000000 0x8888000000000000000000000008 := by
  exact walk_sound 104 _ _ _ _ 0x84fa544d4b922a98d1368708243a247946c848b63a40a192e2c6272e5100b38b8b1012c999a202d918248d0911ac9a9f207da142230535484ca8e5a68a16285448d2a709a02aa0a092030e343e4510b364872046807236a48689141999d1e591931ab4b992ea8b121ca90944280490525cc1b6a48724328cb0e122831f2264f16447868a6c407a92a5cbab28411b76c4049e6c48ba62cd86091418587 0 (by decide +kernel) 111
private theorem h137 : ¬Fits 111 0x6fffffffffffffffffffffffffc0 0xf000000000000000000000000000 0x9480000000000000000000000000 0x8800000000000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h134
  · intro e0 bit; exact h135
  · intro e0 e1 bit; exact h136
private theorem h138 : ¬Fits 111 0x6fbffffffffffffffffffffffd80 0xf3f9e00000000000000000000000 0x9000000000000000000000000240 0x8c40000000000000000000000008 := by
  exact walk_sound 102 _ _ _ _ 0x159b2264f10249461a4628e2d2a386b03a510b22a3929c2238f995e3080d10d122224ccf1328cc9901a8899548351201c2cca3207d9101e3042f3658e9c1a3921e10717921c2d6102a84c0b1c7db9138c490b1a7ce8e3c787af30305183e50f9f1a20ba01a89394202da1b2870f14188910d3acc80c14788312a48e9d14c5b8c1a21aa5326589a6470707 0 (by decide +kernel) 111
private theorem h139 : ¬Fits 111 0x6fbffffffffffffffffffffffd80 0xf3c0000000000000000000000000 0x9000000000000000000000000240 0x8c46200000000000000000000008 := by
  exact walk_sound 102 _ _ _ _ 0x7b520613913468b995e8cf8f6a9471c3e3838c5e68a1f3c4c6313a4d0b122383884a64b1248458173488d1110286b3605ca0d4438ca41a74e8d103179a2894f131e7118f3ac098c10297972878e8a26790913cd9a8f1431a9b228cd901a78d8c44c088f142039c649089c6c5481f3840fb2243878b 0 (by decide +kernel) 111
private theorem h140 : ¬Fits 111 0x6fbfffffffffffffffffffffff80 0xf3c0000000000000000000000000 0x9000000000000000000000000240 0x8c40000000000000000000000008 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h138
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h139
private theorem h141 : ¬Fits 111 0x6fffffffffffffffffffffffff80 0xf3c0000000000000000000000000 0x9000000000000000000000000000 0x8c40000000000000000000000008 := by
  apply split (p:=102) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h140
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h142 : ¬Fits 111 0x6fffffffffffffffffffffffff80 0xf000000000000000000000000000 0x9240000000000000000000000000 0x8c40000000000000000000000008 := by
  exact walk_sound 104 _ _ _ _ 0xd4fa544aca153258a1214dcf8d488108a1c4db2322d4d903468a8d16ac914404491438553171c2c5096a7c81c3c407b62c50c972c31015465c7091a8c7174251013445c78c4884f0f3cd878e12284353e3d794267c60e5e74aa1304878a4234ca0265471c3cd870a1274e8a38d4790182d03642510203a4461f42310b7223c5b63c9cf123e752a25ad908f447488c2a24407 0 (by decide +kernel) 111
private theorem h143 : ¬Fits 111 0x6ffffffffffffffffffffffffe80 0xf0f0000000000000000000000000 0x9000000000000000000000000000 0x8e71000000000000000000000008 := by
  exact walk_sound 103 _ _ _ _ 0x524cc9c3ea50144c887096e9081c344870b5074aa23c4469c4234dac263878a546c8a2363492f3c5cd3028385b5405cf956e386a368499371e2c607 0 (by decide +kernel) 111
private theorem h144 : ¬Fits 111 0x6ffffffffffffffffffffffffe80 0xf000000000000000000000000000 0x9090000000000000000000000000 0x8e71000000000000000000000008 := by
  exact walk_sound 103 _ _ _ _ 0x6c99ba522719a22484f8d182da992874e902280f914475911182c535404911f1a3c69c4441036283c520206510d40c8a0e38cca995641a8e1a30389 0 (by decide +kernel) 111
private theorem h145 : ¬Fits 111 0x6ffffffffffffffffffffffffe80 0xf000000000000000000000000000 0x9000000000000000000000000000 0x8eff710000000000000000000008 := by
  exact walk_sound 103 _ _ _ _ 0x1a6adda2d2e70d2c265891d3654c2464c4c171a70e0d4a6880a1c6108d407c38a466d8951e2db9c1c68f121e80699424cf9c261c5373a48f1e263db953289614201c48c 0 (by decide +kernel) 111
private theorem h146 : ¬Fits 111 0x6fffffffffffffffffffffffff80 0xf000000000000000000000000000 0x9000000000000000000000000000 0x8e71000000000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h143
  · intro e0 bit; exact h144
  · intro e0 e1 bit; exact h145
private theorem h147 : ¬Fits 111 0x6fffffffffffffffffffffffffc0 0xf000000000000000000000000000 0x9000000000000000000000000000 0x8c40000000000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h141
  · intro e0 bit; exact h142
  · intro e0 e1 bit; exact h146
private theorem h148 : ¬Fits 111 0x6fffffffffffffffffffffffffe0 0xf000000000000000000000000000 0x9000000000000000000000000000 0x8800000000000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h129
  · intro e0 bit; exact h137
  · intro e0 e1 bit; exact h147
private theorem h149 : ¬Fits 111 0x6ffffffffffffffffffffffffff0 0xf000000000000000000000000000 0x9000000000000000000000000000 0x8000000000000000000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h93
  · intro e0 bit; exact h117
  · intro e0 e1 bit; exact h148
private theorem h150 : ¬Fits 111 0x7ffffffffffffffffffffffffff0 0xf000000000000000000000000000 0x9000000000000000000000000000 0x8000000000000000000000000000 := by
  apply split (p:=108) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h149
private theorem h151 : ¬Fits 111 0x7ffffffffffffffffffffffffff8 0xf000000000000000000000000000 0x8000000000000000000000000000 0x8000000000000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h59
  · intro e0 bit; exact h150
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h152 : ¬Fits 111 0x7ffffffffffffffffffffffffbc0 0xdffffb0000000000000000000000 0xa000000000000000000000000000 0x8000000000000000000000000000 := by
  exact walk_sound 105 _ _ _ _ 0x449b1427062b366500e36811354841122546c3b256c9021382cc2f623119e1248e2e6c5d09f1a94bad5680ba31a64bad565d61816952b33868aac3e34e9f6aacaa26e2cb1a3260dac3ac922552ad3235eb59211ec8f94 0 (by decide +kernel) 111
private theorem h153 : ¬Fits 111 0x7fd7ffffffffffffffffffffebc0 0xdfedfec000000000000000000000 0xa028000000000000000000000000 0x8000000000000000000000001400 := by
  exact walk_sound 102 _ _ _ _ 0x353a5d01e2024f9f1c85b0f12211a3107da92126ccb340345b334592a326a4a0e167081e1a3d2966a2c909369449d3e404276c4069a422cf976a5458d5275aa2241969c28797952488e1130b889312c8d9c0c8189024611275cd48895074ea33e54d0e5eb0fa35284987 0 (by decide +kernel) 111
private theorem h154 : ¬Fits 111 0x7fd7ffffffffffffffffffffebc0 0xdfec000000000000000000000000 0xa02a028000000000000000000000 0x8000000000000000000000001400 := by
  exact walk_sound 102 _ _ _ _ 0xd0f0732bc90d3cacf0d3670333641c6891064f07246c31d683448834712b1667d6203e616a1347081b2cbd89b4c68fa45258c0e 0 (by decide +kernel) 111
private theorem h155 : ¬Fits 111 0x7fd7fffffffffffffffffffffbc0 0xdfec000000000000000000000000 0xa028000000000000000000000000 0x8000000000000000000000001400 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h153
  · intro e0 bit; exact h154
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h156 : ¬Fits 111 0x7ff7fffffffffffffffffffffbc0 0xdfec000000000000000000000000 0xa028000000000000000000000000 0x8000000000000000000000001000 := by
  apply split (p:=101) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h155
private theorem h157 : ¬Fits 111 0x7ffffffffffffffffffffffffbc0 0xdfec000000000000000000000000 0xa028000000000000000000000000 0x8000000000000000000000000000 := by
  apply split (p:=99) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h156
private theorem h158 : ¬Fits 111 0x7fdffffffffffffffffffffffac0 0xdfffec0000000000000000000000 0xa000000000000000000000000500 0x8020000000000000000000000000 := by
  exact walk_sound 103 _ _ _ _ 0x5884a94464d31a3290a91241cd193644eaa2a4c4ad4248f1c3e3839f3a194301c4079c4038caf223cca11891b12286128e3cbcd871a6d7a052c4f143e65025284091f389861738917903a6060e4aa47994e84b0b 0 (by decide +kernel) 111
private theorem h159 : ¬Fits 111 0x7fdffffffffffffffffffffffac0 0xdfec000000000000000000000000 0xa000000000000000000000000500 0x80a0200000000000000000000000 := by
  exact walk_sound 103 _ _ _ _ 0x74bb332709ae443d99f1a7589e4abce1024dd6172425895281d91e64d478d426d118666d79a2c7d11d665870c523058d5ad579f3838d9c3484b201c48f953c74e183298bb71e990b30e48806 0 (by decide +kernel) 111
private theorem h160 : ¬Fits 111 0x7fdffffffffffffffffffffffbc0 0xdfec000000000000000000000000 0xa000000000000000000000000500 0x8020000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h158
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h159
private theorem h161 : ¬Fits 111 0x7ffffffffffffffffffffffffbc0 0xdfec000000000000000000000000 0xa000000000000000000000000000 0x8020000000000000000000000000 := by
  apply split (p:=101) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h160
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h162 : ¬Fits 111 0x7fffffffffffffffffffffffffc0 0xdfec000000000000000000000000 0xa000000000000000000000000000 0x8000000000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h152
  · intro e0 bit; exact h157
  · intro e0 e1 bit; exact h161
private theorem h163 : ¬Fits 111 0x7afffffffffffffffffffffffe40 0xddffbb0000000000000000000000 0xa500000000000000000000000000 0x80000000000000000000000000a0 := by
  exact walk_sound 102 _ _ _ _ 0x698a1287d28a38cc88c127ce8f3edc6111cc4f8c36d899146ccb0942719156e6c5863ac50964c7d9922850a965ad0c233ecd09256d0d0d 0 (by decide +kernel) 111
private theorem h164 : ¬Fits 111 0x7afffffffffffffffffffffffe40 0xddbb000000000000000000000000 0xa5a5000000000000000000000000 0x80000000000000000000000000a0 := by
  exact walk_sound 102 _ _ _ _ 0x1e6ad8a131cb0b104a3879e1e68e8d38c0a11186591e248d8191a70d142a7d1ab423478a 0 (by decide +kernel) 111
private theorem h165 : ¬Fits 111 0x7afffffffffffffffffffffffe40 0xddbb000000000000000000000000 0xa500000000000000000000000000 0x80800000000000000000000000a0 := by
  exact walk_sound 102 _ _ _ _ 0x303c7450f286c91b424050d30749243e5059e362d0b7203450c6cd0e122a7c8a5304079c3244cb32434e1d668c70c12d0e154c78b1e1c2509e1879b931641a2424c0d963cd8b0b125c99c40bcb0942dca0a1860c1b2664c946668686 0 (by decide +kernel) 111
private theorem h166 : ¬Fits 111 0x7affffffffffffffffffffffff40 0xddbb000000000000000000000000 0xa500000000000000000000000000 0x80000000000000000000000000a0 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h163
  · intro e0 bit; exact h164
  · intro e0 e1 bit; exact h165
private theorem h167 : ¬Fits 111 0x7afffffffffffffffffffffffe40 0xdddd800000000000000000000000 0xa54a000000000000000000000000 0x80000000000000000000000000a0 := by
  exact walk_sound 102 _ _ _ _ 0x8d82240417952488d8e183520e3080b922088e232e4860b4a6892120889a1344471e2a98b90327522c4438609 0 (by decide +kernel) 111
private theorem h168 : ¬Fits 111 0x7afffffffffffffffffffffffe40 0xdd80000000000000000000000000 0xa5ef4a0000000000000000000000 0x80000000000000000000000000a0 := by
  exact walk_sound 102 _ _ _ _ 0x6280aa1267508e423db0c14350241c7d81218747a030307b61c2859f1a68b1d187981626858233890d163c7c50d3a94518605858c1c18e9914a0c0c1c90c0c66b9a0d1e5961e5298fa9285cb332e54831324111f1444e1c2278bb42c34709 0 (by decide +kernel) 111
private theorem h169 : ¬Fits 111 0x7afffffffffffffffffffffffe40 0xdd80000000000000000000000000 0xa54a000000000000000000000000 0x80800000000000000000000000a0 := by
  exact walk_sound 102 _ _ _ _ 0xc061c1cc111116c4f113a7880c1ad0d14448460b3ed491014c8f163a8460d4079817223cc9d1e7988f20807a130318b61a2c50968a4a161a7118c3c8888a1c90a964444ea41c552171e345ad3c5c9a022aca0d1e8138b3cd890d36696221838486 0 (by decide +kernel) 111
private theorem h170 : ¬Fits 111 0x7affffffffffffffffffffffff40 0xdd80000000000000000000000000 0xa54a000000000000000000000000 0x80000000000000000000000000a0 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h167
  · intro e0 bit; exact h168
  · intro e0 e1 bit; exact h169
private theorem h171 : ¬Fits 111 0x7affffffffffffffffffffffffc0 0xdd80000000000000000000000000 0xa500000000000000000000000000 0x80000000000000000000000000a0 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h166
  · intro e0 bit; exact h170
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h172 : ¬Fits 111 0x7effffffffffffffffffffffffc0 0xdd80000000000000000000000000 0xa500000000000000000000000000 0x8000000000000000000000000080 := by
  apply split (p:=106) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h171
private theorem h173 : ¬Fits 111 0x7fffffffffffffffffffffffffc0 0xdd80000000000000000000000000 0xa500000000000000000000000000 0x8000000000000000000000000000 := by
  apply split (p:=104) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h172
private theorem h174 : ¬Fits 111 0x7bfffffffffffffffffffffffec0 0xdddd800000000000000000000000 0xa000000000000000000000000028 0x8400000000000000000000000000 := by
  exact walk_sound 104 _ _ _ _ 0x95a984a3482a2a5cf1b184c5192ac0f144694523565c6120e9cc94447478a3c7088c326c9ad0c516a220384b44040dae4644325205900946889a40c1c62c3254fb7203912040b49950c28e1e2078f8f0e999931858f94346098a446c9355adca861aa4c9b246d519285c89544b88984864d1c467cb0b 0 (by decide +kernel) 111
private theorem h175 : ¬Fits 111 0x7b7ffffffffffffffffffffffe40 0xddbb000000000000000000000000 0xa0a0000000000000000000000028 0x8400000000000000000000000108 := by
  exact walk_sound 102 _ _ _ _ 0x1ba42c505ac3250e1f201872e3649037223c49b6c84b266c5078c667c9b2428d00d124119c684859440d88891eac8983659036223cc953674e93666060a 0 (by decide +kernel) 111
private theorem h176 : ¬Fits 111 0x7b7ffffffffffffffffffffffe40 0xdd80000000000000000000000000 0xa1e1400000000000000000000028 0x8400000000000000000000000108 := by
  exact walk_sound 102 _ _ _ _ 0x1a9d445889a424d19f68405891ca48983cb48963acc89a624d80b123862e3650db12c3d0a11c898112034f943e189b62454bb4447da20266529012392334e4ce1c20655161a38632404909f3e2c6af3654f3620384ac2c552221c8d0361e4460a 0 (by decide +kernel) 111
private theorem h177 : ¬Fits 111 0x7b7ffffffffffffffffffffffe40 0xdd80000000000000000000000000 0xa0a0000000000000000000000028 0x850800000000000000000000010a := by
  exact walk_sound 102 _ _ _ _ 0x2f6ad871b4045b9c1c68e0e16518a3266cf8f1674f8b34b890d1cbce9238709106c68a9e684c70c14c4a1e1a41a182c6cb8d203d9182a8500d1680837223c535382c7303860f211a2c524468188d26303313c34f1b283cd9d2c68b941e29a1c2075a8d1c78e0e4cc478a0c68d916a70d90322cda22485b9216749af243532e263830c4c40bb5442cfb71c61a16163cf971c5ce946a60609 0 (by decide +kernel) 111
private theorem h178 : ¬Fits 111 0x7b7ffffffffffffffffffffffec0 0xdd80000000000000000000000000 0xa0a0000000000000000000000028 0x8400000000000000000000000108 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h175
  · intro e0 bit; exact h176
  · intro e0 e1 bit; exact h177
private theorem h179 : ¬Fits 111 0x7bfffffffffffffffffffffffec0 0xdd80000000000000000000000000 0xa0a0000000000000000000000028 0x8400000000000000000000000000 := by
  apply split (p:=103) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h178
private theorem h180 : ¬Fits 111 0x7bfffffffffffffffffffffffec0 0xdd80000000000000000000000000 0xa000000000000000000000000028 0x8484000000000000000000000000 := by
  exact walk_sound 104 _ _ _ _ 0x9346a7c8335e54bb2484989e209c39e3a30a2d241c48d5668ba36a5c7916ed0d911ac09963ebcb1118c0b96403919f226d8111240530464ce9c1c3d91c1c596152028e231e85b9226303a26a908a92c5ce9f1e405243e7c6a032d0991182d2b35658a8d443cc9f1870c920e3911c2a5108f426149620444b14a44fb2244d5243a9c3ac5a586363234586 0 (by decide +kernel) 111
private theorem h181 : ¬Fits 111 0x7bffffffffffffffffffffffffc0 0xdd80000000000000000000000000 0xa000000000000000000000000028 0x8400000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h174
  · intro e0 bit; exact h179
  · intro e0 e1 bit; exact h180
private theorem h182 : ¬Fits 111 0x7fffffffffffffffffffffffffc0 0xdd80000000000000000000000000 0xa000000000000000000000000000 0x8400000000000000000000000000 := by
  apply split (p:=106) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h181
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h183 : ¬Fits 111 0x7fffffffffffffffffffffffffe0 0xdd80000000000000000000000000 0xa000000000000000000000000000 0x8000000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h162
  · intro e0 bit; exact h173
  · intro e0 e1 bit; exact h182
private theorem h184 : ¬Fits 111 0x75fffffffffffffffffffffff720 0xdbfffed800000000000000000000 0xaa00000000000000000000000000 0x8000000000000000000000000050 := by
  exact walk_sound 102 _ _ _ _ 0x2568dd4982cd529a3658e0e188cb183e60d0c1895a8e2094c296e5571c46797982c58a9c5678fa54891012 0 (by decide +kernel) 111
private theorem h185 : ¬Fits 111 0x75fffffffffffffffffffffff720 0xdbf6c00000000000000000000000 0xaa15400000000000000000000000 0x8000000000000000000000000050 := by
  exact walk_sound 102 _ _ _ _ 0xa8818859292a5c71b445c6a262719ac6e3c418585079c6638691 0 (by decide +kernel) 111
private theorem h186 : ¬Fits 111 0x75fffffffffffffffffffffff720 0xdbf6c00000000000000000000000 0xaa00000000000000000000000000 0x8010000000000000000000000050 := by
  exact walk_sound 102 _ _ _ _ 0x2f3c3ce1e2468c921441a1f289118c1a7528d30d4a8c14212933074f0a1090b2f223461d3228b352620a292cc450c1c25b9d267d0201828aa62ad07122060a1c3481a0f2284fa1205da9442d870a1081334444c485 0 (by decide +kernel) 111
private theorem h187 : ¬Fits 111 0x75ffffffffffffffffffffffff20 0xdbf6c00000000000000000000000 0xaa00000000000000000000000000 0x8000000000000000000000000050 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h184
  · intro e0 bit; exact h185
  · intro e0 e1 bit; exact h186
private theorem h188 : ¬Fits 111 0x75ffffffffffffffffffffffff20 0xdb60000000000000000000000000 0xab54000000000000000000000000 0x8000000000000000000000000050 := by
  exact walk_sound 103 _ _ _ _ 0xbce93248ccae2a347a13ed880b3abc88f18bdb152c509343260a2a2c446353451022223d19a1c6db161e302883c7c7185c5891d3035a0f185579f5e8501e226901920bd094387469138948285e5878b14919a0443d01442687932c799102664c15486062330bd10b10d11943ab099038b8c33368d7211628689 0 (by decide +kernel) 111
private theorem h189 : ¬Fits 111 0x74ffffffffffffffffffffffff00 0xdffb000000000000000000000000 0xaa000000000000000000000000aa 0x8100000000000000000000000050 := by
  exact walk_sound 101 _ _ _ _ 0x1ba32e584a42464b211235b98224910944d480c1ea0c98448870d3a8871e6c5060a4469b921c59692603c689165192c324479f206508f14d0e982854e1b6c3c589188c79a42351974e4c68b427d4911a74da6442860e5278a22462879d4695b1526317992e89023182901a6a605256e3c58d4258ea26c80808 0 (by decide +kernel) 111
private theorem h190 : ¬Fits 111 0x74ffffffffffffffffffffffff00 0xdb60000000000000000000000000 0xaa000000000000000000000000aa 0x8508000000000000000000000052 := by
  exact walk_sound 101 _ _ _ _ 0x68c0d914a6c68c3c8c7945c7c8313a486b32e5082f32487a42a50da1183da962e41299242c52f3c3d713288058c3a807a03c4058e607491b3e4471b3e4532e263858a6a888b7285cd361c4452e3854c1c2428eb7243858966786a2483459a3a2ccaf284479d44390ae263d23320cd937182c4b3445052f3c40e99287ce8d123d99c206cc0e1289b101a2d3102e845a46c487a164bce353630508 0 (by decide +kernel) 111
private theorem h191 : ¬Fits 111 0x74ffffffffffffffffffffffff20 0xdb60000000000000000000000000 0xaa000000000000000000000000aa 0x8100000000000000000000000050 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h189
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h190
private theorem h192 : ¬Fits 111 0x75ffffffffffffffffffffffff20 0xdb60000000000000000000000000 0xaa00000000000000000000000000 0x8100000000000000000000000050 := by
  apply split (p:=104) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h191
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h193 : ¬Fits 111 0x75ffffffffffffffffffffffffa0 0xdb60000000000000000000000000 0xaa00000000000000000000000000 0x8000000000000000000000000050 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h187
  · intro e0 bit; exact h188
  · intro e0 e1 bit; exact h192
private theorem h194 : ¬Fits 111 0x77ffffffffffffffffffffffffa0 0xdb60000000000000000000000000 0xaa00000000000000000000000000 0x8000000000000000000000000010 := by
  apply split (p:=105) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h193
private theorem h195 : ¬Fits 111 0x77fffffffffffffffffffffffea0 0xd8d8000000000000000000000000 0xaaa8000000000000000000000000 0x8000000000000000000000000010 := by
  exact walk_sound 104 _ _ _ _ 0x18a12460f95366cd236a3c68b0a1d5b1287daa030a8d97466cb0f169cda956752123aa0c982450c973c6d5163ec121828284ad36408a11a79a921678f0f38c080e14dce9d1685b8b1a14e90625869632bd10e4c81a210a283a92a5cf16263cd9e2a7d7151a2cf99409d5123ea92142c5903526848b02e2848c 0 (by decide +kernel) 111
private theorem h196 : ¬Fits 111 0x77fffffffffffffffffffffffea0 0xd800000000000000000000000000 0xaaaaa80000000000000000000000 0x8000000000000000000000000010 := by
  exact walk_sound 104 _ _ _ _ 0x1ba32669294169d0144c9450b2ed4c0d1271b1934d4e0f34d071756a9a8f1a309932464b1d38d4d214c2c7af125d8916aac4b16a94a9d5c7d6223cc5a9e16b8f0e3a7c28b0ed119336716b73ed0d274a986096c1c5b54a953272444a10 0 (by decide +kernel) 111
private theorem h197 : ¬Fits 111 0x77fffffffffffffffffffffffea0 0xd800000000000000000000000000 0xaaa8000000000000000000000000 0x8080000000000000000000000010 := by
  exact walk_sound 104 _ _ _ _ 0x1a1f488d21b289508e16d0c9128886a13e7490b18d91926a68c1b344858a2e54b1a364451d604458e12d8f8e427c59060689173c4c5a54038bb52c2c48a685cd1f6a405993e44d262c2c4a56c48f352a2ca2b2cc068914303b5404199f1a8458e463cca622848a130407094a58d263a344a02ca898b1480c913ad478b1c310982e8c9a02ad0b941891a2440d10144a58a9d2425a192c8908e4edc9891640385 0 (by decide +kernel) 111
private theorem h198 : ¬Fits 111 0x77ffffffffffffffffffffffffa0 0xd800000000000000000000000000 0xaaa8000000000000000000000000 0x8000000000000000000000000010 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h195
  · intro e0 bit; exact h196
  · intro e0 e1 bit; exact h197
private theorem h199 : ¬Fits 111 0x75ffffffffffffffffffffffff00 0xd9b000000000000000000000006c 0xaf50000000000000000000000000 0x8200000000000000000000000010 := by
  exact walk_sound 102 _ _ _ _ 0x2f444d79f448068c367861e603c889327881b644c62318d888846d501e3e40d1f1a7cf0e123d9b6483cea2282158f309110846cc88e182989e288109f143119f189581214359b64034f342c41a1f2260d16148918a6c3c6083a9472f3e3d2991828da018dc8885440c902c684236e4061966451b3343448b 0 (by decide +kernel) 111
private theorem h200 : ¬Fits 111 0x75ffffffffffffffffffffffff00 0xd80000000000000000000000006c 0xaf5ea00000000000000000000000 0x8200000000000000000000000010 := by
  exact walk_sound 102 _ _ _ _ 0x6a7889d42287ab2e5508a42d480b1a5d095408080a3e7449d6a3c88e10bce94305488a4220e0b38d09091e69a1e6ad889738c901c167d00b22d4d934e6090f10358a61c5069f48805906e749a56e486894e58a244244fa122614951c250a42265710242050c 0 (by decide +kernel) 111
private theorem h201 : ¬Fits 111 0x75ffffffffffffffffffffffff00 0xd80000000000000000000000006c 0xaf50000000000000000000000000 0x8304000000000000000000000010 := by
  exact walk_sound 102 _ _ _ _ 0x1ab23878b353c40e1d182caa364809312468c2d28306b4424ce1e18405353e4901f187500c1639317344518b42d4a8e142199c2278d8f1cd4e943c747884665395202c51f383d13520292b31e7d4a7462868c5c712195e6091c1e34e1b202979e227cf8c206908d3ac8991147d10a48dc78c3e897971a20589 0 (by decide +kernel) 111
private theorem h202 : ¬Fits 111 0x75ffffffffffffffffffffffff80 0xd80000000000000000000000006c 0xaf50000000000000000000000000 0x8200000000000000000000000010 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h199
  · intro e0 bit; exact h200
  · intro e0 e1 bit; exact h201
private theorem h203 : ¬Fits 111 0x75ffffffffffffffffffffffff00 0xd9b000000000000000000000006c 0xaa00000000000000000000000000 0x8610000000000000000000000010 := by
  exact walk_sound 102 _ _ _ _ 0xcc81e486d71e2070f92148ca16423c6b4443ce1b2435b242664f13306090c1a219212878f1038c080c1ad0f91406868a3ecc90c102d91c24850201434f1b1a858941e38ca11c7cc0f1a80f21247cb9042bc90814710b54444589 0 (by decide +kernel) 111
private theorem h204 : ¬Fits 111 0x75ffffffffffffffffffffffff00 0xd80000000000000000000000006c 0xab54000000000000000000000000 0x8610000000000000000000000010 := by
  exact walk_sound 102 _ _ _ _ 0x6c98d93168479746386b74250f1a223c62e3e4892224a4b092084f0940d081218293354840f94564888c5a60a1f324462268506896e7089d38384a462486a568c0c173a2c508 0 (by decide +kernel) 111
private theorem h205 : ¬Fits 111 0x75ffffffffffffffffffffffff00 0xd80000000000000000000000006c 0xaa00000000000000000000000000 0x871c200000000000000000000010 := by
  exact walk_sound 102 _ _ _ _ 0x1a9e3c54d9a4e689186a788a040207b7345919828290984c4c88816d10103484a0e6670aa16e4490818d5b952239b1b1c8c60f48d5090467cd941c20db33a48fa36e4481f4638d19242d1b4223c40a66d120f14d0d12423c6a42a4908f46d889016c519342595131c3cc991e74c931889b922028409 0 (by decide +kernel) 111
private theorem h206 : ¬Fits 111 0x75ffffffffffffffffffffffff80 0xd80000000000000000000000006c 0xaa00000000000000000000000000 0x8610000000000000000000000010 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h203
  · intro e0 bit; exact h204
  · intro e0 e1 bit; exact h205
private theorem h207 : ¬Fits 111 0x75ffffffffffffffffffffffffa0 0xd80000000000000000000000006c 0xaa00000000000000000000000000 0x8200000000000000000000000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h202
  · intro e0 e1 bit; exact h206
private theorem h208 : ¬Fits 111 0x77ffffffffffffffffffffffffa0 0xd800000000000000000000000000 0xaa00000000000000000000000000 0x8200000000000000000000000010 := by
  apply split (p:=105) (by decide)
  · intro bit; exact h207
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h209 : ¬Fits 111 0x77ffffffffffffffffffffffffe0 0xd800000000000000000000000000 0xaa00000000000000000000000000 0x8000000000000000000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h194
  · intro e0 bit; exact h198
  · intro e0 e1 bit; exact h208
private theorem h210 : ¬Fits 111 0x7fffffffffffffffffffffffffe0 0xd800000000000000000000000000 0xaa00000000000000000000000000 0x8000000000000000000000000000 := by
  apply split (p:=107) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h209
private theorem h211 : ¬Fits 111 0x77fffffffffffffffffffffffb80 0xdffffec000000000000000000000 0xa000000000000000000000000014 0x8800000000000000000000000000 := by
  exact walk_sound 103 _ _ _ _ 0xa4e985e748182c7542e2c4919b4e30c33427101632791252cd9b92207d1a6446cc2d388d014 0 (by decide +kernel) 111
private theorem h212 : ¬Fits 111 0x77fffffffffffffffffffffffb80 0xdffb000000000000000000000000 0xa028000000000000000000000014 0x8800000000000000000000000000 := by
  exact walk_sound 103 _ _ _ _ 0x2c5c79f401c5b1666d3184ed9a9b5458c9e404842568dd59a304559a585090e3e75198664d89c345d2a2645070d46690b4308519a3660e121ea91af6c5840c 0 (by decide +kernel) 111
private theorem h213 : ¬Fits 111 0x77fffffffffffffffffffffffb80 0xdffb000000000000000000000000 0xa000000000000000000000000014 0x8822000000000000000000000000 := by
  exact walk_sound 103 _ _ _ _ 0x5caa95e5c38b3a98d1f30d589d2870a9c404071d541c4b562a501842acd1f625080c46906af66bd29c248501a3050fa340a4a372c40fa03e48d274438608 0 (by decide +kernel) 111
private theorem h214 : ¬Fits 111 0x77ffffffffffffffffffffffff80 0xdffb000000000000000000000000 0xa000000000000000000000000014 0x8800000000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h211
  · intro e0 bit; exact h212
  · intro e0 e1 bit; exact h213
private theorem h215 : ¬Fits 111 0x757ffffffffffffffffffffffe80 0xdedec00000000000000000000000 0xa280000000000000000000000014 0x8800000000000000000000000154 := by
  exact walk_sound 101 _ _ _ _ 0x5e788ab2a4d00f1acc99532d079242cca0a1cc8b966888927485d4162030d9e185da941c6cfb546345876c8482144288a922588a2147d8141c31217306d8122a61a163cc87911a1d3b6664d59c28bd09c4e78a0a3a851253080519306939220314b66a4581a36b989c28750135e6862518492962028e9b2ca4f112a811185870709 0 (by decide +kernel) 111
private theorem h216 : ¬Fits 111 0x757ffffffffffffffffffffffe80 0xdec0000000000000000000000000 0xa2a2800000000000000000000014 0x8800000000000000000000000154 := by
  exact walk_sound 101 _ _ _ _ 0x30343cd1c1e4191a2471812282d89e2464d140e84c2f2c4061d3e3d032281cf2f1e30e2f1c1c68b12bc79742351a01c2cd1c28558161c6ce0d683c5894070e163e5da373634f1440611a41ec579f4848fa85868a0c4a3058f62bd09d4038ca4606891d3e8948c38491ae68611b3183880a 0 (by decide +kernel) 111
private theorem h217 : ¬Fits 111 0x757fffffffffffffffffffffff80 0xdec0000000000000000000000000 0xa280000000000000000000000014 0x8800000000000000000000000154 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h215
  · intro e0 bit; exact h216
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h218 : ¬Fits 111 0x777fffffffffffffffffffffff80 0xdec0000000000000000000000000 0xa280000000000000000000000014 0x8800000000000000000000000110 := by
  apply split (p:=105) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h217
private theorem h219 : ¬Fits 111 0x77ffffffffffffffffffffffff80 0xdec0000000000000000000000000 0xa280000000000000000000000014 0x8800000000000000000000000000 := by
  apply split (p:=103) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h218
private theorem h220 : ¬Fits 111 0x75fffffffffffffffffffffffd80 0xdeef600000000000000000000000 0xa000000000000000000000000054 0x8a20000000000000000000000000 := by
  exact walk_sound 102 _ _ _ _ 0x7540d16bd99d48490b66e74c1c186d11a38554a21ac090c20757b546a8d272878c193491096485090c3a5521b3860f8b4234e1f6c587876468508 0 (by decide +kernel) 111
private theorem h221 : ¬Fits 111 0x75fffffffffffffffffffffffd80 0xdec0000000000000000000000000 0xa050000000000000000000000054 0x8a20000000000000000000000000 := by
  exact walk_sound 102 _ _ _ _ 0x1823486d7a0247cd14221d7a5204118d2484eac22347b04259190466878d16c4d143a7488d3254a1d605080f186d10e40d880d3e706a3604470b0e786201a89b92202989b20a8e181674f8c30bca8b1e7910f2cb49b316446af2a5100b428058d3a80f0d3ec898b1878f8c36cca0b32c519a6468a9e383858f141da353a8c591368c7a16c5058d5e5c9a43c3479e363db121828e182289a901c8910d36c4a124275a1f142c388 0 (by decide +kernel) 111
private theorem h222 : ¬Fits 111 0x75fffffffffffffffffffffffd80 0xdec0000000000000000000000000 0xa000000000000000000000000054 0x8a65100000000000000000000000 := by
  exact walk_sound 102 _ _ _ _ 0x994a62668cb14c4c99b1c64c911035091329481260bc7971ad109114c0c932e6cb1018d9094248cdb128387883e51a934449093466090e16dce8f389080d5874c1d586480b36d51163c80f121488fa01471613222c407 0 (by decide +kernel) 111
private theorem h223 : ¬Fits 111 0x75ffffffffffffffffffffffff80 0xdec0000000000000000000000000 0xa000000000000000000000000054 0x8a20000000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h220
  · intro e0 bit; exact h221
  · intro e0 e1 bit; exact h222
private theorem h224 : ¬Fits 111 0x77ffffffffffffffffffffffff80 0xdec0000000000000000000000000 0xa000000000000000000000000014 0x8a20000000000000000000000000 := by
  apply split (p:=105) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h223
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h225 : ¬Fits 111 0x77ffffffffffffffffffffffffc0 0xdec0000000000000000000000000 0xa000000000000000000000000014 0x8800000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h214
  · intro e0 bit; exact h219
  · intro e0 e1 bit; exact h224
private theorem h226 : ¬Fits 111 0x76ffffffffffffffffffffffff00 0xdbf6c00000000000000000000000 0xa500000000000000000000000014 0x8800000000000000000000000088 := by
  exact walk_sound 102 _ _ _ _ 0xcdab53e4870d347479f383850b6e5cc1d66487216a4c58c6274a19364862644713162628d18207169414653b440345886c848a13e7c60e6278ba16a5068b368ca9240413161a2d3192279a8e20305283268e1c1820d211ad880f4864a94423d0b726392a36a84909 0 (by decide +kernel) 111
private theorem h227 : ¬Fits 111 0x76ffffffffffffffffffffffff00 0xd9b0000000000000000000000000 0xa794000000000000000000000014 0x8800000000000000000000000088 := by
  exact walk_sound 102 _ _ _ _ 0xd9c24cd1986c9c91c3a40c1a242470a44d5111427c88c3e6c823645478a16acd1242747136e4c8a034287203290a0f123179c20c8eaf26bc60d126d09144d098e2a60b93505849950599091a28588 0 (by decide +kernel) 111
private theorem h228 : ¬Fits 111 0x76ffffffffffffffffffffffff00 0xd9b0000000000000000000000000 0xa500000000000000000000000014 0x8a2000000000000000000000008a := by
  exact walk_sound 102 _ _ _ _ 0x323e6d12d3a48f1c242d99c1e8c6115e7889d68349b24848f2528398192c85a0f1a2c4b23854e25163d91430454962030d211e7db10188510d6c4058914d9a21227501236d090c1a30d9f1c8c71b1834e9f24799921e2c49d3e34eb618415992e75a901c7900b40c880e128d2b33c3c508 0 (by decide +kernel) 111
private theorem h229 : ¬Fits 111 0x76ffffffffffffffffffffffff40 0xd9b0000000000000000000000000 0xa500000000000000000000000014 0x8800000000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h226
  · intro e0 bit; exact h227
  · intro e0 e1 bit; exact h228
private theorem h230 : ¬Fits 111 0x77ffffffffffffffffffffffff40 0xd9b0000000000000000000000000 0xa500000000000000000000000014 0x8800000000000000000000000000 := by
  apply split (p:=104) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h229
private theorem h231 : ¬Fits 111 0x77fffffffffffffffffffffffe40 0xd8d8000000000000000000000000 0xa54a000000000000000000000014 0x8800000000000000000000000000 := by
  exact walk_sound 103 _ _ _ _ 0x121820cd4a12ab51103460a0f16a4d173c8850d366c91a485c88b1894c15447880e6e589a0302c31a605050d3add0964c5c89d6a2d8b61438609 0 (by decide +kernel) 111
private theorem h232 : ¬Fits 111 0x77fffffffffffffffffffffffe40 0xd800000000000000000000000000 0xa5ef4a0000000000000000000014 0x8800000000000000000000000000 := by
  exact walk_sound 103 _ _ _ _ 0x68749a23e307272a64a9b282d291505c80a0c7d09f1c78e0a2a94b0b0c89a9442a49320c2860d30a8b2166449a544910aa2a611a83e3c81464d5b06668c78a60848a24870e0e0c2c62c2e54d2c2e48d9d28718122018689 0 (by decide +kernel) 111
private theorem h233 : ¬Fits 111 0x77fffffffffffffffffffffffe40 0xd800000000000000000000000000 0xa54a000000000000000000000014 0x8888000000000000000000000000 := by
  exact walk_sound 103 _ _ _ _ 0x669ce921488916463c72222552934865314202869e64849b72c54b3428405ac2e54e332439035684858a0cc900f42706913e8069e5c4870a424cf0a3ca4b8d48d4a213a30589 0 (by decide +kernel) 111
private theorem h234 : ¬Fits 111 0x77ffffffffffffffffffffffff40 0xd800000000000000000000000000 0xa54a000000000000000000000014 0x8800000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h231
  · intro e0 bit; exact h232
  · intro e0 e1 bit; exact h233
private theorem h235 : ¬Fits 111 0x76ffffffffffffffffffffffff00 0xd8000000000000000000000000d8 0xa794000000000000000000000014 0x8910000000000000000000000000 := by
  exact walk_sound 102 _ _ _ _ 0xd52922cb0b131a90c16463521a20311142e8d10c4275a1018345b4424518c3e6490e4078f104ad090e1229ba32874e921ebcb923c6090c44d5a101a2559728906246c447246870e8e322c508 0 (by decide +kernel) 111
private theorem h236 : ¬Fits 111 0x76ffffffffffffffffffffffff00 0xd8000000000000000000000000d8 0xa500000000000000000000000014 0x8b34400000000000000000000000 := by
  exact walk_sound 102 _ _ _ _ 0xd11b44881a182c888b72a58f2c2634634425191b2e7908910319192c806206a4c48b20d0d1140786103478a2228d490c16d10923a64a103248b966a547216c4060812c591a2230f90309488b483cb1e2694ca32e4048e6470a124840f9d226d6921c315132a8071b663db8c222440a 0 (by decide +kernel) 111
private theorem h237 : ¬Fits 111 0x76ffffffffffffffffffffffff40 0xd8000000000000000000000000d8 0xa500000000000000000000000014 0x8910000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h235
  · intro e0 e1 bit; exact h236
private theorem h238 : ¬Fits 111 0x77ffffffffffffffffffffffff40 0xd800000000000000000000000000 0xa500000000000000000000000014 0x8910000000000000000000000000 := by
  apply split (p:=104) (by decide)
  · intro bit; exact h237
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h239 : ¬Fits 111 0x77ffffffffffffffffffffffffc0 0xd800000000000000000000000000 0xa500000000000000000000000014 0x8800000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h230
  · intro e0 bit; exact h234
  · intro e0 e1 bit; exact h238
private theorem h240 : ¬Fits 111 0x77fffffffffffffffffffffffdc0 0xd86c000000000000000000000000 0xa000000000000000000000000014 0x8c40000000000000000000000000 := by
  exact walk_sound 104 _ _ _ _ 0x546356e7890b5858a2344446aa38551a01a3ce2520717141a2c42e4c50f9444587913e74f112678f32203860a3ad92933e45295243d591325d61520810a00c794911e285b7668c79f407c78e3e548a242390b71e3459d40451362430eb71ed880b44598921884e361e35b940c2910b38948244ad090d387c71a485031d4238fb324185a132c4b0b26c4ab2163052136d8d293c3c407 0 (by decide +kernel) 111
private theorem h241 : ¬Fits 111 0x77fffffffffffffffffffffffdc0 0xd800000000000000000000000000 0xa050000000000000000000000014 0x8c40000000000000000000000000 := by
  exact walk_sound 104 _ _ _ _ 0x1a1f448dba3221da1b2a94d0f202d41d2a8c89e382d02a2c3478a6a688213e3891f4630eb724386b73e50f223a4461f24746154851a0c1e383886a6c89f3e2882b2848520187cf3324386a52e54b1a2638b963488c101630f22185da121c8d0b4202c5075e8cb1a2c611191a1c61d4034e3424405993838aaa2e44f34468989f1e91087185193132486b22e3d0901670e9248dc90d1c28406 0 (by decide +kernel) 111
private theorem h242 : ¬Fits 111 0x77fffffffffffffffffffffffdc0 0xd800000000000000000000000000 0xa000000000000000000000000014 0x8c46200000000000000000000000 := by
  exact walk_sound 104 _ _ _ _ 0xf956ed4e343a74f1c3461a9c346db202064e1c143d215305110a4498ba62c2860d3c54d271e7ce9214611144a5869e5a4cfb11a2860b1adce201a40f9c204c88f5e5489d444869b3634936164060e 0 (by decide +kernel) 111
private theorem h243 : ¬Fits 111 0x77ffffffffffffffffffffffffc0 0xd800000000000000000000000000 0xa000000000000000000000000014 0x8c40000000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h240
  · intro e0 bit; exact h241
  · intro e0 e1 bit; exact h242
private theorem h244 : ¬Fits 111 0x77ffffffffffffffffffffffffe0 0xd800000000000000000000000000 0xa000000000000000000000000014 0x8800000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h225
  · intro e0 bit; exact h239
  · intro e0 e1 bit; exact h243
private theorem h245 : ¬Fits 111 0x7fffffffffffffffffffffffffe0 0xd800000000000000000000000000 0xa000000000000000000000000000 0x8800000000000000000000000000 := by
  apply split (p:=107) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h244
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h246 : ¬Fits 111 0x7ffffffffffffffffffffffffff0 0xd800000000000000000000000000 0xa000000000000000000000000000 0x8000000000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h183
  · intro e0 bit; exact h210
  · intro e0 e1 bit; exact h245
private theorem h247 : ¬Fits 111 0x7bffffffffffffffffffffffff10 0xc79e300000000000000000000000 0xb400000000000000000000000000 0x8000000000000000000000000020 := by
  exact walk_sound 104 _ _ _ _ 0x205e7cf891861090267d2104cd89911cacb9646452af2848d212878d936e6448824c501b30353194e6c6934480e2d1e4949d08b8989466d9161a3979f2a79495287d0883cd0b8a3695a20182501e4640f1f68409a5406579a4c9d08a6a7070b 0 (by decide +kernel) 111
private theorem h248 : ¬Fits 111 0x7bffffffffffffffffffffffff10 0xc718000000000000000000000000 0xb568000000000000000000000000 0x8000000000000000000000000020 := by
  exact walk_sound 104 _ _ _ _ 0x84a20143961a5c288226c395ad6e352b63a842363c38e9d1434588587950a6c3d234425909c2c79a182e2d3a02a78e9528d8d0e2c90c151425ba228610232039135283c4044660d134a8cf0e1a5d09040a88131668e133ed4b0d20854312685035302848c 0 (by decide +kernel) 111
private theorem h249 : ¬Fits 111 0x7affffffffffffffffffffffff00 0xcf79800000000000000000000000 0xb4000000000000000000000000b4 0x8100000000000000000000000020 := by
  exact walk_sound 102 _ _ _ _ 0x2364dcc111cb0a99408c68e1860f1540410981c4442b3664d352438f972654eb4203868b66b4c1316dca11428868f6c7c8a3485da93144041c4241235203d1232cb098a4a713231c2c62724590104278f8f145d0966848620624450b6c7882354dc7114041494227da921620c353e74e966668689 0 (by decide +kernel) 111
private theorem h250 : ¬Fits 111 0x7affffffffffffffffffffffff00 0xc718000000000000000000000000 0xb4000000000000000000000000b4 0x8910000000000000000000000022 := by
  exact walk_sound 102 _ _ _ _ 0x3464d0d141694b15463c61d66809a336b090e1a289b34249011525080d3c78920684068a12d0f113a8c7104680520684470f5a549a0462861f644c6a434c0c35382c488 0 (by decide +kernel) 111
private theorem h251 : ¬Fits 111 0x7affffffffffffffffffffffff10 0xc718000000000000000000000000 0xb4000000000000000000000000b4 0x8100000000000000000000000020 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h249
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h250
private theorem h252 : ¬Fits 111 0x7bffffffffffffffffffffffff10 0xc718000000000000000000000000 0xb400000000000000000000000000 0x8100000000000000000000000020 := by
  apply split (p:=104) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h251
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h253 : ¬Fits 111 0x7bffffffffffffffffffffffff90 0xc718000000000000000000000000 0xb400000000000000000000000000 0x8000000000000000000000000020 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h247
  · intro e0 bit; exact h248
  · intro e0 e1 bit; exact h252
private theorem h254 : ¬Fits 111 0x79fffffffffffffffffffffffe90 0xc6c6000000000000000000000000 0xb6d0000000000000000000000000 0x8000000000000000000000000060 := by
  exact walk_sound 103 _ _ _ _ 0xa151408d9b1c1e345214e7d6355e6898d5068a1c644c88b4a7118f3aa180f283981f288cf843cb880c1e691123e5571618343a8285c8a11e8892a2a38634364cab02c4838a526cb1d36447a54671396263519d1489714187ca2e3230dae2cb860d0e9111852508955e7912e403c589 0 (by decide +kernel) 111
private theorem h255 : ¬Fits 111 0x79fffffffffffffffffffffffe90 0xc600000000000000000000000000 0xb6f6d00000000000000000000000 0x8000000000000000000000000060 := by
  exact walk_sound 103 _ _ _ _ 0x215e80935326131f1e3969d2870f911460f194a6098b0e7511034842361c3cf112cd1a181660b14145c38c40753a21449917167108b5ea5a901840b3138a519d486cb185858b916685a2b364052e5c807256260d924e50f31143898d 0 (by decide +kernel) 111
private theorem h256 : ¬Fits 111 0x797ffffffffffffffffffffffe10 0xc60000000000000000000000018c 0xb7fda00000000000000000000000 0x8080000000000000000000000060 := by
  exact walk_sound 101 _ _ _ _ 0x689093046405a246c068f22d4a1a42d880b3c9c8216c40684387c82368446891830e25247d9171e89a2640b9b2118697962251b36343079a4048b2b2e348343c4d03328351211c759921e3058a 0 (by decide +kernel) 111
private theorem h257 : ¬Fits 111 0x797ffffffffffffffffffffffe10 0xc60000000000000000000000018c 0xb6d0000000000000000000000000 0x8181000000000000000000000060 := by
  exact walk_sound 101 _ _ _ _ 0x647d21e646ca9a326060b6ed0f8b1e90a1c428460d1c1191f2678f0c167d21042d870c1acc91e1ed101318b8f11387080b5e7cf0e46717141a2c60412d111442351971c493143070c8c168ce1230c8b8c1c11a242290e101a79b126c3c7096081a9328b8b2e183458a 0 (by decide +kernel) 111
private theorem h258 : ¬Fits 111 0x797ffffffffffffffffffffffe90 0xc60000000000000000000000018c 0xb6d0000000000000000000000000 0x8080000000000000000000000060 := by
  apply split (p:=7) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h256
  · intro e0 e1 bit; exact h257
private theorem h259 : ¬Fits 111 0x79fffffffffffffffffffffffe90 0xc600000000000000000000000000 0xb6d0000000000000000000000000 0x8080000000000000000000000060 := by
  apply split (p:=103) (by decide)
  · intro bit; exact h258
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h260 : ¬Fits 111 0x79ffffffffffffffffffffffff90 0xc600000000000000000000000000 0xb6d0000000000000000000000000 0x8000000000000000000000000060 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h254
  · intro e0 bit; exact h255
  · intro e0 e1 bit; exact h259
private theorem h261 : ¬Fits 111 0x7bffffffffffffffffffffffff90 0xc600000000000000000000000000 0xb6d0000000000000000000000000 0x8000000000000000000000000020 := by
  apply split (p:=105) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h260
private theorem h262 : ¬Fits 111 0x79ffffffffffffffffffffffff00 0xcffcc00000000000000000000000 0xb40000000000000000000000005a 0x8200000000000000000000000020 := by
  exact walk_sound 102 _ _ _ _ 0xdcc10387c6914248c202084aaa283448a6e64b21443cb222a9cb8f12690103ed070f103161b3a30e1c2240f1f2679b911e35aa12681b921eb4c9638dc78c24a4a301a4040a54a4ba76054b2a3058e9c1029020105519718391a46e7c90b 0 (by decide +kernel) 111
private theorem h263 : ¬Fits 111 0x79ffffffffffffffffffffffff00 0xce60000000000000000000000000 0xb56800000000000000000000005a 0x8200000000000000000000000020 := by
  exact walk_sound 102 _ _ _ _ 0xda12070f8e168da111a7989362911186a70b213a5078c5e6c9b02a4ce37262c61f3e3d334202c689668ca1b3054b2b2e306a71c550114491b8f1a2169d3e41a9e228db901655b983ad890b107db8f4668737283048a 0 (by decide +kernel) 111
private theorem h264 : ¬Fits 111 0x79ffffffffffffffffffffffff00 0xce60000000000000000000000000 0xb40000000000000000000000005a 0x8304000000000000000000000020 := by
  exact walk_sound 102 _ _ _ _ 0x3668d4e89369048b3ec92111ec4d123a64a9166888982e506094a68a162268592465db9416306af3a38d9d1c3d91d286da13222d79c2e61a161e78e904ac888c1624f324444d201c70f10122da173079b901285b92163052f365909e163101d167d8111839799222901d1c95b1016859906c3462e48505093cdcf0e386498f5a6caa136386223638ca52c3c48a5064b211c88fa32a386212284c0f3ca14231a28588 0 (by decide +kernel) 111
private theorem h265 : ¬Fits 111 0x79ffffffffffffffffffffffff80 0xce60000000000000000000000000 0xb40000000000000000000000005a 0x8200000000000000000000000020 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h262
  · intro e0 bit; exact h263
  · intro e0 e1 bit; exact h264
private theorem h266 : ¬Fits 111 0x79fffffffffffffffffffffffb80 0xc631800000000000000000000000 0xb40000000000000000000000005a 0x8a20000000000000000000000022 := by
  exact walk_sound 102 _ _ _ _ 0x19a7285469e424472b2a50e1c2a389a3268cb9012314982a6d08e165899c2298b8e1884f1026a4b321c3c48838cd1133e553142039a152c55594203d037203449f4040bb42a3cda4187db8e20753b44450407 0 (by decide +kernel) 111
private theorem h267 : ¬Fits 111 0x79fffffffffffffffffffffffb80 0xc600000000000000000000000000 0xb42d00000000000000000000005a 0x8a20000000000000000000000022 := by
  exact walk_sound 102 _ _ _ _ 0x6448f0f525c9212031913287891d2e50ba92a3040e648091f3c4481a3e40eb22c212b126386074648c2122b4f97407068b0e7900c40c488d106ce1268d8c114034bb65c5088b3a7c61a6e343905e688a1167d9121e20709 0 (by decide +kernel) 111
private theorem h268 : ¬Fits 111 0x79fffffffffffffffffffffffb80 0xc600000000000000000000000000 0xb40000000000000000000000005a 0x8a22880000000000000000000022 := by
  exact walk_sound 102 _ _ _ _ 0x352c7cd1f38ccf11347c4955c5c58f687881d266109c262478d68909273054d1c18484323e54c9a2420e9d221cc9a2465b910e8181310246b72a50f9d1840d992a65692222c69c48310a1101d0b7243c48e 0 (by decide +kernel) 111
private theorem h269 : ¬Fits 111 0x79ffffffffffffffffffffffff80 0xc600000000000000000000000000 0xb40000000000000000000000005a 0x8a20000000000000000000000022 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h266
  · intro e0 bit; exact h267
  · intro e0 e1 bit; exact h268
private theorem h270 : ¬Fits 111 0x79ffffffffffffffffffffffff90 0xc600000000000000000000000000 0xb40000000000000000000000005a 0x8200000000000000000000000020 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h265
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h269
private theorem h271 : ¬Fits 111 0x7bffffffffffffffffffffffff90 0xc600000000000000000000000000 0xb400000000000000000000000000 0x8200000000000000000000000020 := by
  apply split (p:=105) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h270
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h272 : ¬Fits 111 0x7bffffffffffffffffffffffffd0 0xc600000000000000000000000000 0xb400000000000000000000000000 0x8000000000000000000000000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h253
  · intro e0 bit; exact h261
  · intro e0 e1 bit; exact h271
private theorem h273 : ¬Fits 111 0x7fffffffffffffffffffffffffd0 0xc600000000000000000000000000 0xb400000000000000000000000000 0x8000000000000000000000000000 := by
  apply split (p:=106) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h272
private theorem h274 : ¬Fits 111 0x7e7ffffffffffffffffffffffe50 0xc1c1800000000000000000000000 0xb5a0000000000000000000000000 0x8000000000000000000000000180 := by
  exact walk_sound 103 _ _ _ _ 0x64c891516d131118bca923c2d03424306b03444f9c18351241a757b6182c7045e7871f18949af2a305a026bcb0b3cc078c1a2979f2480f1e1c2cc9a24817941630da218698951e798341cdc58d14a4a1634d0b114e95836282dba228bc98e44807a01ac59b52c282066ecc5321660f8f44c99af32607a52a710131860f993e5cf9a4c4d90c2240fa13288922426d1ac243c89640317a01a7919a60387a22664da55e510aa3244509 0 (by decide +kernel) 111
private theorem h275 : ¬Fits 111 0x7e7ffffffffffffffffffffffe50 0xc180000000000000000000000000 0xb5b5a00000000000000000000000 0x8000000000000000000000000180 := by
  exact walk_sound 103 _ _ _ _ 0x3166cce121c7599d2410e1e2871b141e2cb1a38512141ac9b0b2430a1a4830cb3204cfb04a7562b32807203234cae2618791129c919403cc18262d29a3248fac263462d1ec0b28407d31e54a4ab76e54e1462608a7648d00e3a74a8b3874d2c088d12d262c90a 0 (by decide +kernel) 111
private theorem h276 : ¬Fits 111 0x7e7fffffffffffffffffffffff50 0xc180000000000000000000000000 0xb5a0000000000000000000000000 0x8000000000000000000000000180 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h274
  · intro e0 bit; exact h275
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h277 : ¬Fits 111 0x7f7fffffffffffffffffffffff50 0xc180000000000000000000000000 0xb5a0000000000000000000000000 0x8000000000000000000000000100 := by
  apply split (p:=104) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h276
private theorem h278 : ¬Fits 111 0x7fffffffffffffffffffffffff50 0xc180000000000000000000000000 0xb5a0000000000000000000000000 0x8000000000000000000000000000 := by
  apply split (p:=103) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h277
private theorem h279 : ¬Fits 111 0x7fffffffffffffffffffffffbf50 0xc003000000000000000000000000 0xb5eb400000000000000000000000 0x8000000000000000000000000000 := by
  exact walk_sound 105 _ _ _ _ 0x84ba01489511209571260bcd296ec4f10142131c2a8040c467cd8c1618a1426cc22a2cd4b8a40bd820329cc2f446113732505093cd05040c250302c5d20a627da1e607d036624480f 0 (by decide +kernel) 111
private theorem h280 : ¬Fits 111 0x7fffffffffffffffffffffffbf50 0xc000000000000000000000000000 0xb5ebd7ad00000000000000000000 0x8000000000000000000000000000 := by
  exact walk_sound 105 _ _ _ _ 0x267d99610856a262c8f9e265cf14344cb1e5490b9a32d4d955a6c68860d58b2667869d1a2183164599b76c41a9556b991646946b16011bb668a45324e5503466bc7915e80f9e4855029104d9045069b2336d4e9c 0 (by decide +kernel) 111
private theorem h281 : ¬Fits 111 0x7fffffffffffffffffffffffbf50 0xc000000000000000000000000000 0xb5eb400000000000000000000000 0x8002000000000000000000000000 := by
  exact walk_sound 105 _ _ _ _ 0x296c5cc894c60b8a60c4c9816948ae5e85319409d21b341061738199b55270e9b38b8e8f4874f1f469909426811b42c60e2a4aa1b8b686860948893a2288848a084480d 0 (by decide +kernel) 111
private theorem h282 : ¬Fits 111 0x7fffffffffffffffffffffffff50 0xc000000000000000000000000000 0xb5eb400000000000000000000000 0x8000000000000000000000000000 := by
  apply split (p:=14) (by decide)
  · intro bit; exact h279
  · intro e0 bit; exact h280
  · intro e0 e1 bit; exact h281
private theorem h283 : ¬Fits 111 0x7effffffffffffffffffffffff10 0xc0000000000000000000000000c0 0xb7f6800000000000000000000000 0x8100000000000000000000000000 := by
  exact walk_sound 104 _ _ _ _ 0x38cd1972a7868c3874a903a946a7605c70f5670b982c547196e588a1347592b6c2c80f10611164440f9e64608a54ead213327d7143c4d89d2e990a210105b23a5cba1624c68c24b8b963c7040d64788a734345846284eb62021032282c61362659152e58e086c7c8362e50d28262c88e647ca18323d01f203101f2291a941c35b202095b8f22808a63030b2828c858e1a10509 0 (by decide +kernel) 111
private theorem h284 : ¬Fits 111 0x7efffffffffffffffffffffffb10 0xc0300000000000000000000000c0 0xb5a0000000000000000000000000 0x8304000000000000000000000000 := by
  exact walk_sound 103 _ _ _ _ 0x16a2306ce11108501044d8888128d1083cd89093eb52231a3181c2034f211e518171a20ea13ab872f1a2048c16d19201e3519d3c5472f1c5cf0d3c4da112024e201239b13182d72e16b870e3c3d9222088f0e186908f38c0a8e128918e42d4809449d79d1a2c404 0 (by decide +kernel) 111
private theorem h285 : ¬Fits 111 0x7efffffffffffffffffffffffb10 0xc0000000000000000000000000c0 0xb5ad680000000000000000000000 0x8304000000000000000000000000 := by
  exact walk_sound 103 _ _ _ _ 0xa0c8d448c8192e40c99302c8934a5cf27324931e2898a8e5cc4816446571e442468c 0 (by decide +kernel) 111
private theorem h286 : ¬Fits 111 0x7efffffffffffffffffffffffb10 0xc0000000000000000000000000c0 0xb5a0000000000000000000000000 0x8324c10000000000000000000000 := by
  exact walk_sound 103 _ _ _ _ 0x1f64a0f1852c920e2e5519348d4c0e5e68730425c8333e44d9b224840f5c6489a38508194254dac2c40789 0 (by decide +kernel) 111
private theorem h287 : ¬Fits 111 0x7effffffffffffffffffffffff10 0xc0000000000000000000000000c0 0xb5a0000000000000000000000000 0x8304000000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h284
  · intro e0 bit; exact h285
  · intro e0 e1 bit; exact h286
private theorem h288 : ¬Fits 111 0x7effffffffffffffffffffffff50 0xc0000000000000000000000000c0 0xb5a0000000000000000000000000 0x8100000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h283
  · intro e0 e1 bit; exact h287
private theorem h289 : ¬Fits 111 0x7fffffffffffffffffffffffff50 0xc000000000000000000000000000 0xb5a0000000000000000000000000 0x8100000000000000000000000000 := by
  apply split (p:=104) (by decide)
  · intro bit; exact h288
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h290 : ¬Fits 111 0x7fffffffffffffffffffffffffd0 0xc000000000000000000000000000 0xb5a0000000000000000000000000 0x8000000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h278
  · intro e0 bit; exact h282
  · intro e0 e1 bit; exact h289
private theorem h291 : ¬Fits 111 0x78ffffffffffffffffffffffff00 0xc386000000000000000000000030 0xbf40000000000000000000000000 0x84000000000000000000000000c6 := by
  exact walk_sound 101 _ _ _ _ 0x646501018ccc11424069b4440f372428ba11ad898b1ca129f468c99640406ac2c4521038d1b1314393982c848a34231219222d120402d0372048508668499a464059d4445131222c6233c745a56e386206a39a8f1a2199e2454a1834b8b08186861b6a610b226205b5423cd9c222d1302038b9d284939b1888eb32620b9b28810b13434509 0 (by decide +kernel) 111
private theorem h292 : ¬Fits 111 0x78ffffffffffffffffffffffff00 0xc300000000000000000000000030 0xbf7e800000000000000000000000 0x84000000000000000000000000c6 := by
  exact walk_sound 101 _ _ _ _ 0x324041598265d393142d595285d28a42513151e2c62e385529f163119e167da151e28ba224c4a8c38c4e231c2069840450a02230f9d189d8931c34b3438d129e669c89f423051c4231017223458f5cdcc9e223cfa024759911841a22248841a243501b1a7588d2030589 0 (by decide +kernel) 111
private theorem h293 : ¬Fits 111 0x78ffffffffffffffffffffffff80 0xc300000000000000000000000030 0xbf40000000000000000000000000 0x84000000000000000000000000c6 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h291
  · intro e0 bit; exact h292
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h294 : ¬Fits 111 0x7affffffffffffffffffffffff80 0xc300000000000000000000000030 0xbf40000000000000000000000000 0x8400000000000000000000000084 := by
  apply split (p:=105) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h293
private theorem h295 : ¬Fits 111 0x7bffffffffffffffffffffffff80 0xc300000000000000000000000030 0xbf40000000000000000000000000 0x8400000000000000000000000000 := by
  apply split (p:=104) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h294
private theorem h296 : ¬Fits 111 0x7bffffffffffffffffffffffff80 0xc000000000000000000000000030 0xbffd000000000000000000000000 0x8400000000000000000000000000 := by
  exact walk_sound 104 _ _ _ _ 0x35aac247072e4c6901f201c62a3e50c972a312212c94b921a20a9768808a0407490d38609a050552b26cd838f1c24b183048eae304d2a9625ce204a94a9e3c2c7a54045a9520517222e74d911274d0e3cc488c0e78e1034c078e2a89a111820c2d3cc9a152c695192670c8e24dd0112a9cc1010358972088f0d2240ea11c88db61e343b63c44e1a2020f371e1ce2e24852931ec43881a3058a 0 (by decide +kernel) 111
private theorem h297 : ¬Fits 111 0x79bffffffffffffffffffffffd00 0xc1e0c00000000000000000000070 0xbf40000000000000000000000000 0x8610000000000000000000000218 := by
  exact walk_sound 100 _ _ _ _ 0x64787311c5d00c145d012427878a1ac89b54030d34223909d1439b111a2d7a122bc69748386332458e8a3c7450c3a88924604878d6058a201a7c8af2c3461b48350971838d9d1c518181468d32323c588 0 (by decide +kernel) 111
private theorem h298 : ¬Fits 111 0x79bffffffffffffffffffffffd00 0xc060000000000000000000000070 0xbf7e800000000000000000000000 0x8610000000000000000000000218 := by
  exact walk_sound 100 _ _ _ _ 0x2e3464da51a212a33eb8a8d1e80e0d6cc0b914030b0b 0 (by decide +kernel) 111
private theorem h299 : ¬Fits 111 0x79bffffffffffffffffffffffd00 0xc060000000000000000000000070 0xbf40000000000000000000000000 0x871c20000000000000000000021c := by
  exact walk_sound 100 _ _ _ _ 0x608ce9f68786183258532344921e1c3082e3850917364d7212c8191022297182484c121a84cb22e4470b5e68c1f304079a4638e2e244463426889173c3d0351e3861b4034eb1263929c18618901e28588 0 (by decide +kernel) 111
private theorem h300 : ¬Fits 111 0x79bffffffffffffffffffffffd80 0xc060000000000000000000000070 0xbf40000000000000000000000000 0x8610000000000000000000000218 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h297
  · intro e0 bit; exact h298
  · intro e0 e1 bit; exact h299
private theorem h301 : ¬Fits 111 0x79fffffffffffffffffffffffd80 0xc060000000000000000000000070 0xbf40000000000000000000000000 0x8610000000000000000000000000 := by
  apply split (p:=102) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h300
private theorem h302 : ¬Fits 111 0x79fffffffffffffffffffffffd80 0xc000000000000000000000000070 0xbf5fa00000000000000000000000 0x8610000000000000000000000000 := by
  exact walk_sound 102 _ _ _ _ 0x7599f22751901a8111036a0a941ca8c924a38f9a6a547a11cd5a9d307058a 0 (by decide +kernel) 111
private theorem h303 : ¬Fits 111 0x79fffffffffffffffffffffffd80 0xc000000000000000000000000070 0xbf40000000000000000000000000 0x8653080000000000000000000000 := by
  exact walk_sound 102 _ _ _ _ 0x48b1aac2a6863434909114e6caa12060e1334a8a9018cd818262d99f2664d921639a23207c72330407871a45ba64240b1e228cd911431719224d417247d3352828688 0 (by decide +kernel) 111
private theorem h304 : ¬Fits 111 0x79ffffffffffffffffffffffff80 0xc000000000000000000000000070 0xbf40000000000000000000000000 0x8610000000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h301
  · intro e0 bit; exact h302
  · intro e0 e1 bit; exact h303
private theorem h305 : ¬Fits 111 0x7bffffffffffffffffffffffff80 0xc000000000000000000000000030 0xbf40000000000000000000000000 0x8610000000000000000000000000 := by
  apply split (p:=105) (by decide)
  · intro bit; exact h304
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h306 : ¬Fits 111 0x7bffffffffffffffffffffffffc0 0xc000000000000000000000000030 0xbf40000000000000000000000000 0x8400000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h295
  · intro e0 bit; exact h296
  · intro e0 e1 bit; exact h305
private theorem h307 : ¬Fits 111 0x7bbffffffffffffffffffffffd80 0xc361800000000000000000000030 0xb4000000000000000000000002d0 0x8c40000000000000000000000000 := by
  exact walk_sound 102 _ _ _ _ 0xd4d903c7490e4840c254039013465488a18908184a31091485c90d42494941a71a901c285b4445101e202d9192a7528c107da141e299a1268ce8a1874d933cd888c1668d13345498a288191218209a43eac98e284cc21402cc1824c1b0b14753b44444687 0 (by decide +kernel) 111
private theorem h308 : ¬Fits 111 0x7bbffffffffffffffffffffffd80 0xc060000000000000000000000030 0xb4000000000000000000000002d0 0x8e71000000000000000000000000 := by
  exact walk_sound 102 _ _ _ _ 0x1a33367942434dd2201c74e0d44d868b1e21aa02264f131c70e0e32d0d0d447861f6a44688161da22286108d227cf8740dca901cd500c3a6480d42dc68f449471f28406186e49b8f1a1c40a 0 (by decide +kernel) 111
private theorem h309 : ¬Fits 111 0x7bbffffffffffffffffffffffdc0 0xc060000000000000000000000030 0xb4000000000000000000000002d0 0x8c40000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h307
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h308
private theorem h310 : ¬Fits 111 0x7bfffffffffffffffffffffffdc0 0xc060000000000000000000000030 0xb400000000000000000000000000 0x8c40000000000000000000000000 := by
  apply split (p:=102) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h309
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h311 : ¬Fits 111 0x7bfffffffffffffffffffffffdc0 0xc000000000000000000000000030 0xb45a000000000000000000000000 0x8c40000000000000000000000000 := by
  exact walk_sound 104 _ _ _ _ 0x256ca8b121c8861a3a446a0668091b1a6c90e14c0e1344d898f3664898564480c16990954a4cd981e89415184103630793af3e81bb33840f1d2430a9240cd0186660ba1362c90e6660a23424da192a78e8e1619310328108f44d8b0b0e28688 0 (by decide +kernel) 111
private theorem h312 : ¬Fits 111 0x7bfffffffffffffffffffffffdc0 0xc000000000000000000000000030 0xb400000000000000000000000000 0x8c46200000000000000000000000 := by
  exact walk_sound 104 _ _ _ _ 0x296ad1b9624d0f1d6c74f1f325c896205889534789345044d0e4270894203d71b208891f38c0911188d83032587194050e201e1c5993c58d1822546343851a9b207100c0c28e23207d6131e2cd9d1451615228cd8c44d080f161c40d 0 (by decide +kernel) 111
private theorem h313 : ¬Fits 111 0x7bffffffffffffffffffffffffc0 0xc000000000000000000000000030 0xb400000000000000000000000000 0x8c40000000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h310
  · intro e0 bit; exact h311
  · intro e0 e1 bit; exact h312
private theorem h314 : ¬Fits 111 0x7bffffffffffffffffffffffffd0 0xc000000000000000000000000030 0xb400000000000000000000000000 0x8400000000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h306
  · intro e0 e1 bit; exact h313
private theorem h315 : ¬Fits 111 0x7fffffffffffffffffffffffffd0 0xc000000000000000000000000000 0xb400000000000000000000000000 0x8400000000000000000000000000 := by
  apply split (p:=106) (by decide)
  · intro bit; exact h314
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h316 : ¬Fits 111 0x7ffffffffffffffffffffffffff0 0xc000000000000000000000000000 0xb400000000000000000000000000 0x8000000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h273
  · intro e0 bit; exact h290
  · intro e0 e1 bit; exact h315
private theorem h317 : ¬Fits 111 0x7ffffffffffffffffffffffffd80 0xcf7fbcc000000000000000000000 0xa000000000000000000000000000 0x9000000000000000000000000000 := by
  exact walk_sound 104 _ _ _ _ 0x90f954848da1184db8e22b90113e7cb07386cb19507060a3478f8c3ea090f1a951374264e373add010 0 (by decide +kernel) 111
private theorem h318 : ¬Fits 111 0x7ffffffffffffffffffffffffd80 0xcf79800000000000000000000000 0xa050000000000000000000000000 0x9000000000000000000000000000 := by
  exact walk_sound 104 _ _ _ _ 0xd4e903a8c80d3090a22625468c5484a2322785103c6869b4e4c80e0e90b15483d81a1e61a11201ce241c75b9322291a01c81792187cb1c2694fad4450588 0 (by decide +kernel) 111
private theorem h319 : ¬Fits 111 0x7ffffffffffffffffffffffffd80 0xcf79800000000000000000000000 0xa000000000000000000000000000 0x9048000000000000000000000000 := by
  exact walk_sound 104 _ _ _ _ 0x161d1c7931220c50153ab8b0e1aa8c954460b0f4874923524c88e10b9014486c80f3c8489b6e50588408859f56586a32aa8fa74030507 0 (by decide +kernel) 111
private theorem h320 : ¬Fits 111 0x7fffffffffffffffffffffffff80 0xcf79800000000000000000000000 0xa000000000000000000000000000 0x9000000000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h317
  · intro e0 bit; exact h318
  · intro e0 e1 bit; exact h319
private theorem h321 : ¬Fits 111 0x7dffffffffffffffffffffffff00 0xcffcc00000000000000000000000 0xa280000000000000000000000000 0x9000000000000000000000000048 := by
  exact walk_sound 103 _ _ _ _ 0x418a32070723265921112b8f983e7490c1480f251c9db121475b8f38a071016351982c8491b4e48c35243049b363cd951e24f3220385af3a58da31670d901424c1d1c65b94127da121430cb43661a196868688 0 (by decide +kernel) 111
private theorem h322 : ¬Fits 111 0x7dffffffffffffffffffffffff00 0xce60000000000000000000000000 0xa3c5000000000000000000000000 0x9000000000000000000000000048 := by
  exact walk_sound 103 _ _ _ _ 0x181b186cd90264d298625088e6284d9b1c20f301a407995888fae3c3d9a22048f324444f9b2830e24288da131820528464d01f1440d232494720303c50b3260b9b5e5071e6a498b71e28609 0 (by decide +kernel) 111
private theorem h323 : ¬Fits 111 0x7dffffffffffffffffffffffff00 0xce60000000000000000000000000 0xa280000000000000000000000000 0x9120000000000000000000000048 := by
  exact walk_sound 103 _ _ _ _ 0x34606c9a11a38ea11a5181e207cd8e24c8c153cc081312cd112428c70d5a7cb1e684c80916d89a32268c952eacb0e1ad0e9136d498b4074735203448a627c79d443cf9f1824834404931724251a312dc78c16bce954a6070b445d9141c3589d2874e901a7cf0b3ec088d126cf9042747353030508 0 (by decide +kernel) 111
private theorem h324 : ¬Fits 111 0x7dffffffffffffffffffffffff80 0xce60000000000000000000000000 0xa280000000000000000000000000 0x9000000000000000000000000048 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h321
  · intro e0 bit; exact h322
  · intro e0 e1 bit; exact h323
private theorem h325 : ¬Fits 111 0x7fffffffffffffffffffffffff80 0xce60000000000000000000000000 0xa280000000000000000000000000 0x9000000000000000000000000000 := by
  apply split (p:=105) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h324
private theorem h326 : ¬Fits 111 0x7fffffffffffffffffffffffff80 0xce60000000000000000000000000 0xa000000000000000000000000000 0x9240000000000000000000000000 := by
  exact walk_sound 105 _ _ _ _ 0x6eacc1c426dba32268d141829624267d18a2074f964475b93182c4aa2e48e9e1c40d152c75793183db212c78f13185cd154ad480e162162122b099c1c9089942391a230b088e102d6a1307ce8e167500e1edc80d14cd09242512171c4581b2c7c8b3283479e3c2cfb41e20f301e3052334ccfb64040487 0 (by decide +kernel) 111
private theorem h327 : ¬Fits 111 0x7fffffffffffffffffffffffffc0 0xce60000000000000000000000000 0xa000000000000000000000000000 0x9000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h320
  · intro e0 bit; exact h325
  · intro e0 e1 bit; exact h326
private theorem h328 : ¬Fits 111 0x7afffffffffffffffffffffffe40 0xcddd980000000000000000000000 0xa500000000000000000000000000 0x90000000000000000000000000b4 := by
  exact walk_sound 102 _ _ _ _ 0x6cd10916c60b9d2c3c6096850c211285b94222d99e2a909282e3889c3c4cdb42830d3322dc58e1219323288500e204d09a6e4c4a654506113c707a2585071a2e3ca2c2e49220688498d 0 (by decide +kernel) 111
private theorem h329 : ¬Fits 111 0x7afffffffffffffffffffffffe40 0xcd98000000000000000000000000 0xa5a5000000000000000000000000 0x90000000000000000000000000b4 := by
  exact walk_sound 102 _ _ _ _ 0x315a5890e5a7c79c6044a1b3449031243830b2cd49a6407151f2884e8a1a2d4a2245ca981cacd992e9cc10162551e2a7120b126cc9530acb091c851145a4c71c5c452311a3c50c 0 (by decide +kernel) 111
private theorem h330 : ¬Fits 111 0x7afffffffffffffffffffffffe40 0xcd98000000000000000000000000 0xa500000000000000000000000000 0x90900000000000000000000000b4 := by
  exact walk_sound 102 _ _ _ _ 0x6cd1a1d2419b353c405a93658f9d164c5153e4ca922e71a8f0c39021208da0f2434636688c9152a64aaa2c307332c610332034eb71ac9b0f18294143084d8a1a81a141865b9628d0cb3342c309 0 (by decide +kernel) 111
private theorem h331 : ¬Fits 111 0x7affffffffffffffffffffffff40 0xcd98000000000000000000000000 0xa500000000000000000000000000 0x90000000000000000000000000b4 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h328
  · intro e0 bit; exact h329
  · intro e0 e1 bit; exact h330
private theorem h332 : ¬Fits 111 0x7bffffffffffffffffffffffff40 0xcd98000000000000000000000000 0xa500000000000000000000000000 0x9000000000000000000000000024 := by
  apply split (p:=104) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h331
private theorem h333 : ¬Fits 111 0x7bfffffffffffffffffffffffd40 0xcc66000000000000000000000000 0xa54a000000000000000000000000 0x9000000000000000000000000024 := by
  exact walk_sound 103 _ _ _ _ 0x11b12e8078d608081f461860e38c4f91386490c4480a2b2a41113445888610290952c8c91e3c584231a8041c505088a5e64b14505c9216e35a9f54dd9361c3030b 0 (by decide +kernel) 111
private theorem h334 : ¬Fits 111 0x7bfffffffffffffffffffffffd40 0xcc00000000000000000000000000 0xa55aa50000000000000000000000 0x9000000000000000000000000024 := by
  exact walk_sound 103 _ _ _ _ 0x1a2028850061e89191461922b28306a4427198f18788232c3c31a624198e1a289ad3060c122869ab432cdb9a1a74c1646ccfa12441b242488e0f1434a344444f372634ea11c81b941e1840b 0 (by decide +kernel) 111
private theorem h335 : ¬Fits 111 0x7bfffffffffffffffffffffffd40 0xcc00000000000000000000000000 0xa54a000000000000000000000000 0x9048000000000000000000000024 := by
  exact walk_sound 103 _ _ _ _ 0x6cd4e1e1e394172694d0f2021518268072152d09101a90996488489730590b6203452a2c5500d42d068f0c7910e4cb59911485aa33e3040b 0 (by decide +kernel) 111
private theorem h336 : ¬Fits 111 0x7bffffffffffffffffffffffff40 0xcc00000000000000000000000000 0xa54a000000000000000000000000 0x9000000000000000000000000024 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h333
  · intro e0 bit; exact h334
  · intro e0 e1 bit; exact h335
private theorem h337 : ¬Fits 111 0x7affffffffffffffffffffffff00 0xcc000000000000000000000000cc 0xa794000000000000000000000000 0x9120000000000000000000000024 := by
  exact walk_sound 102 _ _ _ _ 0xd92972a2d1122e7c70d4854c264838f1a584098918dd9a022c8d1230b0a8e167cf8b36cc9901821aa0287cf8b2498b8d1ccc916403d235243841b4438cb5243cf334c897922c7869d404859412c4d144640da0247da8e1230e1d18717951e84f2f322c68a 0 (by decide +kernel) 111
private theorem h338 : ¬Fits 111 0x7affffffffffffffffffffffff00 0xcc000000000000000000000000cc 0xa500000000000000000000000000 0x9364800000000000000000000024 := by
  exact walk_sound 102 _ _ _ _ 0x30d9a953a74933303ca9b1a50b314044e9c1e5ce141431418284918c3ecca0e10cd9182c35a1d2870d15183901430846a22480c8e22205b7565098d6664ba444307a11e5d1124481a931a29b1f24807242e406213845037203c58868989141a7ce1c2038c2026859931e3103440490332c45014665471c6c3180e2020589 0 (by decide +kernel) 111
private theorem h339 : ¬Fits 111 0x7affffffffffffffffffffffff40 0xcc000000000000000000000000cc 0xa500000000000000000000000000 0x9120000000000000000000000024 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h337
  · intro e0 e1 bit; exact h338
private theorem h340 : ¬Fits 111 0x7bffffffffffffffffffffffff40 0xcc00000000000000000000000000 0xa500000000000000000000000000 0x9120000000000000000000000024 := by
  apply split (p:=104) (by decide)
  · intro bit; exact h339
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h341 : ¬Fits 111 0x7bffffffffffffffffffffffffc0 0xcc00000000000000000000000000 0xa500000000000000000000000000 0x9000000000000000000000000024 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h332
  · intro e0 bit; exact h336
  · intro e0 e1 bit; exact h340
private theorem h342 : ¬Fits 111 0x7fffffffffffffffffffffffffc0 0xcc00000000000000000000000000 0xa500000000000000000000000000 0x9000000000000000000000000000 := by
  apply split (p:=106) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h341
private theorem h343 : ¬Fits 111 0x7bfffffffffffffffffffffffec0 0xcccc000000000000000000000000 0xa000000000000000000000000028 0x9480000000000000000000000000 := by
  exact walk_sound 104 _ _ _ _ 0x374448b0c6e8488b38d918f32c0d0b1a9cd14305ca0f2258e224e4c71014b0f14446c7116878ba144d080d14b8e16445db8c1e79a102484bb616307090e549b34040ea12279991123d09e3e4523624405b16c78f8e206900b2cc4a0f1ac5b1c28719926e38807525cc9e38387a640350b11c4059c40450b2202d01e647c607129c91a52b091562d91103ab88934254eb64050506 0 (by decide +kernel) 111
private theorem h344 : ¬Fits 111 0x7b7ffffffffffffffffffffffe40 0xcc00000000000000000000000198 0xa1e1400000000000000000000028 0x9480000000000000000000000000 := by
  exact walk_sound 102 _ _ _ _ 0x33364091e3c2c70d3a808212a8ca1016316952878d8d1c70e9436c888e0c88d9b2018cad1c445895064b2d48310b16c407283449a2e3454ba3164d89b2078f89227901632506a02280c0e12307b1367471a40447b23a4d3231234c1e2480e9012185b14650e18242d1172a7d811123860a 0 (by decide +kernel) 111
private theorem h345 : ¬Fits 111 0x7b7ffffffffffffffffffffffe40 0xcc00000000000000000000000198 0xa0a0000000000000000000000028 0x95a9000000000000000000000000 := by
  exact walk_sound 102 _ _ _ _ 0x66a11312c74db6666090f4e3ca1e24343354248e1c245d518183969b2480e8d18452164c5480b0c24735444cc1d1c7501012747a4324430d3c787a03ec488e36648194c5c69e3035a8e121858a 0 (by decide +kernel) 111
private theorem h346 : ¬Fits 111 0x7b7ffffffffffffffffffffffec0 0xcc00000000000000000000000198 0xa0a0000000000000000000000028 0x9480000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h344
  · intro e0 e1 bit; exact h345
private theorem h347 : ¬Fits 111 0x7bfffffffffffffffffffffffec0 0xcc00000000000000000000000000 0xa0a0000000000000000000000028 0x9480000000000000000000000000 := by
  apply split (p:=103) (by decide)
  · intro bit; exact h346
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h348 : ¬Fits 111 0x7bfffffffffffffffffffffffec0 0xcc00000000000000000000000000 0xa000000000000000000000000028 0x9494800000000000000000000000 := by
  exact walk_sound 104 _ _ _ _ 0x358335250c35385cc972e5121c2e24711365ca99526ca166490b9614b1b231c35636424d99a2c618101e1c60a6a889a33a30db72c388893ec90103828e9b2644e9f20758121c7c9252c38f371e2848c0c41a372e586a8265d1901c98d17448878d46512171e3050f2eccf1240552171e30d1e2275b0d203848b 0 (by decide +kernel) 111
private theorem h349 : ¬Fits 111 0x7bffffffffffffffffffffffffc0 0xcc00000000000000000000000000 0xa000000000000000000000000028 0x9480000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h343
  · intro e0 bit; exact h347
  · intro e0 e1 bit; exact h348
private theorem h350 : ¬Fits 111 0x7fffffffffffffffffffffffffc0 0xcc00000000000000000000000000 0xa000000000000000000000000000 0x9480000000000000000000000000 := by
  apply split (p:=106) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h349
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h351 : ¬Fits 111 0x7fffffffffffffffffffffffffe0 0xcc00000000000000000000000000 0xa000000000000000000000000000 0x9000000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h327
  · intro e0 bit; exact h342
  · intro e0 e1 bit; exact h350
private theorem h352 : ¬Fits 111 0x7dfffffffffffffffffffffffe20 0xc3c7860000000000000000000000 0xaa00000000000000000000000000 0x9000000000000000000000000048 := by
  exact walk_sound 103 _ _ _ _ 0x587099b3c44b25221459f3e788a1248cb8e0a30e222494c361e2c51b2e49b8b1c251354448d212098e90122d81d2a7ce92164d025684060a464d0853a5c78934806341e28aa5247160f22c8d246e8080d 0 (by decide +kernel) 111
private theorem h353 : ¬Fits 111 0x7dfffffffffffffffffffffffe20 0xc386000000000000000000000000 0xaaaa000000000000000000000000 0x9000000000000000000000000048 := by
  exact walk_sound 103 _ _ _ _ 0x324444b8d327c90e6470aa01e88d8c1c291122c8c7206850799365cfaa264048b627481b364479d46511b724405333e4ceb12440f95504c6934a55b8c1c2c485 0 (by decide +kernel) 111
private theorem h354 : ¬Fits 111 0x7dfffffffffffffffffffffffe20 0xc386000000000000000000000000 0xaa00000000000000000000000000 0x9090000000000000000000000048 := by
  exact walk_sound 103 _ _ _ _ 0x366a7c88d4244b1d1e84f111231b1b2a8108d18ccc1540cc78c128c71a42350b2223c28a68b87983a246ae3448b3526447344638cb5263c9a46e486994638eb42a28d1e1ed070c2a74b1b1e6c8312e1448b 0 (by decide +kernel) 111
private theorem h355 : ¬Fits 111 0x7dffffffffffffffffffffffff20 0xc386000000000000000000000000 0xaa00000000000000000000000000 0x9000000000000000000000000048 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h352
  · intro e0 bit; exact h353
  · intro e0 e1 bit; exact h354
private theorem h356 : ¬Fits 111 0x7cfffffffffffffffffffffffe20 0xc3c3000000000000000000000000 0xab54000000000000000000000000 0x90000000000000000000000000d8 := by
  exact walk_sound 102 _ _ _ _ 0xd19b1324c7a7265d0a01a3c5aa305cd312840da31c7d313222862d305161e2894f0a1a70e9336dca8a1874e8e308cb21303861f6e49a1b6ed1ab61434589 0 (by decide +kernel) 111
private theorem h357 : ¬Fits 111 0x7cfffffffffffffffffffffffe20 0xc300000000000000000000000000 0xabff540000000000000000000000 0x90000000000000000000000000d8 := by
  exact walk_sound 102 _ _ _ _ 0x323c48da724410a3169518f0a88c121230f271e6861a1e24f9818cc80d1440b9b20d0c243ad1b36204ce142c7592622ccc96447c689168901f1480bb2244060e 0 (by decide +kernel) 111
private theorem h358 : ¬Fits 111 0x7cfffffffffffffffffffffffe20 0xc300000000000000000000000000 0xab54000000000000000000000000 0x90900000000000000000000000d8 := by
  exact walk_sound 102 _ _ _ _ 0xd9a3542386a6384cd9820545b33460e1c12818941a3c63446491a044304994c48e9b2214d321e3069e2094a9336d47361e318a468d0b96341458a 0 (by decide +kernel) 111
private theorem h359 : ¬Fits 111 0x7cffffffffffffffffffffffff20 0xc300000000000000000000000000 0xab54000000000000000000000000 0x90000000000000000000000000d8 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h356
  · intro e0 bit; exact h357
  · intro e0 e1 bit; exact h358
private theorem h360 : ¬Fits 111 0x7dffffffffffffffffffffffff20 0xc300000000000000000000000000 0xab54000000000000000000000000 0x9000000000000000000000000048 := by
  apply split (p:=104) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h359
private theorem h361 : ¬Fits 111 0x7cffffffffffffffffffffffff00 0xc718000000000000000000000000 0xaa000000000000000000000000aa 0x9120000000000000000000000048 := by
  exact walk_sound 102 _ _ _ _ 0x66cce1316d909214d119444552161c3c6353a49b952c75b13163109f3e3851d6a3880d12919905cc5b8a687470b668079f3e4070c6c4d1913c7891b6c4870b6c70ca26c406193c40d34243c5896a8889e6e5082524690893ec5b8d1cc4c94428458946dc90e4450fb43c3c508 0 (by decide +kernel) 111
private theorem h362 : ¬Fits 111 0x7cffffffffffffffffffffffff00 0xc300000000000000000000000000 0xaa000000000000000000000000aa 0x95a900000000000000000000004a := by
  exact walk_sound 102 _ _ _ _ 0x19a13c891932e886914661597142cc272088c901c49ab4627490a6454a252e4c58c546cc1a2844b0e68dcd111ad0c133c7c88d189ca962850b8d42d098e16258b12e447262a511121ac4c124641092465888e12a8b963e70692424da95126d892623078e16d181d22353122e8d11018a8c16407c68c40dca0b14d5194425d216223111b564c721623988f1a2c488 0 (by decide +kernel) 111
private theorem h363 : ¬Fits 111 0x7cffffffffffffffffffffffff20 0xc300000000000000000000000000 0xaa000000000000000000000000aa 0x9120000000000000000000000048 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h361
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h362
private theorem h364 : ¬Fits 111 0x7dffffffffffffffffffffffff20 0xc300000000000000000000000000 0xaa00000000000000000000000000 0x9120000000000000000000000048 := by
  apply split (p:=104) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h363
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h365 : ¬Fits 111 0x7dffffffffffffffffffffffffa0 0xc300000000000000000000000000 0xaa00000000000000000000000000 0x9000000000000000000000000048 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h355
  · intro e0 bit; exact h360
  · intro e0 e1 bit; exact h364
private theorem h366 : ¬Fits 111 0x7fffffffffffffffffffffffffa0 0xc300000000000000000000000000 0xaa00000000000000000000000000 0x9000000000000000000000000000 := by
  apply split (p:=105) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h365
private theorem h367 : ¬Fits 111 0x7fffffffffffffffffffffffff20 0xc180000000000000000000000000 0xaaa8000000000000000000000000 0x9000000000000000000000000000 := by
  exact walk_sound 105 _ _ _ _ 0xd92123670993605070b2e90f9f1624bb02ad048f185d69c6ad4a9834d5012427ce8f1484fa21e85b96122c6b46a60b9520b8a11422cdb734286a11a64f1142412181c2511d1a79b911c2860862951121055a201e318a020657181e3559e285cd9a1a94e8846a09101c294992660c142470e9842dc88d167d09646dc88b3cdc8a4409d1881430485 0 (by decide +kernel) 111
private theorem h368 : ¬Fits 111 0x7fffffffffffffffffffffffff20 0xc000000000000000000000000000 0xabfd500000000000000000000000 0x9000000000000000000000000000 := by
  exact walk_sound 105 _ _ _ _ 0x1e60809213829328322c82442551894e692961a2901b22152b41e2c71b38b0b252e6922148d0e1f56acaac5a50b182c7d39d4064f961ad12124a7489312b4e943858813668489952588093c787a346382a13e8190e202050c 0 (by decide +kernel) 111
private theorem h369 : ¬Fits 111 0x7fffffffffffffffffffffffff20 0xc000000000000000000000000000 0xaaa8000000000000000000000000 0x9120000000000000000000000000 := by
  exact walk_sound 105 _ _ _ _ 0x1b4ecd5a326b571d203842a687888a2061a9f1a809282c2878c38c0f922a5ca1b585050e3c7c72230d490f182cf364c491a13264a8b1c70e0f48b49901874e8d3cbca8e48a54953879a2f3244622285900b4a885881abd112428458d687c89a6c585880a3c509 0 (by decide +kernel) 111
private theorem h370 : ¬Fits 111 0x7fffffffffffffffffffffffffa0 0xc000000000000000000000000000 0xaaa8000000000000000000000000 0x9000000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h367
  · intro e0 bit; exact h368
  · intro e0 e1 bit; exact h369
private theorem h371 : ¬Fits 111 0x7dffffffffffffffffffffffff80 0xc000000000000000000000000060 0xaf50000000000000000000000000 0x9240000000000000000000000000 := by
  exact walk_sound 104 _ _ _ _ 0x507cd1b2e7919b2a8921316b11932c54b913668915545088c1269b222865392486c6091e7500f366da9120345293248b95324181e2a85a901a296982a6db101a807b722385ad30550b0204d1a72e60f206648d8c30850871e30d191c89096505038f1644488 0 (by decide +kernel) 111
private theorem h372 : ¬Fits 111 0x7dfffffffffffffffffffffffe80 0xc0c0000000000000000000000060 0xaa00000000000000000000000000 0x96d2000000000000000000000000 := by
  exact walk_sound 103 _ _ _ _ 0x6694fa05e6caa64634d1b266d914142db241a84f9e18388343e39b201a7ce8d163d3132e7c7a040cc88e1825b3140486b43e3111a2a34525225500e40dc69016cd20d367498c44706994c5c78a58609a13e3503622318142c89a0d34dda8c142c487 0 (by decide +kernel) 111
private theorem h373 : ¬Fits 111 0x7dfffffffffffffffffffffffe80 0xc000000000000000000000000060 0xaaaa000000000000000000000000 0x96d2000000000000000000000000 := by
  exact walk_sound 103 _ _ _ _ 0x1d60886171cc8f9216bcc9236b4b901a98b961e58e10348c9964a5088e12a8c942854e905848d1a525088c5c54d1d344461b5c54821302588b1c34507 0 (by decide +kernel) 111
private theorem h374 : ¬Fits 111 0x7dfffffffffffffffffffffffe80 0xc000000000000000000000000060 0xaa00000000000000000000000000 0x96d6d20000000000000000000000 := by
  exact walk_sound 103 _ _ _ _ 0x22b19b73a70cad586082d2454d186c7c91c2e5481c444cfa92a48633663ca8e6a7c90b5a74b263a4098c6a789202498b1116690923cd888b4cdda92141c48d 0 (by decide +kernel) 111
private theorem h375 : ¬Fits 111 0x7dffffffffffffffffffffffff80 0xc000000000000000000000000060 0xaa00000000000000000000000000 0x96d2000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h372
  · intro e0 bit; exact h373
  · intro e0 e1 bit; exact h374
private theorem h376 : ¬Fits 111 0x7dffffffffffffffffffffffffa0 0xc000000000000000000000000060 0xaa00000000000000000000000000 0x9240000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h371
  · intro e0 e1 bit; exact h375
private theorem h377 : ¬Fits 111 0x7fffffffffffffffffffffffffa0 0xc000000000000000000000000000 0xaa00000000000000000000000000 0x9240000000000000000000000000 := by
  apply split (p:=105) (by decide)
  · intro bit; exact h376
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h378 : ¬Fits 111 0x7fffffffffffffffffffffffffe0 0xc000000000000000000000000000 0xaa00000000000000000000000000 0x9000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h366
  · intro e0 bit; exact h370
  · intro e0 e1 bit; exact h377
private theorem h379 : ¬Fits 111 0x7effffffffffffffffffffffff00 0xc79e300000000000000000000000 0xa0000000000000000000000000a0 0x9900000000000000000000000000 := by
  exact walk_sound 103 _ _ _ _ 0x81b9e4028896324cb292a38816404909a1e30b172ad951220344b34084723425d7111c3d617264d20c42c890f14b8f11388460a44d4790388491d645072256d46316a345091078a9b3ac8c1464d91104ab8911365d6144e64b0b 0 (by decide +kernel) 111
private theorem h380 : ¬Fits 111 0x7effffffffffffffffffffffff00 0xc78c000000000000000000000000 0xa2800000000000000000000000a2 0x9900000000000000000000000000 := by
  exact walk_sound 103 _ _ _ _ 0xd462b36492175a4d9b240406b2384cf1b2c3453144390201a3d0a32e9ca121431bb43e4910f466090c368081b6a48519663db9016344b74449b1c247db131829a9e1c74f8a128da121e2d8a22255a9824d519338c0892187c9a828452372228fa2422d0b5223cab4286cfb43430688 0 (by decide +kernel) 111
private theorem h381 : ¬Fits 111 0x7effffffffffffffffffffffff00 0xc78c000000000000000000000000 0xa0000000000000000000000000a0 0x9b64000000000000000000000000 := by
  exact walk_sound 103 _ _ _ _ 0xd2768c0c10608080c24b8d2e3e5111f423040a628081f3e205232e8cb101835aa52a8cba52a3c71f323cd292a3171f2ec480e3cc89954851a09102868b 0 (by decide +kernel) 111
private theorem h382 : ¬Fits 111 0x7effffffffffffffffffffffff40 0xc78c000000000000000000000000 0xa0000000000000000000000000a0 0x9900000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h379
  · intro e0 bit; exact h380
  · intro e0 e1 bit; exact h381
private theorem h383 : ¬Fits 111 0x7effffffffffffffffffffffff40 0xc180000000000000000000000000 0xa0000000000000000000000000a0 0x9dc8000000000000000000000000 := by
  exact walk_sound 104 _ _ _ _ 0xd4c963e90f31404199e306ce1214395162ecd090268ce3328385093ad1114444509824347b564d86b238406282664e9c20487193c5901d263d0a144291b6243848b0cdce9c1838f9f2a40da0249072530304a036292b7202c6a93458f19224cd1d2c819931e2d616268d10b3cb4b0d386c91d684852124d08214aa118a1824308 0 (by decide +kernel) 111
private theorem h384 : ¬Fits 111 0x7effffffffffffffffffffffff60 0xc180000000000000000000000000 0xa0000000000000000000000000a0 0x9900000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h382
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h383
private theorem h385 : ¬Fits 111 0x7fffffffffffffffffffffffff60 0xc180000000000000000000000000 0xa000000000000000000000000000 0x9900000000000000000000000000 := by
  apply split (p:=104) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h384
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h386 : ¬Fits 111 0x7efffffffffffffffffffffffe20 0xc0c00000000000000000000000c0 0xa3c5000000000000000000000000 0x9900000000000000000000000000 := by
  exact walk_sound 103 _ _ _ _ 0xbcea0188989528818a26684e323c48f1f202d10f485c88c1ccda9c1a3d81e2888d8a1839b1f1a8510f428d03422385893cc1bb430545b23a40e991c2c6b2384cf211c30d172c719941c2c4a32660d9a1c41094485c80c3a68a1d66444965e4990f182c505 0 (by decide +kernel) 111
private theorem h387 : ¬Fits 111 0x7efffffffffffffffffffffffe20 0xc0000000000000000000000000c0 0xa3e7c50000000000000000000000 0x9900000000000000000000000000 := by
  exact walk_sound 103 _ _ _ _ 0x12982288a1d3e35128284881e6468f3544a58365e8c89d4a2481464687b23a58532424ce18226cd910a245b23a5109f2025aa22084f901214d9c246da94202860e 0 (by decide +kernel) 111
private theorem h388 : ¬Fits 111 0x7efffffffffffffffffffffffe20 0xc0000000000000000000000000c0 0xa3c5000000000000000000000000 0x9999000000000000000000000000 := by
  exact walk_sound 103 _ _ _ _ 0xd8f1d6e68f1118d4e1438b4a101e94b1a2c94d153ec09944454eb7163078e 0 (by decide +kernel) 111
private theorem h389 : ¬Fits 111 0x7effffffffffffffffffffffff20 0xc0000000000000000000000000c0 0xa3c5000000000000000000000000 0x9900000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h386
  · intro e0 bit; exact h387
  · intro e0 e1 bit; exact h388
private theorem h390 : ¬Fits 111 0x7effffffffffffffffffffffff20 0xc0000000000000000000000000c0 0xa140000000000000000000000000 0x9b64000000000000000000000000 := by
  exact walk_sound 104 _ _ _ _ 0x5480c143a7d7a2206961724ccd8b3e8068f64489926e64a0a2279b222260e1530b0a0e1ea88942c847a536d8a10142523422808332a50f911cccd904c7460b426539522385282e4cb251c78a262c487a23a38dac282cdac2a95a302e586a11828488 0 (by decide +kernel) 111
private theorem h391 : ¬Fits 111 0x7effffffffffffffffffffffff60 0xc0000000000000000000000000c0 0xa140000000000000000000000000 0x9900000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h389
  · intro e0 e1 bit; exact h390
private theorem h392 : ¬Fits 111 0x7fffffffffffffffffffffffff60 0xc000000000000000000000000000 0xa140000000000000000000000000 0x9900000000000000000000000000 := by
  apply split (p:=104) (by decide)
  · intro bit; exact h391
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h393 : ¬Fits 111 0x7ffffffffffffffffffffffffb60 0xc030000000000000000000000000 0xa000000000000000000000000000 0x9932000000000000000000000000 := by
  exact walk_sound 105 _ _ _ _ 0xccd953a90e353c50e1a20444a93850f1b224cf252470eaf204448b68909a1383881b3a41237224859c44450ad2e40fa46e44dac22819923039b85182c488 0 (by decide +kernel) 111
private theorem h394 : ¬Fits 111 0x7ffffffffffffffffffffffffb60 0xc000000000000000000000000000 0xa028000000000000000000000000 0x9932000000000000000000000000 := by
  exact walk_sound 105 _ _ _ _ 0x62958b33a38cac2a5d2182a3462b2a5cf96406c6a338c478e182d2b75254f196654a163c4929920210a1644c6133a49294207d70f20d869a363c70f3e7c82342d5a0e1a18589 0 (by decide +kernel) 111
private theorem h395 : ¬Fits 111 0x7ffffffffffffffffffffffffb60 0xc000000000000000000000000000 0xa000000000000000000000000000 0x99364c8000000000000000000000 := by
  exact walk_sound 105 _ _ _ _ 0xc1e54993a5462c62e588902d406d50864cce9f1075996545591e507591c30585b3625499b404d99e5055b26225521842d19956a4c914 0 (by decide +kernel) 111
private theorem h396 : ¬Fits 111 0x7fffffffffffffffffffffffff60 0xc000000000000000000000000000 0xa000000000000000000000000000 0x9932000000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h393
  · intro e0 bit; exact h394
  · intro e0 e1 bit; exact h395
private theorem h397 : ¬Fits 111 0x7fffffffffffffffffffffffffe0 0xc000000000000000000000000000 0xa000000000000000000000000000 0x9900000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h385
  · intro e0 bit; exact h392
  · intro e0 e1 bit; exact h396
private theorem h398 : ¬Fits 111 0x7ffffffffffffffffffffffffff0 0xc000000000000000000000000000 0xa000000000000000000000000000 0x9000000000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h351
  · intro e0 bit; exact h378
  · intro e0 e1 bit; exact h397
private theorem h399 : ¬Fits 111 0x7ffffffffffffffffffffffffff8 0xc000000000000000000000000000 0xa000000000000000000000000000 0x8000000000000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h246
  · intro e0 bit; exact h316
  · intro e0 e1 bit; exact h398
private theorem h400 : ¬Fits 111 0x7ffffffffffffffffffffffffffc 0xc000000000000000000000000000 0x8000000000000000000000000000 0x8000000000000000000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h151
  · intro e0 bit; exact h399
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h401 : ¬Fits 111 0x7ffffffffffffffffffffffffffe 0x8000000000000000000000000000 0x8000000000000000000000000000 0x8000000000000000000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h400
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬TargetSums.Avoidable 111 3 := initial h401
end KG111At111

namespace KB111
theorem forced_111 : ¬TargetSums.Avoidable 111 3 := KG111At111.result
end KB111


theorem TargetSums.composite_111 : TargetSums.composite_111.Statement := KB111.forced_111
