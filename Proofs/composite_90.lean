import TargetSums.Statements

namespace KS90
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
end KS90

namespace KS90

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

end KS90

namespace KS90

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
end KS90

namespace KG90At90
open KS90
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 90 0x3fffffffffffffffeffefb0 0x7fffffffffffc0000000000 0x40000000000000000000000 0x40000000000000000000000 := by
  exact walk_sound 84 _ _ _ _ 0x4468e1e58e8d3e48f8e2c756924498f1e3c7449a323479f0e9d30458545a51c7481c12387a00e9428e4298587342cca8168d0840ab15aa 0 (by decide +kernel) 90
private theorem h1 : ¬Fits 90 0x3fffffffffffffffeffefb0 0x7fffffc0000000000000000 0x40000040000000000000000 0x40000000000000000000000 := by
  exact walk_sound 84 _ _ _ _ 0xd3c24f195044d272269594383868e4a28a9d5a88f073c6542a124cd1e12347874a28a1e583c99d283c99f3278aac2c6868f42153084e70a903a48a9d2459604209ca133c294a7563ca14464c81e1c6821d3e5159e22584a226389193854e192cad617 0 (by decide +kernel) 90
private theorem h2 : ¬Fits 90 0x3ffffffffffffffffffefb0 0x7fffffc0000000000000000 0x40000000000000000000000 0x40000000000000000000000 := by
  apply split (p:=24) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h1
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h3 : ¬Fits 90 0x3ffbfffffffffffffffe7b0 0x7fffff80000000000000000 0x40040000000000000000000 0x40000000000000000001000 := by
  exact walk_sound 83 _ _ _ _ 0xc161e78e1942b489e2e4521220551a92624f1a584081e40b0a081c808ac241cf8e3a4c4921c80698465ce10224ce8f32851ad2c6c7a72420e8e347501c2824d844e3c92412253985aa5090363c6a6263c3a20894a8a 0 (by decide +kernel) 90
private theorem h4 : ¬Fits 90 0x3ffbfffffffffffffffe7b0 0x7ffc0000000000000000000 0x400c0080000000000000000 0x40000000000000000001000 := by
  exact walk_sound 83 _ _ _ _ 0x99240587132a4478d12108103c40e8d1c64d9e267d18e3480a9844915a84ab0f18089160d26591233884f133894716385482144b4517 0 (by decide +kernel) 90
private theorem h5 : ¬Fits 90 0x3ffbfffffffffffffffe7b0 0x7ffc0000000000000000000 0x40040000000000000000000 0x40080000000000000001002 := by
  exact walk_sound 83 _ _ _ _ 0x1936914aa347499a38784072444a1f2e3cb9f4e3c70d26a13133e78c9d2a248903854d13345cc22485d0142a80c234290b965444a84269078e0aa8a9a563c29e246d593081ca283a54c913899414127102b22a8f14584c3943a7881f544840a 0 (by decide +kernel) 90
private theorem h6 : ¬Fits 90 0x3ffbfffffffffffffffefb0 0x7ffc0000000000000000000 0x40040000000000000000000 0x40000000000000000001000 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h3
  · intro e0 bit; exact h4
  · intro e0 e1 bit; exact h5
private theorem h7 : ¬Fits 90 0x3ffffffffffffffffffefb0 0x7ffc0000000000000000000 0x40040000000000000000000 0x40000000000000000000000 := by
  apply split (p:=78) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h6
private theorem h8 : ¬Fits 90 0x3ffffffffffffffffffffb0 0x7ffc0000000000000000000 0x40000000000000000000000 0x40000000000000000000000 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h2
  · intro e0 bit; exact h7
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h9 : ¬Fits 90 0x3effffffffffffffffffd80 0x7fffffc0000000000000000 0x41000000000000000000000 0x40000000000000000000040 := by
  exact walk_sound 82 _ _ _ _ 0x694ab3044a0e3434718303438f4898c0b1e68e9b16751174e7cd8a4a4461c58a8b1f4a5149d5660e0e4650c1a3838a0a4c59012 0 (by decide +kernel) 90
private theorem h10 : ¬Fits 90 0x3effffffffffffffffffd80 0x7fff8000000000000000000 0x41208000000000000000000 0x40000000000000000000040 := by
  exact walk_sound 82 _ _ _ _ 0x9840e426c91e5a4939e2a5148d20710961068e943690918308470f 0 (by decide +kernel) 90
private theorem h11 : ¬Fits 90 0x3effffffffffffffffffd80 0x7fff8000000000000000000 0x41000000000000000000000 0x40200000000000000000040 := by
  exact walk_sound 82 _ _ _ _ 0x155254a903444d94464858f507c59c146d28f542861a2a3d19b562858d3640b172c3869332a088b0e58d8f308d1133250e0b1a60d0732552120e28a14188d1a21e3941a1678e8e14750ac201d4111c5098e0e5d4131450e973c68688 0 (by decide +kernel) 90
private theorem h12 : ¬Fits 90 0x3efffffffffffffffffff80 0x7fff8000000000000000000 0x41000000000000000000000 0x40000000000000000000040 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h9
  · intro e0 bit; exact h10
  · intro e0 e1 bit; exact h11
private theorem h13 : ¬Fits 90 0x3efffffffffffffffffff80 0x7ff80000000000000000000 0x45100000000000000000000 0x40000000000000000000040 := by
  exact walk_sound 83 _ _ _ _ 0xa4c8e38648884a5cb8c3aa06884c504aa3c48b171040f14123839b3224896542441c5624a1552244074c98c9830896992a507282c38c2628405a93638a9a1c249191e6130c1c20c1c20586942a40b9344994ad221cd11569cd153694a8f28384225048d1e505858a 0 (by decide +kernel) 90
private theorem h14 : ¬Fits 90 0x3afffffffffffffffffff00 0x7ffff000000000000000000 0x41000000000000000000010 0x44000000000000000000044 := by
  exact walk_sound 81 _ _ _ _ 0x144c689162c504162c38d21447c80a58609142c4051a3428c20243842c585882c28b0c0c 0 (by decide +kernel) 90
private theorem h15 : ¬Fits 90 0x3afffffffffffffffffff00 0x7ff80000000000000000000 0x41820000000000000000010 0x44000000000000000000044 := by
  exact walk_sound 81 _ _ _ _ 0x90b8c1a54c8e16acb8f345478b149cd11545cb8c14a4b9346446132ea860a1621297246061d185868a3c5c717185548f1420c18483c69754b5497303081a1a5891b1064b12182c9932854b0f207c81f242ce1a5450689 0 (by decide +kernel) 90
private theorem h16 : ¬Fits 90 0x3afffffffffffffffffff00 0x7ff80000000000000000000 0x41000000000000000000010 0x44880000000000000000044 := by
  exact walk_sound 81 _ _ _ _ 0x15a93828ead2a284162c28829363461634344261c44d082c54710484440c14ac7981a656101824f122c74b10126489f2a3c4251c58c8838704093090c882a908091860f9a2a9c789585050b 0 (by decide +kernel) 90
private theorem h17 : ¬Fits 90 0x3afffffffffffffffffff80 0x7ff80000000000000000000 0x41000000000000000000010 0x44000000000000000000044 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h14
  · intro e0 bit; exact h15
  · intro e0 e1 bit; exact h16
private theorem h18 : ¬Fits 90 0x3efffffffffffffffffff80 0x7ff80000000000000000000 0x41000000000000000000000 0x44000000000000000000044 := by
  apply split (p:=86) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h17
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h19 : ¬Fits 90 0x3efffffffffffffffffff90 0x7ff80000000000000000000 0x41000000000000000000000 0x40000000000000000000040 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h12
  · intro e0 bit; exact h13
  · intro e0 e1 bit; exact h18
private theorem h20 : ¬Fits 90 0x3cffffffffffffffffff790 0x7f0fe000000000000000000 0x43080000000000000000000 0x40000000000000000000060 := by
  exact walk_sound 82 _ _ _ _ 0x25363cd972240a17204d291146950e10253982051610147560e2e9488c105ce0a32507093c5901a1a1d5192070c1e181c92b2e44b191a78488345920e144960d582839b2e44d993ca05081ea0f0c364870d526cc092e9468c0e8cc942c70607266ca1d263849b386cb110e5c98e2e85592106882b2854d252a3cb8e2480bac1c24b9f4a64e1e4e50504 0 (by decide +kernel) 90
private theorem h21 : ¬Fits 90 0x3cffffffffffffffffff790 0x7f000000000000000000000 0x43086100000000000000000 0x40000000000000000000060 := by
  exact walk_sound 82 _ _ _ _ 0x711991c70d8c307460a52386ac3094a950e309a426a84291080f2136311194c44b884644b10 0 (by decide +kernel) 90
private theorem h22 : ¬Fits 90 0x3cffffffffffffffffff790 0x7f000000000000000000000 0x43080000000000000000000 0x40080000000000000000060 := by
  exact walk_sound 82 _ _ _ _ 0xca256b4a1e1c29116247cc8d18249a83434b961824d98226d51118284144a6479a2c345193228b9f243c41a36a889036a06a82e893ad1028487 0 (by decide +kernel) 90
private theorem h23 : ¬Fits 90 0x3cfffffffffffffffffff90 0x7f000000000000000000000 0x43080000000000000000000 0x40000000000000000000060 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h20
  · intro e0 bit; exact h21
  · intro e0 e1 bit; exact h22
private theorem h24 : ¬Fits 90 0x3efffffffffffffffffff90 0x7f000000000000000000000 0x43080000000000000000000 0x40000000000000000000040 := by
  apply split (p:=85) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h23
private theorem h25 : ¬Fits 90 0x3cffffffffffffffffffb80 0x7ffffc00000000000000000 0x41000000000000000000020 0x42000000000000000000042 := by
  exact walk_sound 81 _ _ _ _ 0x405099a186cb16201d0a1262069a1ea4b942a74ea3283c49a3898d8e 0 (by decide +kernel) 90
private theorem h26 : ¬Fits 90 0x3cffffffffffffffffffb80 0x7ff00000000000000000000 0x41104000000000000000020 0x42000000000000000000042 := by
  exact walk_sound 81 _ _ _ _ 0xacd8d3c5478e24786a14e487884878b1548407962e30ba81c2cc0f4a4860e1031016249c60e40ac80b101cc99301c5954c4c714224cc281c6082a2c30f191c2c7934c6069c4e586152a44e285840589 0 (by decide +kernel) 90
private theorem h27 : ¬Fits 90 0x3cffffffffffffffffffb80 0x7ff00000000000000000000 0x41000000000000000000020 0x42108000000000000000042 := by
  exact walk_sound 81 _ _ _ _ 0x134c94c1c2e9cd8c28645882c7c59a18545880e5cd0b343ce121a207293430b9920388143630d131c3440f3440c2a1838b951a7148e182039522a8c0b288cc941c1cb954240591464118d285cda6341c789 0 (by decide +kernel) 90
private theorem h28 : ¬Fits 90 0x3cfffffffffffffffffff80 0x7ff00000000000000000000 0x41000000000000000000020 0x42000000000000000000042 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h25
  · intro e0 bit; exact h26
  · intro e0 e1 bit; exact h27
private theorem h29 : ¬Fits 90 0x3cfffffffffffffffffff80 0x7f000000000000000000000 0x45100000000000000000022 0x42000000000000000000042 := by
  exact walk_sound 82 _ _ _ _ 0x507489b2aa0a902e5098b0ea4c913834c16185c90c161c4233048d181820b2a266148c10384a8382ce0c36447a3524840d384499328a08295a80d0d382c79e2050f9d102c91b186118f16247272c3cd9056548964e447081a58b892e7068834a080c0eb0c8e346ca202030796241cf222440a952074ba3384458a 0 (by decide +kernel) 90
private theorem h30 : ¬Fits 90 0x38ffffffffffffffffffd80 0x7f3f8000000000000000000 0x41000000000000000000030 0x46200000000000000000046 := by
  exact walk_sound 80 _ _ _ _ 0x13941e60c1b16351912044e072ea498d10a54171c68a8c162cb1e1c5948e18206963620dac1c2cdac1a5531016303991c649a83c3cb161834f17368080a 0 (by decide +kernel) 90
private theorem h31 : ¬Fits 90 0x38ffffffffffffffffffd80 0x7f000000000000000000000 0x41208000000000000000030 0x46200000000000000000046 := by
  exact walk_sound 80 _ _ _ _ 0xf5438d8d22685133a5868b58608182830516542ca2a1e287084a6871d2e2c61a34a488f14595123aa0918525c81a2230407 0 (by decide +kernel) 90
private theorem h32 : ¬Fits 90 0x38ffffffffffffffffffd80 0x7f000000000000000000000 0x41000000000000000000030 0x46231000000000000000046 := by
  exact walk_sound 80 _ _ _ _ 0xe9e38614181ca4d131e955a21c403ab347838a16889102e6078e5470792584c420347148f101c697527082b324c9a71e2842b1464a951e2cda9242038c 0 (by decide +kernel) 90
private theorem h33 : ¬Fits 90 0x38fffffffffffffffffff80 0x7f000000000000000000000 0x41000000000000000000030 0x46200000000000000000046 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h30
  · intro e0 bit; exact h31
  · intro e0 e1 bit; exact h32
private theorem h34 : ¬Fits 90 0x3cfffffffffffffffffff80 0x7f000000000000000000000 0x41000000000000000000020 0x46200000000000000000046 := by
  apply split (p:=86) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h33
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h35 : ¬Fits 90 0x3cfffffffffffffffffff90 0x7f000000000000000000000 0x41000000000000000000020 0x42000000000000000000042 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h28
  · intro e0 bit; exact h29
  · intro e0 e1 bit; exact h34
private theorem h36 : ¬Fits 90 0x3efffffffffffffffffff90 0x7f000000000000000000000 0x41000000000000000000000 0x42000000000000000000042 := by
  apply split (p:=85) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h35
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h37 : ¬Fits 90 0x3efffffffffffffffffffb0 0x7f000000000000000000000 0x41000000000000000000000 0x40000000000000000000040 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h19
  · intro e0 bit; exact h24
  · intro e0 e1 bit; exact h36
private theorem h38 : ¬Fits 90 0x3ffffffffffffffffffffb0 0x7f000000000000000000000 0x41000000000000000000000 0x40000000000000000000000 := by
  apply split (p:=84) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h37
private theorem h39 : ¬Fits 90 0x3fffffffffffffffffffff0 0x7f000000000000000000000 0x40000000000000000000000 0x40000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h8
  · intro e0 bit; exact h38
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h40 : ¬Fits 90 0x37ffffffffffffffffff760 0x7fffffe0000000000000000 0x48000000000000000000000 0x40000000000000000000008 := by
  exact walk_sound 83 _ _ _ _ 0x1a144870d4238f26203c90f3684c1a2a4d2101a811274c70d2b24a15234c3d52932688a34ca441026888a520a16153c451a61ea5596 0 (by decide +kernel) 90
private theorem h41 : ¬Fits 90 0x37ffffffffffffffffff760 0x7fff0000000000000000000 0x48090000000000000000000 0x40000000000000000000008 := by
  exact walk_sound 83 _ _ _ _ 0x8c289183cf9c3254fad1414d14323d21c223ce9728304a930a0a26129d02c0a1851626a4d903cb079d366868e 0 (by decide +kernel) 90
private theorem h42 : ¬Fits 90 0x37ffffffffffffffffff760 0x7fff0000000000000000000 0x48000000000000000000000 0x40080000000000000000008 := by
  exact walk_sound 83 _ _ _ _ 0x122958a159328306932a3c9a02a345222a352152654c2526402943454c911c30e1a3e508861a58c8f383cc0d1458a0a5634fa92268ca7361461c208078f4e5c6055850488 0 (by decide +kernel) 90
private theorem h43 : ¬Fits 90 0x37fffffffffffffffffff60 0x7fff0000000000000000000 0x48000000000000000000000 0x40000000000000000000008 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h40
  · intro e0 bit; exact h41
  · intro e0 e1 bit; exact h42
private theorem h44 : ¬Fits 90 0x377ffffffffffffffffff20 0x7ffe0000000000000000000 0x48900000000000000000000 0x40000000000000000000088 := by
  exact walk_sound 82 _ _ _ _ 0x2b2c44e29323cc0b4a74a29284041b225cf2122506882e7069c3a402935048aa4241459c5838b17406428940591ad44489a22c3c98f5058f9c506460a 0 (by decide +kernel) 90
private theorem h45 : ¬Fits 90 0x377ffffffffffffffffff20 0x7f800000000000000000000 0x49b24000000000000000000 0x40000000000000000000088 := by
  exact walk_sound 82 _ _ _ _ 0x3551a1e9ca162aa051016acc913c4868b345c61a503458a10648122c34ca72044b9818953ac2e5859b3a288880a64e0b30605882c6c79852404051e6cea7202caa822a8585143489314a8e183854993323c90c26a8c8a2e746a03a449aa1434809 0 (by decide +kernel) 90
private theorem h46 : ¬Fits 90 0x367ffffffffffffffffff00 0x7ffc0000000000000000000 0x48900000000000000000048 0x4100000000000000000008a := by
  exact walk_sound 80 _ _ _ _ 0x88892306048c2e548174c344175870a231e40e0818808903220ba328385aa3434e971624e96127920f16204962e38d162034d99526060a 0 (by decide +kernel) 90
private theorem h47 : ¬Fits 90 0x367ffffffffffffffffff00 0x7f800000000000000000000 0x4ad4800000000000000004a 0x4100000000000000000008a := by
  exact walk_sound 80 _ _ _ _ 0x2b3430b151e34d99145960c1a5118f1638e10266071a4e3c697504561a2e6c590586c8a326486a1223848a586c7ab18648a2243452c1e60b161a2cc281e30488 0 (by decide +kernel) 90
private theorem h48 : ¬Fits 90 0x367ffffffffffffffffff00 0x7f800000000000000000000 0x48900000000000000000048 0x4308000000000000000008e := by
  exact walk_sound 80 _ _ _ _ 0x141c5264592526899b1e9ce0f3a7088a50548972c2c5121a5122b2030c952069510182541b205d4921a6ce8c2ea498d36a069744b45891424d1d1e6d58f122cc181a6158f1268d28322c508 0 (by decide +kernel) 90
private theorem h49 : ¬Fits 90 0x367ffffffffffffffffff20 0x7f800000000000000000000 0x48900000000000000000048 0x4100000000000000000008a := by
  apply split (p:=5) (by decide)
  · intro bit; exact h46
  · intro e0 bit; exact h47
  · intro e0 e1 bit; exact h48
private theorem h50 : ¬Fits 90 0x377ffffffffffffffffff20 0x7f800000000000000000000 0x48900000000000000000000 0x4100000000000000000008a := by
  apply split (p:=84) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h49
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h51 : ¬Fits 90 0x377ffffffffffffffffff60 0x7f800000000000000000000 0x48900000000000000000000 0x40000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h44
  · intro e0 bit; exact h45
  · intro e0 e1 bit; exact h50
private theorem h52 : ¬Fits 90 0x37fffffffffffffffffff60 0x7f800000000000000000000 0x48900000000000000000000 0x40000000000000000000008 := by
  apply split (p:=83) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h51
private theorem h53 : ¬Fits 90 0x377ffffffffffffffffff20 0x7ffe0000000000000000000 0x48000000000000000000090 0x40800000000000000000008 := by
  exact walk_sound 82 _ _ _ _ 0x161a164852a2c60c0b1a60d8a308890d183cc8d26987103648d8e4a4852b2c3049a5a29429423c88c4a447ab3a245aa1e68a2b2428cab20246a12248d8e226cea9222861c2054c9e142d61e1670a8e1264dab3434421264959b1254b901858b8c3a8890f104d19b22715951448b964a5069e36315901c5cd1330555925258585 0 (by decide +kernel) 90
private theorem h54 : ¬Fits 90 0x367ffffffffffffffffff00 0x7ffc0000000000000000000 0x49200000000000000000092 0x40800000000000000000048 := by
  exact walk_sound 80 _ _ _ _ 0x526c696444051b2e8cf1448448162a3840b5840b9a583451f3a54f12162061a2248d0e3668594464050d3c3ca9d3a3452b3a5120e1620e1b4e60609 0 (by decide +kernel) 90
private theorem h55 : ¬Fits 90 0x367ffffffffffffffffff00 0x7f800000000000000000000 0x4b690000000000000000096 0x40800000000000000000048 := by
  exact walk_sound 80 _ _ _ _ 0x15449d6983a3131816a4d8e3cb468b2e8c68a487481e22306993630e271c34525145928c1c2c4a92c3cd8c34a470d36a491b4e6cc9d1c5082c2a286ab3a38c933e3c61012acb8e3645110143d60b2e74e0a22ac92b1638488 0 (by decide +kernel) 90
private theorem h56 : ¬Fits 90 0x367ffffffffffffffffff00 0x7f800000000000000000000 0x49200000000000000000092 0x4284000000000000000004a := by
  exact walk_sound 80 _ _ _ _ 0x14942e556961c685a8342cb9a16287a82e3cc151e35517285d38f18284282a44e0d2e6069a5a3c50824509975038691303d62a18285a9363cc1d166160f10293993228c932470a274040609 0 (by decide +kernel) 90
private theorem h57 : ¬Fits 90 0x367ffffffffffffffffff20 0x7f800000000000000000000 0x49200000000000000000092 0x40800000000000000000048 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h54
  · intro e0 bit; exact h55
  · intro e0 e1 bit; exact h56
private theorem h58 : ¬Fits 90 0x377ffffffffffffffffff20 0x7f800000000000000000000 0x49200000000000000000092 0x40800000000000000000008 := by
  apply split (p:=84) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h57
private theorem h59 : ¬Fits 90 0x377ffffffffffffffffff20 0x7f800000000000000000000 0x48000000000000000000090 0x41820000000000000000008 := by
  exact walk_sound 82 _ _ _ _ 0xd2a5a4891122b0b9018a8d0b2e255911c40a17226d6111c353951a60c8e189c9142c7c99016a8a91324078e3260718523460b1090aa03c94b90346ca173814828282ca1e564468a 0 (by decide +kernel) 90
private theorem h60 : ¬Fits 90 0x377ffffffffffffffffff60 0x7f800000000000000000000 0x48000000000000000000090 0x40800000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h53
  · intro e0 bit; exact h58
  · intro e0 e1 bit; exact h59
private theorem h61 : ¬Fits 90 0x37fffffffffffffffffff60 0x7f800000000000000000000 0x48000000000000000000000 0x40800000000000000000008 := by
  apply split (p:=83) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h60
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h62 : ¬Fits 90 0x37fffffffffffffffffffe0 0x7f800000000000000000000 0x48000000000000000000000 0x40000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h43
  · intro e0 bit; exact h52
  · intro e0 e1 bit; exact h61
private theorem h63 : ¬Fits 90 0x377ffffffffffffffffff40 0x7bf78000000000000000000 0x4c800000000000000000000 0x40000000000000000000088 := by
  exact walk_sound 82 _ _ _ _ 0x15171e60f0b1864d0b36b06901490a10364068c2eb47275830588565079a342c6142a40bac162102620286a22444d171628d1d42445883068899584069a38a4f0f12715a63a3d197283d1131a28c102e449a52248f9442b050d12a0a103438ba058444143a356113c754191025397283d11320988142254e0f4e60606 0 (by decide +kernel) 90
private theorem h64 : ¬Fits 90 0x377ffffffffffffffffff40 0x78f00000000000000000000 0x4ee40000000000000000000 0x40000000000000000000088 := by
  exact walk_sound 82 _ _ _ _ 0xd9c2c2cca91a38fa72690f95565490f466481a425490846409913a2c9982820e1136507a14a44da72820609 0 (by decide +kernel) 90
private theorem h65 : ¬Fits 90 0x377ffffffffffffffffff40 0x78f00000000000000000000 0x4c800000000000000000000 0x4200000000000000000008c := by
  exact walk_sound 82 _ _ _ _ 0x50a4c0950647a73034c922c3049e2640c8f16a0c0c345c60d2e70615484c709505491c3a385a8345158e1a30429284099c182d49818595101c2539422609091a6d60d58305880ca0b902c6068836786164e4468b32704144e4461130ac995465c91d2a2058e24746983a2c71d5840cac222060922a0d8e2c68411463c48c306062c36b048b0c5d5191c64c8b0c68e0636b078b1070b15186960e4e4c68a 0 (by decide +kernel) 90
private theorem h66 : ¬Fits 90 0x377ffffffffffffffffff60 0x78f00000000000000000000 0x4c800000000000000000000 0x40000000000000000000088 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h63
  · intro e0 bit; exact h64
  · intro e0 e1 bit; exact h65
private theorem h67 : ¬Fits 90 0x37fffffffffffffffffff60 0x78f00000000000000000000 0x4c800000000000000000000 0x40000000000000000000008 := by
  apply split (p:=83) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h66
private theorem h68 : ¬Fits 90 0x37fffffffffffffffffff60 0x78000000000000000000000 0x4c990000000000000000000 0x40000000000000000000008 := by
  exact walk_sound 84 _ _ _ _ 0x184c6c7223244a92108c8903448d292420497363cd2a2620dab2494f9d362048a443c8a44e19393243cd14563d5192c3d2275418cab583832956716192c5521240450191a24414129d52b36351aa5664c0a505150a50b05080a6cf9a201540a2e609a61a3070b 0 (by decide +kernel) 90
private theorem h69 : ¬Fits 90 0x377ffffffffffffffffff40 0x780000000000000000000f0 0x4ee40000000000000000000 0x40800000000000000000008 := by
  exact walk_sound 82 _ _ _ _ 0xcab3e4888b305c6a92e3cb9b20286143048c9a423860b1090c942e6078a345c51a543460b4448a283028e144a3c4174a34b8a4c2d3191e5940a207960e228c7a31a2840c125d69e1c6c7181234b1818615901e20a1c26ad59724595191860d081a64d082a2118f1a38586 0 (by decide +kernel) 90
private theorem h70 : ¬Fits 90 0x377ffffffffffffffffff40 0x780000000000000000000f0 0x4c800000000000000000000 0x42840000000000000000008 := by
  exact walk_sound 82 _ _ _ _ 0x52615972858b141aa8d8a5258a091e84c11386040d2c644174048809524ce0e5a4479934404ac2240d1b1e60c8e3a9078a12205ac3a5c8082e6c79b1498c8d288c80f4a2cc98167869b262c41b5434aa31ca85891468a8b1e9492c1434606 0 (by decide +kernel) 90
private theorem h71 : ¬Fits 90 0x377ffffffffffffffffff60 0x780000000000000000000f0 0x4c800000000000000000000 0x40800000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h69
  · intro e0 e1 bit; exact h70
private theorem h72 : ¬Fits 90 0x37fffffffffffffffffff60 0x78000000000000000000000 0x4c800000000000000000000 0x40800000000000000000008 := by
  apply split (p:=83) (by decide)
  · intro bit; exact h71
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h73 : ¬Fits 90 0x37fffffffffffffffffffe0 0x78000000000000000000000 0x4c800000000000000000000 0x40000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h67
  · intro e0 bit; exact h68
  · intro e0 e1 bit; exact h72
private theorem h74 : ¬Fits 90 0x37ffffffffffffffffffec0 0x7bfbc000000000000000000 0x48000000000000000000000 0x44000000000000000000008 := by
  exact walk_sound 83 _ _ _ _ 0x154a6c815324cca5241c62b32451152470c0f507158e0e2d01b2064e0e165cc8b32b0789189cf912ca478c38686204a9cf8d1218b922c5d2915a5149250b0a8a 0 (by decide +kernel) 90
private theorem h75 : ¬Fits 90 0x37bfffffffffffffffffe40 0x7bf78000000000000000000 0x48480000000000000000000 0x44000000000000000000118 := by
  exact walk_sound 81 _ _ _ _ 0x14971e24b9718792aa1a245953034e2c1824d184c6458a309cc0f583ca1c36304972e30fa82234520264501d126542c1e28e18223851d4c54586 0 (by decide +kernel) 90
private theorem h76 : ¬Fits 90 0x37bfffffffffffffffffe40 0x7bc00000000000000000000 0x48d89000000000000000000 0x44000000000000000000118 := by
  exact walk_sound 81 _ _ _ _ 0x14151cacf8b0c68d8b34a85861a54a8e30a078b36a481a4c306980c24c96205968e0c6138f165558e5854a15546859036513900c2469324acf0e3c6c71f28304983034aa2243830a 0 (by decide +kernel) 90
private theorem h77 : ¬Fits 90 0x37bfffffffffffffffffe40 0x7bc00000000000000000000 0x48480000000000000000000 0x4488000000000000000011a := by
  exact walk_sound 81 _ _ _ _ 0x2b285868b4e5891e36486094c4c8972a447153238c291a3058a16a4c903668699544048c2e4c8935048719543142b1624506 0 (by decide +kernel) 90
private theorem h78 : ¬Fits 90 0x37bfffffffffffffffffec0 0x7bc00000000000000000000 0x48480000000000000000000 0x44000000000000000000118 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h75
  · intro e0 bit; exact h76
  · intro e0 e1 bit; exact h77
private theorem h79 : ¬Fits 90 0x37ffffffffffffffffffec0 0x7bc00000000000000000000 0x48480000000000000000000 0x44000000000000000000008 := by
  apply split (p:=82) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h78
private theorem h80 : ¬Fits 90 0x37ffffffffffffffffffec0 0x7bc00000000000000000000 0x48000000000000000000000 0x44440000000000000000008 := by
  exact walk_sound 83 _ _ _ _ 0xea45664913383cf17383482a24706993238ba4242c5283438a991a2cc191c5549212283243240c191c28d94404c80918b0d9528348a82e3cca820385292e40b9b1e38c9518653111e2c4ab346850e2e6459a223850c56607194e3c5975244bab182c51b2a2d02520344a62e2cc122038b9c1c6d50e1628f141c7551032851ad14304865054799284071f2644e0b3854f121c2832b3028c252234c1614485a02e30487 0 (by decide +kernel) 90
private theorem h81 : ¬Fits 90 0x37fffffffffffffffffffc0 0x7bc00000000000000000000 0x48000000000000000000000 0x44000000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h74
  · intro e0 bit; exact h79
  · intro e0 e1 bit; exact h80
private theorem h82 : ¬Fits 90 0x37ffffffffffffffffffec0 0x78780000000000000000000 0x4a400000000000000000000 0x44000000000000000000008 := by
  exact walk_sound 83 _ _ _ _ 0x13ab322519422350981ca4e0f14a88902eac60f30646294ab468a169cc122c4c68c306461c523c68b5864d191858d8d2c5c48b344d6161e283aa46606893a4c79a1c29199246472024286072a687964c4471a1c8088c309870a0e2d397225ce89185cd0c30586090ea8d99563449a4c3c60a344151c2260b913264f0f141c6173228d921c255991c8890d32a4ea55a44586 0 (by decide +kernel) 90
private theorem h83 : ¬Fits 90 0x37ffffffffffffffffffec0 0x78000000000000000000000 0x4a4a4000000000000000000 0x44000000000000000000008 := by
  exact walk_sound 83 _ _ _ _ 0x80e8f345c50e266081920b050b1854e17229132a5ab0b143094d90307038b3a68e862aa49071454a923a2cd131c18d952675090181c48d 0 (by decide +kernel) 90
private theorem h84 : ¬Fits 90 0x37ffffffffffffffffffec0 0x78000000000000000000000 0x4a400000000000000000000 0x44440000000000000000008 := by
  exact walk_sound 83 _ _ _ _ 0x149b2e5c7943e5c89d1858b1012b141b22348192e6488c14acc8d325c80c3860c8e3450f921a24506506c69534487293840d94483848a0c8ce96348480f2c5481242404903c493891418587 0 (by decide +kernel) 90
private theorem h85 : ¬Fits 90 0x37fffffffffffffffffffc0 0x78000000000000000000000 0x4a400000000000000000000 0x44000000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h82
  · intro e0 bit; exact h83
  · intro e0 e1 bit; exact h84
private theorem h86 : ¬Fits 90 0x37fffffffffffffffffff80 0x79e00000000000000000000 0x48000000000000000000000 0x46200000000000000000008 := by
  exact walk_sound 83 _ _ _ _ 0x1129306cca8526462a3030b1a1c1c4262a44d1910286ab326040c266c798303040a54749952a2861a3034c2b1e28407383489c207142c1c3c5a33648e8a2a386982c38da920344272c48fac2034b98165d60f1820b9b1c5d40e169ce15502c69d3aa0c0c145cd88289880b2a78616583051e46b06883234b233838389 0 (by decide +kernel) 90
private theorem h87 : ¬Fits 90 0x37fffffffffffffffffff80 0x78000000000000000000000 0x49200000000000000000000 0x46200000000000000000008 := by
  exact walk_sound 83 _ _ _ _ 0x15ab2e48b1b1c4d0172240d8b1c6cba51c2c509528079b32246a11c5092d1e30c2b1c245085664717343c5212e4ce0930a480c16746943230e2b1e2ce2b325cc0c2a24407 0 (by decide +kernel) 90
private theorem h88 : ¬Fits 90 0x37fffffffffffffffffff80 0x78000000000000000000000 0x48000000000000000000000 0x47388000000000000000008 := by
  exact walk_sound 83 _ _ _ _ 0xad49534a89153084d0d2e6c72b3458e151e2d6181eb0b931c7438a307879d2e40389185d12b5a786922c305923644e98182c51d2248f0f3430c941e28c971c60ca61a303895484b8e127089034385a83434aa81c3c5222e48b941c2ca951a6d10f1630388 0 (by decide +kernel) 90
private theorem h89 : ¬Fits 90 0x37fffffffffffffffffffc0 0x78000000000000000000000 0x48000000000000000000000 0x46200000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h86
  · intro e0 bit; exact h87
  · intro e0 e1 bit; exact h88
private theorem h90 : ¬Fits 90 0x37fffffffffffffffffffe0 0x78000000000000000000000 0x48000000000000000000000 0x44000000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h81
  · intro e0 bit; exact h85
  · intro e0 e1 bit; exact h89
private theorem h91 : ¬Fits 90 0x37ffffffffffffffffffff0 0x78000000000000000000000 0x48000000000000000000000 0x40000000000000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h62
  · intro e0 bit; exact h73
  · intro e0 e1 bit; exact h90
private theorem h92 : ¬Fits 90 0x3fffffffffffffffffffff0 0x78000000000000000000000 0x48000000000000000000000 0x40000000000000000000000 := by
  apply split (p:=87) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h91
private theorem h93 : ¬Fits 90 0x3fffffffffffffffffffff8 0x78000000000000000000000 0x40000000000000000000000 0x40000000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h39
  · intro e0 bit; exact h92
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h94 : ¬Fits 90 0x3fffffffffffffffffffbc0 0x6ffffd80000000000000000 0x50000000000000000000000 0x40000000000000000000000 := by
  exact walk_sound 84 _ _ _ _ 0x486121036789a7262ceac2aa4492588cc235484c0b2e88aa2305501732b4b0624911203c54e8d168cd114280f94 0 (by decide +kernel) 90
private theorem h95 : ¬Fits 90 0x3fffffffffffffffffffbc0 0x6ff60000000000000000000 0x50140000000000000000000 0x40000000000000000000000 := by
  exact walk_sound 84 _ _ _ _ 0x181624f8b22b0689109839c56244202490d1038696181c60d093288c09106871312a468b3c3cb1e362cd272424e8f444069728352ac241961a2454aa626248ab24607a1222542b2a71022584c38c 0 (by decide +kernel) 90
private theorem h96 : ¬Fits 90 0x3fffffffffffffffffffbc0 0x6ff60000000000000000000 0x50000000000000000000000 0x40100000000000000000000 := by
  exact walk_sound 84 _ _ _ _ 0x5d51c1624d12542cb8d3c50b103c5870c383932024689a6524880644649993c483952aa49894ca8c980e4d4901e6530f2ea8a103c64d871a90d203860d0c5838daa4a58588 0 (by decide +kernel) 90
private theorem h97 : ¬Fits 90 0x3ffffffffffffffffffffc0 0x6ff60000000000000000000 0x50000000000000000000000 0x40000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h94
  · intro e0 bit; exact h95
  · intro e0 e1 bit; exact h96
private theorem h98 : ¬Fits 90 0x3d7ffffffffffffffffff40 0x6edd8000000000000000000 0x52800000000000000000000 0x400000000000000000000a0 := by
  exact walk_sound 82 _ _ _ _ 0xa951b1a60c0b36a068a187c712326879c56386094038a9d127950b207c79232645893c3cf141430c1c4e686864298b8f2e68c911858f0d387d40d1e28e0c2850c893a9c88e284c8943c584963aa4d8b0c3c7963e88914269cc1c4e68688 0 (by decide +kernel) 90
private theorem h99 : ¬Fits 90 0x3d7ffffffffffffffffff40 0x6ec00000000000000000000 0x52a50000000000000000000 0x400000000000000000000a0 := by
  exact walk_sound 82 _ _ _ _ 0x1397165cc8c1aa0e0b2a9c910145ce0d32a888f40448154c3458a12a151b302872c2844aa61e34598165cd9a1e4d58d54307090c80a93306850d3264618523850b2828b133aa4b1c545c699342c60e0c70ca91a3cd9a3a956ac56a0a15205129b226c5182c34709446c81b3a353922054b92182c8912084d0e2e70f271c30488 0 (by decide +kernel) 90
private theorem h100 : ¬Fits 90 0x3d7ffffffffffffffffffc0 0x6ec00000000000000000000 0x52800000000000000000000 0x400000000000000000000a0 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h98
  · intro e0 bit; exact h99
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h101 : ¬Fits 90 0x3f7ffffffffffffffffffc0 0x6ec00000000000000000000 0x52800000000000000000000 0x40000000000000000000080 := by
  apply split (p:=85) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h100
private theorem h102 : ¬Fits 90 0x3ffffffffffffffffffffc0 0x6ec00000000000000000000 0x52800000000000000000000 0x40000000000000000000000 := by
  apply split (p:=83) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h101
private theorem h103 : ¬Fits 90 0x3dffffffffffffffffffec0 0x6eeec000000000000000000 0x50000000000000000000028 0x42000000000000000000000 := by
  exact walk_sound 83 _ _ _ _ 0x4a6c81a2a4c5202e50aa518483992e30f2620384911ea89940e30a991c6d4950c28e970e40f13184ca182628da92a186992a64a192a1d51850486a452b0b0b 0 (by decide +kernel) 90
private theorem h104 : ¬Fits 90 0x3dffffffffffffffffffec0 0x6ec00000000000000000000 0x50500000000000000000028 0x42000000000000000000000 := by
  exact walk_sound 83 _ _ _ _ 0x141b166ca122a2cc9a1a39417206cc8e182951620707983a2cc20223c5251e2c718342c518484c6060ca510f36394941e28f1c1c647141418d28306459e306459a503830c306540b1e5cea730304ac2c44d132c2c48e4e50b185a2470c326079a54406a15049395546448e3c4499a563470c4e58695283849b54ac88c14ace8e2e50789426cb163e5078c3c6091912693ac123cf922c391111e750283030507 0 (by decide +kernel) 90
private theorem h105 : ¬Fits 90 0x3dffffffffffffffffffec0 0x6ec00000000000000000000 0x50000000000000000000028 0x42420000000000000000000 := by
  exact walk_sound 83 _ _ _ _ 0x5cc1f4ab552b509091626246972e3c8aa544c88c504871920293961e5ca901469393181d0132260a90145cf2b22305a32c34b160e391171e546902224915406899f4a4c6213234586 0 (by decide +kernel) 90
private theorem h106 : ¬Fits 90 0x3dfffffffffffffffffffc0 0x6ec00000000000000000000 0x50000000000000000000028 0x42000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h103
  · intro e0 bit; exact h104
  · intro e0 e1 bit; exact h105
private theorem h107 : ¬Fits 90 0x3ffffffffffffffffffffc0 0x6ec00000000000000000000 0x50000000000000000000000 0x42000000000000000000000 := by
  apply split (p:=85) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h106
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h108 : ¬Fits 90 0x3ffffffffffffffffffffe0 0x6ec00000000000000000000 0x50000000000000000000000 0x40000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h97
  · intro e0 bit; exact h102
  · intro e0 e1 bit; exact h107
private theorem h109 : ¬Fits 90 0x3afffffffffffffffffff20 0x6dfb6000000000000000000 0x55000000000000000000000 0x40000000000000000000050 := by
  exact walk_sound 82 _ _ _ _ 0xad4982058f0d3c4c60a1058b8c30a860e1264893225c51746488181a4451b2ca85084ca09890a8162b387869e1e68e2956348983c30d281c40c182c80f9920350a75a7102654b090b 0 (by decide +kernel) 90
private theorem h110 : ¬Fits 90 0x3afffffffffffffffffff20 0x6db00000000000000000000 0x55aa0000000000000000000 0x40000000000000000000050 := by
  exact walk_sound 82 _ _ _ _ 0x1111266c7984cac78c545891a2a4462b303cc281e302882a6091b4a3c61c446d0ac54a8c9028a0f913834c961e2c5222c3ce2c1e4d514523150b10815103e60fa91628689 0 (by decide +kernel) 90
private theorem h111 : ¬Fits 90 0x3afffffffffffffffffff20 0x6db00000000000000000000 0x55000000000000000000000 0x40800000000000000000050 := by
  exact walk_sound 82 _ _ _ _ 0x285264e944c6469e2e487a82e3ce98242c5273430b981638c1a1c7d60e16290152260c91146c99d2438589307459b5044798543c7a6209860b12b052c54607aa344d4901a2cc0b3c4879534a0d8c1420aab2a34e0e2c307952c34caa1828aaa1ca868916b14901e28d1a1230d18164928d4e2860e1254e8f2ca498c125cd0a347960b1a70ca94040405 0 (by decide +kernel) 90
private theorem h112 : ¬Fits 90 0x3afffffffffffffffffffa0 0x6db00000000000000000000 0x55000000000000000000000 0x40000000000000000000050 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h109
  · intro e0 bit; exact h110
  · intro e0 e1 bit; exact h111
private theorem h113 : ¬Fits 90 0x3bfffffffffffffffffffa0 0x6db00000000000000000000 0x55000000000000000000000 0x40000000000000000000010 := by
  apply split (p:=84) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h112
private theorem h114 : ¬Fits 90 0x3bffffffffffffffffffea0 0x6c6c0000000000000000000 0x55540000000000000000000 0x40000000000000000000010 := by
  exact walk_sound 83 _ _ _ _ 0x4460a9830345854694a253260b9d1e2d21c28714141425418302cf261c28b2a1a14c261c94c22581450756707982aa868b3c98b1e384d1a22e2848c 0 (by decide +kernel) 90
private theorem h115 : ¬Fits 90 0x3bffffffffffffffffffea0 0x6c000000000000000000000 0x55555400000000000000000 0x40000000000000000000010 := by
  exact walk_sound 83 _ _ _ _ 0x807932c2cc173034495306879e563c68c286101f3a70e0f245911e4c14c07424499a123cd9f4680a10 0 (by decide +kernel) 90
private theorem h116 : ¬Fits 90 0x3bffffffffffffffffffea0 0x6c000000000000000000000 0x55540000000000000000000 0x40400000000000000000010 := by
  exact walk_sound 83 _ _ _ _ 0x2b465c70b585069a1630e10246851c54b058e125139420b4e175a2c48a26605984e2c4982a2d50914303985070717343849c3228bab1638623324c9ab2830fab3680f8f286849c1c7c9891640385 0 (by decide +kernel) 90
private theorem h117 : ¬Fits 90 0x3bfffffffffffffffffffa0 0x6c000000000000000000000 0x55540000000000000000000 0x40000000000000000000010 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h114
  · intro e0 bit; exact h115
  · intro e0 e1 bit; exact h116
private theorem h118 : ¬Fits 90 0x3afffffffffffffffffff00 0x6cd8000000000000000006c 0x57a80000000000000000000 0x41000000000000000000010 := by
  exact walk_sound 81 _ _ _ _ 0x120d266061c58444963830a2622211ab2e7048f424c79b3a20ea6583860a54606191c8c90a1a84a8d3040d9c145910f1820d961469291105cb981870a25343448b 0 (by decide +kernel) 90
private theorem h119 : ¬Fits 90 0x3afffffffffffffffffff00 0x6c00000000000000000006c 0x57af5000000000000000000 0x41000000000000000000010 := by
  exact walk_sound 81 _ _ _ _ 0x121a1e68b0b1a64d0a3a8488e10a8d9c48247995668e293244b1a1e206a53e40c981a256122254c0e1264a26242050c 0 (by decide +kernel) 90
private theorem h120 : ¬Fits 90 0x3afffffffffffffffffff00 0x6c00000000000000000006c 0x57a80000000000000000000 0x41820000000000000000010 := by
  exact walk_sound 81 _ _ _ _ 0xad010302ca9d2248d0d307080a404c91a1c7061c2a385082ca4d0e3c38c0b1458b0a1c5950a1a315191a785183440da82228f18189d32d1a20589 0 (by decide +kernel) 90
private theorem h121 : ¬Fits 90 0x3afffffffffffffffffff80 0x6c00000000000000000006c 0x57a80000000000000000000 0x41000000000000000000010 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h118
  · intro e0 bit; exact h119
  · intro e0 e1 bit; exact h120
private theorem h122 : ¬Fits 90 0x3afffffffffffffffffff80 0x6c00000000000000000006c 0x55000000000000000000000 0x43080000000000000000010 := by
  exact walk_sound 82 _ _ _ _ 0x2b3a78d18546879d34205a92070718364840c58647a02240c8e1064b97206d60f102942b2c3c6a8223cd101670813343cca9564050812a4d0d327478c1250d1036ac90c1480990264888c5a6c71b283449d1e7090d32b0c9d162842c525c524243c6963c35411266c6883a38a293834b19144d41218205a93034e941e389961a68c1210294aa222c487 0 (by decide +kernel) 90
private theorem h123 : ¬Fits 90 0x3afffffffffffffffffffa0 0x6c00000000000000000006c 0x55000000000000000000000 0x41000000000000000000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h121
  · intro e0 e1 bit; exact h122
private theorem h124 : ¬Fits 90 0x3bfffffffffffffffffffa0 0x6c000000000000000000000 0x55000000000000000000000 0x41000000000000000000010 := by
  apply split (p:=84) (by decide)
  · intro bit; exact h123
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h125 : ¬Fits 90 0x3bfffffffffffffffffffe0 0x6c000000000000000000000 0x55000000000000000000000 0x40000000000000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h113
  · intro e0 bit; exact h117
  · intro e0 e1 bit; exact h124
private theorem h126 : ¬Fits 90 0x3ffffffffffffffffffffe0 0x6c000000000000000000000 0x55000000000000000000000 0x40000000000000000000000 := by
  apply split (p:=86) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h125
private theorem h127 : ¬Fits 90 0x3bfffffffffffffffffff80 0x6ffd8000000000000000000 0x50000000000000000000014 0x44000000000000000000000 := by
  exact walk_sound 83 _ _ _ _ 0x3ca15162c4071e3438e142030d102460a123040f2a1c3041e5888a121050b121c5081a2080a0e2498c18505840c3860c202c486122c39112204c91d4294e292468e872e6cf9256b4a0a 0 (by decide +kernel) 90
private theorem h128 : ¬Fits 90 0x3bfffffffffffffffffff80 0x6f600000000000000000000 0x51400000000000000000014 0x44000000000000000000000 := by
  exact walk_sound 83 _ _ _ _ 0xa0e102e6ca0b2a543934e4061f281d58d1624b951650d0e1eb05892a6541c30496182830b283448f2c1c4052b26706952e4892628287242c48ba62030baa1c8950d161cb2c3844b9a30386272854c2c22343983028c28203131c28593101480c2c3838488 0 (by decide +kernel) 90
private theorem h129 : ¬Fits 90 0x3bfffffffffffffffffff80 0x6f600000000000000000000 0x50000000000000000000014 0x45100000000000000000000 := by
  exact walk_sound 83 _ _ _ _ 0x695283634f1b24a4b8a2a5880c4e40a142c387884050919584870b2eacb8d2e6c80b3838b1e146931116203a34cb1316221d3111a647992c345a93434ba8203cb981a6928e161cd25202c526302cc98163cd292234b971a6d4291630b9616a4b9a163c5074e68899382c6943c3cc25243051e2c38c25248cba25a285871080b123430d1640486104448c1444486181c50b203428409 0 (by decide +kernel) 90
private theorem h130 : ¬Fits 90 0x3bfffffffffffffffffffc0 0x6f600000000000000000000 0x50000000000000000000014 0x44000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h127
  · intro e0 bit; exact h128
  · intro e0 e1 bit; exact h129
private theorem h131 : ¬Fits 90 0x3bfffffffffffffffffff40 0x6cd80000000000000000000 0x52800000000000000000014 0x44000000000000000000000 := by
  exact walk_sound 83 _ _ _ _ 0x5448c8b34455ac26a4c0e3e5068b1290b0f2c6480c2c6c6155240589147ca912c6c60d26606984e3c5892e5c81a3638ca71c24b944e7878a1044ba42a60d0d246c70a3c4089f186d60f142d199267082c1e246124c3449b345c70930b068a162159f1c64c0a1658f0e209c98b185cb0c309c98a2c685291a2c418586871b303459b302ce2c20305182820727203cd1920b098e3864e9e4248486 0 (by decide +kernel) 90
private theorem h132 : ¬Fits 90 0x3bfffffffffffffffffff40 0x6c000000000000000000000 0x52a50000000000000000014 0x44000000000000000000000 := by
  exact walk_sound 83 _ _ _ _ 0x506070e346c50d3a5499c164cc8e208490b141941722786161c28c971a98a2058305893a4899a1cb4d1356405062268c861e5140a1834b9726b548f265ca9028a47141458b0b1854c1230a88061a24aa150b05173e3c5973a34c10222c6253038d141435218504452c1c30488 0 (by decide +kernel) 90
private theorem h133 : ¬Fits 90 0x3bfffffffffffffffffff40 0x6c000000000000000000000 0x52800000000000000000014 0x44880000000000000000000 := by
  exact walk_sound 83 _ _ _ _ 0x74e1b4098a11366c68c58786192e24590566c81b366460b3468c1024708ac18204ac524888b58349934a4048e54488175a3861a1aa88891028caa5a4c6981870c191a2cf92224d6921c64a9a243848a3234a1b1e68a1f203449a209088e2cace991628406 0 (by decide +kernel) 90
private theorem h134 : ¬Fits 90 0x3bfffffffffffffffffffc0 0x6c000000000000000000000 0x52800000000000000000014 0x44000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h131
  · intro e0 bit; exact h132
  · intro e0 e1 bit; exact h133
private theorem h135 : ¬Fits 90 0x3bffffffffffffffffffdc0 0x6c360000000000000000000 0x50000000000000000000014 0x46200000000000000000000 := by
  exact walk_sound 83 _ _ _ _ 0x4aac59a34446a6343cd161a2c4132c5c891347082c1c3051c1a4cb26243ceac207910f142d3151e7c71a2ca878d1664a8c38a480b3a64ca6281851f34411921a6469b165d40c14710183c3c407 0 (by decide +kernel) 90
private theorem h136 : ¬Fits 90 0x3bffffffffffffffffffdc0 0x6c000000000000000000000 0x50280000000000000000014 0x46200000000000000000000 := by
  exact walk_sound 83 _ _ _ _ 0x2b4258887266c80b465c895165868f14a4d1234b070d345c619583c7071094c902e2ce121c3529b1c74d8c2c647143e4058a0e5c698186531016695983030a2a525080b3060c8d1c28406 0 (by decide +kernel) 90
private theorem h137 : ¬Fits 90 0x3bffffffffffffffffffdc0 0x6c000000000000000000000 0x50000000000000000000014 0x46231000000000000000000 := by
  exact walk_sound 83 _ _ _ _ 0x8ac485c9974a60f1c3694f8f305460d346cd0a305d48d143059d3840e0f4a6c925164060e 0 (by decide +kernel) 90
private theorem h138 : ¬Fits 90 0x3bfffffffffffffffffffc0 0x6c000000000000000000000 0x50000000000000000000014 0x46200000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h135
  · intro e0 bit; exact h136
  · intro e0 e1 bit; exact h137
private theorem h139 : ¬Fits 90 0x3bfffffffffffffffffffe0 0x6c000000000000000000000 0x50000000000000000000014 0x44000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h130
  · intro e0 bit; exact h134
  · intro e0 e1 bit; exact h138
private theorem h140 : ¬Fits 90 0x3ffffffffffffffffffffe0 0x6c000000000000000000000 0x50000000000000000000000 0x44000000000000000000000 := by
  apply split (p:=86) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h139
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h141 : ¬Fits 90 0x3fffffffffffffffffffff0 0x6c000000000000000000000 0x50000000000000000000000 0x40000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h108
  · intro e0 bit; exact h126
  · intro e0 e1 bit; exact h140
private theorem h142 : ¬Fits 90 0x3dfffffffffffffffffff10 0x63cf1800000000000000000 0x5a000000000000000000000 0x40000000000000000000020 := by
  exact walk_sound 83 _ _ _ _ 0x6131726708292238d9852509173a6d4991220f191a6c9a04e48f9f5a10820583471b08a4a19349c60942608a92650c9e307070b 0 (by decide +kernel) 90
private theorem h143 : ¬Fits 90 0x3dfffffffffffffffffff10 0x638c0000000000000000000 0x5ab40000000000000000000 0x40000000000000000000020 := by
  exact walk_sound 83 _ _ _ _ 0x81310349c6ab0838b971a2c41f2a3d2172c888171654c942c98a8a12894941c356141e202183c34824262cb8f38586904c4cd26302848c 0 (by decide +kernel) 90
private theorem h144 : ¬Fits 90 0x3dfffffffffffffffffff10 0x638c0000000000000000000 0x5a000000000000000000000 0x40800000000000000000020 := by
  exact walk_sound 83 _ _ _ _ 0xe28524878c3c3c995283868a3c4491b1a4c812307880d142539d206148e1e50d0e3c4c69734a4e0b12214991c7061832444173638daa1c345ac323cd1834404171a5c79c4a3858c583c81c1464ca92228599344559d287090b1078fa93434484 0 (by decide +kernel) 90
private theorem h145 : ¬Fits 90 0x3dfffffffffffffffffff90 0x638c0000000000000000000 0x5a000000000000000000000 0x40000000000000000000020 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h142
  · intro e0 bit; exact h143
  · intro e0 e1 bit; exact h144
private theorem h146 : ¬Fits 90 0x3cffffffffffffffffffe90 0x63630000000000000000000 0x5b680000000000000000000 0x40000000000000000000060 := by
  exact walk_sound 82 _ _ _ _ 0x56116151a2919b1a4cc911670aa11e507251a508191e64b0d0e9898f2a5470c3aa89071438b1d1e6d2131a6d60c34a468744a089e523c589 0 (by decide +kernel) 90
private theorem h147 : ¬Fits 90 0x3cffffffffffffffffffe90 0x63000000000000000000000 0x5b7b6800000000000000000 0x40000000000000000000060 := by
  exact walk_sound 82 _ _ _ _ 0x1616244160f1c5cb8a36a898b0e6d4ac1e7951c2e1c616205c5991ea880c1e8942a52a07962e44b294038a194c3898d 0 (by decide +kernel) 90
private theorem h148 : ¬Fits 90 0x3cffffffffffffffffffe90 0x63000000000000000000000 0x5b680000000000000000000 0x40400000000000000000060 := by
  exact walk_sound 82 _ _ _ _ 0x2d52a0c8c16a4a0f5a6c70428a4d8b366460d54686232a44d8b2e6458c0824e0d2870929342cd2a18382152834b281e384994a3458a40505992260d8b34ac6842ab0689186cd8f4aa89152a44a242c3cd911a40a9c1a6150f182c507 0 (by decide +kernel) 90
private theorem h149 : ¬Fits 90 0x3cfffffffffffffffffff90 0x63000000000000000000000 0x5b680000000000000000000 0x40000000000000000000060 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h146
  · intro e0 bit; exact h147
  · intro e0 e1 bit; exact h148
private theorem h150 : ¬Fits 90 0x3dfffffffffffffffffff90 0x63000000000000000000000 0x5b680000000000000000000 0x40000000000000000000020 := by
  apply split (p:=84) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h149
private theorem h151 : ¬Fits 90 0x3cfffffffffffffffffff00 0x67fe6000000000000000000 0x5a00000000000000000005a 0x41000000000000000000020 := by
  exact walk_sound 81 _ _ _ _ 0x283444c9d122959c30a4789369c788188ce10325078d326871f243cea820205192058d93145d58c1c9d41352b090b 0 (by decide +kernel) 90
private theorem h152 : ¬Fits 90 0x3cfffffffffffffffffff00 0x67300000000000000000000 0x5ab4000000000000000005a 0x41000000000000000000020 := by
  exact walk_sound 81 _ _ _ _ 0x2278d262234f292e610ac2c3c629567861c267c80b1a24e0b28ace8d2860895443c6883060d8b3254588246102b283048a 0 (by decide +kernel) 90
private theorem h153 : ¬Fits 90 0x3cfffffffffffffffffff00 0x67300000000000000000000 0x5a00000000000000000005a 0x41820000000000000000020 := by
  exact walk_sound 81 _ _ _ _ 0x14a93c2cc0f4e608952c304aa2c2ce0c1aa4b8f2a6888b2e647994eac60b1274911566c59a267490b1829518185d60c1c545191a64596463462256284aa526879b2a30c981e2451d2ca470c2ab07a61a28588 0 (by decide +kernel) 90
private theorem h154 : ¬Fits 90 0x3cfffffffffffffffffff80 0x67300000000000000000000 0x5a00000000000000000005a 0x41000000000000000000020 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h151
  · intro e0 bit; exact h152
  · intro e0 e1 bit; exact h153
private theorem h155 : ¬Fits 90 0x3cfffffffffffffffffff80 0x63000000000000000000000 0x5a00000000000000000005a 0x45100000000000000000022 := by
  exact walk_sound 82 _ _ _ _ 0x515ab2844d8f586481d1e354a32468c121068b872a6d488123561920749911668a1c243c48e54686112848cac182072b2c40eac1c303ac2644d87365c6883898e175460818209490f10384a7343901c269480918a4c0b2ab470c34ac78910b4613346c71c347480d1248e0f2e5c828282038a 0 (by decide +kernel) 90
private theorem h156 : ¬Fits 90 0x3cfffffffffffffffffff90 0x63000000000000000000000 0x5a00000000000000000005a 0x41000000000000000000020 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h154
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h155
private theorem h157 : ¬Fits 90 0x3dfffffffffffffffffff90 0x63000000000000000000000 0x5a000000000000000000000 0x41000000000000000000020 := by
  apply split (p:=84) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h156
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h158 : ¬Fits 90 0x3dfffffffffffffffffffd0 0x63000000000000000000000 0x5a000000000000000000000 0x40000000000000000000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h145
  · intro e0 bit; exact h150
  · intro e0 e1 bit; exact h157
private theorem h159 : ¬Fits 90 0x3ffffffffffffffffffffd0 0x63000000000000000000000 0x5a000000000000000000000 0x40000000000000000000000 := by
  apply split (p:=85) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h158
private theorem h160 : ¬Fits 90 0x3ffffffffffffffffffff50 0x60c00000000000000000000 0x5ad00000000000000000000 0x40000000000000000000000 := by
  exact walk_sound 85 _ _ _ _ 0x13961c78c920844f0f1668b9a5a4861a364cfac347501832607911264b13166540d18603161610f26586502854a48a3385101b5a753ab4e745a53464f2c367558b2429415186cb0c1a98d8d306458e0860c8b2a9060d1490892302cb0e485058c40b0798502c68a3470895545059a3aa8b0a08195ab1e94b0f3630c9730a88903264919423c894303540f5870d8f1ab13272228488 0 (by decide +kernel) 90
private theorem h161 : ¬Fits 90 0x3ffffffffffffffffffff50 0x60000000000000000000000 0x5af5a000000000000000000 0x40000000000000000000000 := by
  exact walk_sound 85 _ _ _ _ 0xa531b50685a6329d41a083021d58747a6268079e58510ab4888a16084480d08613983268b17088c48f526cb0f4a984842c2d4a548a132c3c3021e248d29916a10903c80e9c329c825407d608465c61f1618b9944a452432610a13050c8a12ac208128c41e3a7831824b4f1b224078e 0 (by decide +kernel) 90
private theorem h162 : ¬Fits 90 0x3f7ffffffffffffffffff10 0x600000000000000000000c0 0x5bfb4000000000000000000 0x40800000000000000000000 := by
  exact walk_sound 83 _ _ _ _ 0x1c315233c40f162e387982c38c9456407883064e9822308a446a48983c7551e166080e32346123450699322c214562c6235058e192e5c88e3a2ca183a406201e5158e1a5cd91567138e1a10509 0 (by decide +kernel) 90
private theorem h163 : ¬Fits 90 0x3f7ffffffffffffffffff10 0x600000000000000000000c0 0x5ad00000000000000000000 0x41820000000000000000000 := by
  exact walk_sound 83 _ _ _ _ 0xb0e975654f8e506c8282e4840f22acd90345c80f1280c1030485912268914402d09658b468c2e644194c6040934b04aa1a3158d2a98688502048c1698b8d5aa0a8e3458496564c60b523460d2e5861b303849d2e2558d162020a 0 (by decide +kernel) 90
private theorem h164 : ¬Fits 90 0x3f7ffffffffffffffffff50 0x600000000000000000000c0 0x5ad00000000000000000000 0x40800000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h162
  · intro e0 e1 bit; exact h163
private theorem h165 : ¬Fits 90 0x3ffffffffffffffffffff50 0x60000000000000000000000 0x5ad00000000000000000000 0x40800000000000000000000 := by
  apply split (p:=83) (by decide)
  · intro bit; exact h164
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h166 : ¬Fits 90 0x3ffffffffffffffffffffd0 0x60000000000000000000000 0x5ad00000000000000000000 0x40000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h160
  · intro e0 bit; exact h161
  · intro e0 e1 bit; exact h165
private theorem h167 : ¬Fits 90 0x3dfffffffffffffffffff80 0x61800000000000000000030 0x5fa00000000000000000000 0x42000000000000000000000 := by
  exact walk_sound 83 _ _ _ _ 0x7a8362d599362c6192e30aa91e28d1c523840d328061c52386965260eac3628d191a2c7ab2c3d0191840d161a71190182c4a94c5c80d2c645174c4c58e5654d8d34707ac26287252444c97222cd9650485081a54c8b3e38a8b1858c0c309478d1078792383082c3048e93102cd105638f1b1c7898830a55ac1a28487 0 (by decide +kernel) 90
private theorem h168 : ¬Fits 90 0x3dfffffffffffffffffff80 0x60000000000000000000030 0x5ffe8000000000000000000 0x42000000000000000000000 := by
  exact walk_sound 83 _ _ _ _ 0x12951c6cd87185cd0c369890d1074c1c1a64b2b1e384972464e182648f2350352292cb16a73c3c8a12a40a193224c1a181d21d48b06083c6cb1a566c91b2a4040d566c8962e343962a1d52b1a3058a 0 (by decide +kernel) 90
private theorem h169 : ¬Fits 90 0x3dfffffffffffffffffff80 0x60000000000000000000030 0x5fa00000000000000000000 0x43080000000000000000000 := by
  exact walk_sound 83 _ _ _ _ 0xeacc2548488a22840f9c18a4a1c1c94990383c38d3a6881536286142a487a1282868846a8e0d32495941cb0c903454798408c718382c5252c705182c30828324ca2b22292981a5cc111c2ca9e1e653111898a922a6470c2c5471a4a3c50b1058f0832a068f30a0d9616acc0a2e6c50d4244c171c693911a2d41d1864d0c329478d3460e0c2c5c71b302938f1620389 0 (by decide +kernel) 90
private theorem h170 : ¬Fits 90 0x3dfffffffffffffffffffc0 0x60000000000000000000030 0x5fa00000000000000000000 0x42000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h167
  · intro e0 bit; exact h168
  · intro e0 e1 bit; exact h169
private theorem h171 : ¬Fits 90 0x3dffffffffffffffffffdc0 0x60300000000000000000030 0x5a000000000000000000000 0x46200000000000000000000 := by
  exact walk_sound 83 _ _ _ _ 0x293c5cd2b3c3c42c3638b951a6d48d102c3a93244c282038d1944347ab383150d0e205293038e1b1430d981a5cca71c285ad1c50c0b3a5078a525461d28305993428aa624304132e38c124e2c52c2234386 0 (by decide +kernel) 90
private theorem h172 : ¬Fits 90 0x3dffffffffffffffffffdc0 0x60000000000000000000030 0x5a2d0000000000000000000 0x46200000000000000000000 := by
  exact walk_sound 83 _ _ _ _ 0xd27323510c246c70a306479b2a9c80c1684a132c486103c1d5263840c0c2aa942c505890e4c64994322c31a1894b0b0e28688 0 (by decide +kernel) 90
private theorem h173 : ¬Fits 90 0x3dffffffffffffffffffdc0 0x60000000000000000000030 0x5a000000000000000000000 0x46231000000000000000000 := by
  exact walk_sound 83 _ _ _ _ 0x9224c78fab2254d23383961d1e78d2924446292050a07165959518706143428faa1e2ce98225958f161c40d 0 (by decide +kernel) 90
private theorem h174 : ¬Fits 90 0x3dfffffffffffffffffffc0 0x60000000000000000000030 0x5a000000000000000000000 0x46200000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h171
  · intro e0 bit; exact h172
  · intro e0 e1 bit; exact h173
private theorem h175 : ¬Fits 90 0x3dfffffffffffffffffffd0 0x60000000000000000000030 0x5a000000000000000000000 0x42000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h170
  · intro e0 e1 bit; exact h174
private theorem h176 : ¬Fits 90 0x3ffffffffffffffffffffd0 0x60000000000000000000000 0x5a000000000000000000000 0x42000000000000000000000 := by
  apply split (p:=85) (by decide)
  · intro bit; exact h175
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h177 : ¬Fits 90 0x3fffffffffffffffffffff0 0x60000000000000000000000 0x5a000000000000000000000 0x40000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h159
  · intro e0 bit; exact h166
  · intro e0 e1 bit; exact h176
private theorem h178 : ¬Fits 90 0x3ffffffffffffffffffff80 0x67bcc000000000000000000 0x50000000000000000000000 0x48000000000000000000000 := by
  exact walk_sound 84 _ _ _ _ 0x94d10366070d307c79d4644708165cf0f3844e941620c8f3035021388ccab5a305072e9cb8d2e5c68c52608185240707484c794361cf142228b9718714141621224247118e2268c9c147930f1a78e1d3a80809 0 (by decide +kernel) 90
private theorem h179 : ¬Fits 90 0x3ffffffffffffffffffff80 0x67300000000000000000000 0x51400000000000000000000 0x48000000000000000000000 := by
  exact walk_sound 84 _ _ _ _ 0x98e1b2898b92566498950686972c4048b5050899563869b2e2cba9203448a52acd1034604974c3c60b326c59552386943a34c291a24c9e506060a10b0c132c9488e44a082c587091d2844d0c3a6c79f263040a4c6481b30285983238e271e2860922a8c892c6060a3038c0a2e8480b1a90a922e64609267140e1668c1b12688a124286124c68da03234407 0 (by decide +kernel) 90
private theorem h180 : ¬Fits 90 0x3ffffffffffffffffffff80 0x67300000000000000000000 0x50000000000000000000000 0x49200000000000000000000 := by
  exact walk_sound 84 _ _ _ _ 0x3e5099834709111e6460a30a8d103064c0c16250172064c0c1e54e0c408080e1620c283c38d1a102cb9716711101a28b172258b0f308958c149ce224040487 0 (by decide +kernel) 90
private theorem h181 : ¬Fits 90 0x3ffffffffffffffffffffc0 0x67300000000000000000000 0x50000000000000000000000 0x48000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h178
  · intro e0 bit; exact h179
  · intro e0 e1 bit; exact h180
private theorem h182 : ¬Fits 90 0x3dfffffffffffffffffff40 0x66cc0000000000000000000 0x52800000000000000000000 0x48000000000000000000024 := by
  exact walk_sound 83 _ _ _ _ 0x12a922405a72e4c5173038cab24346292048c901838e981a8138f1828c1a1a4d3941860e27342c309549d6143054706165d6285648b8d16a0d0e3e6080b1260c092c4848e226c6a91e2862a2844b9b1824aab222cb0c2e44a1c5438486285481634a461134a558e309c929544c688 0 (by decide +kernel) 90
private theorem h183 : ¬Fits 90 0x3dfffffffffffffffffff40 0x66000000000000000000000 0x52a50000000000000000000 0x48000000000000000000024 := by
  exact walk_sound 83 _ _ _ _ 0x101b1c98a90106099d24406a52c44caa1a28d2c1e18f0f2e295285a3040b266c7962630698341960d1454c144eb15982cb0d90307450d3e3889d1a74d171e1840b5264d8c1c5ce0c384d1910c2052c26487102c20c122228998247110e1818589 0 (by decide +kernel) 90
private theorem h184 : ¬Fits 90 0x3dfffffffffffffffffff40 0x66000000000000000000000 0x52800000000000000000000 0x48900000000000000000024 := by
  exact walk_sound 83 _ _ _ _ 0x151d5638a165458898322861a366470854ad39c1ca4a0d3064888169d49e1eac992288098d14b0b123a6c61c5a3c5884a60719363c619326089d524040b12b12111c355131c495131230f13226c59d54a480c10745943438a9a268890e10a8ea82c5859412a8a90365048c38a07ab1634506 0 (by decide +kernel) 90
private theorem h185 : ¬Fits 90 0x3dfffffffffffffffffffc0 0x66000000000000000000000 0x52800000000000000000000 0x48000000000000000000024 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h182
  · intro e0 bit; exact h183
  · intro e0 e1 bit; exact h184
private theorem h186 : ¬Fits 90 0x3ffffffffffffffffffffc0 0x66000000000000000000000 0x52800000000000000000000 0x48000000000000000000000 := by
  apply split (p:=85) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h185
private theorem h187 : ¬Fits 90 0x3dffffffffffffffffffec0 0x66660000000000000000000 0x50000000000000000000028 0x4a400000000000000000000 := by
  exact walk_sound 83 _ _ _ _ 0x164c60599322c6a6263cca51c405283044d1c1e7c80d1464e0f2e5558c1c2439e3240e8f3655092202d599206d58f1aac91432a47100e64e0f2ca880b3234a8b4eac60712594951648b0c544c7a15450506 0 (by decide +kernel) 90
private theorem h188 : ¬Fits 90 0x3dffffffffffffffffffec0 0x66000000000000000000000 0x50500000000000000000028 0x4a400000000000000000000 := by
  exact walk_sound 83 _ _ _ _ 0xa8b20362d58e3a3432a2648d0e24746144c4058612a8a135864c861a60a1c2238b901ab0486162951e1c5cd8b1850d0e38647063ab088b1268c0c24a880e286d4a7302c9a92a44b9612307ac303d51a1a60a090c2cb98165d4891c30507 0 (by decide +kernel) 90
private theorem h189 : ¬Fits 90 0x3dffffffffffffffffffec0 0x66000000000000000000000 0x50000000000000000000028 0x4a4a4000000000000000000 := by
  exact walk_sound 83 _ _ _ _ 0x1e912ac52688141a307112aaca1654646aa304ce161e1c62b2a4cca71c4449d3840a2b2644f191c6cc98502848c0c6949c1cacd8d329878c1428c8f3230b27203848b 0 (by decide +kernel) 90
private theorem h190 : ¬Fits 90 0x3dfffffffffffffffffffc0 0x66000000000000000000000 0x50000000000000000000028 0x4a400000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h187
  · intro e0 bit; exact h188
  · intro e0 e1 bit; exact h189
private theorem h191 : ¬Fits 90 0x3ffffffffffffffffffffc0 0x66000000000000000000000 0x50000000000000000000000 0x4a400000000000000000000 := by
  apply split (p:=85) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h190
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h192 : ¬Fits 90 0x3ffffffffffffffffffffe0 0x66000000000000000000000 0x50000000000000000000000 0x48000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h181
  · intro e0 bit; exact h186
  · intro e0 e1 bit; exact h191
private theorem h193 : ¬Fits 90 0x3efffffffffffffffffff20 0x61c30000000000000000000 0x55000000000000000000000 0x48000000000000000000048 := by
  exact walk_sound 83 _ _ _ _ 0x52586aa203cd891860c8c345c60936494111e1452c2c7088e2e607981e4869d2e28a281c30da034a0b85122d5181c68c1b1c28c161e608a820245ac3c3cb1b2e405152a40c2a1c2c4851e50c0b3050895543828c2c68519502c7094040916302459c2c7880c1454d994c3c5152844c8b5040688 0 (by decide +kernel) 90
private theorem h194 : ¬Fits 90 0x3efffffffffffffffffff20 0x61800000000000000000000 0x55aa0000000000000000000 0x48000000000000000000048 := by
  exact walk_sound 83 _ _ _ _ 0xaca0d4e74a8b3c40c1a4e3478c345cf892cb060d22ac9ac1851419341458a22648152e246183a24da82034514426149d2c84791342cf2a2030720303c8981e2d519205d211143122b3034e181430b1b5630eaa1a2c488 0 (by decide +kernel) 90
private theorem h195 : ¬Fits 90 0x3efffffffffffffffffff20 0x61800000000000000000000 0x55000000000000000000000 0x48900000000000000000048 := by
  exact walk_sound 83 _ _ _ _ 0x29505ce0b3264712526861c265872a3834d9b1a30d103c4c70b123952c30486a92440a2c22384ab3848c281e385a82a34b992030c17184d4141629011284d2911854a8e14a868b12215a9485490a3660c0f1874a123430f2920344ac1a5c5ab30386282c44e981c2ce1a186540f1625515224d494206cc8e34414121ca93ad1e28405 0 (by decide +kernel) 90
private theorem h196 : ¬Fits 90 0x3efffffffffffffffffffa0 0x61800000000000000000000 0x55000000000000000000000 0x48000000000000000000048 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h193
  · intro e0 bit; exact h194
  · intro e0 e1 bit; exact h195
private theorem h197 : ¬Fits 90 0x3ffffffffffffffffffffa0 0x61800000000000000000000 0x55000000000000000000000 0x48000000000000000000000 := by
  apply split (p:=84) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h196
private theorem h198 : ¬Fits 90 0x3ffffffffffffffffffff20 0x60c00000000000000000000 0x55540000000000000000000 0x48000000000000000000000 := by
  exact walk_sound 84 _ _ _ _ 0x1920489941c2ce2b1e308985278ca6587c51d306448b1ab0e10325850d3a6cd1b1268e261c28608586062c2a3c6ac3034b2520385252c48c181a2cf0e38445923a455881430485 0 (by decide +kernel) 90
private theorem h199 : ¬Fits 90 0x3ffffffffffffffffffff20 0x60000000000000000000000 0x55fea800000000000000000 0x48000000000000000000000 := by
  exact walk_sound 84 _ _ _ _ 0x6cd92227081532288a31e2c71d389cd0f586559630a501a1aa8a1312a4d9338548093850e8e202050c 0 (by decide +kernel) 90
private theorem h200 : ¬Fits 90 0x3ffffffffffffffffffff20 0x60000000000000000000000 0x55540000000000000000000 0x48900000000000000000000 := by
  exact walk_sound 84 _ _ _ _ 0x34a4f902228c1a1e308162c38f1e543c60b344c91c1c58aa0264061d3238da258a491a1aa0e0d38685880a3c509 0 (by decide +kernel) 90
private theorem h201 : ¬Fits 90 0x3ffffffffffffffffffffa0 0x60000000000000000000000 0x55540000000000000000000 0x48000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h198
  · intro e0 bit; exact h199
  · intro e0 e1 bit; exact h200
private theorem h202 : ¬Fits 90 0x3efffffffffffffffffff80 0x60000000000000000000060 0x57a80000000000000000000 0x49200000000000000000000 := by
  exact walk_sound 83 _ _ _ _ 0x2a2c855a3304c5a22e44b1422304991c50d0f36616101a29199205098d145500d347488e165cc93389159658b549a1e7490f1644488 0 (by decide +kernel) 90
private theorem h203 : ¬Fits 90 0x3efffffffffffffffffff80 0x60000000000000000000060 0x55000000000000000000000 0x4b690000000000000000000 := by
  exact walk_sound 83 _ _ _ _ 0x224050b15344d41c207ca9218a4a16166491318a09922c5488b346059142485071234ba9302cc17203539920512111c25318205cc111878a8c328870d141d42658a8b0d3c6c598343882c546c79928a488e18254981a5cd8d1460d97463480b3068615503c52432606154ca160a1624388 0 (by decide +kernel) 90
private theorem h204 : ¬Fits 90 0x3efffffffffffffffffffa0 0x60000000000000000000060 0x55000000000000000000000 0x49200000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h202
  · intro e0 e1 bit; exact h203
private theorem h205 : ¬Fits 90 0x3ffffffffffffffffffffa0 0x60000000000000000000000 0x55000000000000000000000 0x49200000000000000000000 := by
  apply split (p:=84) (by decide)
  · intro bit; exact h204
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h206 : ¬Fits 90 0x3ffffffffffffffffffffe0 0x60000000000000000000000 0x55000000000000000000000 0x48000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h197
  · intro e0 bit; exact h201
  · intro e0 e1 bit; exact h205
private theorem h207 : ¬Fits 90 0x3f7ffffffffffffffffff40 0x63c60000000000000000000 0x500000000000000000000a0 0x4c800000000000000000000 := by
  exact walk_sound 83 _ _ _ _ 0x79599125ce081460c0a2aa880c1a7479520a878e34a461d1c74996502050d16ad29750a55aa34345182c3cc2d242861f204859b186098a38a080b1a2531324a4e8a3eb558f16b4d1230b090c3655311146148f4ea160c1a20f172268a8e2050e0c328480d12b069a1eb0c8e424878a5a6c9281e40d911c6940d14244153a50c15304490d4e58586 0 (by decide +kernel) 90
private theorem h208 : ¬Fits 90 0x3f7ffffffffffffffffff40 0x60c00000000000000000000 0x500000000000000000000a0 0x4ee40000000000000000000 := by
  exact walk_sound 83 _ _ _ _ 0x4480e1e52787293040a281c284a22a509a424347a43030d9c2438c171e58d2a1c24586425c7193a40d9712751101634aa0267d50f165cc0d52648252428a1f206958a1824308 0 (by decide +kernel) 90
private theorem h209 : ¬Fits 90 0x3f7ffffffffffffffffff60 0x60c00000000000000000000 0x500000000000000000000a0 0x4c800000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h207
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h208
private theorem h210 : ¬Fits 90 0x3ffffffffffffffffffff60 0x60c00000000000000000000 0x50000000000000000000000 0x4c800000000000000000000 := by
  apply split (p:=83) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h209
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h211 : ¬Fits 90 0x3ffffffffffffffffffff60 0x60000000000000000000000 0x50a00000000000000000000 0x4c800000000000000000000 := by
  exact walk_sound 85 _ _ _ _ 0xa98e2256649924e687ac3250511425c8953c3cc91345080a1280d10527072c36490111c295151c40f921e64c8b564d0165ab1518182848826a4d0c36b080f4e5ca94483078e4a5ca14424881c34254253c40a255868a0916a0d1c0a5079014307175250ba830713171670d8c1ca8c8f3838a981e5cf911c2c4a852acd9c1635519186150e1625217204d6101864c891aac60b1414406 0 (by decide +kernel) 90
private theorem h212 : ¬Fits 90 0x3ffffffffffffffffffff60 0x60000000000000000000000 0x50000000000000000000000 0x4c990000000000000000000 := by
  exact walk_sound 85 _ _ _ _ 0x4860f273a7d2972c5429d5024f9e38549a53a4ca911c3cc1740849922869216428d6ac2a6868c425cb182a6878e182d19d2a78f152874b082e7498c38616181c68ea81c3430b129cea4384d42830444a83a4cf96284448b3aa0b103c4d191242cda02e40aa2226540c162440a 0 (by decide +kernel) 90
private theorem h213 : ¬Fits 90 0x3ffffffffffffffffffffe0 0x60000000000000000000000 0x50000000000000000000000 0x4c800000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h210
  · intro e0 bit; exact h211
  · intro e0 e1 bit; exact h212
private theorem h214 : ¬Fits 90 0x3fffffffffffffffffffff0 0x60000000000000000000000 0x50000000000000000000000 0x48000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h192
  · intro e0 bit; exact h206
  · intro e0 e1 bit; exact h213
private theorem h215 : ¬Fits 90 0x3fffffffffffffffffffff8 0x60000000000000000000000 0x50000000000000000000000 0x40000000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h141
  · intro e0 bit; exact h177
  · intro e0 e1 bit; exact h214
private theorem h216 : ¬Fits 90 0x3fffffffffffffffffffffc 0x60000000000000000000000 0x40000000000000000000000 0x40000000000000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h93
  · intro e0 bit; exact h215
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h217 : ¬Fits 90 0x3fffffffffffffffffffffe 0x40000000000000000000000 0x40000000000000000000000 0x40000000000000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h216
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬TargetSums.Avoidable 90 3 := initial h217
end KG90At90

namespace KB90
theorem forced_90 : ¬TargetSums.Avoidable 90 3 := KG90At90.result
end KB90


theorem TargetSums.composite_90 : TargetSums.composite_90.Statement := KB90.forced_90
