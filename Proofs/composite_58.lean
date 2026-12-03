import TargetSums.Statements

namespace KS58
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
end KS58

namespace KS58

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

end KS58

namespace KS58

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
end KS58

namespace KG58At58
open KS58
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 58 0x3ffffffffffefb0 0x7fffffc00000000 0x400000000000000 0x400000000000000 := by
  exact walk_sound 53 _ _ _ _ 0x1a28711321c28d2a40a072c246911e10c90264c7952c205151a382050e484892810e0d1e2868d1470c9a10403891410690143488a3470c9b16209952e6c518 0 (by decide +kernel) 58
private theorem h1 : ¬Fits 58 0x3ffffffffffefb0 0x7ffc00000000000 0x400400000000000 0x400000000000000 := by
  exact walk_sound 53 _ _ _ _ 0x122a7091b3440815123878f2470a902a38e1a0a40d96243c70f3a702072248e091e40712382050e2034908266851c2a4048f1e68887382068e383c5193014788365c6912050d090a4079c0e487083068c960e384911a6839c2a44414346450b 0 (by decide +kernel) 58
private theorem h2 : ¬Fits 58 0x3ffffffffffffb0 0x7ffc00000000000 0x400000000000000 0x400000000000000 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h1
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h3 : ¬Fits 58 0x3efffffffffff90 0x7ff800000000000 0x410000000000000 0x400000000000040 := by
  exact walk_sound 52 _ _ _ _ 0x1b203068c14589091e3880c382859b1c2888e14685881c386881848e991e2c99a1a2470e2c4050e1c2041a16706071c58c8d20407072070d90164888c10306960e707912440e0b142ce13243c88a262c68d22705872c7058d285479d1c508101c6450b3068688342839516283932254e08205858d3054e0f0e284163020e102e20b0c0e385103838c142c48484 0 (by decide +kernel) 58
private theorem h4 : ¬Fits 58 0x3efffffffffff90 0x7f0000000000000 0x430800000000000 0x400000000000040 := by
  exact walk_sound 52 _ _ _ _ 0xf2e30492182488a107060a1e2081a142439a1e3868c0e6869a28307991c20996203c60e1024811103cd0d0e443913858812343c7920e4c6891c3c99124744102a40494362820b 0 (by decide +kernel) 58
private theorem h5 : ¬Fits 58 0x3efffffffffff90 0x7f0000000000000 0x410000000000000 0x420000000000042 := by
  exact walk_sound 52 _ _ _ _ 0x1836707101a64688204838c364858e1e2840f1c28d1b382039718348161a2058e2220710181ca122c405092c687100e2078c1c245991a7098b12387921040c0c0e34d1b1e48696162840c2e7460b181c78e22346881c386880e4cc1638647891e387882638b91362c4072650b90184880b1248d8d28507893238504 0 (by decide +kernel) 58
private theorem h6 : ¬Fits 58 0x3efffffffffffb0 0x7f0000000000000 0x410000000000000 0x400000000000040 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h3
  · intro e0 bit; exact h4
  · intro e0 e1 bit; exact h5
private theorem h7 : ¬Fits 58 0x3ffffffffffffb0 0x7f0000000000000 0x410000000000000 0x400000000000000 := by
  apply split (p:=52) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h6
private theorem h8 : ¬Fits 58 0x3fffffffffffff0 0x7f0000000000000 0x400000000000000 0x400000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h2
  · intro e0 bit; exact h7
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h9 : ¬Fits 58 0x37fffffffffff60 0x7fff00000000000 0x480000000000000 0x400000000000008 := by
  exact walk_sound 52 _ _ _ _ 0x6068a2a34e100a5c311143cb991830a1936244121e5068a2460b8c2c287902c347082258994243050e10206913044a8b 0 (by decide +kernel) 58
private theorem h10 : ¬Fits 58 0x37fffffffffff60 0x7f8000000000000 0x489000000000000 0x400000000000008 := by
  exact walk_sound 52 _ _ _ _ 0x3064913183449d36348981228c8d266058a1054b902e34e0e2c2469c1c3c48a303c50f2c3048822306993638a0b22245881a40c0c1414c8e1660c0a1038c8c3238a163a20291342871b243051a1a688092444291386488d1c44e092a3cb8e3030506 0 (by decide +kernel) 58
private theorem h11 : ¬Fits 58 0x37fffffffffff60 0x7f8000000000000 0x480000000000000 0x408000000000008 := by
  exact walk_sound 52 _ _ _ _ 0x1034747911c4c80d34445902c74588105c8111e7068a1a50c1d22485082238c8a164878f1070d8c126070a206450a243c589205c6983650510126850f1e6c7091050b96383c5881844d0d1c54e0c12149991c3081b1824a90162cd891a508903234410183c9081a44d8e1e40b092a6469a3a2c286 0 (by decide +kernel) 58
private theorem h12 : ¬Fits 58 0x37fffffffffffe0 0x7f8000000000000 0x480000000000000 0x400000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h9
  · intro e0 bit; exact h10
  · intro e0 e1 bit; exact h11
private theorem h13 : ¬Fits 58 0x37fffffffffff60 0x78f000000000000 0x4c8000000000000 0x400000000000008 := by
  exact walk_sound 52 _ _ _ _ 0x58e1d18347093240608182c5891c5c5880c4068b2a68b8e3830490243c3112220d0d1438c982268e9a32484102270b081824c941450c8b105070c185850d2248c8f123080a205c689164869c1024b9320484933230305 0 (by decide +kernel) 58
private theorem h14 : ¬Fits 58 0x37fffffffffff60 0x780000000000000 0x4c9900000000000 0x400000000000008 := by
  exact walk_sound 52 _ _ _ _ 0x1c70988246c4092448c88122831624309851e34b1530286953620b0a324470b 0 (by decide +kernel) 58
private theorem h15 : ¬Fits 58 0x37fffffffffff60 0x780000000000000 0x4c8000000000000 0x408000000000008 := by
  exact walk_sound 52 _ _ _ _ 0x996347481112289091e704881648c121438b8a34303191e60d9c1a40588203cd8c1634d8b2028d08182470f106c8163474d0f1c2c305 0 (by decide +kernel) 58
private theorem h16 : ¬Fits 58 0x37fffffffffffe0 0x780000000000000 0x4c8000000000000 0x400000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h13
  · intro e0 bit; exact h14
  · intro e0 e1 bit; exact h15
private theorem h17 : ¬Fits 58 0x37fffffffffffc0 0x7bc000000000000 0x480000000000000 0x440000000000008 := by
  exact walk_sound 52 _ _ _ _ 0x1c50d8d2e2899314186931230d91144c90b123ca8c242c510126c70a1c686090c4450e184830d2e304873a4848f3a2c5192830816122830e1c18a1b1234e101a64706143c60b1c6058a2c3448e2a345151e4cd8b0c1c78f1844c87164078c2440a8d12189113854508 0 (by decide +kernel) 58
private theorem h18 : ¬Fits 58 0x37fffffffffffc0 0x780000000000000 0x4a4000000000000 0x440000000000008 := by
  exact walk_sound 52 _ _ _ _ 0x363ce8f1828a8f1840506123878e0c3879a0c2c3911c3c80c122cb191c68e902a289900e2469b1e2881a142cd8e1644e0a0e3cd100e44813141c591241c79918287931838b19362c308 0 (by decide +kernel) 58
private theorem h19 : ¬Fits 58 0x37fffffffffffc0 0x780000000000000 0x480000000000000 0x462000000000008 := by
  exact walk_sound 52 _ _ _ _ 0x363868b163848c206080a1640696181c48f343078a2044e0c0e20819202c5091e3c508143870b144081912203973068d9d38385102420390303c58e202ca0d10448082c7051316284161c1c486 0 (by decide +kernel) 58
private theorem h20 : ¬Fits 58 0x37fffffffffffe0 0x780000000000000 0x480000000000000 0x440000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h17
  · intro e0 bit; exact h18
  · intro e0 e1 bit; exact h19
private theorem h21 : ¬Fits 58 0x37ffffffffffff0 0x780000000000000 0x480000000000000 0x400000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h12
  · intro e0 bit; exact h16
  · intro e0 e1 bit; exact h20
private theorem h22 : ¬Fits 58 0x3fffffffffffff0 0x780000000000000 0x480000000000000 0x400000000000000 := by
  apply split (p:=55) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h21
private theorem h23 : ¬Fits 58 0x3fffffffffffff8 0x780000000000000 0x400000000000000 0x400000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h8
  · intro e0 bit; exact h22
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h24 : ¬Fits 58 0x3ffffffffffffc0 0x6ff600000000000 0x500000000000000 0x400000000000000 := by
  exact walk_sound 53 _ _ _ _ 0x6122060c1a2018e92205470f22646872c5091a16209143448893165ca872e40b941248b0c1270b0e0c5c9892c4049724244061038b96245ca0a 0 (by decide +kernel) 58
private theorem h25 : ¬Fits 58 0x3ffffffffffffc0 0x6ec000000000000 0x528000000000000 0x400000000000000 := by
  exact walk_sound 53 _ _ _ _ 0x2c80a243850930405902a38486222858f325c3131a54e9c365888e124070b2254609103470c245c6092048d8d0c5c78c1a4878a184489a16189152e34407 0 (by decide +kernel) 58
private theorem h26 : ¬Fits 58 0x3ffffffffffffc0 0x6ec000000000000 0x500000000000000 0x420000000000000 := by
  exact walk_sound 53 _ _ _ _ 0x111c6ce1b2228993181c909182c6111240d0d1618893364080f1438c971818c8f147058f3030491163860e2e6c8911828d9a1e30a142e28390181c8161c24c0f1444c061a48a112e58588 0 (by decide +kernel) 58
private theorem h27 : ¬Fits 58 0x3ffffffffffffe0 0x6ec000000000000 0x500000000000000 0x400000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h24
  · intro e0 bit; exact h25
  · intro e0 e1 bit; exact h26
private theorem h28 : ¬Fits 58 0x3bfffffffffffa0 0x6db000000000000 0x550000000000000 0x400000000000010 := by
  exact walk_sound 52 _ _ _ _ 0xb9c3a3c58e143090b123cd89143c68b1e6060a106070f1e6848b282860f243070c24648080a4cc0c2c48412267080a263cd0d1244810303848c2060a12206c4851870c111c606123040587 0 (by decide +kernel) 58
private theorem h29 : ¬Fits 58 0x3bfffffffffffa0 0x6c0000000000000 0x555400000000000 0x400000000000010 := by
  exact walk_sound 52 _ _ _ _ 0xc0d183c68e1240e1b181c88e143860d364c8070a2c5891e34611265cb053454a102c5080f3064b8b1c2ca0a0e3480a3424608 0 (by decide +kernel) 58
private theorem h30 : ¬Fits 58 0x3bfffffffffffa0 0x6c0000000000000 0x550000000000000 0x410000000000010 := by
  exact walk_sound 52 _ _ _ _ 0xe0d1e30a0f246c40a3a445953628409363460c2028890362840d3254d9328205963238a9b16243982068e0d1c284123430d102c7440b123c7082c70b0f1c28612384450d1848a9b122c385 0 (by decide +kernel) 58
private theorem h31 : ¬Fits 58 0x3bfffffffffffe0 0x6c0000000000000 0x550000000000000 0x400000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h28
  · intro e0 bit; exact h29
  · intro e0 e1 bit; exact h30
private theorem h32 : ¬Fits 58 0x3ffffffffffffe0 0x6c0000000000000 0x550000000000000 0x400000000000000 := by
  apply split (p:=54) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h31
private theorem h33 : ¬Fits 58 0x3bfffffffffffc0 0x6f6000000000000 0x500000000000014 0x440000000000000 := by
  exact walk_sound 52 _ _ _ _ 0x791344078f101cb181e3838e1440d0d1860507222c70a32605871060c101830d0a102480d2c2c4962848a97246080a1a6c70e382c390203079c1a1c816302440730386103830416243871810309101c50506 0 (by decide +kernel) 58
private theorem h34 : ¬Fits 58 0x3bfffffffffffc0 0x6c0000000000000 0x528000000000014 0x440000000000000 := by
  exact walk_sound 52 _ _ _ _ 0x38e1b223c710126478e2270488147078b204048a2238d8b14203161c346941418a113a2c4962e34d19347460c386cb911a24b90183459c18244152e4c70914346892e60e8a1048d0f164861a3070588224060f2e2c412202ce0c14507172424307 0 (by decide +kernel) 58
private theorem h35 : ¬Fits 58 0x3bfffffffffffc0 0x6c0000000000000 0x500000000000014 0x462000000000000 := by
  exact walk_sound 52 _ _ _ _ 0x4cb993868e90145068b243c68c1c40c931470a8d1670707105478d26385072c40c880c60788164060a1e2858c382c8170c28a162e20389 0 (by decide +kernel) 58
private theorem h36 : ¬Fits 58 0x3bfffffffffffe0 0x6c0000000000000 0x500000000000014 0x440000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h33
  · intro e0 bit; exact h34
  · intro e0 e1 bit; exact h35
private theorem h37 : ¬Fits 58 0x3ffffffffffffe0 0x6c0000000000000 0x500000000000000 0x440000000000000 := by
  apply split (p:=54) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h36
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h38 : ¬Fits 58 0x3fffffffffffff0 0x6c0000000000000 0x500000000000000 0x400000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h27
  · intro e0 bit; exact h32
  · intro e0 e1 bit; exact h37
private theorem h39 : ¬Fits 58 0x3dfffffffffff90 0x638c00000000000 0x5a0000000000000 0x400000000000020 := by
  exact walk_sound 52 _ _ _ _ 0x382c51236284922064589103c811243458f162069c163088f20686890858b9a10445991e24c151e24c16184cd0e1e6c488123481a1c649901e4cc1d245c7193670587 0 (by decide +kernel) 58
private theorem h40 : ¬Fits 58 0x3dfffffffffff90 0x630000000000000 0x5b6800000000000 0x400000000000020 := by
  exact walk_sound 52 _ _ _ _ 0x81b3238a1c125460a224860f287080f162838e161c79a0e3048c2848d0c385098d286878e1c303921e28710322c488 0 (by decide +kernel) 58
private theorem h41 : ¬Fits 58 0x3dfffffffffff90 0x630000000000000 0x5a0000000000000 0x410000000000020 := by
  exact walk_sound 52 _ _ _ _ 0x1a708101a487161638a920e48c931c24d8e18447891070919362038a1c68b1b1e4048d163050e145ce0a1248919142c419363c989263040c2e3c99d122890e1e38615203cc081468a92362c384 0 (by decide +kernel) 58
private theorem h42 : ¬Fits 58 0x3dfffffffffffd0 0x630000000000000 0x5a0000000000000 0x400000000000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h39
  · intro e0 bit; exact h40
  · intro e0 e1 bit; exact h41
private theorem h43 : ¬Fits 58 0x3ffffffffffffd0 0x630000000000000 0x5a0000000000000 0x400000000000000 := by
  apply split (p:=53) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h42
private theorem h44 : ¬Fits 58 0x3ffffffffffff50 0x60c000000000000 0x5ad000000000000 0x400000000000000 := by
  exact walk_sound 53 _ _ _ _ 0x60717362c6132e3c889223449912649863a5c90a163480422345101a6851234282061468911203c7182e28488 0 (by decide +kernel) 58
private theorem h45 : ¬Fits 58 0x3ffffffffffff50 0x600000000000000 0x5af5a0000000000 0x400000000000000 := by
  exact walk_sound 53 _ _ _ _ 0x99b2250a962e28c131640b15084480f0c74e0d0c2c597206030b2e682181a70e892c482111a1860b1e70d92085058d207051134288863248589086880c2a44e86207078e 0 (by decide +kernel) 58
private theorem h46 : ¬Fits 58 0x3ffffffffffff50 0x600000000000000 0x5ad000000000000 0x408000000000000 := by
  exact walk_sound 53 _ _ _ _ 0x91a1e40491265c68c1c5c60f303059a242c98e1e605880828c90203c7151e2089a2e4c91026685941a2cb0d0828486 0 (by decide +kernel) 58
private theorem h47 : ¬Fits 58 0x3ffffffffffffd0 0x600000000000000 0x5ad000000000000 0x400000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h44
  · intro e0 bit; exact h45
  · intro e0 e1 bit; exact h46
private theorem h48 : ¬Fits 58 0x3ffffffffffffd0 0x600000000000000 0x5a0000000000000 0x420000000000000 := by
  exact walk_sound 54 _ _ _ _ 0x30895326c791186058c20305871034c8f1434a8c16407192868a0e143441a344038c2030b8710286101a6c50b1c306082c34386125c6961e4c688206870f302c512344480f1620798162c68e1464d9132203891c4c40f2c38491244cb102834a17206060b146090c1c6440d2864a8f203c7901624b121c6c78e1c48508183c40c224cd0a121c304 0 (by decide +kernel) 58
private theorem h49 : ¬Fits 58 0x3fffffffffffff0 0x600000000000000 0x5a0000000000000 0x400000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h43
  · intro e0 bit; exact h47
  · intro e0 e1 bit; exact h48
private theorem h50 : ¬Fits 58 0x3ffffffffffffc0 0x673000000000000 0x500000000000000 0x480000000000000 := by
  exact walk_sound 53 _ _ _ _ 0x40c92123448e1620812144cc17121cc96223c48a223c596322840d1c60e0f143478c12548141c344961648c0d101c7901044619141c9101640391302c40c1c646922440486 0 (by decide +kernel) 58
private theorem h51 : ¬Fits 58 0x3ffffffffffffc0 0x660000000000000 0x528000000000000 0x480000000000000 := by
  exact walk_sound 53 _ _ _ _ 0x40e92144440b183850e382c419203069a102c4951a307901820d1034248161a283081c3479032205911c28d981e3440b385050d246c30b1274a8a243089b1444d0b0c2470b2c4448e1e28611205c48618288923234407 0 (by decide +kernel) 58
private theorem h52 : ¬Fits 58 0x3ffffffffffffc0 0x660000000000000 0x500000000000000 0x4a4000000000000 := by
  exact walk_sound 53 _ _ _ _ 0x5088c285839b22248993a3031a1c2880d1c2458e304048e223030b14449091c4cd911e4460a0e2469b202890b2c3848724405901c1c59b0e24915325c81b3a28308 0 (by decide +kernel) 58
private theorem h53 : ¬Fits 58 0x3ffffffffffffe0 0x660000000000000 0x500000000000000 0x480000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h50
  · intro e0 bit; exact h51
  · intro e0 e1 bit; exact h52
private theorem h54 : ¬Fits 58 0x3ffffffffffffa0 0x618000000000000 0x550000000000000 0x480000000000000 := by
  exact walk_sound 53 _ _ _ _ 0x1c345460e363c5893438490363859d1e28818162441a1e30a0f1a24d8a243861434705080a4cc911848c0b1440d8a324870f1e30a8a2e2c488203888c1470699122cb9c262c80c262c485164858916385143034407 0 (by decide +kernel) 58
private theorem h55 : ¬Fits 58 0x3ffffffffffffa0 0x600000000000000 0x555400000000000 0x480000000000000 := by
  exact walk_sound 53 _ _ _ _ 0x13203090b1e3461a226c5092270d8e382cb1836609092e4c40a186478c32446891a4468c1030d8e14386991824287 0 (by decide +kernel) 58
private theorem h56 : ¬Fits 58 0x3ffffffffffffa0 0x600000000000000 0x550000000000000 0x492000000000000 := by
  exact walk_sound 53 _ _ _ _ 0x24d1a246050c2024695143470924345073058e0f243049d1c2c81814243882c34492223450d222cc8e2e24405 0 (by decide +kernel) 58
private theorem h57 : ¬Fits 58 0x3ffffffffffffe0 0x600000000000000 0x550000000000000 0x480000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h54
  · intro e0 bit; exact h55
  · intro e0 e1 bit; exact h56
private theorem h58 : ¬Fits 58 0x3ffffffffffffe0 0x600000000000000 0x500000000000000 0x4c8000000000000 := by
  exact walk_sound 54 _ _ _ _ 0x123871b203cd122a4c8902c48a0c30305972650d922874e1a16248893230889162c990282c488143ca8e1450e9c1640509343850f30284882c407972c3c711126cc8b1838d0e287468f1624d101238e0b1414406224cd1b1a2c30f1c3481a185888d3a6ce090c20d931a40b0d166480a20386892448c0d1034689184850f1a2441a1e58890306ce9c1618287 0 (by decide +kernel) 58
private theorem h59 : ¬Fits 58 0x3fffffffffffff0 0x600000000000000 0x500000000000000 0x480000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h53
  · intro e0 bit; exact h57
  · intro e0 e1 bit; exact h58
private theorem h60 : ¬Fits 58 0x3fffffffffffff8 0x600000000000000 0x500000000000000 0x400000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h38
  · intro e0 bit; exact h49
  · intro e0 e1 bit; exact h59
private theorem h61 : ¬Fits 58 0x3fffffffffffffc 0x600000000000000 0x400000000000000 0x400000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h23
  · intro e0 bit; exact h60
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h62 : ¬Fits 58 0x3fffffffffffffe 0x400000000000000 0x400000000000000 0x400000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h61
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬TargetSums.Avoidable 58 3 := initial h62
end KG58At58

namespace KB58
theorem forced_58 : ¬TargetSums.Avoidable 58 3 := KG58At58.result
end KB58


theorem TargetSums.composite_58 : TargetSums.composite_58.Statement := KB58.forced_58
