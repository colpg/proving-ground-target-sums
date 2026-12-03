import TargetSums.Statements

namespace KS56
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
end KS56

namespace KS56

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

end KS56

namespace KS56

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
end KS56

namespace KG56At56
open KS56
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 56 0xffffffffffefb0 0x1ffffff00000000 0x100000000000000 0x100000000000000 := by
  exact walk_sound 51 _ _ _ _ 0xe506921e3870b102039a086c2900e44a04221068f2644793166c7052c20993104c3920a6c790103c908343c8081e4841a366448b2e54418 0 (by decide +kernel) 56
private theorem h1 : ¬Fits 56 0xffffffffffefb0 0x1fff00000000000 0x100100000000000 0x100000000000000 := by
  exact walk_sound 51 _ _ _ _ 0x2648c1a22107943040a8924348920e6490e1a3cc950864c0e1e68b0f1e6c38f205089c126c710246840a1c386872468d94323c3940a686902c284093058a901a48d9c1260b963844815322470f206c3872068d880820d8e1260896223879b1a684042e4cb13346450b 0 (by decide +kernel) 56
private theorem h2 : ¬Fits 56 0xffffffffffffb0 0x1fff00000000000 0x100000000000000 0x100000000000000 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h1
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h3 : ¬Fits 56 0xfbffffffffff90 0x1ffe00000000000 0x104000000000000 0x100000000000040 := by
  exact walk_sound 50 _ _ _ _ 0x103270b0c143c48e205861b142c80c1c2870c302c40e22304102e30590363448e2458e0a2038908246491b181c7171a5081a1c1c70c324058d184840c2044b96381cd0f1c40c0b1460c0f284478b1a44b8b0e2c38f2650e13246c70a205cb8a0e2ca0d104058e141ca08366850b24546942e6c7961450c0a34387962e308081c688182a48484 0 (by decide +kernel) 56
private theorem h4 : ¬Fits 56 0xfbffffffffff90 0x1fc000000000000 0x10c200000000000 0x100000000000040 := by
  exact walk_sound 50 _ _ _ _ 0x34a8c1230490142060a1e20798142438a1868694223c2112434c1710348901a3449532207161a1c491343438c3244c0f24483913424793246c40f1250613342820b 0 (by decide +kernel) 56
private theorem h5 : ¬Fits 56 0xfbffffffffff90 0x1fc000000000000 0x104000000000000 0x108000000000042 := by
  exact walk_sound 50 _ _ _ _ 0x14343c80d1a34907185498b165c508264450b2a6cd080e387081638410303038f185480a126090e103cb8e1260b8d1a2cd9738407102e20817181ca151e4499516289932670b0c1c4040e18384072260a9a303c48b1c3c410267060c282c4071a58d9a201cc112c54d0b124840d2a3c7893038504 0 (by decide +kernel) 56
private theorem h6 : ¬Fits 56 0xfbffffffffffb0 0x1fc000000000000 0x104000000000000 0x100000000000040 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h3
  · intro e0 bit; exact h4
  · intro e0 e1 bit; exact h5
private theorem h7 : ¬Fits 56 0xffffffffffffb0 0x1fc000000000000 0x104000000000000 0x100000000000000 := by
  apply split (p:=50) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h6
private theorem h8 : ¬Fits 56 0xfffffffffffff0 0x1fc000000000000 0x100000000000000 0x100000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h2
  · intro e0 bit; exact h7
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h9 : ¬Fits 56 0xdfffffffffff60 0x1fffc0000000000 0x120000000000000 0x100000000000008 := by
  exact walk_sound 50 _ _ _ _ 0xa0d2c34515304028a1a4c890145860e2c4cc1a12202993218b08365088f32705151e6ca8d1a309963270714243ca13103c8063624e083240b0b 0 (by decide +kernel) 56
private theorem h10 : ¬Fits 56 0xdfffffffffff60 0x1fe000000000000 0x122400000000000 0x100000000000008 := by
  exact walk_sound 50 _ _ _ _ 0xc2458e122624e0f1a40d09145c68e2e2c5081a54e0a2c34d8e223c69a22405161a28515182440c2c48e191a2c89a103cc0c141460d1634b0a103cb8c2858d880a40b8b145868c2434c1234404922e5068e206c48f3030506 0 (by decide +kernel) 56
private theorem h11 : ¬Fits 56 0xdfffffffffff60 0x1fe000000000000 0x120000000000000 0x102000000000008 := by
  exact walk_sound 50 _ _ _ _ 0xa94102c7101a6080b1c605882840b1034345142e6c893142088c2e2859b302c81638304961e2889c143c70b1254c0d3248710124880f1668709105cd0e24306901c606090a34b921838d0c124c80b2a4068e2238d0d10307883244d0e263cb1a362c286 0 (by decide +kernel) 56
private theorem h12 : ¬Fits 56 0xdfffffffffffe0 0x1fe000000000000 0x120000000000000 0x100000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h9
  · intro e0 bit; exact h10
  · intro e0 e1 bit; exact h11
private theorem h13 : ¬Fits 56 0xdfffffffffffe0 0x1e0000000000000 0x132000000000000 0x100000000000008 := by
  exact walk_sound 51 _ _ _ _ 0x191c5cd1b184449a202469c1220596262871514606062e6cd0e103c69b166858f3020609183c40f2c34d1b303470b0c1429a2220892102489a12287982a50a141e4c60a1c20c9612603151e64e0d1a40692327070b2c50d8f1e2479b18205921230d8b1018c8f1644d0b223048f241899132345122454d92104081410304971a2881b162058c144069220607891e3c510283448e1020d891e40a171818287 0 (by decide +kernel) 56
private theorem h14 : ¬Fits 56 0xdfffffffffffc0 0x1ef000000000000 0x120000000000000 0x110000000000008 := by
  exact walk_sound 50 _ _ _ _ 0xd36704992a2c5113228310162461b1c28891162450c242481b162c71214586090c387950c40b0c121cd941238d8b142478c1c5c48a0c38606226048f3064e0e1e185191a2c797162890e222899b16183901e48b07166498c1e6c48612587943654508 0 (by decide +kernel) 56
private theorem h15 : ¬Fits 56 0xdfffffffffffc0 0x1e0000000000000 0x129000000000000 0x110000000000008 := by
  exact walk_sound 50 _ _ _ _ 0x13226458e1a283091c3430c2e6c30b0e4078b1868c893838d1b304051820246962428919142cc8d1660a1c141c6981c3438d1c6c38b1238c0f143850c1860894382c308 0 (by decide +kernel) 56
private theorem h16 : ¬Fits 56 0xdfffffffffffc0 0x1e0000000000000 0x120000000000000 0x118800000000008 := by
  exact walk_sound 50 _ _ _ _ 0x343450b142848c186888a1c287071248c0b1e2880f181c40f2e48709223c5081e3858f34244071c68994363060a221c9981e2c88b223440e1a20b953828817321c486 0 (by decide +kernel) 56
private theorem h17 : ¬Fits 56 0xdfffffffffffe0 0x1e0000000000000 0x120000000000000 0x110000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h14
  · intro e0 bit; exact h15
  · intro e0 e1 bit; exact h16
private theorem h18 : ¬Fits 56 0xdffffffffffff0 0x1e0000000000000 0x120000000000000 0x100000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h12
  · intro e0 bit; exact h13
  · intro e0 e1 bit; exact h17
private theorem h19 : ¬Fits 56 0xfffffffffffff0 0x1e0000000000000 0x120000000000000 0x100000000000000 := by
  apply split (p:=53) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h18
private theorem h20 : ¬Fits 56 0xfffffffffffff8 0x1e0000000000000 0x100000000000000 0x100000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h8
  · intro e0 bit; exact h19
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h21 : ¬Fits 56 0xffffffffffffc0 0x1bfd80000000000 0x140000000000000 0x100000000000000 := by
  exact walk_sound 51 _ _ _ _ 0xe16603923040309263ce191a1c7181620809385871a2024a971634b931050696124c9082e249990e3049b1018b062a40d15242c40610388961a54a0a 0 (by decide +kernel) 56
private theorem h22 : ¬Fits 56 0xffffffffffffc0 0x1bb000000000000 0x14a000000000000 0x100000000000000 := by
  exact walk_sound 51 _ _ _ _ 0x5c88a24705092c38593323848620645981a4cb9c0c486953664991126c60b2260609106c80c1e546091c48b0d0c4ca0c2c4c78a223889916189113234407 0 (by decide +kernel) 56
private theorem h23 : ¬Fits 56 0xffffffffffffc0 0x1bb000000000000 0x140000000000000 0x108000000000000 := by
  exact walk_sound 51 _ _ _ _ 0x141e50e19346480a1a60607226860b2e4c49026345861c6c60e1464b8c0c3890a2458d0b22586091a3870c1c6c71a18288891e307132c283942030a0e124478c301869228345182058588 0 (by decide +kernel) 56
private theorem h24 : ¬Fits 56 0xffffffffffffe0 0x1bb000000000000 0x140000000000000 0x100000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h21
  · intro e0 bit; exact h22
  · intro e0 e1 bit; exact h23
private theorem h25 : ¬Fits 56 0xefffffffffffa0 0x1b6c00000000000 0x154000000000000 0x100000000000010 := by
  exact walk_sound 50 _ _ _ _ 0x2e70d8f1a2c5111c2c48f3224510182c69718284171e40c09166858c1a4860e2248c10101481818308051044a9a304051326646891e4060e122899332242971a68c9128244980a60b902c70587 0 (by decide +kernel) 56
private theorem h26 : ¬Fits 56 0xefffffffffffa0 0x1b0000000000000 0x155500000000000 0x100000000000010 := by
  exact walk_sound 50 _ _ _ _ 0x5058c1a2c709226c6071e3860c34448070a247991e3059112508920a4ca1028589192a5079a2c54608 0 (by decide +kernel) 56
private theorem h27 : ¬Fits 56 0xefffffffffffa0 0x1b0000000000000 0x154000000000000 0x104000000000010 := by
  exact walk_sound 50 _ _ _ _ 0x40d881a4868a303c5922028409342c6121438d8a103cc941e2c718322c487386cd131e2071a1860898102c4912420e1b342068e1430918222861b1e30b1c122c385 0 (by decide +kernel) 56
private theorem h28 : ¬Fits 56 0xefffffffffffe0 0x1b0000000000000 0x154000000000000 0x100000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h25
  · intro e0 bit; exact h26
  · intro e0 e1 bit; exact h27
private theorem h29 : ¬Fits 56 0xffffffffffffe0 0x1b0000000000000 0x154000000000000 0x100000000000000 := by
  apply split (p:=52) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h28
private theorem h30 : ¬Fits 56 0xefffffffffffc0 0x1bd800000000000 0x140000000000014 0x110000000000000 := by
  exact walk_sound 50 _ _ _ _ 0x7902c4878f101c811287088c0e3051a303460b282838d1628a8b0e2060c2030c0a1024d142c2c4942458c162028d0a1c30a8b0e3c88f0e4861a1220b101838c0c101c9141c50c8818389101c50506 0 (by decide +kernel) 56
private theorem h31 : ¬Fits 56 0xefffffffffffc0 0x1b0000000000000 0x14a000000000014 0x110000000000000 := by
  exact walk_sound 50 _ _ _ _ 0x48d8e1a24c0d1c30e091028a0f164470a224cc8a1018a0b1a3490a0c2861816247151a28c1c3464d111a24b9718448171824415307071012285901264b1b1420818262c91b162088d1834b8b1034590143ca162424307 0 (by decide +kernel) 56
private theorem h32 : ¬Fits 56 0xefffffffffffc0 0x1b0000000000000 0x140000000000014 0x118800000000000 := by
  exact walk_sound 50 _ _ _ _ 0xb34448073270c981e6098c1644d8c1c5c90a1c386961e1c40f1e4438e2064406344c4132a30511142c8153628713246479a3820389 0 (by decide +kernel) 56
private theorem h33 : ¬Fits 56 0xefffffffffffe0 0x1b0000000000000 0x140000000000014 0x110000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h30
  · intro e0 bit; exact h31
  · intro e0 e1 bit; exact h32
private theorem h34 : ¬Fits 56 0xffffffffffffe0 0x1b0000000000000 0x140000000000000 0x110000000000000 := by
  apply split (p:=52) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h33
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h35 : ¬Fits 56 0xfffffffffffff0 0x1b0000000000000 0x140000000000000 0x100000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h24
  · intro e0 bit; exact h29
  · intro e0 e1 bit; exact h34
private theorem h36 : ¬Fits 56 0xf7ffffffffff90 0x18e300000000000 0x168000000000000 0x100000000000020 := by
  exact walk_sound 50 _ _ _ _ 0x6490a262c5093844818162441020345941e5cd0b1848a9026344843620c171c24413142c8912c306091c3cd0910306921a3891022588183644b083268587 0 (by decide +kernel) 56
private theorem h37 : ¬Fits 56 0xf7ffffffffff90 0x18c000000000000 0x16da00000000000 0x100000000000020 := by
  exact walk_sound 50 _ _ _ _ 0x2638a121660789182889118446942a58e1b1a3058a0e4850b0e60c8c1c48c98306098d1864b0f1c406071e2870f2e2c488 0 (by decide +kernel) 56
private theorem h38 : ¬Fits 56 0xf7ffffffffff90 0x18c000000000000 0x168000000000000 0x104000000000020 := by
  exact walk_sound 50 _ _ _ _ 0x9162e4069a2838c8b1c483972e4c7092c3c81c122079a101c51a323c709283c50e146c5091c40d8a16208163270b0f1240897346c48a22386111a345182258a97382c384 0 (by decide +kernel) 56
private theorem h39 : ¬Fits 56 0xf7ffffffffffd0 0x18c000000000000 0x168000000000000 0x100000000000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h36
  · intro e0 bit; exact h37
  · intro e0 e1 bit; exact h38
private theorem h40 : ¬Fits 56 0xffffffffffffd0 0x18c000000000000 0x168000000000000 0x100000000000000 := by
  apply split (p:=51) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h39
private theorem h41 : ¬Fits 56 0xffffffffffffd0 0x180000000000000 0x16b400000000000 0x100000000000000 := by
  exact walk_sound 52 _ _ _ _ 0xf304048d1c4cc0c1a586102e305981e2c70d2e2c4041460818323c4181e6469324346172e386912e3420a1218217142ca12222c61924448082c1849536686880c4480c105ce04163081b1e689161e18a8a2a5c21a366448822609131010c8b164cd931a6878e1e60c92183c7113624589363491116306953844c951648510342868c3028a1a141030f30648111a6ca961424407 0 (by decide +kernel) 56
private theorem h42 : ¬Fits 56 0xffffffffffffd0 0x180000000000000 0x168000000000000 0x108000000000000 := by
  exact walk_sound 52 _ _ _ _ 0xc2254c921c30b07183050b0e206961a28791182ca97302c50d10607100e3890d0e2050a1a38593206441b1a1c3091e5879a367070f1a20a981c3cb8b1458d0d1e485881a5c58d1e28b8d3650407123c6881a54709244ca8f2858b153458b0c1628a0e36345963668c102840589384c7122a389101034788203cc0a121c304 0 (by decide +kernel) 56
private theorem h43 : ¬Fits 56 0xfffffffffffff0 0x180000000000000 0x168000000000000 0x100000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h40
  · intro e0 bit; exact h41
  · intro e0 e1 bit; exact h42
private theorem h44 : ¬Fits 56 0xffffffffffffc0 0x19cc00000000000 0x140000000000000 0x120000000000000 := by
  exact walk_sound 51 _ _ _ _ 0x1c5c7091a2470b103880a2058b890e50b9c223c48a1a3459528705081c64b90323049b34349152e2038f2020618141c88f1c1c69916208922840486 0 (by decide +kernel) 56
private theorem h45 : ¬Fits 56 0xffffffffffffc0 0x198000000000000 0x14a000000000000 0x120000000000000 := by
  exact walk_sound 51 _ _ _ _ 0x91a326458a1a54588223460d2e20589202c60b1a3040e1e20718123cc0d141860f1a40b881650b8a363c608165468a1c6830b122cc0f1838d0a1e585861238596282469614307091c188913034407 0 (by decide +kernel) 56
private theorem h46 : ¬Fits 56 0xffffffffffffc0 0x198000000000000 0x140000000000000 0x129000000000000 := by
  exact walk_sound 51 _ _ _ _ 0x1a3c896126cc8c1244c8c0c6870a284048b2c4048d186458a183848c366c58e18283991e2878a1870487246859022643891e546142058d1c3628308 0 (by decide +kernel) 56
private theorem h47 : ¬Fits 56 0xffffffffffffe0 0x198000000000000 0x140000000000000 0x120000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h44
  · intro e0 bit; exact h45
  · intro e0 e1 bit; exact h46
private theorem h48 : ¬Fits 56 0xffffffffffffe0 0x180000000000000 0x154000000000000 0x120000000000000 := by
  exact walk_sound 52 _ _ _ _ 0x79b242c6091a2870c1238d8a0e30c1a1e4460920405902a28487105c809206068a14685902c6869b38244052a386121630811362848b363868a2c60d89365c9881430892304078c103068a265c6090a1cb982634719202c49818247911c2cc8d1438d8b1220c0e184cb8d125c6102630c1a142028d2e3c612342c50c1a28d951c2c88c1e5458910307151828d0f2e2459a182c819382428b1824d8c1444c1b1a20386 0 (by decide +kernel) 56
private theorem h49 : ¬Fits 56 0xffffffffffffe0 0x180000000000000 0x140000000000000 0x132000000000000 := by
  exact walk_sound 52 _ _ _ _ 0x14b102c344851e4c68920449142c5c58f2820b132614d1816247982a5c60b2640d8b122050c2a48d12222478f1440d8a1220c111e6c7112a2850c1c6c70f1624b0f1230a8b14144061c44c99222c3191e3480d32243082c4868f3434594323ca8d124089b1a20690124081b1220c92125c9952070d1b1618287 0 (by decide +kernel) 56
private theorem h50 : ¬Fits 56 0xfffffffffffff0 0x180000000000000 0x140000000000000 0x120000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h47
  · intro e0 bit; exact h48
  · intro e0 e1 bit; exact h49
private theorem h51 : ¬Fits 56 0xfffffffffffff8 0x180000000000000 0x140000000000000 0x100000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h35
  · intro e0 bit; exact h43
  · intro e0 e1 bit; exact h50
private theorem h52 : ¬Fits 56 0xfffffffffffffc 0x180000000000000 0x100000000000000 0x100000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h20
  · intro e0 bit; exact h51
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h53 : ¬Fits 56 0xfffffffffffffe 0x100000000000000 0x100000000000000 0x100000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h52
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬TargetSums.Avoidable 56 3 := initial h53
end KG56At56

namespace KB56
theorem forced_56 : ¬TargetSums.Avoidable 56 3 := KG56At56.result
end KB56


theorem TargetSums.composite_56 : TargetSums.composite_56.Statement := KB56.forced_56
