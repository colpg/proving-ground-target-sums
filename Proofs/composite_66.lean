import TargetSums.Statements

namespace KS66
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
end KS66

namespace KS66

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

end KS66

namespace KS66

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
end KS66

namespace KG66At66
open KS66
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 66 0x3ffffffffffffefb0 0x7fffffc0000000000 0x40000000000000000 0x40000000000000000 := by
  exact walk_sound 61 _ _ _ _ 0x70690366841e1e70710404441a1a80a8b1e4c512243c79f142041e4025085082ce0b1e6ca143e548853858715163c5920e74e112c3850a34250840a28816083479c263c21b4050b9d2068918 0 (by decide +kernel) 66
private theorem h1 : ¬Fits 66 0x3ffffffffffffefb0 0x7ffc0000000000000 0x40040000000000000 0x40000000000000000 := by
  exact walk_sound 61 _ _ _ _ 0x6498f347890f3e3868f3278c182a24f2134804142e404103085016323c9951c3c292304c2072844b941238792225c8081420691205429322408991c8079a1c55014127c28f2834c081458398407cb8f424469020609891a3c91340443941e8081a2c3c41d1a48e0e2c1500e284091f20744992a8450b 0 (by decide +kernel) 66
private theorem h2 : ¬Fits 66 0x3ffffffffffffffb0 0x7ffc0000000000000 0x40000000000000000 0x40000000000000000 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h1
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h3 : ¬Fits 66 0x3efffffffffffff80 0x7fff8000000000000 0x41000000000000000 0x40000000000000040 := by
  exact walk_sound 59 _ _ _ _ 0x192684d921e3c70b227c58d2644a13222c39434806992258b8e1c4c8072e648931444d132c7c688264498c3654a982848da13e30e951e5888b0e4ca971c4480d3e30391222c9970e50d87207c60e3c74b08383ce182a3d09a1464909 0 (by decide +kernel) 66
private theorem h4 : ¬Fits 66 0x3efffffffffffff80 0x7ff80000000000000 0x45100000000000000 0x40000000000000040 := by
  exact walk_sound 59 _ _ _ _ 0x3c9923a206092c4080e0e34a1b305071016549913438416206c8872244796386858a 0 (by decide +kernel) 66
private theorem h5 : ¬Fits 66 0x3efffffffffffff80 0x7ff80000000000000 0x41000000000000000 0x44000000000000044 := by
  exact walk_sound 59 _ _ _ _ 0x69f34386881c5460a26586092a4441040308973028598242cb941628813144cf0a1620a14144cd0a103d01d3c84696182cd143e5ce9134846892438414344050e2428d1a1c20b122a2c793405c607 0 (by decide +kernel) 66
private theorem h6 : ¬Fits 66 0x3efffffffffffff90 0x7ff80000000000000 0x41000000000000000 0x40000000000000040 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h3
  · intro e0 bit; exact h4
  · intro e0 e1 bit; exact h5
private theorem h7 : ¬Fits 66 0x3efffffffffffff90 0x7f000000000000000 0x43080000000000000 0x40000000000000040 := by
  exact walk_sound 60 _ _ _ _ 0x3a3470a3858609227048e1a30508186c514143c4152420e8a121cc991864f0e1a644111e44b962a54d9f4244e153634b96205c89028384093854899182091e1a1c995303090c383ca111a58d8c0e38a0d2c384913a4c908203080f0e54a1f322820b 0 (by decide +kernel) 66
private theorem h8 : ¬Fits 66 0x3cfffffffffffff80 0x7ff00000000000000 0x41000000000000020 0x42000000000000042 := by
  exact walk_sound 58 _ _ _ _ 0x2470d96104858d101c90e3a407121e344161e3878b182038d221c99a2c807893c4871e423c4112220a993e30890162038d2438a9a203cd961858b101624612362108d2e50b941224c9a388070a 0 (by decide +kernel) 66
private theorem h9 : ¬Fits 66 0x3cfffffffffffff80 0x7f000000000000000 0x45100000000000022 0x42000000000000042 := by
  exact walk_sound 58 _ _ _ _ 0x2038505873a3068f221c413267440e122c80c2634b903a20e20284059a282471a1a409881e4d0a0181c71e223cb162c4458a 0 (by decide +kernel) 66
private theorem h10 : ¬Fits 66 0x3cfffffffffffff80 0x7f000000000000000 0x41000000000000020 0x46200000000000046 := by
  exact walk_sound 58 _ _ _ _ 0x50e992c3cf13142c79122345102820b0d30484071880f92165c8902c2c508242ce0f145901e101cf101a5878d107880b1e4860820806072844e8d3440509 0 (by decide +kernel) 66
private theorem h11 : ¬Fits 66 0x3cfffffffffffff90 0x7f000000000000000 0x41000000000000020 0x42000000000000042 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h8
  · intro e0 bit; exact h9
  · intro e0 e1 bit; exact h10
private theorem h12 : ¬Fits 66 0x3efffffffffffff90 0x7f000000000000000 0x41000000000000000 0x42000000000000042 := by
  apply split (p:=61) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h11
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h13 : ¬Fits 66 0x3efffffffffffffb0 0x7f000000000000000 0x41000000000000000 0x40000000000000040 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h6
  · intro e0 bit; exact h7
  · intro e0 e1 bit; exact h12
private theorem h14 : ¬Fits 66 0x3ffffffffffffffb0 0x7f000000000000000 0x41000000000000000 0x40000000000000000 := by
  apply split (p:=60) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h13
private theorem h15 : ¬Fits 66 0x3fffffffffffffff0 0x7f000000000000000 0x40000000000000000 0x40000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h2
  · intro e0 bit; exact h14
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h16 : ¬Fits 66 0x37fffffffffffff60 0x7fff0000000000000 0x48000000000000000 0x40000000000000008 := by
  exact walk_sound 60 _ _ _ _ 0x6080d1a545151a4c9943e4028e2850b910c3ca9640309111e30914122091a2a3cc1b3250e0a2c4c80c3a347142480f9c1e40c9b1414f85324c892407c790304cc192a74b0b 0 (by decide +kernel) 66
private theorem h17 : ¬Fits 66 0x37fffffffffffff60 0x7f800000000000000 0x48900000000000000 0x40000000000000008 := by
  exact walk_sound 60 _ _ _ _ 0x347091d1844513223089c182448e1e346143a24510288048b267c58a1070a0a26806961e389141c34fa0367d094225048a282c7911450f0c1220b0c1c7c89d1c2c71230484142034e1a40305053a2878e3c405941e6c58a10405101880a1d1014813107c5111a28296368071d3c3490c1670d931a50c8d20245912e3ca213480a0d24485903638aa00a249961e547963e30506 0 (by decide +kernel) 66
private theorem h18 : ¬Fits 66 0x37fffffffffffff60 0x7f800000000000000 0x48000000000000000 0x40800000000000008 := by
  exact walk_sound 60 _ _ _ _ 0x245d01e383c5911c4088e1a7498c2c4c80b287c7103c305882284f142044e171a28a143a6c90d2428412225040e2030f0a166040f302889338406093e6d012143c88d227068a146078b125080d3048e1c2c4049c203c99f1c244122e78a15242060e2634892107cd9a2c6108c1214d9b3c7d0943a3460d3840fa0182471d202c81f12347092230910126900d107080c24747883e4451c3e38a1026549102c2c286 0 (by decide +kernel) 66
private theorem h19 : ¬Fits 66 0x37fffffffffffffe0 0x7f800000000000000 0x48000000000000000 0x40000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h16
  · intro e0 bit; exact h17
  · intro e0 e1 bit; exact h18
private theorem h20 : ¬Fits 66 0x37fffffffffffff60 0x78f00000000000000 0x4c800000000000000 0x40000000000000008 := by
  exact walk_sound 60 _ _ _ _ 0x60f9c38406973e384921e3041c1e2ca09224900b1018d90104078d164098c345871f2648f081824911184900b0c7ca0c3a2c4123858d211a28a18366c8121050994103c99b103049d1c30a0a225d00b107498c2e7050d2654410203500f124c60f2628b8a227468920484113474409267c8152870b1a4230305 0 (by decide +kernel) 66
private theorem h21 : ¬Fits 66 0x37fffffffffffff60 0x78000000000000000 0x4c990000000000000 0x40000000000000008 := by
  exact walk_sound 60 _ _ _ _ 0x71c262099210247921048e88122880f1068905127cd082e58a95305c81822646122214615366070b 0 (by decide +kernel) 66
private theorem h22 : ¬Fits 66 0x37fffffffffffff60 0x78000000000000000 0x4c800000000000000 0x40800000000000008 := by
  exact walk_sound 60 _ _ _ _ 0xe16384048f42606912e4049c1a38889224c909102d090124cf921450f8a2e7468c0c6491b205858828485102c305903e2c70f205cd8a103049b30349111e2099f2458f181a30c8d1c2c305 0 (by decide +kernel) 66
private theorem h23 : ¬Fits 66 0x37fffffffffffffe0 0x78000000000000000 0x4c800000000000000 0x40000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h20
  · intro e0 bit; exact h21
  · intro e0 e1 bit; exact h22
private theorem h24 : ¬Fits 66 0x37fffffffffffffc0 0x7bc00000000000000 0x48000000000000000 0x44000000000000008 := by
  exact walk_sound 60 _ _ _ _ 0x182060f9f26288901418914165c8091874e931c2899b242c49b2238a0c2a2cf8a1e64689323c7133e2c5184030486324071024283102a58f0c121cf1312446a0182c50e20486123e38f09141908d1c5860b0c30a103434309226c5913854692242469c1c1850c3450596327858a3c4849122345121e2891c342c3071a4078c1e48c181c1c598222ca93183cb0c2c586890c586914054508 0 (by decide +kernel) 66
private theorem h25 : ¬Fits 66 0x37fffffffffffffc0 0x78000000000000000 0x4a400000000000000 0x44000000000000008 := by
  exact walk_sound 60 _ _ _ _ 0x407c591222491d3230519223099312283171e38a141418b0d1e38f8a0c2c38b1438c8a163058f3258916343c810144ca18181c48d407890a2a30e8d142cb8e1850590288078a0e7488a40446072654710362838b36447920e3cd8c1448391224038c1a48a97222c308 0 (by decide +kernel) 66
private theorem h26 : ¬Fits 66 0x37fffffffffffffc0 0x78000000000000000 0x48000000000000000 0x46200000000000008 := by
  exact walk_sound 60 _ _ _ _ 0x80ea03e6068e2a2c696145048c344458d262c50f1c2879b181c49e242c99f1e290111648c8b181c40f307d092242849b2034a0e122840c282891b182ca8e163cc1f42244072c50e1f4250513226c5080e4100f162c98d207468840446903830412228060a2840b171a2091c1c1c486 0 (by decide +kernel) 66
private theorem h27 : ¬Fits 66 0x37fffffffffffffe0 0x78000000000000000 0x48000000000000000 0x44000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h24
  · intro e0 bit; exact h25
  · intro e0 e1 bit; exact h26
private theorem h28 : ¬Fits 66 0x37ffffffffffffff0 0x78000000000000000 0x48000000000000000 0x40000000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h19
  · intro e0 bit; exact h23
  · intro e0 e1 bit; exact h27
private theorem h29 : ¬Fits 66 0x3fffffffffffffff0 0x78000000000000000 0x48000000000000000 0x40000000000000000 := by
  apply split (p:=63) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h28
private theorem h30 : ¬Fits 66 0x3fffffffffffffff8 0x78000000000000000 0x40000000000000000 0x40000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h15
  · intro e0 bit; exact h29
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h31 : ¬Fits 66 0x3ffffffffffffffc0 0x6ff60000000000000 0x50000000000000000 0x40000000000000000 := by
  exact walk_sound 61 _ _ _ _ 0xa1e343490c2460c122018992364c48e0e4079d3074aa01a1cc102a60e8b1040919122079d3848c0e247c59526484902c68313262491b2868b07183c6062070c1c344858e366071e2c7881a1860a0a 0 (by decide +kernel) 66
private theorem h32 : ¬Fits 66 0x3ffffffffffffffc0 0x6ec00000000000000 0x52800000000000000 0x40000000000000000 := by
  exact walk_sound 61 _ _ _ _ 0xe0e1a44e10145d08f1e6c58a128090b1e787090c8099038285943e48706166c79b264051122384954040595266470c1220f8e1a446123e3049d3c4070e1e30c9a2c6d00d0c7488c2c6878a2644716362c30f2e50598265481c3e34407 0 (by decide +kernel) 66
private theorem h33 : ¬Fits 66 0x3ffffffffffffffc0 0x6ec00000000000000 0x50000000000000000 0x42000000000000000 := by
  exact walk_sound 61 _ _ _ _ 0xa163c78792144890c0e4098c166c68e1a4c4951e7468b0c7499b223051b183c9941e28598147c606223c512402c98c2c6c60912407093c386193434d9318708891c5888c142c7131250a0f1848d8f2c60e8c141cc121448390363849d4040a8a226461d2c7c30d2450c133258588 0 (by decide +kernel) 66
private theorem h34 : ¬Fits 66 0x3ffffffffffffffe0 0x6ec00000000000000 0x50000000000000000 0x40000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h31
  · intro e0 bit; exact h32
  · intro e0 e1 bit; exact h33
private theorem h35 : ¬Fits 66 0x3bfffffffffffffa0 0x6db00000000000000 0x55000000000000000 0x40000000000000010 := by
  exact walk_sound 60 _ _ _ _ 0x40b1d3644711182c51018405892848793342c48a24585943c305081a64b0f2260f89167880c246860e2c5460f1a708080a4470c224060e20302882a6cc941a2c5151e4cb963a3448c2040419343849b1c7480f3470e890a78b8d387469114708143448587 0 (by decide +kernel) 66
private theorem h36 : ¬Fits 66 0x3bfffffffffffffa0 0x6c000000000000000 0x55540000000000000 0x40000000000000010 := by
  exact walk_sound 60 _ _ _ _ 0x78a0c1e7c70922545143e286071638a091e7c70c2a50f9f1e2c8070a4c88b1a24e0f363461a126cf9e127869a36508120a78b8b28505091c6c50d32283951e2c91a1424608 0 (by decide +kernel) 66
private theorem h37 : ¬Fits 66 0x3bfffffffffffffa0 0x6c000000000000000 0x55000000000000000 0x41000000000000010 := by
  exact walk_sound 60 _ _ _ _ 0x1010302c50f242061e2c20a921028e901644e9214204992630912182898f123900b1420c153650808164478e2264d0b121cc93344880a103c80a2c5c68c302888f1448c0d102c4892c34d121c208991e80f11103481212389081430911126d0151c3050f2e348101058c98122c385 0 (by decide +kernel) 66
private theorem h38 : ¬Fits 66 0x3bfffffffffffffe0 0x6c000000000000000 0x55000000000000000 0x40000000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h35
  · intro e0 bit; exact h36
  · intro e0 e1 bit; exact h37
private theorem h39 : ¬Fits 66 0x3ffffffffffffffe0 0x6c000000000000000 0x55000000000000000 0x40000000000000000 := by
  apply split (p:=62) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h38
private theorem h40 : ¬Fits 66 0x3bfffffffffffffc0 0x6f600000000000000 0x50000000000000014 0x44000000000000000 := by
  exact walk_sound 60 _ _ _ _ 0x58e9a28310151e20814167090b24805880e6889c1e54a1d161cb92144c71a2234b141878507324868f243050c347c587104891030505953e284093a5059020785891c407892870b1418609202028e0b1a3090e24805872048613223439020309201c2441a203890c1c509201820a1c28388101c610081848e164050506 0 (by decide +kernel) 66
private theorem h41 : ¬Fits 66 0x3bfffffffffffffc0 0x6c000000000000000 0x52800000000000014 0x44000000000000000 := by
  exact walk_sound 60 _ _ _ _ 0x74a0f182c81d2e2ca8c402049b2038f961648889102869e202ca121228a111248e8b142032024349121418a0d3e305892444c0c1a4cf93286078c24344992e2c98c2654a1d285508c1220ca0367c913242452126484932a745083448511222859e24308992e2c40a20406162278588183888b226c60a38589a02424307 0 (by decide +kernel) 66
private theorem h42 : ¬Fits 66 0x3bfffffffffffffc0 0x6c000000000000000 0x50000000000000014 0x46200000000000000 := by
  exact walk_sound 60 _ _ _ _ 0x4101e1859b388108b3e30e0d206c60b244478b304060e38445913c3c50e2034b8b1c1c40c2a3491e4028393202cf203e6ca0e14203131e34793105500c1448819142c9921648d0b3c18512282c51a1e20389 0 (by decide +kernel) 66
private theorem h43 : ¬Fits 66 0x3bfffffffffffffe0 0x6c000000000000000 0x50000000000000014 0x44000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h40
  · intro e0 bit; exact h41
  · intro e0 e1 bit; exact h42
private theorem h44 : ¬Fits 66 0x3ffffffffffffffe0 0x6c000000000000000 0x50000000000000000 0x44000000000000000 := by
  apply split (p:=62) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h43
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h45 : ¬Fits 66 0x3fffffffffffffff0 0x6c000000000000000 0x50000000000000000 0x40000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h34
  · intro e0 bit; exact h39
  · intro e0 e1 bit; exact h44
private theorem h46 : ¬Fits 66 0x3dfffffffffffff90 0x638c0000000000000 0x5a000000000000000 0x40000000000000020 := by
  exact walk_sound 60 _ _ _ _ 0x2470a8a244050920507963e2c48814407882c7868b405c40f402c612242c910107d00d1210d9f1a2c41b2c2ca16142490824485913c2848c18408111c60a923478488386499b32347143624b133638587 0 (by decide +kernel) 66
private theorem h47 : ¬Fits 66 0x3dfffffffffffff90 0x63000000000000000 0x5b680000000000000 0x40000000000000020 := by
  exact walk_sound 60 _ _ _ _ 0x48e201a382142234d1d2630209284420f38384991828d122a7848c2678a944044811363058a0e749163a2c3901e74f07184859e1878b113c70704427498d2248a202e507121e5038f241c5162234a8d2c84897402c488 0 (by decide +kernel) 66
private theorem h48 : ¬Fits 66 0x3dfffffffffffff90 0x63000000000000000 0x5a000000000000000 0x41000000000000020 := by
  exact walk_sound 60 _ _ _ _ 0x34e9c404c80f1a308921238d101c5900c0e4c89742408081c2468d184459d1e24410242481d342038a2c7cc931644f8b124c98c143cb0e1444f8c14248981448f8a1620b0e3e4c88d1250f931048f8c122868e1440e88187488d2a54f881454a1f242c384 0 (by decide +kernel) 66
private theorem h49 : ¬Fits 66 0x3dfffffffffffffd0 0x63000000000000000 0x5a000000000000000 0x40000000000000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h46
  · intro e0 bit; exact h47
  · intro e0 e1 bit; exact h48
private theorem h50 : ¬Fits 66 0x3ffffffffffffffd0 0x63000000000000000 0x5a000000000000000 0x40000000000000000 := by
  apply split (p:=61) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h49
private theorem h51 : ¬Fits 66 0x3ffffffffffffff50 0x60c00000000000000 0x5ad00000000000000 0x40000000000000000 := by
  exact walk_sound 61 _ _ _ _ 0x49013184d012222481c3a24d9c20648a02a2cd1a16485212234a161c105981a28b111848e0d1450e8b3e282062a4909c347d019224100f2270a13368091c3e28488 0 (by decide +kernel) 66
private theorem h52 : ¬Fits 66 0x3ffffffffffffff50 0x60000000000000000 0x5af5a000000000000 0x40000000000000000 := by
  exact walk_sound 61 _ _ _ _ 0xc7491b28746192a3ca1b2c54a20224069f32182182870a9d203c61d0c48c172c74f201618a0b0c64a0a1284b1c24105881a304982420b9e326c78e 0 (by decide +kernel) 66
private theorem h53 : ¬Fits 66 0x3ffffffffffffff50 0x60000000000000000 0x5ad00000000000000 0x40800000000000000 := by
  exact walk_sound 61 _ _ _ _ 0x3448c1c2c3c4922444a171a3089f1858c88182cd911c4c59b1c50b09266068b1010514206c70f2a34e8f1044f1d302c612262c61c203898e1a4ce8d0828486 0 (by decide +kernel) 66
private theorem h54 : ¬Fits 66 0x3ffffffffffffffd0 0x60000000000000000 0x5ad00000000000000 0x40000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h51
  · intro e0 bit; exact h52
  · intro e0 e1 bit; exact h53
private theorem h55 : ¬Fits 66 0x3dfffffffffffffc0 0x60000000000000030 0x5fa00000000000000 0x42000000000000000 := by
  exact walk_sound 60 _ _ _ _ 0x227ca9c2838a071a5478c283440b203c716207c58a3a64a0d262c89b186480c227050b105ca9f166cc8e422869c1e5069138785880e24b0f18349882478709304cb9f1840a0f2420f931a4499d1a3058a165460f3a206934034e961e646101a6c60b127cf131c6888e2c405082850e0d103478b2070f211424386 0 (by decide +kernel) 66
private theorem h56 : ¬Fits 66 0x3dfffffffffffffc0 0x60000000000000030 0x5a000000000000000 0x46200000000000000 := by
  exact walk_sound 60 _ _ _ _ 0x3438a9a3a7c9111e7cb111870a8c3c50598362c3881a7098a1e3480c164cf103c3cb9f3e58718201c50d1078612107890b0e48a0e3e40ea00e205201c3080e142c893145c5211820a9e1a1c309 0 (by decide +kernel) 66
private theorem h57 : ¬Fits 66 0x3dfffffffffffffd0 0x60000000000000030 0x5a000000000000000 0x42000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h55
  · intro e0 e1 bit; exact h56
private theorem h58 : ¬Fits 66 0x3ffffffffffffffd0 0x60000000000000000 0x5a000000000000000 0x42000000000000000 := by
  apply split (p:=61) (by decide)
  · intro bit; exact h57
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h59 : ¬Fits 66 0x3fffffffffffffff0 0x60000000000000000 0x5a000000000000000 0x40000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h50
  · intro e0 bit; exact h54
  · intro e0 e1 bit; exact h58
private theorem h60 : ¬Fits 66 0x3ffffffffffffffc0 0x67300000000000000 0x50000000000000000 0x48000000000000000 := by
  exact walk_sound 61 _ _ _ _ 0x6898a2454589305478f3038588184059136345133430519202439e4048491162ca0f323448a2248590286860a107c90e404c908147098b267850c126c80a2c6458d24385901e30e0d101cd141a4c50e1040888267060a0e7080c2828707264451d387c5881c708923e3c68a4040486 0 (by decide +kernel) 66
private theorem h61 : ¬Fits 66 0x3ffffffffffffffc0 0x66000000000000000 0x52800000000000000 0x48000000000000000 := by
  exact walk_sound 61 _ _ _ _ 0xf9e14449083630711102ca0b1e4c510143c588364c615146c808162469d2a309141820813106d0092648f8d1418f9510406912218aa01820597284cd8d14350202034a08168078e28288911440b8c0c2c49b1e28b111a30f13206c60a266ce0b0c2470f165c59e40504911a6c78a184878b2068f890c309113078b1a4234407 0 (by decide +kernel) 66
private theorem h62 : ¬Fits 66 0x3ffffffffffffffc0 0x66000000000000000 0x50000000000000000 0x4a400000000000000 := by
  exact walk_sound 61 _ _ _ _ 0xc931850b1d243101d2224c122240509181860f2e2881b1c245a02c2c68626503094058692187430b146c80c20305892680f941e7090b262470c141cb0f1a38d90144c88a245c7090e48695202ce1324543942630f871248b162828308 0 (by decide +kernel) 66
private theorem h63 : ¬Fits 66 0x3ffffffffffffffe0 0x66000000000000000 0x50000000000000000 0x48000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h60
  · intro e0 bit; exact h61
  · intro e0 e1 bit; exact h62
private theorem h64 : ¬Fits 66 0x3ffffffffffffffa0 0x61800000000000000 0x55000000000000000 0x48000000000000000 := by
  exact walk_sound 61 _ _ _ _ 0x9993874a0e3844610162461f222491b1c2ce0d18485133a7c589107890c262870d126498c1444909323081f1c745080a7898b1e506132c34ea01628d971850e0d1478f951a3071b404ca0c2454e1f16244161c3090f0a28c101c4c50d1e7061c0a2459e242888f122c9941450e0b1214b131870e0e127c810147429e1c5c89d3e34407 0 (by decide +kernel) 66
private theorem h65 : ¬Fits 66 0x3ffffffffffffffa0 0x60000000000000000 0x55540000000000000 0x48000000000000000 := by
  exact walk_sound 61 _ _ _ _ 0x6c80c244c60b1e506153078a851e284921640c9a163869a2a58c12384c494202050c1c4061e285469c1e3499d143041626346931c287141648b8a1824287 0 (by decide +kernel) 66
private theorem h66 : ¬Fits 66 0x3ffffffffffffffa0 0x60000000000000000 0x55000000000000000 0x49200000000000000 := by
  exact walk_sound 61 _ _ _ _ 0x79e3a50d1f1e4061d1c30a8e0e246971c349101c24797183cb0d141c9a03c2c78f1824e0f14405923a7c5090e20b9e244c609203900d144c70a2848597347460b2224405 0 (by decide +kernel) 66
private theorem h67 : ¬Fits 66 0x3ffffffffffffffe0 0x60000000000000000 0x55000000000000000 0x48000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h64
  · intro e0 bit; exact h65
  · intro e0 e1 bit; exact h66
private theorem h68 : ¬Fits 66 0x3ffffffffffffff60 0x60c00000000000000 0x50000000000000000 0x4c800000000000000 := by
  exact walk_sound 61 _ _ _ _ 0x227470e12547981838892122c3161c4079a1634991164cc9712184123a4c695207868b38546141440e9f1a24790163c98c367100d105cc90186468924405172270f09105091a2c2c305 0 (by decide +kernel) 66
private theorem h69 : ¬Fits 66 0x3ffffffffffffff60 0x60000000000000000 0x50a00000000000000 0x4c800000000000000 := by
  exact walk_sound 61 _ _ _ _ 0x1c54f0f22545092a44a13143c89f2e610a03c284883c58795383c71d2a40e163a7078b367450c1c7cf1c1c4888b1280a092684f8b1414406 0 (by decide +kernel) 66
private theorem h70 : ¬Fits 66 0x3ffffffffffffff60 0x60000000000000000 0x50000000000000000 0x4c990000000000000 := by
  exact walk_sound 61 _ _ _ _ 0xc1a1471a32544052e54c9336207982a6c9143a5c6152c2c719283481e162489b2624b13122c992164069c162440a 0 (by decide +kernel) 66
private theorem h71 : ¬Fits 66 0x3ffffffffffffffe0 0x60000000000000000 0x50000000000000000 0x4c800000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h68
  · intro e0 bit; exact h69
  · intro e0 e1 bit; exact h70
private theorem h72 : ¬Fits 66 0x3fffffffffffffff0 0x60000000000000000 0x50000000000000000 0x48000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h63
  · intro e0 bit; exact h67
  · intro e0 e1 bit; exact h71
private theorem h73 : ¬Fits 66 0x3fffffffffffffff8 0x60000000000000000 0x50000000000000000 0x40000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h45
  · intro e0 bit; exact h59
  · intro e0 e1 bit; exact h72
private theorem h74 : ¬Fits 66 0x3fffffffffffffffc 0x60000000000000000 0x40000000000000000 0x40000000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h30
  · intro e0 bit; exact h73
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h75 : ¬Fits 66 0x3fffffffffffffffe 0x40000000000000000 0x40000000000000000 0x40000000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h74
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬TargetSums.Avoidable 66 3 := initial h75
end KG66At66

namespace KB66
theorem forced_66 : ¬TargetSums.Avoidable 66 3 := KG66At66.result
end KB66


theorem TargetSums.composite_66 : TargetSums.composite_66.Statement := KB66.forced_66
