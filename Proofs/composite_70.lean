import TargetSums.Statements

namespace KS70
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
end KS70

namespace KS70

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

end KS70

namespace KS70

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
end KS70

namespace KG70At70
open KS70
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 70 0x3fffffffffffffefb0 0x7fffffc00000000000 0x400000000000000000 0x400000000000000000 := by
  exact walk_sound 65 _ _ _ _ 0xb8e3820708202489b122c58d24402914238c8f2648e1f0a249a1168c384205438b2010f0d2e548190a845211a7cb9038889873680e082a689130a84219103c5203850285086c909445cb18 0 (by decide +kernel) 70
private theorem h1 : ¬Fits 70 0x3fffffffffffffefb0 0x7ffc00000000000000 0x400400000000000000 0x400000000000000000 := by
  exact walk_sound 65 _ _ _ _ 0x2848f12224c80d2678e103c544912a1cd8820642210868a1b26588920a50a8e343c292244c2072844994126c8112a4d11210287101c4069c2050389343c39a425841522642a21a28d903c8c28d1264c0914648893848a0a42746a2308cb961e7089c2a54d131240f14444838524382083440e1622407923a6880724704901064ea1385450b 0 (by decide +kernel) 70
private theorem h2 : ¬Fits 70 0x3fffffffffffffffb0 0x7ffc00000000000000 0x400000000000000000 0x400000000000000000 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h1
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h3 : ¬Fits 70 0x3effffffffffffff80 0x7fff80000000000000 0x410000000000000000 0x400000000000000040 := by
  exact walk_sound 63 _ _ _ _ 0x81f18487a1225088b288858d2250996222c3963888ba03a6cd92287078e205899b201c813364c50b263cc1b2e2cca21a20c192450a0d1620b073828d941a5cfa11068a07181cd8e1e38b1e3e40c0b105c5083034e0e208862014404162c5cc101820f1a1070909 0 (by decide +kernel) 70
private theorem h4 : ¬Fits 70 0x3effffffffffffff80 0x7ff800000000000000 0x451000000000000000 0x400000000000000040 := by
  exact walk_sound 63 _ _ _ _ 0x13262089042209093048b141c1ce882a4d11e1c5080b245848f3838412207488722547923c7058a 0 (by decide +kernel) 70
private theorem h5 : ¬Fits 70 0x3effffffffffffff80 0x7ff800000000000000 0x410000000000000000 0x440000000000000044 := by
  exact walk_sound 63 _ _ _ _ 0x15287d19d3c50808263c60a2058609264ca882458c9d1230916345050b404480b1e5458a2850514227050b104488a2678508266cd1320305942640b1b32344962450414384051224289221c20b144460607 0 (by decide +kernel) 70
private theorem h6 : ¬Fits 70 0x3effffffffffffff90 0x7ff800000000000000 0x410000000000000000 0x400000000000000040 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h3
  · intro e0 bit; exact h4
  · intro e0 e1 bit; exact h5
private theorem h7 : ¬Fits 70 0x3effffffffffffff90 0x7f0000000000000000 0x430800000000000000 0x400000000000000040 := by
  exact walk_sound 64 _ _ _ _ 0x8060e1448d0c1230818125518c142070f2e28a0a1e20a9b203091e10284871474e8c3a3c70d1a70e95402469a3e24e16206ca90185061a1c2049c2a48d8c1058a0938886871064c16386c7953234b0d181ca930e48e8e125c8972e484141a543951e40b1f1074c1b262820b 0 (by decide +kernel) 70
private theorem h8 : ¬Fits 70 0x3cffffffffffffff80 0x7ff000000000000000 0x410000000000000020 0x420000000000000042 := by
  exact walk_sound 62 _ _ _ _ 0x5d00b2820a8c1620396242071a2638a121a209951c48e0c101cb141650392327078944447113e3c4142c3ca2216447083634896442c40726347183c507922a30898202c4982654f881a54914286c7892a6c917267070a 0 (by decide +kernel) 70
private theorem h9 : ¬Fits 70 0x3cffffffffffffff80 0x7f0000000000000000 0x451000000000000022 0x420000000000000042 := by
  exact walk_sound 62 _ _ _ _ 0x3e6c88b0e7c78d305858710488882c7440e126878c26349982040f10202cb14162471e1a409921c20b8f3640607287cf222a6c60f2434810364458a 0 (by decide +kernel) 70
private theorem h10 : ¬Fits 70 0x3cffffffffffffff80 0x7f0000000000000000 0x410000000000000020 0x462000000000000046 := by
  exact walk_sound 62 _ _ _ _ 0x1079110263c693142cc8f1c3d0071a6469028209151a4c9080e30f941a58a0d167cb0d206858a10546171e28aa23a4888c101cf0f1a3c98d1070a0b2c446082258b1d1630394264868b3a40509 0 (by decide +kernel) 70
private theorem h11 : ¬Fits 70 0x3cffffffffffffff90 0x7f0000000000000000 0x410000000000000020 0x420000000000000042 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h8
  · intro e0 bit; exact h9
  · intro e0 e1 bit; exact h10
private theorem h12 : ¬Fits 70 0x3effffffffffffff90 0x7f0000000000000000 0x410000000000000000 0x420000000000000042 := by
  apply split (p:=65) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h11
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h13 : ¬Fits 70 0x3effffffffffffffb0 0x7f0000000000000000 0x410000000000000000 0x400000000000000040 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h6
  · intro e0 bit; exact h7
  · intro e0 e1 bit; exact h12
private theorem h14 : ¬Fits 70 0x3fffffffffffffffb0 0x7f0000000000000000 0x410000000000000000 0x400000000000000000 := by
  apply split (p:=64) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h13
private theorem h15 : ¬Fits 70 0x3ffffffffffffffff0 0x7f0000000000000000 0x400000000000000000 0x400000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h2
  · intro e0 bit; exact h14
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h16 : ¬Fits 70 0x37ffffffffffffff60 0x7fff00000000000000 0x480000000000000000 0x400000000000000008 := by
  exact walk_sound 64 _ _ _ _ 0x11171a3d08d14609a02e4c80540686193e4430f1a3c51d2884f8c3e5ce8c2e504880a60c992244a1344288052648f0d1c291100a5049c26705112814b892e6499c0a60b0b 0 (by decide +kernel) 70
private theorem h17 : ¬Fits 70 0x377fffffffffffff20 0x7ffe00000000000000 0x489000000000000000 0x400000000000000088 := by
  exact walk_sound 62 _ _ _ _ 0x50a9f4468b9b2834911242c81d1c5d105125900f424cd982654792328c60a 0 (by decide +kernel) 70
private theorem h18 : ¬Fits 70 0x377fffffffffffff20 0x7f8000000000000000 0x49b240000000000000 0x400000000000000088 := by
  exact walk_sound 62 _ _ _ _ 0x3c447913c40596247c58a105469d203099f2e4440528482933e2cf05146caa13c3c90c324c6963a34809 0 (by decide +kernel) 70
private theorem h19 : ¬Fits 70 0x377fffffffffffff20 0x7f8000000000000000 0x489000000000000000 0x41000000000000008a := by
  exact walk_sound 62 _ _ _ _ 0x404468f3e5888a465051134406131a304991240a0d2e4c68b422450f265048b26584a216284203c586143e34c8f1c488231e3499b42545912640709145468f44605163088609108ca0c2e7ce0f42385912424b1e16209961a4cb974230505 0 (by decide +kernel) 70
private theorem h20 : ¬Fits 70 0x377fffffffffffff60 0x7f8000000000000000 0x489000000000000000 0x400000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h17
  · intro e0 bit; exact h18
  · intro e0 e1 bit; exact h19
private theorem h21 : ¬Fits 70 0x37ffffffffffffff60 0x7f8000000000000000 0x489000000000000000 0x400000000000000008 := by
  apply split (p:=63) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h20
private theorem h22 : ¬Fits 70 0x377fffffffffffff20 0x7ffe00000000000000 0x480000000000000090 0x408000000000000008 := by
  exact walk_sound 62 _ _ _ _ 0x3258e101634613224081b383049e302ca0b304048d4444a0c26547a11c24d134234417262490c2484788327d011144509c1c4ca923058585 0 (by decide +kernel) 70
private theorem h23 : ¬Fits 70 0x377fffffffffffff20 0x7f8000000000000000 0x492000000000000092 0x408000000000000008 := by
  exact walk_sound 62 _ _ _ _ 0x3e5cb0f34506922a305083e3c6951044f8d3e2859c1c3c715144cb2120304973a58e8a2c386963a3450a3a3c5892a44c0e1a3c99f42506a022404a02e3c9a11c244143e8ca9c1e5c7a116206152244e8a1a5079f1620a1f3a30485 0 (by decide +kernel) 70
private theorem h24 : ¬Fits 70 0x377fffffffffffff20 0x7f8000000000000000 0x480000000000000090 0x418200000000000008 := by
  exact walk_sound 62 _ _ _ _ 0xe1e848a34440a0b164471122386a02a30889202ca151c44e8c16210a23850811227868a 0 (by decide +kernel) 70
private theorem h25 : ¬Fits 70 0x377fffffffffffff60 0x7f8000000000000000 0x480000000000000090 0x408000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h22
  · intro e0 bit; exact h23
  · intro e0 e1 bit; exact h24
private theorem h26 : ¬Fits 70 0x37ffffffffffffff60 0x7f8000000000000000 0x480000000000000000 0x408000000000000008 := by
  apply split (p:=63) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h25
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h27 : ¬Fits 70 0x37ffffffffffffffe0 0x7f8000000000000000 0x480000000000000000 0x400000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h16
  · intro e0 bit; exact h21
  · intro e0 e1 bit; exact h26
private theorem h28 : ¬Fits 70 0x37ffffffffffffff60 0x78f000000000000000 0x4c8000000000000000 0x400000000000000008 := by
  exact walk_sound 64 _ _ _ _ 0x3c8088944545a130349231c24f8e163910d1820713165900e1248b8d1e8860b1018f93104ce8d164880c4240b8e364c71540206092438618242c31128187a01620b1a247868a3678710425879f20484221a2c98816647973e20609324860f44405122630a22182c41d2630b201434a11104910d423c4971a3cb201a28d97447850d1250ba22220a99223cc221024a0f2044b953c30305 0 (by decide +kernel) 70
private theorem h29 : ¬Fits 70 0x37ffffffffffffff60 0x780000000000000000 0x4c9900000000000000 0x400000000000000008 := by
  exact walk_sound 64 _ _ _ _ 0x3e44c2340409082248a08123891b2420892402048a424109e244c6181220e1a1a58a922470488346c69814351080a408171264f903c3070b 0 (by decide +kernel) 70
private theorem h30 : ¬Fits 70 0x37ffffffffffffff60 0x780000000000000000 0x4c8000000000000000 0x408000000000000008 := by
  exact walk_sound 64 _ _ _ _ 0x267cb0e30247922434a1b2024f0f1c890101288b131e284881638b2046585972020a1e1228b221a303102e78a151620815144d08c165ce17462c99e203ce0a103049f32347211e20a212e590121a3ce8d1c2c305 0 (by decide +kernel) 70
private theorem h31 : ¬Fits 70 0x37ffffffffffffffe0 0x780000000000000000 0x4c8000000000000000 0x400000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h28
  · intro e0 bit; exact h29
  · intro e0 e1 bit; exact h30
private theorem h32 : ¬Fits 70 0x37fffffffffffffec0 0x7bfbc0000000000000 0x480000000000000000 0x440000000000000008 := by
  exact walk_sound 63 _ _ _ _ 0x13425861640489171c1c59f322c90f12309131858e8d1218b172888a8a 0 (by decide +kernel) 70
private theorem h33 : ¬Fits 70 0x37fffffffffffffec0 0x7bc000000000000000 0x484800000000000000 0x440000000000000008 := by
  exact walk_sound 63 _ _ _ _ 0xe91163490c124468e227460b145459016506163a38b1f16245064244714242c319423448e1e2cf1d44546971a38a092a3c706147849622245932c2510b144c60f262499042345112c28a96382c307 0 (by decide +kernel) 70
private theorem h34 : ¬Fits 70 0x37fffffffffffffec0 0x7bc000000000000000 0x480000000000000000 0x444400000000000008 := by
  exact walk_sound 63 _ _ _ _ 0x7d00a1e4c81c2234b0a285cf091418811143cd9012310a32038523243899c1e2c4972638a201430b951650f8b1448e0d128898e223070b1434a1e14304863a4c712242830e423501e4430487 0 (by decide +kernel) 70
private theorem h35 : ¬Fits 70 0x37ffffffffffffffc0 0x7bc000000000000000 0x480000000000000000 0x440000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h32
  · intro e0 bit; exact h33
  · intro e0 e1 bit; exact h34
private theorem h36 : ¬Fits 70 0x37ffffffffffffffc0 0x780000000000000000 0x4a4000000000000000 0x440000000000000008 := by
  exact walk_sound 64 _ _ _ _ 0x99b408cc0d1860989425060a4250617242450636507112028311203c92114185871e40711222c6162e64a1836585951458a062870607123501b183c5101a3c8a21a2859b2a307091a2ca0e288878a0e7ca0a244c60724887151c7c5071684a0c2850487208860a2c3c8971e1c6122024a1f222c308 0 (by decide +kernel) 70
private theorem h37 : ¬Fits 70 0x37ffffffffffffffc0 0x780000000000000000 0x480000000000000000 0x462000000000000008 := by
  exact walk_sound 64 _ _ _ _ 0x2045010208502336407151670a8a3050389184ce93165490b145090a203cf8c0e25112168490f1438a8b247858c0e20c183c6478b1c485091e4c68c263cb8e12284171a38b0a2c3c60b242888b4254e09101c99c4248422283501518588881480b8c1c7c5080e4c6981c3c58f1e34a201a20e951a4500c103d00b267869e1828ba2165089e1a211a21c1c486 0 (by decide +kernel) 70
private theorem h38 : ¬Fits 70 0x37ffffffffffffffe0 0x780000000000000000 0x480000000000000000 0x440000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h35
  · intro e0 bit; exact h36
  · intro e0 e1 bit; exact h37
private theorem h39 : ¬Fits 70 0x37fffffffffffffff0 0x780000000000000000 0x480000000000000000 0x400000000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h27
  · intro e0 bit; exact h31
  · intro e0 e1 bit; exact h38
private theorem h40 : ¬Fits 70 0x3ffffffffffffffff0 0x780000000000000000 0x480000000000000000 0x400000000000000000 := by
  apply split (p:=67) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h39
private theorem h41 : ¬Fits 70 0x3ffffffffffffffff8 0x780000000000000000 0x400000000000000000 0x400000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h15
  · intro e0 bit; exact h40
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h42 : ¬Fits 70 0x3fffffffffffffffc0 0x6ff600000000000000 0x500000000000000000 0x400000000000000000 := by
  exact walk_sound 65 _ _ _ _ 0xb2044746892c30e1244689100c549892474d0f2e5cf8d2868c1a2c2c412327c48820584a1403cc222c38b183e3459934484903a703132444490227449f384c38c186039f20806061c8919d3c48610267089f3441016187861b4270a0a 0 (by decide +kernel) 70
private theorem h43 : ¬Fits 70 0x3fffffffffffffffc0 0x6ec000000000000000 0x528000000000000000 0x400000000000000000 := by
  exact walk_sound 65 _ _ _ _ 0x10151a45190144500f266858a126c90e185468b267508e1218b111a44e8a164d09f2c383183e3cf1520411161c24b901a4890c1644c103838609108890d2e546151a3ca1d1c30493264090f2830c153a343191c3ca0c2c44f0f144888e2c7c5861e78a152640a9c4658e9f4434407 0 (by decide +kernel) 70
private theorem h44 : ¬Fits 70 0x3fffffffffffffffc0 0x6ec000000000000000 0x500000000000000000 0x420000000000000000 := by
  exact walk_sound 65 _ _ _ _ 0x1d1e3c696227488c1a5c80a287c98c0e7480a1a5c88c167088e1e40889304caa01a2c31b40848131c7c80c147c80f265078a165451518188a0222891e1650e910c30b23403049d2638e9d1c3078e1a88f9f363860b1e58493304460a3a3c494283c612423ca0e1e3cca03c7108c141ce1914411120e4c82340384a22a28e91185cf142c8c30d2450a983458588 0 (by decide +kernel) 70
private theorem h45 : ¬Fits 70 0x3fffffffffffffffe0 0x6ec000000000000000 0x500000000000000000 0x400000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h42
  · intro e0 bit; exact h43
  · intro e0 e1 bit; exact h44
private theorem h46 : ¬Fits 70 0x3bffffffffffffffa0 0x6db000000000000000 0x550000000000000000 0x400000000000000010 := by
  exact walk_sound 64 _ _ _ _ 0x427d1921e50b0b1488b0e263858a244850f4638589228478f382c49a145868f12505963c305082474b0f3244516443448b44506143a3070f2a309961a808080a54b1b1e31094185c80c0a209113844b0b1464b131e4d0191a2510d208ca882e78709283911220486993c4c485444c69e3e3488c1c40b0e4048587 0 (by decide +kernel) 70
private theorem h47 : ¬Fits 70 0x3bffffffffffffffa0 0x6c0000000000000000 0x555400000000000000 0x400000000000000010 := by
  exact walk_sound 64 _ _ _ _ 0x4454611263849f465451342286072834712124d08e1854a8c3c4498b201c28d322c789343cf8d1848511341509f1670f9d1c805a1446c69e2a2429e1c7ca102e385853c385942828496402891d141cc15164081e1424608 0 (by decide +kernel) 70
private theorem h48 : ¬Fits 70 0x3bffffffffffffffa0 0x6c0000000000000000 0x550000000000000000 0x410000000000000010 := by
  exact walk_sound 64 _ _ _ _ 0x203e3888b3c2c7131030d0c1e584141668788147ca0d1c3480b204c78f3e405081245114184c98c144d0941254f0b1420c173e5081d1820593243898d207888b121cd973c8c99514206912428c991a3110a304c513383440b127c90d2444708302879f445440d3a2c812125099210286102a24a16385478c145898d445471c18209131058d8d122c385 0 (by decide +kernel) 70
private theorem h49 : ¬Fits 70 0x3bffffffffffffffe0 0x6c0000000000000000 0x550000000000000000 0x400000000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h46
  · intro e0 bit; exact h47
  · intro e0 e1 bit; exact h48
private theorem h50 : ¬Fits 70 0x3fffffffffffffffe0 0x6c0000000000000000 0x550000000000000000 0x400000000000000000 := by
  apply split (p:=66) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h49
private theorem h51 : ¬Fits 70 0x3bffffffffffffffc0 0x6f6000000000000000 0x500000000000000014 0x440000000000000000 := by
  exact walk_sound 64 _ _ _ _ 0x3cc213e4861d223c41334385914040593262c4073e8cb12167888f2838587364851d2a3c81d22348a018885073e40693243050e247050b0e20c0e1838c0c204900c403cca14688508123898b28885892848f0b127ce202068a0c34309122c3880a3c406904228716347068b0e88a0c2a8868724806142c2910e1220d121c40b0c1c5891a1c3041a2020b0e30887183e7089946206161c7880c4450506 0 (by decide +kernel) 70
private theorem h52 : ¬Fits 70 0x3bffffffffffffffc0 0x6c0000000000000000 0x528000000000000014 0x440000000000000000 := by
  exact walk_sound 64 _ _ _ _ 0x88a20242c8102c2ca1030304093e5071f2c30f9112205133c585a2283cd0e12289a12a247113c2c5080c88b8d4040591242c50622385114230589224c3193c3068e2284b943e5461624186893a3858d2a2c6122834b981c30488424ca1416249151848e8b1228e101a5090b12509963a3c508407890a2a4450b245861f12446a1142c41a242c9101630b163a345881840c0b2a8060a2058a9e2424307 0 (by decide +kernel) 70
private theorem h53 : ¬Fits 70 0x3bffffffffffffffc0 0x6c0000000000000000 0x500000000000000014 0x462000000000000000 := by
  exact walk_sound 64 _ _ _ _ 0x3c20b8d1870c9b1870690308c50c163488f1a6480c1c78a0b284478a144880d2a787071084a8d2a4908b141cb221648d103e8cf911c284062e506a12a2c4172a6470c146c98f2a7450b2688a0b2c8059f388830a2c4871d182891f1e20389 0 (by decide +kernel) 70
private theorem h54 : ¬Fits 70 0x3bffffffffffffffe0 0x6c0000000000000000 0x500000000000000014 0x440000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h51
  · intro e0 bit; exact h52
  · intro e0 e1 bit; exact h53
private theorem h55 : ¬Fits 70 0x3fffffffffffffffe0 0x6c0000000000000000 0x500000000000000000 0x440000000000000000 := by
  apply split (p:=66) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h54
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h56 : ¬Fits 70 0x3ffffffffffffffff0 0x6c0000000000000000 0x500000000000000000 0x400000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h45
  · intro e0 bit; exact h50
  · intro e0 e1 bit; exact h55
private theorem h57 : ¬Fits 70 0x3dffffffffffffff90 0x638c00000000000000 0x5a0000000000000000 0x400000000000000020 := by
  exact walk_sound 64 _ _ _ _ 0x5a04054520203489a1a28494243cb1f162441e1e306941058f8d165c68f2e210963e2c613223c58f2a44d0b107508d121111b242c40e425c5942c2848e203c412262ca12442848c184499612447183248d993e88488306c98f108068e2864f892c409953e38587 0 (by decide +kernel) 70
private theorem h58 : ¬Fits 70 0x3dffffffffffffff90 0x630000000000000000 0x5b6800000000000000 0x400000000000000020 := by
  exact walk_sound 64 _ _ _ _ 0x8501d20382132634f122630209402c90f1e3821138384a21628b922240689185901228648902c4860b141cd132c4c5872a4cfa00e30c201874b9140590931a3499c3280d941c5080f241c6972c1c50f1c34b1c322c488 0 (by decide +kernel) 70
private theorem h59 : ¬Fits 70 0x3dffffffffffffff90 0x630000000000000000 0x5a0000000000000000 0x410000000000000020 := by
  exact walk_sound 64 _ _ _ _ 0x4270919163c693187c48d1e4c59a1a3c48e3c48712444c607225c420364481210384a1324460e22306161e2441418646894470f880e287a23e3c88b2244589245460a2a8470a227c6191424a8e1e585153e285882044d2238789161a24e0e1a50e8d103c92218245102e28a1b422061f2834b0d344040a2c30a22242c384 0 (by decide +kernel) 70
private theorem h60 : ¬Fits 70 0x3dffffffffffffffd0 0x630000000000000000 0x5a0000000000000000 0x400000000000000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h57
  · intro e0 bit; exact h58
  · intro e0 e1 bit; exact h59
private theorem h61 : ¬Fits 70 0x3fffffffffffffffd0 0x630000000000000000 0x5a0000000000000000 0x400000000000000000 := by
  apply split (p:=65) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h60
private theorem h62 : ¬Fits 70 0x3fffffffffffffff50 0x60c000000000000000 0x5ad000000000000000 0x400000000000000000 := by
  exact walk_sound 65 _ _ _ _ 0xb22483114448610446c911124058d182cf152868a8b3478592147098d284c7042c8868a2a386143e34512422cd9c44282061e78b99348cc0b3c748902448b864674895326899b4628488 0 (by decide +kernel) 70
private theorem h63 : ¬Fits 70 0x3fffffffffffffff50 0x600000000000000000 0x5af5a0000000000000 0x400000000000000000 := by
  exact walk_sound 65 _ _ _ _ 0x212248f162264f1d1410806246cd8f0868f083084c93244480d2e64984202c68f1854d972848911263c21016690a03c34e9c3e8110b0c4c59e0c7cb892e7c508224058b36883133078409207868b367078e 0 (by decide +kernel) 70
private theorem h64 : ¬Fits 70 0x3fffffffffffffff50 0x600000000000000000 0x5ad000000000000000 0x408000000000000000 := by
  exact walk_sound 65 _ _ _ _ 0xf2c810161e2480d224cd8d1854c164230712106c40c167ca0e263460b40349151260f8d162020a3e407973e3c417207889542785a1263091516310971c50d141a5d08d0828486 0 (by decide +kernel) 70
private theorem h65 : ¬Fits 70 0x3fffffffffffffffd0 0x600000000000000000 0x5ad000000000000000 0x400000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h62
  · intro e0 bit; exact h63
  · intro e0 e1 bit; exact h64
private theorem h66 : ¬Fits 70 0x3dffffffffffffffc0 0x600000000000000030 0x5fa000000000000000 0x420000000000000000 := by
  exact walk_sound 64 _ _ _ _ 0x5ce96384c720283c38d324460f42286882c406941c58f8f2e8458a406d0902428a171c2cb1f187488c2c3450b103080f422c8a0222c50d4454a0d2864da21620389344c60e2e34412327078e12489991284e8c205090f3a30419425c6902c54b8d182c5203e54616468440d224c6a1204458f3c5081540305893c3c6941c84a0e42546942428415283091b1a20b91166c8a11424386 0 (by decide +kernel) 70
private theorem h67 : ¬Fits 70 0x3dffffffffffffffc0 0x600000000000000030 0x5a0000000000000000 0x462000000000000000 := by
  exact walk_sound 64 _ _ _ _ 0x162264a9a244078e384461e40546121e2c60e161c40d268090a204460b2a488153485013448d0971c3899d221c50d108900d1e20f8c1c44587423c710383c9161a1c40a3e58611388450b1e3c51d2e3ce0c107cfa21a1c309 0 (by decide +kernel) 70
private theorem h68 : ¬Fits 70 0x3dffffffffffffffd0 0x600000000000000030 0x5a0000000000000000 0x420000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h66
  · intro e0 e1 bit; exact h67
private theorem h69 : ¬Fits 70 0x3fffffffffffffffd0 0x600000000000000000 0x5a0000000000000000 0x420000000000000000 := by
  apply split (p:=65) (by decide)
  · intro bit; exact h68
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h70 : ¬Fits 70 0x3ffffffffffffffff0 0x600000000000000000 0x5a0000000000000000 0x400000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h61
  · intro e0 bit; exact h65
  · intro e0 e1 bit; exact h69
private theorem h71 : ¬Fits 70 0x3fffffffffffffffc0 0x673000000000000000 0x500000000000000000 0x480000000000000000 := by
  exact walk_sound 65 _ _ _ _ 0x1242445132c2c49c2c3cb1b1c2c410282c99e1a28b123a4851342404873c7d0921250a891650a8d2440689145ca10245060b2050a0f128860a105458e2c60e221e30b08144c98b327850c1284a0a263858d2c3ce0e165090c2c78fa01a2039e2c34b911c209131058d0c141c82024309901c1cb9414748a01e6918b1050e11284890d3834e1d4440486 0 (by decide +kernel) 70
private theorem h72 : ¬Fits 70 0x3fffffffffffffffc0 0x660000000000000000 0x528000000000000000 0x480000000000000000 := by
  exact walk_sound 65 _ _ _ _ 0x74fa2423c6192620e8f1c41091102d10d1e505131c5078b107c88c2c30e90102c4913c54612283040f26389231c20da14024a141848f8b1a283222c2099220349940c4d10c102d0971a4d10d14511142c8888d2a50308168890e2e4440a2a50515423030b127ca8a288468c244c7124030510223108b0c24c9224185a2226058928587112a3c50c22585942e747090c4d091203cba12634407 0 (by decide +kernel) 70
private theorem h73 : ¬Fits 70 0x3fffffffffffffffc0 0x660000000000000000 0x500000000000000000 0x4a4000000000000000 := by
  exact walk_sound 65 _ _ _ _ 0x301cea23068a142c78b0c263c88938488943e7848c0c6878e2828c8d403848b428070d0c8c78e28184902034913402430b143880c2e3088b124c80e4478590183cf121650e8e182839d263489f20289171444e0e121cd111e3cf901674a8d268080726805913030389342c9992828308 0 (by decide +kernel) 70
private theorem h74 : ¬Fits 70 0x3fffffffffffffffe0 0x660000000000000000 0x500000000000000000 0x480000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h71
  · intro e0 bit; exact h72
  · intro e0 e1 bit; exact h73
private theorem h75 : ¬Fits 70 0x3fffffffffffffffa0 0x618000000000000000 0x550000000000000000 0x480000000000000000 := by
  exact walk_sound 65 _ _ _ _ 0xaa13e290921c80a8c44505893e4869e2e24a211c2cf91185850d2a44f0d16244133e58613166480d1278e8b2830f161648a0b1274b102e3099e1e284053a50596283c60f183489e188428b143ca0c187868a2479015388c5922030719222c8a11430a16186d00f308c589108878c2c5028a3448715403489e187c2891680a8a304448b2650514227c5890a50c8c30687092a4c59a26287104050b9d4634407 0 (by decide +kernel) 70
private theorem h76 : ¬Fits 70 0x3fffffffffffffffa0 0x600000000000000000 0x555400000000000000 0x480000000000000000 := by
  exact walk_sound 65 _ _ _ _ 0x207c98c262898c16389141854d1b44309051e284991e4079c16387913464b181a889892250897202050c226108c3e8071416350131a40591143041a2834a211c28a961648d0a1824287 0 (by decide +kernel) 70
private theorem h77 : ¬Fits 70 0x3fffffffffffffffa0 0x600000000000000000 0x550000000000000000 0x492000000000000000 := by
  exact walk_sound 65 _ _ _ _ 0x2e749943479123224861e26309960e2469b24348a11c24915184ce0d141cf152a4100d1e4c609404450c2640599387910b121c41a1c2cf90182498b2c4068a224850f3438593367c98b2224405 0 (by decide +kernel) 70
private theorem h78 : ¬Fits 70 0x3fffffffffffffffe0 0x600000000000000000 0x550000000000000000 0x480000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h75
  · intro e0 bit; exact h76
  · intro e0 e1 bit; exact h77
private theorem h79 : ¬Fits 70 0x3fffffffffffffff60 0x60c000000000000000 0x500000000000000000 0x4c8000000000000000 := by
  exact walk_sound 65 _ _ _ _ 0x287101f2c3890928547991e38c11122c31c1c4099e1634990164899e1218415425ca8d2a5cf99368d0a21a2cd9e3e84c8c28547a116344921c485942430f1f1a20d92203ce8d128080f226878a248880d3c284882840a9e2c2c305 0 (by decide +kernel) 70
private theorem h80 : ¬Fits 70 0x3fffffffffffffff60 0x600000000000000000 0x50a000000000000000 0x4c8000000000000000 := by
  exact walk_sound 65 _ _ _ _ 0x7891e3228892203cb951424c111c4088e145ce8f2a8850910450911e54e0f1c849102e78a9c448d09e262ca22143070a2880b8e3c3c70d36385893c506932c2c494307c60b1414406 0 (by decide +kernel) 70
private theorem h81 : ¬Fits 70 0x3fffffffffffffff60 0x600000000000000000 0x500000000000000000 0x4c9900000000000000 := by
  exact walk_sound 65 _ _ _ _ 0xe3480f9a167489f0c64f8d3654e933e703112c14fa02450d97185c70c1674e943850e8b1260f902224993122c8132e445a03640a1f162440a 0 (by decide +kernel) 70
private theorem h82 : ¬Fits 70 0x3fffffffffffffffe0 0x600000000000000000 0x500000000000000000 0x4c8000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h79
  · intro e0 bit; exact h80
  · intro e0 e1 bit; exact h81
private theorem h83 : ¬Fits 70 0x3ffffffffffffffff0 0x600000000000000000 0x500000000000000000 0x480000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h74
  · intro e0 bit; exact h78
  · intro e0 e1 bit; exact h82
private theorem h84 : ¬Fits 70 0x3ffffffffffffffff8 0x600000000000000000 0x500000000000000000 0x400000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h56
  · intro e0 bit; exact h70
  · intro e0 e1 bit; exact h83
private theorem h85 : ¬Fits 70 0x3ffffffffffffffffc 0x600000000000000000 0x400000000000000000 0x400000000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h41
  · intro e0 bit; exact h84
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h86 : ¬Fits 70 0x3ffffffffffffffffe 0x400000000000000000 0x400000000000000000 0x400000000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h85
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬TargetSums.Avoidable 70 3 := initial h86
end KG70At70

namespace KB70
theorem forced_70 : ¬TargetSums.Avoidable 70 3 := KG70At70.result
end KB70


theorem TargetSums.composite_70 : TargetSums.composite_70.Statement := KB70.forced_70
