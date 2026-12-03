import TargetSums.Statements

namespace KS77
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
end KS77

namespace KS77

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

end KS77

namespace KS77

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
end KS77

namespace KG77At77
open KS77
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 77 0x1fffffffffffffffefb0 0x3fffffe0000000000000 0x20000000000000000000 0x20000000000000000000 := by
  exact walk_sound 72 _ _ _ _ 0x25142d1092a90d201e2078846984874c7ca1124949a62c4c6a548288882a38996322900f3e6c91d143849010982050e7c6a62864f1546991990e50b0d2c8cf972028f8e4420c842054a8808585874a84e98 0 (by decide +kernel) 77
private theorem h1 : ¬Fits 77 0x1ffdffffffffffffe7b0 0x3fffffc0000000000000 0x20020000000000000000 0x20000000000000001000 := by
  exact walk_sound 70 _ _ _ _ 0x1c1e90897244081b2624997347c80f36510920e54ba13250ba22a80b0d104821a3c40a25246c7a412342991c98a10409109d385ca8a 0 (by decide +kernel) 77
private theorem h2 : ¬Fits 77 0x1ffdffffffffffffe7b0 0x3ffe0000000000000000 0x20060040000000000000 0x20000000000000001000 := by
  exact walk_sound 70 _ _ _ _ 0x13284ca0d2040d8f0e984134a80f8a48251141e903942080a97 0 (by decide +kernel) 77
private theorem h3 : ¬Fits 77 0x1ffdffffffffffffe7b0 0x3ffe0000000000000000 0x20020000000000000000 0x20040000000000001002 := by
  exact walk_sound 70 _ _ _ _ 0x4c50992224c7923a3869a3c711924c544972454c1b2e9908e1a850142e592111e9070538549241e1491a261039b245489c282481f2224e133e4840a 0 (by decide +kernel) 77
private theorem h4 : ¬Fits 77 0x1ffdffffffffffffefb0 0x3ffe0000000000000000 0x20020000000000000000 0x20000000000000001000 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h1
  · intro e0 bit; exact h2
  · intro e0 e1 bit; exact h3
private theorem h5 : ¬Fits 77 0x1fffffffffffffffefb0 0x3ffe0000000000000000 0x20020000000000000000 0x20000000000000000000 := by
  apply split (p:=65) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h4
private theorem h6 : ¬Fits 77 0x1fffffffffffffffffb0 0x3ffe0000000000000000 0x20000000000000000000 0x20000000000000000000 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h5
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h7 : ¬Fits 77 0x1f7fffffffffffffff80 0x3fffc000000000000000 0x20800000000000000000 0x20000000000000000040 := by
  exact walk_sound 70 _ _ _ _ 0x1b428d316222c791243c88e4828595229858d264c6943c445872a4901c4858e0d303490a2a9478e20405134a403982e4c397344c5102860a8e286129b1a20f883828593168129d3c6870a3460f152870690387c422282ca19108c70f3488c871a44c9d488c69e204cf1d204ce9b2e6488c28587132e34ba332744223a2d2182e7440d3a94d0b3c3459e4a8c909 0 (by decide +kernel) 77
private theorem h8 : ¬Fits 77 0x1f7fffffffffffffff80 0x3ffc0000000000000000 0x22880000000000000000 0x20000000000000000040 := by
  exact walk_sound 70 _ _ _ _ 0x233038d1522209161858f8d1060a09464c9172024707224ca881e511880e404a440647194258e8e3e5080b383c716124528e1060b17484439a2a7cb951e1ca90384899a3a5858a 0 (by decide +kernel) 77
private theorem h9 : ¬Fits 77 0x1f7fffffffffffffff80 0x3ffc0000000000000000 0x20800000000000000000 0x22000000000000000044 := by
  exact walk_sound 70 _ _ _ _ 0x4428891106081c2a3521c1a209161828f171a5cf901824897125908f1048a89249048c3069094142d223407070b2c6110f1628f1322585192e3118a16210181848b0a28546163c3c5083e7c6a23040a8d324860b465880f4a2cb1d283448f328929338487912488a082650b09228480a3691295344889a1c4050f2248b13288490e1064a93305c607 0 (by decide +kernel) 77
private theorem h10 : ¬Fits 77 0x1f7fffffffffffffff90 0x3ffc0000000000000000 0x20800000000000000000 0x20000000000000000040 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h7
  · intro e0 bit; exact h8
  · intro e0 e1 bit; exact h9
private theorem h11 : ¬Fits 77 0x1f7fffffffffffffff90 0x3f800000000000000000 0x21840000000000000000 0x20000000000000000040 := by
  exact walk_sound 71 _ _ _ _ 0x25409088e1444a1518251151a6049648305083060798146120f103d1102a886a510284872c64717186108e1a8cc122c84616426d0914c5881244548191e289a01c204a62c645184630418282499b3c343a31840d980e6c61142604114a284a60e38f914a805081e48c8d1e5128c0e88a960e5930e126cb1340484144864a8f2a487a51c24ca1282820b 0 (by decide +kernel) 77
private theorem h12 : ¬Fits 77 0x1e7fffffffffffffff80 0x3ff80000000000000000 0x20800000000000000020 0x21000000000000000042 := by
  exact walk_sound 69 _ _ _ _ 0x79d30846924a4841920985880e58b1810390951c50a8d105490e288c6080e4cc1c20985a5309838f1288b8e242c90f1054a8f2c8c59446307084c588973c405880e1c9252838a8d4685295205058f325c6961859110162531218550261035118285510f1258c17327070a 0 (by decide +kernel) 77
private theorem h13 : ¬Fits 77 0x1e7fffffffffffffff80 0x3f800000000000000000 0x22880000000000000022 0x21000000000000000042 := by
  exact walk_sound 69 _ _ _ _ 0x42913222a2c3a12634891161c4161a48b131820b8d482070942486151e4440d3a889973848b8b1e50c8b28985891c78a102a487084c4cb082c8480c0e84a8e2a4460f24588174c4458a 0 (by decide +kernel) 77
private theorem h14 : ¬Fits 77 0x1e7fffffffffffffff80 0x3f800000000000000000 0x20800000000000000020 0x23100000000000000046 := by
  exact walk_sound 69 _ _ _ _ 0x1224263d1100e6450b486471828944071a707902a405082a5458e34484071884a0d305c68b284c695422c50828546161a3c51146491a62a446080e6898f2e34b11324c688408cc8b2e4c6082a58596462c60730889a524586a24a40509 0 (by decide +kernel) 77
private theorem h15 : ¬Fits 77 0x1e7fffffffffffffff90 0x3f800000000000000000 0x20800000000000000020 0x21000000000000000042 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h12
  · intro e0 bit; exact h13
  · intro e0 e1 bit; exact h14
private theorem h16 : ¬Fits 77 0x1f7fffffffffffffff90 0x3f800000000000000000 0x20800000000000000000 0x21000000000000000042 := by
  apply split (p:=72) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h15
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h17 : ¬Fits 77 0x1f7fffffffffffffffb0 0x3f800000000000000000 0x20800000000000000000 0x20000000000000000040 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h10
  · intro e0 bit; exact h11
  · intro e0 e1 bit; exact h16
private theorem h18 : ¬Fits 77 0x1fffffffffffffffffb0 0x3f800000000000000000 0x20800000000000000000 0x20000000000000000000 := by
  apply split (p:=71) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h17
private theorem h19 : ¬Fits 77 0x1ffffffffffffffffff0 0x3f800000000000000000 0x20000000000000000000 0x20000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h6
  · intro e0 bit; exact h18
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h20 : ¬Fits 77 0x1bffffffffffffffff60 0x3fff8000000000000000 0x24000000000000000000 0x20000000000000000008 := by
  exact walk_sound 71 _ _ _ _ 0x9188cf141a40c0d14546982668c1d26402922230ba02218a8d302899c3e30792343888f148110c3a504881a2461414292232480a9c2258f14123cf1a147499036587893c9068e1e548144c906141c41308424cd17105131e346d31940387a11c78b0b 0 (by decide +kernel) 77
private theorem h21 : ¬Fits 77 0x1bbfffffffffffffff20 0x3fff0000000000000000 0x24480000000000000000 0x20000000000000000088 := by
  exact walk_sound 69 _ _ _ _ 0xe0f245cf914c506962e45305164100e48591051248c961e78a193c8060a 0 (by decide +kernel) 77
private theorem h22 : ¬Fits 77 0x1bbfffffffffffffff20 0x3fc00000000000000000 0x24d92000000000000000 0x20000000000000000088 := by
  exact walk_sound 69 _ _ _ _ 0x44647914440592282cca0162842132390143434ca546608880a50b882834a080a4d10b2a84585148c91c32611162430c232c34d134034809 0 (by decide +kernel) 77
private theorem h23 : ¬Fits 77 0x1bbfffffffffffffff20 0x3fc00000000000000000 0x24480000000000000000 0x2080000000000000008a := by
  exact walk_sound 69 _ _ _ _ 0x4098fa2263d29622292161445290186469e20304a01e409a32434c0b2634aa0162450f2c34f0f122d3163c58493407858a10909892a3c90a4a5518d4c2c7112838b221e347a02284597209081132947091490a0f2a4068a2c48598383c609107ca8c2650fa22c606142c5070b3c50b8926905882844f901a509213030505 0 (by decide +kernel) 77
private theorem h24 : ¬Fits 77 0x1bbfffffffffffffff60 0x3fc00000000000000000 0x24480000000000000000 0x20000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h21
  · intro e0 bit; exact h22
  · intro e0 e1 bit; exact h23
private theorem h25 : ¬Fits 77 0x1bffffffffffffffff60 0x3fc00000000000000000 0x24480000000000000000 0x20000000000000000008 := by
  apply split (p:=70) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h24
private theorem h26 : ¬Fits 77 0x1bbfffffffffffffff20 0x3fff0000000000000000 0x24000000000000000090 0x20400000000000000008 := by
  exact walk_sound 69 _ _ _ _ 0x19347ca951a30911204c6923c586094a40c0b2e40518384048d4c5871b4c28614282ca211c24a9340686883c6c4902e3091e483c4192444a8a12506943c4071314387924258585 0 (by decide +kernel) 77
private theorem h27 : ¬Fits 77 0x1bbfffffffffffffff20 0x3fc00000000000000000 0x24900000000000000092 0x20400000000000000008 := by
  exact walk_sound 69 _ _ _ _ 0x4260c8b226850f226069428305081e6469924284144c349a418285a12a3cc981028a8d444911018250193a6090b2428a921a5528d142930e1624b16186078e1a3d0924890a8a1a64a0e228c610128888e269450f2c5850f4c2c709105528a28892102e205982228b22162061f28389a21434916144d30b1054a223030485 0 (by decide +kernel) 77
private theorem h28 : ¬Fits 77 0x1bbfffffffffffffff20 0x3fc00000000000000000 0x24000000000000000090 0x20c10000000000000008 := by
  exact walk_sound 69 _ _ _ _ 0x1680f092294a104650596424471b2840d911c35096185c990165090e2248721182c416464c8172a945924a4468a 0 (by decide +kernel) 77
private theorem h29 : ¬Fits 77 0x1bbfffffffffffffff60 0x3fc00000000000000000 0x24000000000000000090 0x20400000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h26
  · intro e0 bit; exact h27
  · intro e0 e1 bit; exact h28
private theorem h30 : ¬Fits 77 0x1bffffffffffffffff60 0x3fc00000000000000000 0x24000000000000000000 0x20400000000000000008 := by
  apply split (p:=70) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h29
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h31 : ¬Fits 77 0x1bffffffffffffffffe0 0x3fc00000000000000000 0x24000000000000000000 0x20000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h20
  · intro e0 bit; exact h25
  · intro e0 e1 bit; exact h30
private theorem h32 : ¬Fits 77 0x1bbfffffffffffffff40 0x3dfbc000000000000000 0x26400000000000000000 0x20000000000000000088 := by
  exact walk_sound 69 _ _ _ _ 0x2880c0c229080a28446154830588243d2161830b91304050d244c516482c4132c350a61e249a5283c8921a2881022449a314344a22a38b222220720225d0224220493265119d264091e2a48e1b4260606 0 (by decide +kernel) 77
private theorem h33 : ¬Fits 77 0x1bbfffffffffffffff40 0x3c780000000000000000 0x27720000000000000000 0x20000000000000000088 := by
  exact walk_sound 69 _ _ _ _ 0x4cca21c61291224879d2240a15242111416408141040f8f2274da04c20609 0 (by decide +kernel) 77
private theorem h34 : ¬Fits 77 0x1bbfffffffffffffff40 0x3c780000000000000000 0x26400000000000000000 0x2100000000000000008c := by
  exact walk_sound 69 _ _ _ _ 0x853253e546961298b0f1688b0d243098e1284a8b2a9068c1088c0b263c709244c6923e305880c7c7102a209911a2cc963a446252e4058e164cd0e2c8130818249921c546122030ba1122c31d1838c86248130b1048a9a424c68a 0 (by decide +kernel) 77
private theorem h35 : ¬Fits 77 0x1bbfffffffffffffff60 0x3c780000000000000000 0x26400000000000000000 0x20000000000000000088 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h32
  · intro e0 bit; exact h33
  · intro e0 e1 bit; exact h34
private theorem h36 : ¬Fits 77 0x1bffffffffffffffff60 0x3c780000000000000000 0x26400000000000000000 0x20000000000000000008 := by
  apply split (p:=70) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h35
private theorem h37 : ¬Fits 77 0x1bffffffffffffffff60 0x3c000000000000000000 0x264c8000000000000000 0x20000000000000000008 := by
  exact walk_sound 71 _ _ _ _ 0x1a5470f2248411206c91c38484092c68794484c4193c491163c9040914508a5243502120353232494b9e1a3111f2c54c91488c4883c646a3326051a22252080a6cd101a6089c4c3070b 0 (by decide +kernel) 77
private theorem h38 : ¬Fits 77 0x1bffffffffffffffff60 0x3c000000000000000000 0x26400000000000000000 0x20400000000000000008 := by
  exact walk_sound 71 _ _ _ _ 0x8931220512171498a891e686112634da220251981c54910128cb0f2e98509102ca202c289161e2cb92262c4182a9448a2c8068c0c5d197386479e302861a2248b15182c4171a50c0a2e8460b2e5920a16608901e84723142060930447171a6120f10692102e592181a6530d1c2c305 0 (by decide +kernel) 77
private theorem h39 : ¬Fits 77 0x1bffffffffffffffffe0 0x3c000000000000000000 0x26400000000000000000 0x20000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h36
  · intro e0 bit; exact h37
  · intro e0 e1 bit; exact h38
private theorem h40 : ¬Fits 77 0x1bfffffffffffffffec0 0x3dfde000000000000000 0x24000000000000000000 0x22000000000000000008 := by
  exact walk_sound 70 _ _ _ _ 0x38608132a1c60e1c48c1e1c1c5a246645952070789185491c1e30d221a243193e588242890a8a 0 (by decide +kernel) 77
private theorem h41 : ¬Fits 77 0x1bfffffffffffffffec0 0x3de00000000000000000 0x24240000000000000000 0x22000000000000000008 := by
  exact walk_sound 70 _ _ _ _ 0x485858d24586092450713423058a40448152a24619164c715482c48a0c88c8e26311901618c251a24b91423c5914a909981234f141c60a8c1254796243830a42507892e3ce8d122d01642584a2408458a344c7942e30496266488d1448a092c4878a1a58a1a2a2c307 0 (by decide +kernel) 77
private theorem h42 : ¬Fits 77 0x1bfffffffffffffffec0 0x3de00000000000000000 0x24000000000000000000 0x22220000000000000008 := by
  exact walk_sound 70 _ _ _ _ 0xf147911f243d0982084a8d2a5858a2a4c59524245062660515264048c46888981c291151c5500f1624f141c4ca8a1860b0b288858a2c8c689486c7151e7870b1460920208050c121890f485c723262ca151c283102834ba24030487 0 (by decide +kernel) 77
private theorem h43 : ¬Fits 77 0x1bffffffffffffffffc0 0x3de00000000000000000 0x24000000000000000000 0x22000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h40
  · intro e0 bit; exact h41
  · intro e0 e1 bit; exact h42
private theorem h44 : ¬Fits 77 0x1bffffffffffffffffc0 0x3c000000000000000000 0x25200000000000000000 0x22000000000000000008 := by
  exact walk_sound 71 _ _ _ _ 0x90b0d2e51294184c9101288b0d285088c149498d1e4480c2a647153e3448a0c5111a1c70990485c5062a907934824623141858726487991c6489f142c6192e64a96343cc0b285838a4a449262e18aa4181c48d38849911e291971e5d10d142d11b184d18d166128c2c405a31e28398469490e14587122c303962854715483130a0e2d091184cb090e58c261828e94225cb1f141c61a208070924906a6222c308 0 (by decide +kernel) 77
private theorem h45 : ¬Fits 77 0x1bffffffffffffffff80 0x3cf00000000000000000 0x24000000000000000000 0x23100000000000000008 := by
  exact walk_sound 70 _ _ _ _ 0x264684c0c2858388225850d4454617465040a285060f3434a1f1e28407384c8123a3878b2c309163034b1d4c34420485c699425060836445954a3530c1448a0b225451940344214c38389 0 (by decide +kernel) 77
private theorem h46 : ¬Fits 77 0x1bffffffffffffffff80 0x3c000000000000000000 0x24900000000000000000 0x23100000000000000008 := by
  exact walk_sound 70 _ _ _ _ 0x253288b0e2680b8b364c58a125c80f26546952c30b251c245084850711243c5161e6480c166090c2a6c78b2e94c982a24407 0 (by decide +kernel) 77
private theorem h47 : ¬Fits 77 0x1bffffffffffffffff80 0x3c000000000000000000 0x24000000000000000000 0x239c4000000000000008 := by
  exact walk_sound 70 _ _ _ _ 0x232e5cc263238a971e2cc121e5850d3060b87123121228305991844a8b148890f285078a304ce0d181c4974454b8e164c81b1c3c5151448b0b3454ba61630388 0 (by decide +kernel) 77
private theorem h48 : ¬Fits 77 0x1bffffffffffffffffc0 0x3c000000000000000000 0x24000000000000000000 0x23100000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h45
  · intro e0 bit; exact h46
  · intro e0 e1 bit; exact h47
private theorem h49 : ¬Fits 77 0x1bffffffffffffffffe0 0x3c000000000000000000 0x24000000000000000000 0x22000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h43
  · intro e0 bit; exact h44
  · intro e0 e1 bit; exact h48
private theorem h50 : ¬Fits 77 0x1bfffffffffffffffff0 0x3c000000000000000000 0x24000000000000000000 0x20000000000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h31
  · intro e0 bit; exact h39
  · intro e0 e1 bit; exact h49
private theorem h51 : ¬Fits 77 0x1ffffffffffffffffff0 0x3c000000000000000000 0x24000000000000000000 0x20000000000000000000 := by
  apply split (p:=74) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h50
private theorem h52 : ¬Fits 77 0x1ffffffffffffffffff8 0x3c000000000000000000 0x20000000000000000000 0x20000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h19
  · intro e0 bit; exact h51
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h53 : ¬Fits 77 0x1ffffffffffffffffbc0 0x37fffec0000000000000 0x28000000000000000000 0x20000000000000000000 := by
  exact walk_sound 71 _ _ _ _ 0x6438b2e7c79520846952641324247cc092e8cc2142888a42c4869f42343a4444c5a04894e8b4089194 0 (by decide +kernel) 77
private theorem h54 : ¬Fits 77 0x1ffffffffffffffffbc0 0x37fb0000000000000000 0x280a0000000000000000 0x20000000000000000000 := by
  exact walk_sound 71 _ _ _ _ 0x120e483a61220a194a68c97468058d3490c0e2e7cb08228068b2c645914c484954834aa424188902474c1312649224824c953e4c38c 0 (by decide +kernel) 77
private theorem h55 : ¬Fits 77 0x1ffffffffffffffffbc0 0x37fb0000000000000000 0x28000000000000000000 0x20080000000000000000 := by
  exact walk_sound 71 _ _ _ _ 0x111e94c204a4c68b2e3cc112c38619128d099183891130649100c4c98738889893e908901e48c1f1a3cc942e40f8e3658588 0 (by decide +kernel) 77
private theorem h56 : ¬Fits 77 0x1fffffffffffffffffc0 0x37fb0000000000000000 0x28000000000000000000 0x20000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h53
  · intro e0 bit; exact h54
  · intro e0 e1 bit; exact h55
private theorem h57 : ¬Fits 77 0x1fffffffffffffffffc0 0x37600000000000000000 0x29400000000000000000 0x20000000000000000000 := by
  exact walk_sound 72 _ _ _ _ 0x1f2834b972028b921e809a6162849f3638c951a2c9971e6930c1c243163234aa4142c816267d29234307063c7c7964644b903030895443470940546922a305952a38ba11c3048846546982e286174c3caa21c30493284c8242824b2214309944c68686324878d48446192e8868f1458d89209888e28584a042945862c8ca1e2a54e223434407 0 (by decide +kernel) 77
private theorem h58 : ¬Fits 77 0x1efffffffffffffffec0 0x37776000000000000000 0x28000000000000000028 0x21000000000000000000 := by
  exact walk_sound 70 _ _ _ _ 0x9a32629110241c817327480e1244e981854986145120c267d0061a64c9424552980e94b0b 0 (by decide +kernel) 77
private theorem h59 : ¬Fits 77 0x1efffffffffffffffec0 0x37600000000000000000 0x28280000000000000028 0x21000000000000000000 := by
  exact walk_sound 70 _ _ _ _ 0x1f36812151c7c590323051f243ca241e285a42c2901518190931e4cb8f14509863c8518b2e34f0e0c309a41e7930c129098e2c8870c2c8d28d2a3912340989941c30e101a38b09369488c14447242a60494243c6144a3ca111e549a53030507 0 (by decide +kernel) 77
private theorem h60 : ¬Fits 77 0x1efffffffffffffffec0 0x37600000000000000000 0x28000000000000000028 0x21210000000000000000 := by
  exact walk_sound 70 _ _ _ _ 0x58fa42078699228cb8c465080a484c511424c607225c5133c4460b4c607134a444a04a4cc9c4234586 0 (by decide +kernel) 77
private theorem h61 : ¬Fits 77 0x1effffffffffffffffc0 0x37600000000000000000 0x28000000000000000028 0x21000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h58
  · intro e0 bit; exact h59
  · intro e0 e1 bit; exact h60
private theorem h62 : ¬Fits 77 0x1fffffffffffffffffc0 0x37600000000000000000 0x28000000000000000000 0x21000000000000000000 := by
  apply split (p:=72) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h61
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h63 : ¬Fits 77 0x1fffffffffffffffffe0 0x37600000000000000000 0x28000000000000000000 0x20000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h56
  · intro e0 bit; exact h57
  · intro e0 e1 bit; exact h62
private theorem h64 : ¬Fits 77 0x1d7fffffffffffffff20 0x36fdb000000000000000 0x2a800000000000000000 0x20000000000000000050 := by
  exact walk_sound 69 _ _ _ _ 0x1c2640a191420aa51c24a971430c122044ca326242a43c34e0f4834893308450c32888173884b14348890b 0 (by decide +kernel) 77
private theorem h65 : ¬Fits 77 0x1d7fffffffffffffff20 0x36d80000000000000000 0x2ad50000000000000000 0x20000000000000000050 := by
  exact walk_sound 69 _ _ _ _ 0x165c7973c3c6221648b8c2850605106118c2690c9036348903e3c58a1c88a133a944112640a1e1628689 0 (by decide +kernel) 77
private theorem h66 : ¬Fits 77 0x1d7fffffffffffffff20 0x36d80000000000000000 0x2a800000000000000000 0x20400000000000000050 := by
  exact walk_sound 69 _ _ _ _ 0x85026424c794302c5212e391961e7470b1490a0a2a8470b1248a8f3c5908b128451d243caa61a2cda51e9460a107c80d2c3cb12144930d122d0a5226860f349060e2e4c6141e506a14c40405 0 (by decide +kernel) 77
private theorem h67 : ¬Fits 77 0x1d7fffffffffffffffa0 0x36d80000000000000000 0x2a800000000000000000 0x20000000000000000050 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h64
  · intro e0 bit; exact h65
  · intro e0 e1 bit; exact h66
private theorem h68 : ¬Fits 77 0x1dffffffffffffffffa0 0x36d80000000000000000 0x2a800000000000000000 0x20000000000000000010 := by
  apply split (p:=71) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h67
private theorem h69 : ¬Fits 77 0x1dffffffffffffffffa0 0x36000000000000000000 0x2aaa0000000000000000 0x20000000000000000010 := by
  exact walk_sound 71 _ _ _ _ 0x95215262c6132c28a1f163849a1e411981464b8d482860736607121e384944c386112830c204894994124ca0916403853a5859c3034498483d1a01a3049a3a6cb99163d19732904a23c64e15489488d3094a102434c0b0a610a22c2cd923e4cc142a70e941424b261438a054a28395267468b36852962660ba21424608 0 (by decide +kernel) 77
private theorem h70 : ¬Fits 77 0x1d7fffffffffffffff80 0x3600000000000000006c 0x2bd40000000000000000 0x20800000000000000010 := by
  exact walk_sound 69 _ _ _ _ 0x131248951171a7c910147cc8e365470a107098e1a6051344346232028b133c4451e26846881624b901e5c6961a6088e107130f489451130206981c412981264b091a6490814313171870b892854424323d194105cb0c1454b8d245c8141e304174c20b221a24587 0 (by decide +kernel) 77
private theorem h71 : ¬Fits 77 0x1d7fffffffffffffff80 0x3600000000000000006c 0x2a800000000000000000 0x21840000000000000010 := by
  exact walk_sound 69 _ _ _ _ 0x251e411a630347981688a0e4c44908189098f266c7082650811463c40a445069528405a2343cb212028409169119718988901e6090c143c88c283868924586a3162842146990951a98a8d109088d3098608167088d32587152694521222c487 0 (by decide +kernel) 77
private theorem h72 : ¬Fits 77 0x1d7fffffffffffffffa0 0x3600000000000000006c 0x2a800000000000000000 0x20800000000000000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h70
  · intro e0 e1 bit; exact h71
private theorem h73 : ¬Fits 77 0x1dffffffffffffffffa0 0x36000000000000000000 0x2a800000000000000000 0x20800000000000000010 := by
  apply split (p:=71) (by decide)
  · intro bit; exact h72
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h74 : ¬Fits 77 0x1dffffffffffffffffe0 0x36000000000000000000 0x2a800000000000000000 0x20000000000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h68
  · intro e0 bit; exact h69
  · intro e0 e1 bit; exact h73
private theorem h75 : ¬Fits 77 0x1fffffffffffffffffe0 0x36000000000000000000 0x2a800000000000000000 0x20000000000000000000 := by
  apply split (p:=73) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h74
private theorem h76 : ¬Fits 77 0x1dffffffffffffffff80 0x37fec000000000000000 0x28000000000000000014 0x22000000000000000000 := by
  exact walk_sound 70 _ _ _ _ 0x7a13a4cc0e2660792203048d2c3c7141e4881d1c304132c34fa1267cb082a60f921c44d132838f9b30649152c206091a591892c492932c4c9101284a0a 0 (by decide +kernel) 77
private theorem h77 : ¬Fits 77 0x1dffffffffffffffff80 0x37b00000000000000000 0x28a00000000000000014 0x22000000000000000000 := by
  exact walk_sound 70 _ _ _ _ 0x1c90a0b28646113c34589224ca9f1624c13228c6a032912932050619489499c2444f923a3880a3c5c69320287112830d241a2c3981c448121c30a98166888d0e54b98165851c203099a2a30b0a2e7c3a04a38488 0 (by decide +kernel) 77
private theorem h78 : ¬Fits 77 0x1dffffffffffffffff80 0x37b00000000000000000 0x28000000000000000014 0x22880000000000000000 := by
  exact walk_sound 70 _ _ _ _ 0x1c327d1951890b8f1050c0e1678a0d2e2ca181a6888b101cf9f18443a22c3d196165488f2844f8e161c7a0202c526263c91e2234b0b28310a0141cfa42c351974c305252c450124628587104ce0b3e8c89e185ce1218407953034d2024308982a309193428409 0 (by decide +kernel) 77
private theorem h79 : ¬Fits 77 0x1dffffffffffffffffc0 0x37b00000000000000000 0x28000000000000000014 0x22000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h76
  · intro e0 bit; exact h77
  · intro e0 e1 bit; exact h78
private theorem h80 : ¬Fits 77 0x1dffffffffffffffff40 0x366c0000000000000000 0x29400000000000000014 0x22000000000000000000 := by
  exact walk_sound 70 _ _ _ _ 0x8891d4890994382c4922e30aa4162450b265c6934c2c4972c504a21e284254c4870a48506113c3c50b3038998189849224386a5142c421302cb901630a94144d00d1620d131c4080d1658fa618289941e4d28e4848486 0 (by decide +kernel) 77
private theorem h81 : ¬Fits 77 0x1dffffffffffffffff40 0x36000000000000000000 0x29528000000000000014 0x22000000000000000000 := by
  exact walk_sound 70 _ _ _ _ 0x90b8e2e34917165520b1418aa42e28813483058946587190c5118c1a3d21344988902898b0c266889e2018689425c5932e2c6142234a9e1c30488 0 (by decide +kernel) 77
private theorem h82 : ¬Fits 77 0x1dffffffffffffffff40 0x36000000000000000000 0x29400000000000000014 0x22440000000000000000 := by
  exact walk_sound 70 _ _ _ _ 0x4c88913188470c322c81c1a40c8b2c448172230409425c59626247143030a1e222440a4249225306868b2640716483848a285479448344942c392231628406 0 (by decide +kernel) 77
private theorem h83 : ¬Fits 77 0x1dffffffffffffffffc0 0x36000000000000000000 0x29400000000000000014 0x22000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h80
  · intro e0 bit; exact h81
  · intro e0 e1 bit; exact h82
private theorem h84 : ¬Fits 77 0x1dffffffffffffffffc0 0x36000000000000000000 0x28000000000000000014 0x23100000000000000000 := by
  exact walk_sound 71 _ _ _ _ 0x23482cb181a80e1c4690c8d4860c1e14305a0203c91f203072648585932e4878a302c90f3e3869120309a41e3838838448171a5888c2c8058a0e58999202cba43660a1b322cd991c284064c506932c2c40b344499c1c3050e343cb984a285a23438aa41a2cba5168d1200c288241a5cb9c1828ca51e20389 0 (by decide +kernel) 77
private theorem h85 : ¬Fits 77 0x1dffffffffffffffffe0 0x36000000000000000000 0x28000000000000000014 0x22000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h79
  · intro e0 bit; exact h83
  · intro e0 e1 bit; exact h84
private theorem h86 : ¬Fits 77 0x1fffffffffffffffffe0 0x36000000000000000000 0x28000000000000000000 0x22000000000000000000 := by
  apply split (p:=73) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h85
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h87 : ¬Fits 77 0x1ffffffffffffffffff0 0x36000000000000000000 0x28000000000000000000 0x20000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h63
  · intro e0 bit; exact h75
  · intro e0 e1 bit; exact h86
private theorem h88 : ¬Fits 77 0x1effffffffffffffff90 0x31c60000000000000000 0x2d000000000000000000 0x20000000000000000020 := by
  exact walk_sound 71 _ _ _ _ 0x465861532345152c34c261a284a316406a31c3ca231a9128b12213161850c91104cb13463868b4a507a52e40412203cd9f4c2c618329450b445c8961e2c4152c90d0d121099d205d1122e2c4184660b0b2a38a161424b941e209173a5c98b207c699442848c326499312447112248b1c34644884278992208068e246ca154630491424cb9c4238587 0 (by decide +kernel) 77
private theorem h89 : ¬Fits 77 0x1effffffffffffffff90 0x31800000000000000000 0x2db40000000000000000 0x20000000000000000020 := by
  exact walk_sound 71 _ _ _ _ 0x23242d3181c10a191a7490c3a48596181049f2048a971c10a211c247a51628f192254ca31a246164664a232640b26182c5073e4c716282c395263cfa3421c6122e846104274b9146707144c3898d3480f8f3a5070e2a3cc872c686160e292962634c1d402c488 0 (by decide +kernel) 77
private theorem h90 : ¬Fits 77 0x1e7fffffffffffffff80 0x33980000000000000000 0x2d00000000000000005a 0x20800000000000000020 := by
  exact walk_sound 69 _ _ _ _ 0x13213a2c8931288a8c1a7498f4c5c5953e545891a545931a2c60a2a54712144528b463100a1288a8f324c48a2e946224c285882a8c6a4444878c40586124c2c68920546954a344114a6128c1228a8d22545172698788186091030348951e5531010288a62c44a8e4648587 0 (by decide +kernel) 77
private theorem h91 : ¬Fits 77 0x1e7fffffffffffffff80 0x31800000000000000000 0x2d00000000000000005a 0x22880000000000000022 := by
  exact walk_sound 69 _ _ _ _ 0x1324446078b223c68926544104824694322cda61e247223430c8e485081840386072a604134c8111a2040a8f10384a62438b16123099a184530f1220b161c5928d1254ca3282038a 0 (by decide +kernel) 77
private theorem h92 : ¬Fits 77 0x1e7fffffffffffffff90 0x31800000000000000000 0x2d00000000000000005a 0x20800000000000000020 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h90
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h91
private theorem h93 : ¬Fits 77 0x1effffffffffffffff90 0x31800000000000000000 0x2d000000000000000000 0x20800000000000000020 := by
  apply split (p:=71) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h92
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h94 : ¬Fits 77 0x1effffffffffffffffd0 0x31800000000000000000 0x2d000000000000000000 0x20000000000000000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h88
  · intro e0 bit; exact h89
  · intro e0 e1 bit; exact h93
private theorem h95 : ¬Fits 77 0x1fffffffffffffffffd0 0x31800000000000000000 0x2d000000000000000000 0x20000000000000000000 := by
  apply split (p:=72) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h94
private theorem h96 : ¬Fits 77 0x1fffffffffffffffff50 0x30600000000000000000 0x2d680000000000000000 0x20000000000000000000 := by
  exact walk_sound 72 _ _ _ _ 0xd131c60b062a7c90c286d124245879112345933a8128c2e80a943084a8b2658f0b24291951a5090e085130d14509201630ba61a28a15282cc1e3e282064448ca23468c861a8ce9120647a32288c1b4028488 0 (by decide +kernel) 77
private theorem h97 : ¬Fits 77 0x1fffffffffffffffff50 0x30000000000000000000 0x2d7ad000000000000000 0x20000000000000000000 := by
  exact walk_sound 72 _ _ _ _ 0x306cc8b3260d0418905923c75009429501728482112034d101e80f1f2e5921636350a12844c0a4a2479e2874e0b3240d1f1054a0b0c5459a4898c094c24b9e3e4078e 0 (by decide +kernel) 77
private theorem h98 : ¬Fits 77 0x1fffffffffffffffff50 0x30000000000000000000 0x2d680000000000000000 0x20400000000000000000 := by
  exact walk_sound 72 _ _ _ _ 0x2a90c1e2c40f97103ce912058789462cc11264d00d1848e98124ce8d1859116108840c167ca8e2a2498c168068c3e58a89347868b101051f2a40f971e58b1e203c42318608973a91017165c98d1848915188529824447202c30a1f1c352982c6870d0828486 0 (by decide +kernel) 77
private theorem h99 : ¬Fits 77 0x1fffffffffffffffffd0 0x30000000000000000000 0x2d680000000000000000 0x20000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h96
  · intro e0 bit; exact h97
  · intro e0 e1 bit; exact h98
private theorem h100 : ¬Fits 77 0x1effffffffffffffff80 0x30c00000000000000030 0x2fd00000000000000000 0x21000000000000000000 := by
  exact walk_sound 70 _ _ _ _ 0x101a1654b0c3658512403840d285098d3c951152c2c7a528409171a9860b1284b0d269858e4694b1414388991638d921420b0d26309211a21315185d1881648f8e30484201a28487 0 (by decide +kernel) 77
private theorem h101 : ¬Fits 77 0x1effffffffffffffff80 0x30000000000000000030 0x2fff4000000000000000 0x21000000000000000000 := by
  exact walk_sound 70 _ _ _ _ 0x1c8490c244c6883a60c1d1e3849c3060996368c7962a40a19228c6084688d9c4c60a881a588160e4c39e1a3058a 0 (by decide +kernel) 77
private theorem h102 : ¬Fits 77 0x1effffffffffffffff80 0x30000000000000000030 0x2fd00000000000000000 0x21840000000000000000 := by
  exact walk_sound 70 _ _ _ _ 0x1236909151870d0e44507871a3cb8c2e5050d1074b8d1664a0e28987983850aa616291163e7461332289951c2cb8d3a446242630aa6142c4144c3cc15422d1141a3d00c2278a0c24506a33260f9e1620389 0 (by decide +kernel) 77
private theorem h103 : ¬Fits 77 0x1effffffffffffffffc0 0x30000000000000000030 0x2fd00000000000000000 0x21000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h100
  · intro e0 bit; exact h101
  · intro e0 e1 bit; exact h102
private theorem h104 : ¬Fits 77 0x1effffffffffffffffc0 0x30000000000000000030 0x2d000000000000000000 0x23100000000000000000 := by
  exact walk_sound 71 _ _ _ _ 0x213a8c81e265cd0e3a3c81e22312141658d15185898b3a8d28b0e2069a3434b111c28a18286880c164ca90308089d18551161c509862c8c587143442328792a3283c41b2038a95102c3971844a8e2c8c79948343881490a0e30312182a8c70a16588251e2899a164110c10692201a1c309 0 (by decide +kernel) 77
private theorem h105 : ¬Fits 77 0x1effffffffffffffffd0 0x30000000000000000030 0x2d000000000000000000 0x21000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h103
  · intro e0 e1 bit; exact h104
private theorem h106 : ¬Fits 77 0x1fffffffffffffffffd0 0x30000000000000000000 0x2d000000000000000000 0x21000000000000000000 := by
  apply split (p:=72) (by decide)
  · intro bit; exact h105
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h107 : ¬Fits 77 0x1ffffffffffffffffff0 0x30000000000000000000 0x2d000000000000000000 0x20000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h95
  · intro e0 bit; exact h99
  · intro e0 e1 bit; exact h106
private theorem h108 : ¬Fits 77 0x1fffffffffffffffff80 0x33de6000000000000000 0x28000000000000000000 0x24000000000000000000 := by
  exact walk_sound 71 _ _ _ _ 0xf4a98b0d303ce911c20a141e5c98b104cc26182839a28348911a30816226080e0e58ba62c28c1c402c413248c89238287261e348a34c4c5204290809 0 (by decide +kernel) 77
private theorem h109 : ¬Fits 77 0x1fffffffffffffffff80 0x33980000000000000000 0x28a00000000000000000 0x24000000000000000000 := by
  exact walk_sound 71 _ _ _ _ 0xfa24c746122c24a97122c8911a5120d122879a2050a0c164d20d2e40f8d128130c142090c2838c13428498c2c4c60814647102c2cb0d48286093e544981458aa51634b12125908e164c7951868b1a3234407 0 (by decide +kernel) 77
private theorem h110 : ¬Fits 77 0x1fffffffffffffffff80 0x33980000000000000000 0x28000000000000000000 0x24900000000000000000 := by
  exact walk_sound 71 _ _ _ _ 0x61120283051a1a40911182c4a3223ca261c2c418263871c1650616203450f4c44b933c305254840487 0 (by decide +kernel) 77
private theorem h111 : ¬Fits 77 0x1fffffffffffffffffc0 0x33980000000000000000 0x28000000000000000000 0x24000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h108
  · intro e0 bit; exact h109
  · intro e0 e1 bit; exact h110
private theorem h112 : ¬Fits 77 0x1effffffffffffffff40 0x33660000000000000000 0x29400000000000000000 0x24000000000000000024 := by
  exact walk_sound 70 _ _ _ _ 0x2546689131450a941a30a991c5130c145488c2688f0b0c24e9428185a62e2ca141624a961c6d30f14309941255111165091128847090c60c101e8c611345071a344c688 0 (by decide +kernel) 77
private theorem h113 : ¬Fits 77 0x1effffffffffffffff40 0x33000000000000000000 0x29528000000000000000 0x24000000000000000024 := by
  exact walk_sound 70 _ _ _ _ 0x9a12620b942034b941468a0f0c5510c102c9971a5120d143ca1a30589a330347982498786102ce191c60a08146461a2228aa61818589 0 (by decide +kernel) 77
private theorem h114 : ¬Fits 77 0x1effffffffffffffff40 0x33000000000000000000 0x29400000000000000000 0x24480000000000000024 := by
  exact walk_sound 70 _ _ _ _ 0x88c9b2c38b0c2e587084a5c713244440b445079520345173430c241e2c4212038a901e30c95224d310102c4a51c60613282c92220304153438ca21c20da23250493343089e1634506 0 (by decide +kernel) 77
private theorem h115 : ¬Fits 77 0x1effffffffffffffffc0 0x33000000000000000000 0x29400000000000000000 0x24000000000000000024 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h112
  · intro e0 bit; exact h113
  · intro e0 e1 bit; exact h114
private theorem h116 : ¬Fits 77 0x1fffffffffffffffffc0 0x33000000000000000000 0x29400000000000000000 0x24000000000000000000 := by
  apply split (p:=72) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h115
private theorem h117 : ¬Fits 77 0x1fffffffffffffffffc0 0x33000000000000000000 0x28000000000000000000 0x25200000000000000000 := by
  exact walk_sound 72 _ _ _ _ 0x4131f2050b912e18c942c8871618549111294d911c55025123031c2e38c941828819209870916951971a191951c44b0b0c246122a34ca01c552890c2c5222438a8c323cb911624a121c811a1264c60f4094a150c2c9a51c305074c5869224405262044b151a28a0c4c3848722587983e4059e4c506971c403934c2caa2181c49520949a52828308 0 (by decide +kernel) 77
private theorem h118 : ¬Fits 77 0x1fffffffffffffffffe0 0x33000000000000000000 0x28000000000000000000 0x24000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h111
  · intro e0 bit; exact h116
  · intro e0 e1 bit; exact h117
private theorem h119 : ¬Fits 77 0x1f7fffffffffffffff20 0x30e18000000000000000 0x2a800000000000000000 0x24000000000000000048 := by
  exact walk_sound 70 _ _ _ _ 0x489498c244c4972c3c28a42607134a506964031305122ce961c5c50e2e3c89b202459d223c9a1202891220985890a58b0c22807092a4459c1c3051922288963440688 0 (by decide +kernel) 77
private theorem h120 : ¬Fits 77 0x1f7fffffffffffffff20 0x30c00000000000000000 0x2ad50000000000000000 0x24000000000000000048 := by
  exact walk_sound 70 _ _ _ _ 0x120d2a2cb111e304942c34b1f18910260a2c5201e40a0c344068a3278a162a50591384060e48645932c286122630b1d402c488 0 (by decide +kernel) 77
private theorem h121 : ¬Fits 77 0x1f7fffffffffffffff20 0x30c00000000000000000 0x2a800000000000000000 0x24480000000000000048 := by
  exact walk_sound 70 _ _ _ _ 0x88d172e4919b182cd161c3ca8c309470b1280a8d2e54709423c917483c70b4860619222c5162c30c251a2c4884848517263c6222e3091b203449f482ca0c2258594282c4a42e4071728847261e28405 0 (by decide +kernel) 77
private theorem h122 : ¬Fits 77 0x1f7fffffffffffffffa0 0x30c00000000000000000 0x2a800000000000000000 0x24000000000000000048 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h119
  · intro e0 bit; exact h120
  · intro e0 e1 bit; exact h121
private theorem h123 : ¬Fits 77 0x1fffffffffffffffffa0 0x30c00000000000000000 0x2a800000000000000000 0x24000000000000000000 := by
  apply split (p:=71) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h122
private theorem h124 : ¬Fits 77 0x1fffffffffffffffffa0 0x30000000000000000000 0x2aaa0000000000000000 0x24000000000000000000 := by
  exact walk_sound 72 _ _ _ _ 0xba3245078c26587133a3c60b227071228406152c8d0131a48a080a3c50940448162c8458e2e708932a60d1a1a48a93125890924788081430c1c3e3c6182a7c715282c68f464c698226470a1820a21323498826385172a6058f402d30a1824287 0 (by decide +kernel) 77
private theorem h125 : ¬Fits 77 0x1fffffffffffffffffa0 0x30000000000000000000 0x2a800000000000000000 0x24900000000000000000 := by
  exact walk_sound 72 _ _ _ _ 0x7481d3668f0f206ca921888c8c1c4c5954c283891a512941a509951c24a941858a251a2839f48685962088a0f288470c1298c0a328880b224c5143c6c5890e20aa6282c59234304a0283c91b2034516184098a2c8470b322921f183cc8b2224405 0 (by decide +kernel) 77
private theorem h126 : ¬Fits 77 0x1fffffffffffffffffe0 0x30000000000000000000 0x2a800000000000000000 0x24000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h123
  · intro e0 bit; exact h124
  · intro e0 e1 bit; exact h125
private theorem h127 : ¬Fits 77 0x1fffffffffffffffff60 0x30600000000000000000 0x28000000000000000000 0x26400000000000000000 := by
  exact walk_sound 72 _ _ _ _ 0x952223e38c892a5468f485871720747091619215204c496202c6a2244c61d1e2cb0f2c5918c121841c2a809961834a8f1c4ce9e1a2cda1445898a1898a8c369058d1290b0a209078b344090f364861642288a41e9860d1088c9038906893e4c795443c50e4640b9f1424417208c89e2c2c305 0 (by decide +kernel) 77
private theorem h128 : ¬Fits 77 0x1fffffffffffffffff60 0x30000000000000000000 0x28500000000000000000 0x26400000000000000000 := by
  exact walk_sound 72 _ _ _ _ 0x154c6509a1e505113e587931840509444471a2638510243cc9f18284883090a0f2e5d18f1c50a102c6868d20510951650a0a18388a22888b1518393161c5118e1624f131a48c8b124cd0c369860b1414406 0 (by decide +kernel) 77
private theorem h129 : ¬Fits 77 0x1fffffffffffffffff60 0x30000000000000000000 0x28000000000000000000 0x264c8000000000000000 := by
  exact walk_sound 72 _ _ _ _ 0x546202074fa14058aa20c8519e22602a64a8caa426253262450d222c30b142c30590463ca942c4c61e2670b201a185892271326204448c184c914222459e2440993242c897204cda6162440a 0 (by decide +kernel) 77
private theorem h130 : ¬Fits 77 0x1fffffffffffffffffe0 0x30000000000000000000 0x28000000000000000000 0x26400000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h127
  · intro e0 bit; exact h128
  · intro e0 e1 bit; exact h129
private theorem h131 : ¬Fits 77 0x1ffffffffffffffffff0 0x30000000000000000000 0x28000000000000000000 0x24000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h118
  · intro e0 bit; exact h126
  · intro e0 e1 bit; exact h130
private theorem h132 : ¬Fits 77 0x1ffffffffffffffffff8 0x30000000000000000000 0x28000000000000000000 0x20000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h87
  · intro e0 bit; exact h107
  · intro e0 e1 bit; exact h131
private theorem h133 : ¬Fits 77 0x1ffffffffffffffffffc 0x30000000000000000000 0x20000000000000000000 0x20000000000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h52
  · intro e0 bit; exact h132
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h134 : ¬Fits 77 0x1ffffffffffffffffffe 0x20000000000000000000 0x20000000000000000000 0x20000000000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h133
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬TargetSums.Avoidable 77 3 := initial h134
end KG77At77

namespace KB77
theorem forced_77 : ¬TargetSums.Avoidable 77 3 := KG77At77.result
end KB77


theorem TargetSums.composite_77 : TargetSums.composite_77.Statement := KB77.forced_77
