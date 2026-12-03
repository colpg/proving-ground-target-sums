import TargetSums.Statements

namespace KS75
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
end KS75

namespace KS75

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

end KS75

namespace KS75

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
end KS75

namespace KG75At75
open KS75
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 75 0x7ffffffffffffffefb0 0xffffff8000000000000 0x8000000000000000000 0x8000000000000000000 := by
  exact walk_sound 70 _ _ _ _ 0x8450d40212951a94f0e203c9921264a1e4a102874a749900e908252c4c909283c99f1c385a02668725482c9114424205223d2882c64e13208c2190a24b0b1a84e970e1c5a2105c20b2210511467cd98 0 (by decide +kernel) 75
private theorem h1 : ¬Fits 75 0x7ffffffffffffffefb0 0xfff8000000000000000 0x8008000000000000000 0x8000000000000000000 := by
  exact walk_sound 70 _ _ _ _ 0x1b362099224508141a64ea23c6d09c4a544a020552a04a84f8f105cd944680b1b224910e0a64a92463c292304c2072894a913650491344cd921028893224c695467038944449113a60e0d3080a17308c8952440aa02624997347480f3250e120e2071e2894b932a7c8874a54f16224099c2a24d0e4420a961a90497248121f345050b 0 (by decide +kernel) 75
private theorem h2 : ¬Fits 75 0x7ffffffffffffffffb0 0xfff8000000000000000 0x8000000000000000000 0x8000000000000000000 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h1
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h3 : ¬Fits 75 0x7dfffffffffffffff80 0xffff000000000000000 0x8200000000000000000 0x8000000000000000040 := by
  exact walk_sound 68 _ _ _ _ 0xd214490aa2163d0151e40722142c98a482c6952634c99222c3952c811131a3490a287c78e205051926848073a5cba426292122a6c6883e206183054a902c944143244f8e1e1c58a1a9439e1a6c7a40e84411302d297324460b16292873c90797424119b1a8cc153654da21670b9d4484909 0 (by decide +kernel) 75
private theorem h4 : ¬Fits 75 0x7dfffffffffffffff80 0xfff0000000000000000 0x8a20000000000000000 0x8000000000000000040 := by
  exact walk_sound 68 _ _ _ _ 0x212838a9322209161850e8d105ca094a4491420247072654414422039444507112a5888e245080b484c98932907082458aa3221c6122a6cb151e74990204889a3a5858a 0 (by decide +kernel) 75
private theorem h5 : ¬Fits 75 0x7dfffffffffffffff80 0xfff0000000000000000 0x8200000000000000000 0x8800000000000000044 := by
  exact walk_sound 68 _ _ _ _ 0x384cc082c411233c60688245860a38546952c406092054494403c4103024ca01230c102680a0a16851161c2cb151628a941460a8c188450b1050a0a425099b1e2841a22809942c305931e40a1d423448d328918d384858f247ca081654b232028699449469a2444816142ca9636907081e348162664b142e60607 0 (by decide +kernel) 75
private theorem h6 : ¬Fits 75 0x7dfffffffffffffff90 0xfff0000000000000000 0x8200000000000000000 0x8000000000000000040 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h3
  · intro e0 bit; exact h4
  · intro e0 e1 bit; exact h5
private theorem h7 : ¬Fits 75 0x7dfffffffffffffff90 0xfe00000000000000000 0x8610000000000000000 0x8000000000000000040 := by
  exact walk_sound 69 _ _ _ _ 0x12a2203850a2454609405469a124490c1420b151e58515443c4161e409a21a8c40a121ca221c38b8c1e8070d4058a95368518a40312251c1c41f4894e114880b104054818342889b1c2049532288a21820b131250d1f1a1cc153a5cf1c1e50a0d264520c0e4c98728807091a58b9c24210922a6d1151e5c91e4624ca0282820b 0 (by decide +kernel) 75
private theorem h8 : ¬Fits 75 0x79fffffffffffffff80 0xffe0000000000000000 0x8200000000000000020 0x8400000000000000042 := by
  exact walk_sound 67 _ _ _ _ 0x810a5164c812104c7a416203981a4c40e48547122a344162438a211820393321cd173084789405471216447882e58794188459a2e384201c4489d202c40738488141c4c81e464cc8b1e5cb8d2a3089d202c49f2630aa51034d0f284108f1250d972c7070a 0 (by decide +kernel) 75
private theorem h9 : ¬Fits 75 0x79fffffffffffffff80 0xfe00000000000000000 0x8a20000000000000022 0x8400000000000000042 := by
  exact walk_sound 67 _ _ _ _ 0x10a5483ca8b0e7c90d28445871070592204c414168840e127c88c2a4840d404898c2068a17163c98f166520b1238e12205528e105cc082a8080c0e6498e2a9460f2494815424458a 0 (by decide +kernel) 75
private theorem h10 : ¬Fits 75 0x79fffffffffffffff80 0xfe00000000000000000 0x8200000000000000020 0x8c40000000000000046 := by
  exact walk_sound 67 _ _ _ _ 0x511a23c687a3342859224389954a2038d3434814262840f2c2c818242038c484c69330345932834c8c202c50826506114a3c5184448fa1483c88c101d1951a8cb0e2e4c6883495095165890c105898b248858c0e3c7932c2c90d4a40509 0 (by decide +kernel) 75
private theorem h11 : ¬Fits 75 0x79fffffffffffffff90 0xfe00000000000000000 0x8200000000000000020 0x8400000000000000042 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h8
  · intro e0 bit; exact h9
  · intro e0 e1 bit; exact h10
private theorem h12 : ¬Fits 75 0x7dfffffffffffffff90 0xfe00000000000000000 0x8200000000000000000 0x8400000000000000042 := by
  apply split (p:=70) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h11
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h13 : ¬Fits 75 0x7dfffffffffffffffb0 0xfe00000000000000000 0x8200000000000000000 0x8000000000000000040 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h6
  · intro e0 bit; exact h7
  · intro e0 e1 bit; exact h12
private theorem h14 : ¬Fits 75 0x7ffffffffffffffffb0 0xfe00000000000000000 0x8200000000000000000 0x8000000000000000000 := by
  apply split (p:=69) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h13
private theorem h15 : ¬Fits 75 0x7fffffffffffffffff0 0xfe00000000000000000 0x8000000000000000000 0x8000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h2
  · intro e0 bit; exact h14
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h16 : ¬Fits 75 0x6ffffffffffffffff60 0xfffe000000000000000 0x9000000000000000000 0x8000000000000000008 := by
  exact walk_sound 69 _ _ _ _ 0x425469330345151a4cc1c26402912830ca322189951448d9e18648921e6118c38504883a24e952830f21184ce112a4ca092e945181254a1844347142a8d2922a4110e3884f933650e9c3c94d193a407221c70b0b 0 (by decide +kernel) 75
private theorem h17 : ¬Fits 75 0x6efffffffffffffff20 0xfffc000000000000000 0x9120000000000000000 0x8000000000000000088 := by
  exact walk_sound 67 _ _ _ _ 0x17343d18f3c3cb9e2834a232a2ca9d1c8c9a10a24b131e78b952c7c60a 0 (by decide +kernel) 75
private theorem h18 : ¬Fits 75 0x6efffffffffffffff20 0xff00000000000000000 0x9364800000000000000 0x8000000000000000088 := by
  exact walk_sound 67 _ _ _ _ 0x1a4c7952a40591202cba41628414343889f2030a222c4440526684122c20292402d18514389213e609962430b242e34a1f4234809 0 (by decide +kernel) 75
private theorem h19 : ¬Fits 75 0x6efffffffffffffff20 0xff00000000000000000 0x9120000000000000000 0x820000000000000008a := by
  exact walk_sound 67 _ _ _ _ 0xfa04a80e0f3c4c88a204c5143e406194a304991c407a42434b8e1a5110b122849418747891664893127ce8b1421117128d2921430a211a8858e2860714483c68e287cb903438898463848a46487942a3451b3048c8f182441d30306912c80a0c2844c141c2cf952e24ba41620e132634c1d3e30505 0 (by decide +kernel) 75
private theorem h20 : ¬Fits 75 0x6efffffffffffffff60 0xff00000000000000000 0x9120000000000000000 0x8000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h17
  · intro e0 bit; exact h18
  · intro e0 e1 bit; exact h19
private theorem h21 : ¬Fits 75 0x6ffffffffffffffff60 0xff00000000000000000 0x9120000000000000000 0x8000000000000000008 := by
  apply split (p:=68) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h20
private theorem h22 : ¬Fits 75 0x6efffffffffffffff20 0xfffc000000000000000 0x9000000000000000090 0x8100000000000000008 := by
  exact walk_sound 67 _ _ _ _ 0x2a50f1020346132240a213a304a346605981c28718202468b3038b2014308941648f8e126499f343441c3024b8c265928f105c69124545192464e8e2e4cd994058585 0 (by decide +kernel) 75
private theorem h23 : ¬Fits 75 0x6efffffffffffffff20 0xff00000000000000000 0x9240000000000000092 0x8100000000000000008 := by
  exact walk_sound 67 _ _ _ _ 0x4844b16342879f223498f182841f2434b9214209211a8520a166888f2a4440a26592901824f94384c90b4828a131a5128d142928e16251111860f8e1a450124848a8a1a5c88e2a588092e507252e3cc174a38488248c51f409511524205962e28a21162061d2e38b211434914145090b1058a213030485 0 (by decide +kernel) 75
private theorem h24 : ¬Fits 75 0x6efffffffffffffff20 0xff00000000000000000 0x9000000000000000090 0x8304000000000000008 := by
  exact walk_sound 67 _ _ _ _ 0x423c991264129b163c7911c70a222e4470d4a5061546405942238c1344305882684d102a3ca0b3a4468a 0 (by decide +kernel) 75
private theorem h25 : ¬Fits 75 0x6efffffffffffffff60 0xff00000000000000000 0x9000000000000000090 0x8100000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h22
  · intro e0 bit; exact h23
  · intro e0 e1 bit; exact h24
private theorem h26 : ¬Fits 75 0x6ffffffffffffffff60 0xff00000000000000000 0x9000000000000000000 0x8100000000000000008 := by
  apply split (p:=68) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h25
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h27 : ¬Fits 75 0x6ffffffffffffffffe0 0xff00000000000000000 0x9000000000000000000 0x8000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h16
  · intro e0 bit; exact h21
  · intro e0 e1 bit; exact h26
private theorem h28 : ¬Fits 75 0x6efffffffffffffff40 0xf7ef000000000000000 0x9900000000000000000 0x8000000000000000088 := by
  exact walk_sound 67 _ _ _ _ 0xf131855190145488c288060b1094a0c2e8128a1a94b91402c41226350251e24f921e3d28d1490811208450d125088e34748883a7489e46944091e4c796264069c282cf1b405c606 0 (by decide +kernel) 75
private theorem h29 : ¬Fits 75 0x6efffffffffffffff40 0xf1e0000000000000000 0x9dc8000000000000000 0x8000000000000000088 := by
  exact walk_sound 67 _ _ _ _ 0xa231c652191e5c8902854908404c590302080b1e64b1f4a20609 0 (by decide +kernel) 75
private theorem h30 : ¬Fits 75 0x6efffffffffffffff40 0xf1e0000000000000000 0x9900000000000000000 0x840000000000000008c := by
  exact walk_sound 67 _ _ _ _ 0x8ce931a584a42c3c5a53034c141c24818164458d1821015164928e1240b8d1a8860b1018e8d205c41744345971e4c6102a8cc1716392141c2cb204a20609284c98c2a50ba0122c3241e392180c50a0b1040a97404c68a 0 (by decide +kernel) 75
private theorem h31 : ¬Fits 75 0x6efffffffffffffff60 0xf1e0000000000000000 0x9900000000000000000 0x8000000000000000088 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h28
  · intro e0 bit; exact h29
  · intro e0 e1 bit; exact h30
private theorem h32 : ¬Fits 75 0x6ffffffffffffffff60 0xf1e0000000000000000 0x9900000000000000000 0x8000000000000000008 := by
  apply split (p:=68) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h31
private theorem h33 : ¬Fits 75 0x6ffffffffffffffff60 0xf000000000000000000 0x9932000000000000000 0x8000000000000000008 := by
  exact walk_sound 69 _ _ _ _ 0x4449225226c908386891a3a484092c7079b384c4134248fa3442048a48448932438ba0429509d408c40e3a80b152e9112512211981a88c9814652a3101479a2034d984a3070b 0 (by decide +kernel) 75
private theorem h34 : ¬Fits 75 0x6ffffffffffffffff60 0xf000000000000000000 0x9900000000000000000 0x8100000000000000008 := by
  exact walk_sound 69 _ _ _ _ 0x252640a202c28a091e44d8d2848809425471622404942a3c9a2142440b464c517483c597125041346245163c346062a84b1b243c6951430c0f2464b0b1054795146518c1660ba3142c724205d08a10304961e38b8d2840788288cc164660694262110d1c2c305 0 (by decide +kernel) 75
private theorem h35 : ¬Fits 75 0x6ffffffffffffffffe0 0xf000000000000000000 0x9900000000000000000 0x8000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h32
  · intro e0 bit; exact h33
  · intro e0 e1 bit; exact h34
private theorem h36 : ¬Fits 75 0x6fffffffffffffffec0 0xf7f7800000000000000 0x9000000000000000000 0x8800000000000000008 := by
  exact walk_sound 68 _ _ _ _ 0x2c488122c307202470d8e0e2d21316586991e246132c30ba11a2431732589912894a8a 0 (by decide +kernel) 75
private theorem h37 : ¬Fits 75 0x6fffffffffffffffec0 0xf780000000000000000 0x9090000000000000000 0x8800000000000000008 := by
  exact walk_sound 68 _ _ _ _ 0x4a445932a304a52438c22182c51e2440c151230da21c4920b122830f3038a0c222c315488c68928905a14a449091a7090e4a6049828947061475189283ce0d122cb0f2c24fa01628c111e94c091c50c251a292951264e8f1464a1e2a2c307 0 (by decide +kernel) 75
private theorem h38 : ¬Fits 75 0x6fffffffffffffffec0 0xf780000000000000000 0x9000000000000000000 0x8888000000000000008 := by
  exact walk_sound 68 _ _ _ _ 0x2a9058d1e608212834a95162891516509091418919144c990123101e1e6470a404c7143c3c5894a447102a28614242ca201628a211a24f151c4ca151628a8d424108a18243234454721222c91f1c2830e223499d3e30487 0 (by decide +kernel) 75
private theorem h39 : ¬Fits 75 0x6ffffffffffffffffc0 0xf780000000000000000 0x9000000000000000000 0x8800000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h36
  · intro e0 bit; exact h37
  · intro e0 e1 bit; exact h38
private theorem h40 : ¬Fits 75 0x6ffffffffffffffffc0 0xf000000000000000000 0x9480000000000000000 0x8800000000000000008 := by
  exact walk_sound 69 _ _ _ _ 0x3e4cda03a48611244049f26350a222305174490a0c2e4d18d122831248447192a5c5062640796482830b0e7480f2c38c8a482c6172c84b181c58598221c5181e7c7062888607123509d4a90b8f1458a0f2a7868a163888c268868b2c5928b403c507429080e14506922c303952654713223128a0e2c8991850a890e5928c146ca112e58f8a0e30b932424ca5222c308 0 (by decide +kernel) 75
private theorem h41 : ¬Fits 75 0x6ffffffffffffffffc0 0xf000000000000000000 0x9000000000000000000 0x8c40000000000000008 := by
  exact walk_sound 69 _ _ _ _ 0x11192c610171c5cb0f16490951454a970e24618444890c164099316290901e48a0f146d2a4181c4a52a2c896243c5171448c0b266528b181c4232c80b134650593262c50932387941a5cb8c26647091420b921c545164a9060b2c48e0f164d2182a2440744952911894b082a5450d4250613485040a284c62224905080e68690206870f16506122a34a904a344222a34aa51820a25164910d4a30510262c8191458f8d10610a51c1c486 0 (by decide +kernel) 75
private theorem h42 : ¬Fits 75 0x6ffffffffffffffffe0 0xf000000000000000000 0x9000000000000000000 0x8800000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h39
  · intro e0 bit; exact h40
  · intro e0 e1 bit; exact h41
private theorem h43 : ¬Fits 75 0x6fffffffffffffffff0 0xf000000000000000000 0x9000000000000000000 0x8000000000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h27
  · intro e0 bit; exact h35
  · intro e0 e1 bit; exact h42
private theorem h44 : ¬Fits 75 0x7fffffffffffffffff0 0xf000000000000000000 0x9000000000000000000 0x8000000000000000000 := by
  apply split (p:=72) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h43
private theorem h45 : ¬Fits 75 0x7fffffffffffffffff8 0xf000000000000000000 0x8000000000000000000 0x8000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h15
  · intro e0 bit; exact h44
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h46 : ¬Fits 75 0x7ffffffffffffffffc0 0xdfec000000000000000 0xa000000000000000000 0x8000000000000000000 := by
  exact walk_sound 70 _ _ _ _ 0x223d1913c8490d16348941e5870c263909f3638917305c9100c448873a6c9893a90c0f2478f8d2e48a17207471b2c2c40d2435209104c910162cd943894f913688c0e265841242345962a2c8a324248172a8c9062a40915404c49a20884953e4c38c1a4489548945952241111464920d164d0a23e81096242cf8b12891894484a0a 0 (by decide +kernel) 75
private theorem h47 : ¬Fits 75 0x7ffffffffffffffffc0 0xdd80000000000000000 0xa500000000000000000 0x8000000000000000000 := by
  exact walk_sound 70 _ _ _ _ 0x12971a5d1901454c0f1e48f8b14250151c6478d1688a8f2a9060e12188971a4500a16590934648a0c1c186a21e5119820585112e58709425469224305953438aa01c30488424c6992e286124a3cd211c3049b264d28b2088909228450c265129a1a18c921e34a11185091e1a3c514262cc111c44b10365918b0c8d0941c5509d3434407 0 (by decide +kernel) 75
private theorem h48 : ¬Fits 75 0x7bffffffffffffffec0 0xdddd800000000000000 0xa000000000000000028 0x8400000000000000000 := by
  exact walk_sound 68 _ _ _ _ 0x4509214511120e64b9b483849d2030d1a0c28c184430c1c3c186992454d8c1c4c998127cb0b 0 (by decide +kernel) 75
private theorem h49 : ¬Fits 75 0x7bffffffffffffffec0 0xdd80000000000000000 0xa0a0000000000000028 0x8400000000000000000 := by
  exact walk_sound 68 _ _ _ _ 0xf233a8898e3a2c81218292101e4070f142d216144c6064244793423c511221908b282ce0e0c307111e906094a8898e348510e1854e231a351241e4c70c303869b1258e111828e0d1c604924a3c614483cb0e1e4d1243030507 0 (by decide +kernel) 75
private theorem h50 : ¬Fits 75 0x7bffffffffffffffec0 0xdd80000000000000000 0xa000000000000000028 0x8484000000000000000 := by
  exact walk_sound 68 _ _ _ _ 0x2a8901b1a5c89b2c30a9220291161434c13181c9181438e11182c8a42c38b2322248202684b9d4a34586 0 (by decide +kernel) 75
private theorem h51 : ¬Fits 75 0x7bfffffffffffffffc0 0xdd80000000000000000 0xa000000000000000028 0x8400000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h48
  · intro e0 bit; exact h49
  · intro e0 e1 bit; exact h50
private theorem h52 : ¬Fits 75 0x7ffffffffffffffffc0 0xdd80000000000000000 0xa000000000000000000 0x8400000000000000000 := by
  apply split (p:=70) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h51
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h53 : ¬Fits 75 0x7ffffffffffffffffe0 0xdd80000000000000000 0xa000000000000000000 0x8000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h46
  · intro e0 bit; exact h47
  · intro e0 e1 bit; exact h52
private theorem h54 : ¬Fits 75 0x77fffffffffffffffa0 0xdb60000000000000000 0xaa00000000000000000 0x8000000000000000010 := by
  exact walk_sound 69 _ _ _ _ 0x109e487cd0f1e4c58a4864714184c58a44485133e385892440796422c4a1146c80f2c9068b24907a41828413444c7982c289a41a245a14644d0c1e6918c1c4498c2424a0d3a908080a78b0f1c8078c2490b8c2458605104cf8c3e5c81b1a451961628f162640d1f3c344a222409991420a8a48384933628612203cca226242a02e34f221a44a98223850c32808133884b0d4048587 0 (by decide +kernel) 75
private theorem h55 : ¬Fits 75 0x77fffffffffffffffa0 0xd800000000000000000 0xaaa8000000000000000 0x8000000000000000010 := by
  exact walk_sound 69 _ _ _ _ 0x591232e30a9628384981a40a8a308c4a2143039924388941c24a221c30b97188d19212505900e14995165918d126079e1a3051a362c989168c7a5447879c127c9254648c1348508101e505852c8cb0b26549a0284cf941424a241434a054a283941a4c58f4258ba11424608 0 (by decide +kernel) 75
private theorem h56 : ¬Fits 75 0x75fffffffffffffff80 0xd80000000000000006c 0xaf50000000000000000 0x8200000000000000010 := by
  exact walk_sound 67 _ _ _ _ 0x3e911a02c34f941474b8e328870a106888e2c28b1e1a3108a2838c91144910d102c49b203c98d328c70832887a52c288951034b13203c70d125cb09165c9081430896185449146211971e50b0c1444a8d48388121a304162620a231a24587 0 (by decide +kernel) 75
private theorem h57 : ¬Fits 75 0x75fffffffffffffff80 0xd80000000000000006c 0xaa00000000000000000 0x8610000000000000010 := by
  exact walk_sound 67 _ _ _ _ 0x848104690b0d1e605a224392242420622223ca981c2088f2044d8f10290981a549101644c0f289480a10252a244586232c34b12182870f1854a0d127490d4a2c508427d2172a7ca8d1088c0d2a34608164cb0e2a38ba5222c487 0 (by decide +kernel) 75
private theorem h58 : ¬Fits 75 0x75fffffffffffffffa0 0xd80000000000000006c 0xaa00000000000000000 0x8200000000000000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h56
  · intro e0 e1 bit; exact h57
private theorem h59 : ¬Fits 75 0x77fffffffffffffffa0 0xd800000000000000000 0xaa00000000000000000 0x8200000000000000010 := by
  apply split (p:=69) (by decide)
  · intro bit; exact h58
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h60 : ¬Fits 75 0x77fffffffffffffffe0 0xd800000000000000000 0xaa00000000000000000 0x8000000000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h54
  · intro e0 bit; exact h55
  · intro e0 e1 bit; exact h59
private theorem h61 : ¬Fits 75 0x7ffffffffffffffffe0 0xd800000000000000000 0xaa00000000000000000 0x8000000000000000000 := by
  apply split (p:=71) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h60
private theorem h62 : ¬Fits 75 0x77fffffffffffffff80 0xdffb000000000000000 0xa000000000000000014 0x8800000000000000000 := by
  exact walk_sound 68 _ _ _ _ 0x326049f4644c0e2669010186c5964050c96206c70c103ce9f2e3cb082648c0e22685941c64a8f2a4c40c2691296242c8a12c4c910407ca0a 0 (by decide +kernel) 75
private theorem h63 : ¬Fits 75 0x77fffffffffffffff80 0xdec0000000000000000 0xa280000000000000014 0x8800000000000000000 := by
  exact walk_sound 68 _ _ _ _ 0x892121654c0c2c8c68b125099d1624a8f44852974494596283079b423ce123648d8e20292921a4d10a1c3cb0c288c68b0e58591328070c2a2cc911a1ca99285c920203099a3230b0a2e6c39f4638488 0 (by decide +kernel) 75
private theorem h64 : ¬Fits 75 0x77fffffffffffffff80 0xdec0000000000000000 0xa000000000000000014 0x8a20000000000000000 := by
  exact walk_sound 68 _ _ _ _ 0x70b1f425460e2a3c41330385982434a8b304cb9116203a33a30887485479f2c2d1991e48624161c69f202c51e323c92222348941884f0a0e88d0d269060a283cf924428587106c91d4644e0c2270f0c2044d132430798166ca113428409 0 (by decide +kernel) 75
private theorem h65 : ¬Fits 75 0x77fffffffffffffffc0 0xdec0000000000000000 0xa000000000000000014 0x8800000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h62
  · intro e0 bit; exact h63
  · intro e0 e1 bit; exact h64
private theorem h66 : ¬Fits 75 0x77fffffffffffffff40 0xd9b0000000000000000 0xa500000000000000014 0x8800000000000000000 := by
  exact walk_sound 68 _ _ _ _ 0x2140549951624997184d28b12287111a4d20b1264a10128078a10611a42238513243081c1e285961c4ca0c4824b1746285883e545951e2c61326289a21a2c41822387151654fa418288141e5080e4a48486 0 (by decide +kernel) 75
private theorem h67 : ¬Fits 75 0x77fffffffffffffff40 0xd800000000000000000 0xa54a000000000000014 0x8800000000000000000 := by
  exact walk_sound 68 _ _ _ _ 0xa4688c0d1a545941a2c506265850d228860b1258b86228460d2c5d0912a51091185ca960c34498444c595222c614223499d1c30488 0 (by decide +kernel) 75
private theorem h68 : ¬Fits 75 0x77fffffffffffffff40 0xd800000000000000000 0xa500000000000000014 0x8910000000000000000 := by
  exact walk_sound 68 _ _ _ _ 0x4054b8c2844d8b20686102e2c795206110c1025014165c711303099e222440a428d196164c90e2e74709147898f2a88689248c7231628406 0 (by decide +kernel) 75
private theorem h69 : ¬Fits 75 0x77fffffffffffffffc0 0xd800000000000000000 0xa500000000000000014 0x8800000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h66
  · intro e0 bit; exact h67
  · intro e0 e1 bit; exact h68
private theorem h70 : ¬Fits 75 0x77fffffffffffffffc0 0xd800000000000000000 0xa000000000000000014 0x8c40000000000000000 := by
  exact walk_sound 69 _ _ _ _ 0x223c68c113858d1b4a64698306850c167880f3a7480c1c8ca0b265898f14885922a34a8b4a38388443c8151a4cd8c2a7858a0e547a2202cd1a3e7921632385080c94c0d2a545882a68893343860a485479444285a02e38a9f1a2cb25168909f0c288121a54a201828ba41e20389 0 (by decide +kernel) 75
private theorem h71 : ¬Fits 75 0x77fffffffffffffffe0 0xd800000000000000000 0xa000000000000000014 0x8800000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h65
  · intro e0 bit; exact h69
  · intro e0 e1 bit; exact h70
private theorem h72 : ¬Fits 75 0x7ffffffffffffffffe0 0xd800000000000000000 0xa000000000000000000 0x8800000000000000000 := by
  apply split (p:=71) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h71
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h73 : ¬Fits 75 0x7fffffffffffffffff0 0xd800000000000000000 0xa000000000000000000 0x8000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h53
  · intro e0 bit; exact h61
  · intro e0 e1 bit; exact h72
private theorem h74 : ¬Fits 75 0x7bfffffffffffffff90 0xc718000000000000000 0xb400000000000000000 0x8000000000000000020 := by
  exact walk_sound 69 _ _ _ _ 0x222c30a131a28a951a5cf8d1424c14166870f264c6a5462c48838546151c44415269518d167498f2460808145079f429458c303ce8a163c711268c5883e7928d12112222e2c417445c5942a284991c54788084d2931650ca01424617284c8192238a14247cd94322441c1a7898f288868e4080a1544304983e4cc9c3e38587 0 (by decide +kernel) 75
private theorem h75 : ¬Fits 75 0x7bfffffffffffffff90 0xc600000000000000000 0xb6d0000000000000000 0x8000000000000000020 := by
  exact walk_sound 69 _ _ _ _ 0x42485a22c382142434ea33a4ca0c0824e8f243c60e084120e129058a386089a482461b4044a943c58815249060b141ce8f1c44c8b0e4d10f2464b1d429438c1661022181d2172284d8e4a707131a50f1c4a6ca0e28507940e48a0c281c5112234c1d402c488 0 (by decide +kernel) 75
private theorem h76 : ¬Fits 75 0x7bfffffffffffffff90 0xc600000000000000000 0xb400000000000000000 0x8200000000000000020 := by
  exact walk_sound 69 _ _ _ _ 0x4480b0f224078d44404124824694282c8921e2470846507222c4ce8e181cb1710890253660811403c40e128880e285448c265c614463c488266471146344933288a080e2928b22504951a8898b2678a0b1294b8b229458c1440a8e14889a1187c509344c79626245252e3528a162088e1a89296188498c22586892858695263441a4a6110c122898d22505162694788184d2171a3480f266080814652961e44722242c384 0 (by decide +kernel) 75
private theorem h77 : ¬Fits 75 0x7bfffffffffffffffd0 0xc600000000000000000 0xb400000000000000000 0x8000000000000000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h74
  · intro e0 bit; exact h75
  · intro e0 e1 bit; exact h76
private theorem h78 : ¬Fits 75 0x7ffffffffffffffffd0 0xc600000000000000000 0xb400000000000000000 0x8000000000000000000 := by
  apply split (p:=70) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h77
private theorem h79 : ¬Fits 75 0x7ffffffffffffffff50 0xc180000000000000000 0xb5a0000000000000000 0x8000000000000000000 := by
  exact walk_sound 70 _ _ _ _ 0x222a38c140c50d921850d21423879112609992c346103c6ce143e54593462c90a4244693223821148345153e4c6133e34512282d11d40282063278d194444819424498c423cca02228488 0 (by decide +kernel) 75
private theorem h80 : ¬Fits 75 0x7ffffffffffffffff50 0xc000000000000000000 0xb5eb400000000000000 0x8000000000000000000 := by
  exact walk_sound 70 _ _ _ _ 0x2290c0b3849196341060f10850193e4cb9222406992a3111510508963628c922e3060b1a7891d3848b904020a0c1618d084084c9a445cb8a1274b192819217362021e204089a407078e 0 (by decide +kernel) 75
private theorem h81 : ¬Fits 75 0x7ffffffffffffffff50 0xc000000000000000000 0xb5a0000000000000000 0x8100000000000000000 := by
  exact walk_sound 70 _ _ _ _ 0xc252c80a902e2079c2240a971e24b8d2644f92288068c204c49936346162c21008182d1921c5d28c16847942a24c1d1a2c4041474a901c5c795327880f1060c911a2ce233e4cc931848812382c61a388cb9322390141850e0e1a90b11287070d0828486 0 (by decide +kernel) 75
private theorem h82 : ¬Fits 75 0x7ffffffffffffffffd0 0xc000000000000000000 0xb5a0000000000000000 0x8000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h79
  · intro e0 bit; exact h80
  · intro e0 e1 bit; exact h81
private theorem h83 : ¬Fits 75 0x7bfffffffffffffff80 0xc300000000000000030 0xbf40000000000000000 0x8400000000000000000 := by
  exact walk_sound 68 _ _ _ _ 0x326058f2a30c24144cf8e1034c9128350a5204490b1e80b902a8920c16251191a5920b1c5d2912c387181644c921420a91185500d1058b9744205924438a251a28487 0 (by decide +kernel) 75
private theorem h84 : ¬Fits 75 0x7bfffffffffffffff80 0xc000000000000000030 0xbffd000000000000000 0x8400000000000000000 := by
  exact walk_sound 68 _ _ _ _ 0x4d218185cb8d1048b99343c7092248c931a84a912050a991e7460844812172620695261c91c1a3058a 0 (by decide +kernel) 75
private theorem h85 : ¬Fits 75 0x7bfffffffffffffff80 0xc000000000000000030 0xbf40000000000000000 0x8610000000000000000 := by
  exact walk_sound 68 _ _ _ _ 0x123488b161884a8e40407871a78b0c285050d106c80d2664a0e22547a2329058a3c54e1326287941c2cba41888d0c243120a162080d1e6100b404c6983c3089d24309251a5109e1620389 0 (by decide +kernel) 75
private theorem h86 : ¬Fits 75 0x7bfffffffffffffffc0 0xc000000000000000030 0xbf40000000000000000 0x8400000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h83
  · intro e0 bit; exact h84
  · intro e0 e1 bit; exact h85
private theorem h87 : ¬Fits 75 0x7bfffffffffffffffc0 0xc000000000000000030 0xb400000000000000000 0x8c40000000000000000 := by
  exact walk_sound 69 _ _ _ _ 0xa3a6c81e2a68f101e78f91187cb0b2e30b11166071b1e2c3881a70b8d2e291982e6c80c165491028747122a88b8e2e6430e442c38a1a212a34648788443c7142c2058724507171c3c8a31a1c40a2c48719185c9981c285962828796163c78c10691201a1c309 0 (by decide +kernel) 75
private theorem h88 : ¬Fits 75 0x7bfffffffffffffffd0 0xc000000000000000030 0xb400000000000000000 0x8400000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h86
  · intro e0 e1 bit; exact h87
private theorem h89 : ¬Fits 75 0x7ffffffffffffffffd0 0xc000000000000000000 0xb400000000000000000 0x8400000000000000000 := by
  apply split (p:=70) (by decide)
  · intro bit; exact h88
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h90 : ¬Fits 75 0x7fffffffffffffffff0 0xc000000000000000000 0xb400000000000000000 0x8000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h78
  · intro e0 bit; exact h82
  · intro e0 e1 bit; exact h89
private theorem h91 : ¬Fits 75 0x7ffffffffffffffffc0 0xce60000000000000000 0xa000000000000000000 0x9000000000000000000 := by
  exact walk_sound 70 _ _ _ _ 0x2e8d2931828d8d205458942607984038588269098b288920d14387112e4cf8c14948090e90e0c244c49128245912634d211a2451c2840ba3182cd231a50692128c60a104490e1e50c97247c88c2848608144ca8b268850c12308242628aa21634b95127100e1644a8c327928d101cb0c205869620947082e58e96105528c141cc121a546131e6c80e0e50a0a307500b1049091323c5144a352214440486 0 (by decide +kernel) 75
private theorem h92 : ¬Fits 75 0x7bfffffffffffffff40 0xcd98000000000000000 0xa500000000000000000 0x9000000000000000024 := by
  exact walk_sound 68 _ _ _ _ 0x3214a5451428346133638a0f1828924187d28b0c24d952c185a32c2c8981624c141c4cd0f14312121294b0b283889742384863250c922244b15444c688 0 (by decide +kernel) 75
private theorem h93 : ¬Fits 75 0x7bfffffffffffffff40 0xcc00000000000000000 0xa54a000000000000000 0x9000000000000000024 := by
  exact walk_sound 68 _ _ _ _ 0x7c9882e3880d2848519483c3154a3040b26506933e345183060b10223480e1a50f8f0c2059c2e389971028a152828d251818589 0 (by decide +kernel) 75
private theorem h94 : ¬Fits 75 0x7bfffffffffffffff40 0xcc00000000000000000 0xa500000000000000000 0x9120000000000000024 := by
  exact walk_sound 68 _ _ _ _ 0x8499b2c84a0c248c708444c7101e4440b444c79a2e3451420309a31e2c4241c3478c28588923e4040b12911942a24615242c8a12030412263899e1c209213250493243081d1634506 0 (by decide +kernel) 75
private theorem h95 : ¬Fits 75 0x7bfffffffffffffffc0 0xcc00000000000000000 0xa500000000000000000 0x9000000000000000024 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h92
  · intro e0 bit; exact h93
  · intro e0 e1 bit; exact h94
private theorem h96 : ¬Fits 75 0x7ffffffffffffffffc0 0xcc00000000000000000 0xa500000000000000000 0x9000000000000000000 := by
  apply split (p:=70) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h95
private theorem h97 : ¬Fits 75 0x7ffffffffffffffffc0 0xcc00000000000000000 0xa000000000000000000 0x9480000000000000000 := by
  exact walk_sound 70 _ _ _ _ 0x69f3e38894365901318412111278b11265d08a123031d2638c251828c933a4070916911a12c343232638a1216184a42634a9e1c487090c2c5242630b8d2a4458928887204a84a13183d0a54458594443860a0e94c0d264880a4a308962e28b1248384873e587963c4058f2a34a21201cc8c262cb21181c49520809a42828308 0 (by decide +kernel) 75
private theorem h98 : ¬Fits 75 0x7ffffffffffffffffe0 0xcc00000000000000000 0xa000000000000000000 0x9000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h91
  · intro e0 bit; exact h96
  · intro e0 e1 bit; exact h97
private theorem h99 : ¬Fits 75 0x7dfffffffffffffff20 0xc386000000000000000 0xaa00000000000000000 0x9000000000000000048 := by
  exact walk_sound 68 _ _ _ _ 0x448490c2e58494223c28a46507134a34b231844e240a245a2466050d2a3c719202459b1a3d2971494b981c905890a4090c229070946605933e305183c289133240688 0 (by decide +kernel) 75
private theorem h100 : ¬Fits 75 0x7dfffffffffffffff20 0xc300000000000000000 0xab54000000000000000 0x9000000000000000048 := by
  exact walk_sound 68 _ _ _ _ 0x99f282cb231e309951a5918c3e692051629215183cf8d1464e932c5490b2c5460e3c4059726286112830a9c3e2c488 0 (by decide +kernel) 75
private theorem h101 : ¬Fits 75 0x7dfffffffffffffff20 0xc300000000000000000 0xaa00000000000000000 0x9120000000000000048 := by
  exact walk_sound 68 _ _ _ _ 0x212e6491f2e306a32c38e931858a0e16250171a5490e128ca9d483858e2c30a961628b93184510d1624424244c78c465c60e44406894248595188cc0b383c58944548143a9471e1e28405 0 (by decide +kernel) 75
private theorem h102 : ¬Fits 75 0x7dfffffffffffffffa0 0xc300000000000000000 0xaa00000000000000000 0x9000000000000000048 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h99
  · intro e0 bit; exact h100
  · intro e0 e1 bit; exact h101
private theorem h103 : ¬Fits 75 0x7ffffffffffffffffa0 0xc300000000000000000 0xaa00000000000000000 0x9000000000000000000 := by
  apply split (p:=69) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h102
private theorem h104 : ¬Fits 75 0x7ffffffffffffffffa0 0xc000000000000000000 0xaaa8000000000000000 0x9000000000000000000 := by
  exact walk_sound 70 _ _ _ _ 0x5d092203c6172a38c8f182ce921c34d1018589a33e486912a2028f142479120648a31638c9a3a68c9840646953a4c4942824b9d202050c246089e1e311993c94a1216351911a5528a182092126348951c28915165928a1824287 0 (by decide +kernel) 75
private theorem h105 : ¬Fits 75 0x7ffffffffffffffffa0 0xc000000000000000000 0xaa00000000000000000 0x9240000000000000000 := by
  exact walk_sound 70 _ _ _ _ 0x5111d2a6908f2040a921880d0c465459724283891a4d2971a48a0e124c90c2e4918d141d113342ca9042447903e386093e6851440405911e28a1a322c48710452131690d0c1278a8f1e6c80d149088a328470b2e5519e143cb0b2224405 0 (by decide +kernel) 75
private theorem h106 : ¬Fits 75 0x7ffffffffffffffffe0 0xc000000000000000000 0xaa00000000000000000 0x9000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h103
  · intro e0 bit; exact h104
  · intro e0 e1 bit; exact h105
private theorem h107 : ¬Fits 75 0x7ffffffffffffffff60 0xc180000000000000000 0xa000000000000000000 0x9900000000000000000 := by
  exact walk_sound 70 _ _ _ _ 0x468911c1c84c89485068f46507161e6c70916191152048610462c6a51e4cb1516609994230486107491c305060d2a48712387468b32851162a286122c309a316344a228287221e2d0952a9490c2880510403d18c1a20695205080d1230a8f2a8078a248481744284883a3ca9c2c2c305 0 (by decide +kernel) 75
private theorem h108 : ¬Fits 75 0x7ffffffffffffffff60 0xc000000000000000000 0xa140000000000000000 0x9900000000000000000 := by
  exact walk_sound 70 _ _ _ _ 0x4d297402c7941444e951e54f9014250171c4d10e146090f1e7460a1220ba3203cd143e3c7152440b9a2251213166c98a1838622288899518392151c4900e16251161a4c80b1238b8c2e8860b1414406 0 (by decide +kernel) 75
private theorem h109 : ¬Fits 75 0x7ffffffffffffffff60 0xc000000000000000000 0xa000000000000000000 0x9932000000000000000 := by
  exact walk_sound 70 _ _ _ _ 0x9519e4038e9f3c54f080a890a42a4c41126909142880a8c2c34717182c71e2c5081726745893084e122224a912654a11122cc91206cd921648b9024711a4162440a 0 (by decide +kernel) 75
private theorem h110 : ¬Fits 75 0x7ffffffffffffffffe0 0xc000000000000000000 0xa000000000000000000 0x9900000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h107
  · intro e0 bit; exact h108
  · intro e0 e1 bit; exact h109
private theorem h111 : ¬Fits 75 0x7fffffffffffffffff0 0xc000000000000000000 0xa000000000000000000 0x9000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h98
  · intro e0 bit; exact h106
  · intro e0 e1 bit; exact h110
private theorem h112 : ¬Fits 75 0x7fffffffffffffffff8 0xc000000000000000000 0xa000000000000000000 0x8000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h73
  · intro e0 bit; exact h90
  · intro e0 e1 bit; exact h111
private theorem h113 : ¬Fits 75 0x7fffffffffffffffffc 0xc000000000000000000 0x8000000000000000000 0x8000000000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h45
  · intro e0 bit; exact h112
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h114 : ¬Fits 75 0x7fffffffffffffffffe 0x8000000000000000000 0x8000000000000000000 0x8000000000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h113
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬TargetSums.Avoidable 75 3 := initial h114
end KG75At75

namespace KB75
theorem forced_75 : ¬TargetSums.Avoidable 75 3 := KG75At75.result
end KB75


theorem TargetSums.composite_75 : TargetSums.composite_75.Statement := KB75.forced_75
