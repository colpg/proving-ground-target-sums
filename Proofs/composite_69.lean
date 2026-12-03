import TargetSums.Statements

namespace KS69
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
end KS69

namespace KS69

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

end KS69

namespace KS69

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
end KS69

namespace KG69At69
open KS69
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 69 0x1fffffffffffffefb0 0x3fffffe00000000000 0x200000000000000000 0x200000000000000000 := by
  exact walk_sound 64 _ _ _ _ 0xe427041f10404113624b8b1e706991a3c5082e5899a1688384163c98a141c79d245c995383879d202c892208510808151210e5cc8b1488297085841a1a80e1422107223c88b8d3c58a98 0 (by decide +kernel) 69
private theorem h1 : ¬Fits 69 0x1fffffffffffffefb0 0x3ffe00000000000000 0x200200000000000000 0x200000000000000000 := by
  exact walk_sound 64 _ _ _ _ 0x50b923c3c88f2234e1e3610e951240a932468c21321511330588920a544900a3cc93081cd952260a0944443932c4840a2640f101a40d1b0e64da20e3909a1a48b143234e0a1e611171e808942a649892a388092650a920e7091d0a3cc903858a12204ce1e226c496363489e1260921385450b 0 (by decide +kernel) 69
private theorem h2 : ¬Fits 69 0x1fffffffffffffffb0 0x3ffe00000000000000 0x200000000000000000 0x200000000000000000 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h1
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h3 : ¬Fits 69 0x1f7fffffffffffff80 0x3fffc0000000000000 0x208000000000000000 0x200000000000000040 := by
  exact walk_sound 62 _ _ _ _ 0x89e243c7981e2c9a21634b13285888b0e34e222e68914383c7142c5d0900e5c99f2e4c50c1e7908d1030b0c3c30c15187c91f303c38a167c78e345451b0e78b913234822181c611424481f1e20f951c6ca9d302c71e2e70909 0 (by decide +kernel) 69
private theorem h4 : ¬Fits 69 0x1f7fffffffffffff80 0x3ffc00000000000000 0x228800000000000000 0x200000000000000040 := by
  exact walk_sound 62 _ _ _ _ 0x132220d901e208093e487a0123838d2838f131a50794202c710123cf8e1034aa0221cc932a3ca88384889a3e5858a 0 (by decide +kernel) 69
private theorem h5 : ¬Fits 69 0x1f7fffffffffffff80 0x3ffc00000000000000 0x208000000000000000 0x220000000000000044 := by
  exact walk_sound 62 _ _ _ _ 0xf943674a10104880c144080c124871f1e20c96266c48c3e5d00a166c70b1e4458a2650513442858828545131e28412424480c163d1102478d8d125511d1e4879228206961c6880a2e8108d364050b2a4069f1c20b932c44b142a60607 0 (by decide +kernel) 69
private theorem h6 : ¬Fits 69 0x1f7fffffffffffff90 0x3ffc00000000000000 0x208000000000000000 0x200000000000000040 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h3
  · intro e0 bit; exact h4
  · intro e0 e1 bit; exact h5
private theorem h7 : ¬Fits 69 0x1f7fffffffffffff90 0x3f8000000000000000 0x218400000000000000 0x200000000000000040 := by
  exact walk_sound 63 _ _ _ _ 0x3e3070a3e68609243449744305081840b8a26847882a688084028487247070c187c70d324c9190844607326871f303889c2c40d0f20546151c2049b2a40d0c10609093e886872a50c98247cd8f2a64696423038f2844c8e1234b992420d95203c90f1248c98282820b 0 (by decide +kernel) 69
private theorem h8 : ¬Fits 69 0x1e7fffffffffffff80 0x3ff800000000000000 0x208000000000000020 0x210000000000000042 := by
  exact walk_sound 61 _ _ _ _ 0x9203e2c88828345880e586881c8080e2a506882058716423040740503972c6c789443c7153c3c4103e3cc221648708344492216203921a38c1d263c8951854c101624915382069a2840f0f1254d9d287070a 0 (by decide +kernel) 69
private theorem h9 : ¬Fits 69 0x1e7fffffffffffff80 0x3f8000000000000000 0x228800000000000022 0x210000000000000042 := by
  exact walk_sound 61 _ _ _ _ 0x78f93161cf101a4490b0e20691103c6881c24c8b184c69e3c74a0f1644a0b1238e8c203500e10589a2181ca9f4484a8f1a348163a4458a 0 (by decide +kernel) 69
private theorem h10 : ¬Fits 69 0x1e7fffffffffffff80 0x3f8000000000000000 0x208000000000000020 0x231000000000000046 := by
  exact walk_sound 61 _ _ _ _ 0x1a80c171e7498a163ca8e2c3838d2c489882a38a92101c6202634c131640a8d267c58a105069f1e289213a2c88c101ce931a3908d1058d94163c90c104cb12382c607264c88d3e40509 0 (by decide +kernel) 69
private theorem h11 : ¬Fits 69 0x1e7fffffffffffff90 0x3f8000000000000000 0x208000000000000020 0x210000000000000042 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h8
  · intro e0 bit; exact h9
  · intro e0 e1 bit; exact h10
private theorem h12 : ¬Fits 69 0x1f7fffffffffffff90 0x3f8000000000000000 0x208000000000000000 0x210000000000000042 := by
  apply split (p:=64) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h11
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h13 : ¬Fits 69 0x1f7fffffffffffffb0 0x3f8000000000000000 0x208000000000000000 0x200000000000000040 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h6
  · intro e0 bit; exact h7
  · intro e0 e1 bit; exact h12
private theorem h14 : ¬Fits 69 0x1fffffffffffffffb0 0x3f8000000000000000 0x208000000000000000 0x200000000000000000 := by
  apply split (p:=63) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h13
private theorem h15 : ¬Fits 69 0x1ffffffffffffffff0 0x3f8000000000000000 0x200000000000000000 0x200000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h2
  · intro e0 bit; exact h14
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h16 : ¬Fits 69 0x1bffffffffffffff60 0x3fff80000000000000 0x240000000000000000 0x200000000000000008 := by
  exact walk_sound 63 _ _ _ _ 0x203434a8a2a3499d30649900a5088c28688861a54512306c6152278b99282441d4068a982064e1b2250b221474816327068e1c8879e2e7490c1e687903624d180a74a8b 0 (by decide +kernel) 69
private theorem h17 : ¬Fits 69 0x1bffffffffffffff60 0x3fc000000000000000 0x244800000000000000 0x200000000000000008 := by
  exact walk_sound 63 _ _ _ _ 0x70fa0263ce922228f13226480c247c6091848a0d227068b402450f2a3848b243c4a2162841d2430a221a6478e2a7508d2e4cf141644b89145060f2a28b2218244202a30a9f385510e165088922745881c58692347060a0a7468f1e8080b2a60f8b142098b38406153e588880a5090524745a00a28c961c809a02430a0a3c4c69a3434809245cf174050697242c89a1c6d005124898f1c604994430506 0 (by decide +kernel) 69
private theorem h18 : ¬Fits 69 0x1bbfffffffffffff20 0x3fff00000000000000 0x240000000000000090 0x204000000000000008 := by
  exact walk_sound 61 _ _ _ _ 0x304ce19403460d1c409193c304a02a2cb1c44246911e4461220544a226706883e4c6173a3c4182244a8a2258f8e2e4c7923658585 0 (by decide +kernel) 69
private theorem h19 : ¬Fits 69 0x1bbfffffffffffff20 0x3fc000000000000000 0x249000000000000092 0x204000000000000008 := by
  exact walk_sound 61 _ _ _ _ 0x78a961e78b8d2c7860a107870d2a20a9e1a8450b3238793144899a20304973854e0a2e48694383450c3c3c5892440e8e1a48f121a3071f1e404901c7c80f2c88709105cf1b2838d0b10308931a4ca942a2091e3630485 0 (by decide +kernel) 69
private theorem h20 : ¬Fits 69 0x1bbfffffffffffff20 0x3fc000000000000000 0x240000000000000090 0x20c100000000000008 := by
  exact walk_sound 61 _ _ _ _ 0x112079095202cc911c40a101c34f941854e90167c98e267060b1064889426cb902858e0b2e4468a 0 (by decide +kernel) 69
private theorem h21 : ¬Fits 69 0x1bbfffffffffffff60 0x3fc000000000000000 0x240000000000000090 0x204000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h18
  · intro e0 bit; exact h19
  · intro e0 e1 bit; exact h20
private theorem h22 : ¬Fits 69 0x1bffffffffffffff60 0x3fc000000000000000 0x240000000000000000 0x204000000000000008 := by
  apply split (p:=62) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h21
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h23 : ¬Fits 69 0x1bffffffffffffffe0 0x3fc000000000000000 0x240000000000000000 0x200000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h16
  · intro e0 bit; exact h17
  · intro e0 e1 bit; exact h22
private theorem h24 : ¬Fits 69 0x1bffffffffffffff60 0x3c7800000000000000 0x264000000000000000 0x200000000000000008 := by
  exact walk_sound 63 _ _ _ _ 0x221c404931668a0d224c7093a48a8c106890b244c709225869d442c4063c60411383459126310952c38e931c588881824910184090b0c4ca061e805882c54e8d1468e8e3a48791224841d1a2ca082450b143c206093c4460e3a4050e2860e8c16210141850f8a1a4ca8818406a01e24b0c1e64b0a3858b9c14344902a4cb911048f113c804091e4c8092034f1d2e30305 0 (by decide +kernel) 69
private theorem h25 : ¬Fits 69 0x1bffffffffffffff60 0x3c0000000000000000 0x264c80000000000000 0x200000000000000008 := by
  exact walk_sound 63 _ _ _ _ 0x22227c792104089410247922820893402048a28403113c7490f1a683123c310a24058a921869010386c51e10148162e84e933c3070b 0 (by decide +kernel) 69
private theorem h26 : ¬Fits 69 0x1bffffffffffffff60 0x3c0000000000000000 0x264000000000000000 0x204000000000000008 := by
  exact walk_sound 63 _ _ _ _ 0x2678b0d28247903234a1a2024e8f1c890101288b123828488167c9204454596202091912288991a3031c2c6c8101620811144d00c1644b19442cb11205cd8a103048e2234aa01e209a02e590111a3ce8d1c2c305 0 (by decide +kernel) 69
private theorem h27 : ¬Fits 69 0x1bffffffffffffffe0 0x3c0000000000000000 0x264000000000000000 0x200000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h24
  · intro e0 bit; exact h25
  · intro e0 e1 bit; exact h26
private theorem h28 : ¬Fits 69 0x1bffffffffffffffc0 0x3de000000000000000 0x240000000000000000 0x220000000000000008 := by
  exact walk_sound 63 _ _ _ _ 0xc1c2e78e101a50517267098a0c4888a1e4c809186d020263851e1838c1b1e2c49e2438a0c20845923a2c5113a34498243898d1628a164430486384c7112a485062a5910c121ce95167880c1250921182c51e124098c2a48721122831a2438a13161879d1a2488e1650f951a54915124490e0c28e89228848b3e5910b1484a89308068a2448517327c5860e410161844a922a60707167898b208848c24586163c344862c48b944054508 0 (by decide +kernel) 69
private theorem h29 : ¬Fits 69 0x1bffffffffffffffc0 0x3c0000000000000000 0x252000000000000000 0x220000000000000008 := by
  exact walk_sound 63 _ _ _ _ 0x407d0a216448893a80a0c14390151850711122831a2638790141898d1e5508a0c2c39a2e3889e163058e3264b1a4440595145c9862a646071234f9e183c5101c3c81a1a2859e223071c1a2caa2287078a0e84a0a1c48607243c7151c80507167490c30504872c8460a2a28896441c6174424a22222c308 0 (by decide +kernel) 69
private theorem h30 : ¬Fits 69 0x1bffffffffffffffc0 0x3c0000000000000000 0x240000000000000000 0x231000000000000008 := by
  exact walk_sound 63 _ _ _ _ 0x13208080f22810a21e3c7161634a8a2c4c389188490b264058a28445123c303893e48593223c512242c91c1630388424cd8b228090a1240a8d1c45121122840d1e485121a3059614405a02a704880e50da02020c141a6888c2650511203072114203903a8878b1c54694403441c20348a018208901658e8c143c80b2c30e8d104ce211c1c486 0 (by decide +kernel) 69
private theorem h31 : ¬Fits 69 0x1bffffffffffffffe0 0x3c0000000000000000 0x240000000000000000 0x220000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h28
  · intro e0 bit; exact h29
  · intro e0 e1 bit; exact h30
private theorem h32 : ¬Fits 69 0x1bfffffffffffffff0 0x3c0000000000000000 0x240000000000000000 0x200000000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h23
  · intro e0 bit; exact h27
  · intro e0 e1 bit; exact h31
private theorem h33 : ¬Fits 69 0x1ffffffffffffffff0 0x3c0000000000000000 0x240000000000000000 0x200000000000000000 := by
  apply split (p:=66) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h32
private theorem h34 : ¬Fits 69 0x1ffffffffffffffff8 0x3c0000000000000000 0x200000000000000000 0x200000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h15
  · intro e0 bit; exact h33
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h35 : ¬Fits 69 0x1fffffffffffffffc0 0x37fb00000000000000 0x280000000000000000 0x200000000000000000 := by
  exact walk_sound 64 _ _ _ _ 0x54d964481094161c8941a4070c2e4508b242cc1b24403122624e1a1e7ca1b4234a92284c60e2a585882448f09103c49524610a03e249953038b11108459316809091a2d0120c48989207c495444c38c164d1212240f891e84e921a4cb91426cd190c7cb1a1a74a0a 0 (by decide +kernel) 69
private theorem h36 : ¬Fits 69 0x1fffffffffffffffc0 0x376000000000000000 0x294000000000000000 0x200000000000000000 := by
  exact walk_sound 64 _ _ _ _ 0xe911a3cf901454f8f266458a127898e283868b245cca11c243132e3499c142c9a12c383163a786112c384982434c10182caa02e38609107488d3e54614243d08c124ca90228890c2a6911f1a18b0e1e446162e7878a264c711442c31f2484a133450b1d4234407 0 (by decide +kernel) 69
private theorem h37 : ¬Fits 69 0x1fffffffffffffffc0 0x376000000000000000 0x280000000000000000 0x210000000000000000 := by
  exact walk_sound 64 _ _ _ _ 0x1c3e6c696226ca8c364c80a2448607304c696223059b223880d22249a144345864070b0e3c5860a3c38798283c50b262910c0c446901450d8b208430c2678609204071338386151c34b1e385070c1a5048f344460a1c70989227c78c2878796423d08c141cd9314388120e5cf0e127d0972a28a211878c220c34a183258588 0 (by decide +kernel) 69
private theorem h38 : ¬Fits 69 0x1fffffffffffffffe0 0x376000000000000000 0x280000000000000000 0x200000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h35
  · intro e0 bit; exact h36
  · intro e0 e1 bit; exact h37
private theorem h39 : ¬Fits 69 0x1dffffffffffffffa0 0x36d800000000000000 0x2a8000000000000000 0x200000000000000010 := by
  exact walk_sound 63 _ _ _ _ 0x1e3c507a02828f191c4108b147c98d443858920807963a2c499145c916165108c142111c303c9141485109167488c268460e1a5c60c4235110101488f2231114185910c0a20b1c3a4090b14610132e70e8d1250610262099e1c2498c40409963c2429c2e34f191a444950a38c902e54c183e48587 0 (by decide +kernel) 69
private theorem h40 : ¬Fits 69 0x1dffffffffffffffa0 0x360000000000000000 0x2aaa00000000000000 0x200000000000000010 := by
  exact walk_sound 63 _ _ _ _ 0x1093184498e123d113145d00a181c690262491f1c30a9f22505900e15012163448f403460a2a5049f2e505071674698382d021362501d3e5c38a4054f14204c50b0a350961644a922e58509228450f167c5071e3c58d3a5099d1424608 0 (by decide +kernel) 69
private theorem h41 : ¬Fits 69 0x1dffffffffffffffa0 0x360000000000000000 0x2a8000000000000000 0x208000000000000010 := by
  exact walk_sound 63 _ _ _ _ 0x447870f167c58e2420617163cb0816486151e20520204c59f1c3c6192028409207090c242480c14488121248f8b1420c943628993282059328389963c2c4873254e122a2840d1c60514383461b144088a207068816249912234b1d1c209181e80f9910350161250494242050c1e38b893880a901828aa21a589941048c1b122c385 0 (by decide +kernel) 69
private theorem h42 : ¬Fits 69 0x1dffffffffffffffe0 0x360000000000000000 0x2a8000000000000000 0x200000000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h39
  · intro e0 bit; exact h40
  · intro e0 e1 bit; exact h41
private theorem h43 : ¬Fits 69 0x1fffffffffffffffe0 0x360000000000000000 0x2a8000000000000000 0x200000000000000000 := by
  apply split (p:=65) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h42
private theorem h44 : ¬Fits 69 0x1dffffffffffffff80 0x37fec0000000000000 0x280000000000000014 0x220000000000000000 := by
  exact walk_sound 62 _ _ _ _ 0xb327c9941c3c814182c792283c8171c30419445c9083e2c8121c44d141c2cc1744206091640b12122cb1d206ca0a 0 (by decide +kernel) 69
private theorem h45 : ¬Fits 69 0x1dffffffffffffff80 0x37b000000000000000 0x28a000000000000014 0x220000000000000000 := by
  exact walk_sound 62 _ _ _ _ 0xe11165072116247133a2c4912e7911f3288f9d2830693424c90f2454710145860d2438c983688587144080c2644687325490f203099a26405073c38488 0 (by decide +kernel) 69
private theorem h46 : ¬Fits 69 0x1dffffffffffffff80 0x37b000000000000000 0x280000000000000014 0x228800000000000000 := by
  exact walk_sound 62 _ _ _ _ 0x204901b2a30e121e208101c2c79f262cc13162039c3c4cd0f164c88f22785873848522243c51f223489f186908a0e70b0d263860a2888587105d121167060b3884610266088e181cd174228409 0 (by decide +kernel) 69
private theorem h47 : ¬Fits 69 0x1dffffffffffffffc0 0x37b000000000000000 0x280000000000000014 0x220000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h44
  · intro e0 bit; exact h45
  · intro e0 e1 bit; exact h46
private theorem h48 : ¬Fits 69 0x1dffffffffffffffc0 0x360000000000000000 0x294000000000000014 0x220000000000000000 := by
  exact walk_sound 63 _ _ _ _ 0x20284470b20347911648817182049e2038f1618548891028e9616547921228995125489d1628406424869424485061e5051032305892a50f8c1a5cf17286c78c243c30d127078b265c58c24446972e38609107901344445893c44611202c48a3644691422c4942c8478a1088a8a224450b203861132785883244595185110a3884588404c58f3c3050e3e3c99f2424307 0 (by decide +kernel) 69
private theorem h49 : ¬Fits 69 0x1dffffffffffffffc0 0x360000000000000000 0x280000000000000014 0x231000000000000000 := by
  exact walk_sound 63 _ _ _ _ 0x993206840d326cd9a1a6c794402860b3a4878d164060e3e4859f263c5122634a1d1c1c4202634991342c507243c59f38811133c5070a1018d161a5098b102c995303860a344479338285922834a0b267c5a10c289112e7c5211e20389 0 (by decide +kernel) 69
private theorem h50 : ¬Fits 69 0x1dffffffffffffffe0 0x360000000000000000 0x280000000000000014 0x220000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h47
  · intro e0 bit; exact h48
  · intro e0 e1 bit; exact h49
private theorem h51 : ¬Fits 69 0x1fffffffffffffffe0 0x360000000000000000 0x280000000000000000 0x220000000000000000 := by
  apply split (p:=65) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h50
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h52 : ¬Fits 69 0x1ffffffffffffffff0 0x360000000000000000 0x280000000000000000 0x200000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h38
  · intro e0 bit; exact h43
  · intro e0 e1 bit; exact h51
private theorem h53 : ¬Fits 69 0x1effffffffffffff90 0x31c600000000000000 0x2d0000000000000000 0x200000000000000020 := by
  exact walk_sound 63 _ _ _ _ 0x1f3e545133e4c50920387923a2c4882c3c60e24208a21a2cb8d1e3c5101058e221630a0f1654c12108068908850961620f171638c0a12590151e20217442c78e422848c264c88e1e7c91030791091064c931e7c68e2a48f09424498c3e38587 0 (by decide +kernel) 69
private theorem h54 : ¬Fits 69 0x1effffffffffffff90 0x318000000000000000 0x2db400000000000000 0x200000000000000020 := by
  exact walk_sound 63 _ _ _ _ 0x50f9d1e3821f22350932e30209284478e083d08e127458a084c8901a246133e48a1f1e40a92182c507264498b0e4cf8f3e1c60b3630e9722450a01c7c98d2c80fa2345070d24503922a1c5112234c1b342c488 0 (by decide +kernel) 69
private theorem h55 : ¬Fits 69 0x1effffffffffffff90 0x318000000000000000 0x2d0000000000000000 0x208000000000000020 := by
  exact walk_sound 63 _ _ _ _ 0x2c88e1d2240e091a5098b22887891c7498e2a4c6072c5d08d284c40e124101724307901830b0f122101416646894280f880e28a213e88b0b2844589264860a288870a246c6191424895144910a16208991a74b0c2440689445090f1a2078824746091440b8a2c3c40c3c50695308840a2a30a22242c384 0 (by decide +kernel) 69
private theorem h56 : ¬Fits 69 0x1effffffffffffffd0 0x318000000000000000 0x2d0000000000000000 0x200000000000000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h53
  · intro e0 bit; exact h54
  · intro e0 e1 bit; exact h55
private theorem h57 : ¬Fits 69 0x1fffffffffffffffd0 0x318000000000000000 0x2d0000000000000000 0x200000000000000000 := by
  apply split (p:=64) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h56
private theorem h58 : ¬Fits 69 0x1fffffffffffffff50 0x306000000000000000 0x2d6800000000000000 0x200000000000000000 := by
  exact walk_sound 64 _ _ _ _ 0x347120c2cc121840d99244448d163461f3c54a21382c7133c2c90a3e4c69e2638213363450d2630a1f1a288a0166910a0818c9234885191a6ce912064d91206091c4428488 0 (by decide +kernel) 69
private theorem h59 : ¬Fits 69 0x1fffffffffffffff50 0x300000000000000000 0x2d7ad0000000000000 0x200000000000000000 := by
  exact walk_sound 64 _ _ _ _ 0x12287c89e1474d193818c0f4064ca2244480d22503172c2cd8c2668888243c88c3684f8b3a70e9f382c3181474c1e2e2421c36551212818f86207cf1f225878e 0 (by decide +kernel) 69
private theorem h60 : ¬Fits 69 0x1fffffffffffffff50 0x300000000000000000 0x2d6800000000000000 0x204000000000000000 := by
  exact walk_sound 64 _ _ _ _ 0x3a60f1f2e3c490404491a1a309a01854b1a103059d2438c0d182cd8f1c4449734345880828f181e5500f10309991484fa026309111630ca0346888e2668a0d2e6500d0828486 0 (by decide +kernel) 69
private theorem h61 : ¬Fits 69 0x1fffffffffffffffd0 0x300000000000000000 0x2d6800000000000000 0x200000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h58
  · intro e0 bit; exact h59
  · intro e0 e1 bit; exact h60
private theorem h62 : ¬Fits 69 0x1effffffffffffffc0 0x300000000000000030 0x2fd000000000000000 0x210000000000000000 := by
  exact walk_sound 63 _ _ _ _ 0x9a12c6c98e3a5038d30446131a20a8f1a407152c8058a404088a285c70b22786222230a9e142c415402cba0227450d4244f8d287908b101c49924309121a206922e84709267908f20509122220c21244c695241cc161a3058a3c54615368840d227c6a1424058f343c8103c30589384c6931c7ca0e1c58593242841426309221a208111650c9b1424386 0 (by decide +kernel) 69
private theorem h63 : ¬Fits 69 0x1effffffffffffffc0 0x300000000000000030 0x2d0000000000000000 0x231000000000000000 := by
  exact walk_sound 63 _ _ _ _ 0xa903254d11203c918223059f2a30a93165080b0e2068f1a7cb8a284510c16448902e68a914480b0e304d1110e28688447c60f1030815161ca171c4088f441c40a44506131e6070a164480a285c71a1820fa21a1c309 0 (by decide +kernel) 69
private theorem h64 : ¬Fits 69 0x1effffffffffffffd0 0x300000000000000030 0x2d0000000000000000 0x210000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h62
  · intro e0 e1 bit; exact h63
private theorem h65 : ¬Fits 69 0x1fffffffffffffffd0 0x300000000000000000 0x2d0000000000000000 0x210000000000000000 := by
  apply split (p:=64) (by decide)
  · intro bit; exact h64
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h66 : ¬Fits 69 0x1ffffffffffffffff0 0x300000000000000000 0x2d0000000000000000 0x200000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h57
  · intro e0 bit; exact h61
  · intro e0 e1 bit; exact h65
private theorem h67 : ¬Fits 69 0x1fffffffffffffffc0 0x339800000000000000 0x280000000000000000 0x240000000000000000 := by
  exact walk_sound 64 _ _ _ _ 0x10111440a8b126c90f246870b107898b283068a2848b0f147c8090e7888d1230a8b2248691363448a404c80f403059430804a218284183e38a1b32489951028f94164c68a1824f131458e8b1a4899d1c2c890187c6880e74b0d3030708224441332305073e4461142383902228818442c40e264491c3e34f9c4440486 0 (by decide +kernel) 69
private theorem h68 : ¬Fits 69 0x1fffffffffffffffc0 0x330000000000000000 0x294000000000000000 0x240000000000000000 := by
  exact walk_sound 64 _ _ _ _ 0x109e1c31012107468e1838888167c68f2a28b8d3c3c588424c61518788081625010184ca0c103c68e2a4c41842804901e30ea11a28321345880d26809862e746081658b8d1e7868a2864c161e40695241840b36487182828a221448d0c0c2c49b26288141a309101c4cf8c1440a1f1618498245030b2c2d09f222c4982844c0f14308961658aa21218792224cd1c3c34407 0 (by decide +kernel) 69
private theorem h69 : ¬Fits 69 0x1fffffffffffffffc0 0x330000000000000000 0x280000000000000000 0x252000000000000000 := by
  exact walk_sound 64 _ _ _ _ 0xc952858f93184cb111280b11207448c0c6468e2c28b92443848b407870d0c7868e281849026348a1401858a3c546131838589424ce91223079f242ca211c30507324868f3c40511202899a1c243991c3c698202cf0f1a3d0900e48f0b2e8838924389a12828308 0 (by decide +kernel) 69
private theorem h70 : ¬Fits 69 0x1fffffffffffffffe0 0x330000000000000000 0x280000000000000000 0x240000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h67
  · intro e0 bit; exact h68
  · intro e0 e1 bit; exact h69
private theorem h71 : ¬Fits 69 0x1fffffffffffffffa0 0x30c000000000000000 0x2a8000000000000000 0x240000000000000000 := by
  exact walk_sound 64 _ _ _ _ 0x2a810121c70a0c208870b127088d2824a9e1c2cf101850513442c4883c58611304868940785941884a11282c49e2a4098c248078a1014c8f1654f8f183c70d20806200a2c51e2430d9f1a2901538888921838c191688a0c2a88589108490c2c4828a3244714183481f18782891688a8a224c48b2a4c88a2a54f0b12148191868f8e127488b203c60a4434407 0 (by decide +kernel) 69
private theorem h72 : ¬Fits 69 0x1fffffffffffffffa0 0x300000000000000000 0x2aaa00000000000000 0x240000000000000000 := by
  exact walk_sound 64 _ _ _ _ 0xf3c4c61526305932030f13382849b1e40d1b1638b992c6029a3e4c49b28509881430ca01881095282c6a0243489f143041b2a34b0b1c28a95164d10a1824287 0 (by decide +kernel) 69
private theorem h73 : ¬Fits 69 0x1fffffffffffffffa0 0x300000000000000000 0x2a8000000000000000 0x249000000000000000 := by
  exact walk_sound 64 _ _ _ _ 0x212e511112431014184c8871234d121a44a8e1254a8c246468a0e78a94208068f243049e24290941654fa116243882c8508f1824a8e264068a42445123a385943478c8b2224405 0 (by decide +kernel) 69
private theorem h74 : ¬Fits 69 0x1fffffffffffffffe0 0x300000000000000000 0x2a8000000000000000 0x240000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h71
  · intro e0 bit; exact h72
  · intro e0 e1 bit; exact h73
private theorem h75 : ¬Fits 69 0x1fffffffffffffff60 0x306000000000000000 0x280000000000000000 0x264000000000000000 := by
  exact walk_sound 64 _ _ _ _ 0x7cf0a1c48490283cc0f1c3c8091618e0e2048e8b1a4088b2468e090c20aa02634a974034599404c4931e78689184890b24486203e3441a24407121a24d9326288162478509105ca992c2c305 0 (by decide +kernel) 69
private theorem h76 : ¬Fits 69 0x1fffffffffffffff60 0x300000000000000000 0x285000000000000000 0x264000000000000000 := by
  exact walk_sound 64 _ _ _ _ 0x64c0f282889a1c3ca8a125c88e205470a20787a02a84509108088f366c78e2e7880d3e79095384ca224074b8b285c50c1c3ce143e4c71d1e38a941624f931a4080b125510b1414406 0 (by decide +kernel) 69
private theorem h77 : ¬Fits 69 0x1fffffffffffffff60 0x300000000000000000 0x280000000000000000 0x264c80000000000000 := by
  exact walk_sound 64 _ _ _ _ 0x847201c30f1d0c5430b1e68a9c26189890c78f92286cb8c2c3460b107ce14284cf0b1258f13124c989164098b404081e162440a 0 (by decide +kernel) 69
private theorem h78 : ¬Fits 69 0x1fffffffffffffffe0 0x300000000000000000 0x280000000000000000 0x264000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h75
  · intro e0 bit; exact h76
  · intro e0 e1 bit; exact h77
private theorem h79 : ¬Fits 69 0x1ffffffffffffffff0 0x300000000000000000 0x280000000000000000 0x240000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h70
  · intro e0 bit; exact h74
  · intro e0 e1 bit; exact h78
private theorem h80 : ¬Fits 69 0x1ffffffffffffffff8 0x300000000000000000 0x280000000000000000 0x200000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h52
  · intro e0 bit; exact h66
  · intro e0 e1 bit; exact h79
private theorem h81 : ¬Fits 69 0x1ffffffffffffffffc 0x300000000000000000 0x200000000000000000 0x200000000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h34
  · intro e0 bit; exact h80
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h82 : ¬Fits 69 0x1ffffffffffffffffe 0x200000000000000000 0x200000000000000000 0x200000000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h81
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬TargetSums.Avoidable 69 3 := initial h82
end KG69At69

namespace KB69
theorem forced_69 : ¬TargetSums.Avoidable 69 3 := KG69At69.result
end KB69


theorem TargetSums.composite_69 : TargetSums.composite_69.Statement := KB69.forced_69
