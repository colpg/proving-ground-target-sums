import TargetSums.Statements

namespace KS119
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
end KS119

namespace KS119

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

end KS119

namespace KS119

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
end KS119

namespace KG119At119
open KS119
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 119 0x7ffffffffffffffffffffffeffefb0 0xffffffffffff800000000000000000 0x800000000000000000000000000000 0x800000000000000000000000000000 := by
  exact walk_sound 113 _ _ _ _ 0x7cb353440e05247dd0d38b10a5325942a6ead7b34c98c887485c134a6910b2e85c37223dd2c4e1d3044e2081d62b549e 0 (by decide +kernel) 119
private theorem h1 : ¬Fits 119 0x7ffffffffffffffffffffffeffefb0 0xffffff800000000000000000000000 0x800000800000000000000000000000 0x800000000000000000000000000000 := by
  exact walk_sound 113 _ _ _ _ 0x7d12b54adaa476419ab68996951c94910744879d1c1c92a14102ba4a509223ca9db60854a1b1ab84b820a052126451ba24548287650da24a49d932c8cd2936bd23046bcca04225ca940e482e60c57b368b4e135ecd9131e893273ad0788104141940584a13e8d39544e879d428cda248ec69b3c9ce9926cd8b05c3cf1a52d9d155acc8a96cc8b17 0 (by decide +kernel) 119
private theorem h2 : ¬Fits 119 0x7fffffffffffffffffffffffffefb0 0xffffff800000000000000000000000 0x800000000000000000000000000000 0x800000000000000000000000000000 := by
  apply split (p:=24) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h1
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h3 : ¬Fits 119 0x7ff7ffffffffffffffffffffffe3b0 0xffffffffc000000000000000000000 0x800800000000000000000000000000 0x800000000000000000000000001000 := by
  exact walk_sound 111 _ _ _ _ 0x11231ac99b832351a1483c81340852275c7891d3a215a46ee900420a4d236091c94127518e685913a5a813353a6549330a96b542c489f38a10a55a5180e5a7d5a858b9015 0 (by decide +kernel) 119
private theorem h4 : ¬Fits 119 0x7ff7ffffffffffffffffffffffe3b0 0xffffff000000000000000000000000 0x802802000000000000000000000000 0x800000000000000000000000001000 := by
  exact walk_sound 111 _ _ _ _ 0x32251a01e8cca2363c3936675dba2a4d03566d9111267dc8e3c799a30e7539b32bcfa664e4896 0 (by decide +kernel) 119
private theorem h5 : ¬Fits 119 0x7ff7ffffffffffffffffffffffe3b0 0xffffff000000000000000000000000 0x800800000000000000000000000000 0x802000000000000000000000001004 := by
  exact walk_sound 111 _ _ _ _ 0x1212385910d30e8b0f3e84f3942e4e114e70b9f323c6a2268ce122070b8d2ee8a903acc89c7441b8e26244a14c94ca0445ca201c1129a6c708236cdce8e3c6cd373840e9c406d0253c504273a7d2a35084907 0 (by decide +kernel) 119
private theorem h6 : ¬Fits 119 0x7ff7ffffffffffffffffffffffe7b0 0xffffff000000000000000000000000 0x800800000000000000000000000000 0x800000000000000000000000001000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h3
  · intro e0 bit; exact h4
  · intro e0 e1 bit; exact h5
private theorem h7 : ¬Fits 119 0x7ff7ffffffffffffffffffffffe7b0 0xfff800000000000000000000000000 0x801801000000000000000000000000 0x800000000000000000000000001000 := by
  exact walk_sound 112 _ _ _ _ 0xd0e117488c0f5064aa32c391964844aa7664478d4689b2a688079a3624537288869548c110f4410a3262b4922466599c227520e1eed9903ce9b921ad8a9f6ae081868cd0b454e92a472152b80e2021b3ca8f94561c9296e4c517 0 (by decide +kernel) 119
private theorem h8 : ¬Fits 119 0x7fe7ffffffffffffffffffffffe3b0 0xfffffe000000000000000000000000 0x800800000000000000000000000800 0x801000000000000000000000001002 := by
  exact walk_sound 110 _ _ _ _ 0x1e62542115048f1f40344a83454b2d343c7057444aa52a69a961c75133263c2a13c9531240959a126103ba4c50f2c7448aac3248ea82299d933ae86b520504a00ee11044270805447169d229cd0e34847936868704289531f527898740911a25284908 0 (by decide +kernel) 119
private theorem h9 : ¬Fits 119 0x7fe7ffffffffffffffffffffffe3b0 0xfff800000000000000000000000000 0x802802000000000000000000000802 0x801000000000000000000000001002 := by
  exact walk_sound 110 _ _ _ _ 0xd162d267ca214280a9d547ddb556850224838cbb303543966610a332398236260b96 0 (by decide +kernel) 119
private theorem h10 : ¬Fits 119 0x7fe7ffffffffffffffffffffffe3b0 0xfff800000000000000000000000000 0x800800000000000000000000000800 0x803004000000000000000000001006 := by
  exact walk_sound 110 _ _ _ _ 0x3548dd29b3a78aa12c8c4040e4d29e383c205268ce1a20153bb26203926a9489e42c8b171e410a02eed19f664878e1adda262461193089d8b47470f130e7d41a323822344e490772b98ba088da370e40a89 0 (by decide +kernel) 119
private theorem h11 : ¬Fits 119 0x7fe7ffffffffffffffffffffffe7b0 0xfff800000000000000000000000000 0x800800000000000000000000000800 0x801000000000000000000000001002 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h8
  · intro e0 bit; exact h9
  · intro e0 e1 bit; exact h10
private theorem h12 : ¬Fits 119 0x7ff7ffffffffffffffffffffffe7b0 0xfff800000000000000000000000000 0x800800000000000000000000000000 0x801000000000000000000000001002 := by
  apply split (p:=108) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h11
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h13 : ¬Fits 119 0x7ff7ffffffffffffffffffffffefb0 0xfff800000000000000000000000000 0x800800000000000000000000000000 0x800000000000000000000000001000 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h6
  · intro e0 bit; exact h7
  · intro e0 e1 bit; exact h12
private theorem h14 : ¬Fits 119 0x7fffffffffffffffffffffffffefb0 0xfff800000000000000000000000000 0x800800000000000000000000000000 0x800000000000000000000000000000 := by
  apply split (p:=107) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h13
private theorem h15 : ¬Fits 119 0x7fffffffffffffffffffffffffffb0 0xfff800000000000000000000000000 0x800000000000000000000000000000 0x800000000000000000000000000000 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h2
  · intro e0 bit; exact h14
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h16 : ¬Fits 119 0x7dfffffffffffffffffffffffffd80 0xffffff800000000000000000000000 0x820000000000000000000000000000 0x800000000000000000000000000040 := by
  exact walk_sound 111 _ _ _ _ 0x70a326288ba33c6089a22292943e2050d3c4500e34659981a1d62e6258c9d56a5b3b6a343b53c7089d529111e302d99c2c80bad3a2ce1c167102d425d396387c720704102222304221c51d144a8cf910ea48af267d1b5527d81e3889339229d2ab60bda271ae4b983e3d41552e47a328e92196668b3636a58ab48c132866b9012 0 (by decide +kernel) 119
private theorem h17 : ¬Fits 119 0x7dfffffffffffffffffffffffffd80 0xffff00000000000000000000000000 0x824100000000000000000000000000 0x800000000000000000000000000040 := by
  exact walk_sound 111 _ _ _ _ 0x224c69b906c2068e26589182e58e172ca5d2f1c219142ce14aa36710271abc8a476385363c552a3628c62140e080d4c60f1038ecbb45cecb086e8cea36874a1d46c95161ac8daa44e4934627070f 0 (by decide +kernel) 119
private theorem h18 : ¬Fits 119 0x7dbffffffffffffffffffffffffc80 0xffffff000000000000000000000000 0x820000000000000000000000000208 0x804000000000000000000000000040 := by
  exact walk_sound 109 _ _ _ _ 0x1ca32e8100e1674d9156c4b8e1438ea02864e97147d996201d8232a8d29b6a5458e3e40f211e6dd141c1d3a740750104090f26424c5073e8c5386a392102698c1e2a64fa314e1cb52284b2366ecc3a66c8b2c6ae0d8d 0 (by decide +kernel) 119
private theorem h19 : ¬Fits 119 0x7dbffffffffffffffffffffffffc80 0xffff00000000000000000000000000 0x82820000000000000000000000020a 0x804000000000000000000000000040 := by
  exact walk_sound 109 _ _ _ _ 0xe92114460b8a386ca8f3c71c161ecd93b387c623144c61c463cfa12029396427098b1abce12406858d40906223234587327c8273249138241c5394240fa0222d1b1745061656851236a7878e 0 (by decide +kernel) 119
private theorem h20 : ¬Fits 119 0x7dbffffffffffffffffffffffffc80 0xffff00000000000000000000000000 0x820000000000000000000000000208 0x80c040000000000000000000000040 := by
  exact walk_sound 109 _ _ _ _ 0x3b649069e284db1b3e290221441ba11c9100a16454123c94e0d1c7918c3e9cc12163dd9e14908a0342969a366850e1e9518f38d478e3ed49903ae078c14959121698a9c3c6070a466da961c3d119207d915187dd8c6a4450b1ab119546590a120919161c34f932cb51143658f2f4244587 0 (by decide +kernel) 119
private theorem h21 : ¬Fits 119 0x7dbffffffffffffffffffffffffd80 0xffff00000000000000000000000000 0x820000000000000000000000000208 0x804000000000000000000000000040 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h18
  · intro e0 bit; exact h19
  · intro e0 e1 bit; exact h20
private theorem h22 : ¬Fits 119 0x7dfffffffffffffffffffffffffd80 0xffff00000000000000000000000000 0x820000000000000000000000000000 0x804000000000000000000000000040 := by
  apply split (p:=110) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h21
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h23 : ¬Fits 119 0x7dffffffffffffffffffffffffff80 0xffff00000000000000000000000000 0x820000000000000000000000000000 0x800000000000000000000000000040 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h16
  · intro e0 bit; exact h17
  · intro e0 e1 bit; exact h22
private theorem h24 : ¬Fits 119 0x75dffffffffffffffffffffffffb80 0xfffffc000000000000000000000000 0x8a2000000000000000000000000000 0x800000000000000000000000000450 := by
  exact walk_sound 109 _ _ _ _ 0x1ca52a74f1030e0a8d1caca94444118c76407094440eba48252985e4c60f424929a1a75c121838424287128e4ad8c0d4e4cd251e79c984eacd8c208d2a172888875e7899c4844a99544513422547a774dd58c2060fa03e39110109cc2258d481246dd02754b501a26b8ea55a84b0b 0 (by decide +kernel) 119
private theorem h25 : ¬Fits 119 0x75dffffffffffffffffffffffff380 0xfffffe000000000000000000000000 0x8a2288000000000000000000000000 0x800000000000000000000000000450 := by
  exact walk_sound 108 _ _ _ _ 0x15a21ebdca54058ea23e58f141c4529c2e6910e3678e136a38a10 0 (by decide +kernel) 119
private theorem h26 : ¬Fits 119 0x75dffffffffffffffffffffffff380 0xfff000000000000000000000000000 0x8a33cc510000000000000000000000 0x800000000000000000000000000450 := by
  exact walk_sound 108 _ _ _ _ 0x1922249469e3440f34263049e3e3d0b9223113a262442342d880f46d498946d899e6261b8d122039d46919921e847b63a9d1185e6cca36864a0e 0 (by decide +kernel) 119
private theorem h27 : ¬Fits 119 0x75dffffffffffffffffffffffff380 0xfff000000000000000000000000000 0x8a2288000000000000000000000000 0x801000000000000000000000000450 := by
  exact walk_sound 108 _ _ _ _ 0xd1092428869d723478e727cba21a79a95222158e368c91d3851034203861f4c39037183ca2368446ba10e861212e50a220812883e40e0d1248e252c886253a48424503593a2824707 0 (by decide +kernel) 119
private theorem h28 : ¬Fits 119 0x75dffffffffffffffffffffffffb80 0xfff000000000000000000000000000 0x8a2288000000000000000000000000 0x800000000000000000000000000450 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h25
  · intro e0 bit; exact h26
  · intro e0 e1 bit; exact h27
private theorem h29 : ¬Fits 119 0x75dfffffffffffffffffffffffff80 0xfff000000000000000000000000000 0x8a2000000000000000000000000000 0x800000000000000000000000000450 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h24
  · intro e0 bit; exact h28
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h30 : ¬Fits 119 0x7ddfffffffffffffffffffffffff80 0xfff000000000000000000000000000 0x8a2000000000000000000000000000 0x800000000000000000000000000440 := by
  apply split (p:=115) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h29
private theorem h31 : ¬Fits 119 0x7dffffffffffffffffffffffffff80 0xfff000000000000000000000000000 0x8a2000000000000000000000000000 0x800000000000000000000000000040 := by
  apply split (p:=109) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h30
private theorem h32 : ¬Fits 119 0x75ffffffffffffffffffffffffef00 0xfffffffe0000000000000000000000 0x820000000000000000000000000010 0x880000000000000000000000000044 := by
  exact walk_sound 109 _ _ _ _ 0x5d5af562881a4240e32245969b3cbd09034594965668a136a787af4495018 0 (by decide +kernel) 119
private theorem h33 : ¬Fits 119 0x75ffffffffffffffffffffffffef00 0xffffe0000000000000000000000000 0x820820000000000000000000000010 0x880000000000000000000000000044 := by
  exact walk_sound 109 _ _ _ _ 0x8550b1ec5b9d32811101e6d219406890f74e58ad40708a740d8b1014a5d392ec4e1a2a8d22930dcb10149d19c4258d14125cf9d4648708 0 (by decide +kernel) 119
private theorem h34 : ¬Fits 119 0x75ffffffffffffffffffffffffef00 0xffffe0000000000000000000000000 0x820000000000000000000000000010 0x880880000000000000000000000044 := by
  exact walk_sound 109 _ _ _ _ 0x2152d9d9d428881f3290d983848aaf663569c3474c243e6149a205042730359b73e48c163a90e9a2c392a05c5c88b646c80a 0 (by decide +kernel) 119
private theorem h35 : ¬Fits 119 0x75ffffffffffffffffffffffffff00 0xffffe0000000000000000000000000 0x820000000000000000000000000010 0x880000000000000000000000000044 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h32
  · intro e0 bit; exact h33
  · intro e0 e1 bit; exact h34
private theorem h36 : ¬Fits 119 0x74fffffffffffffffffffffffffd00 0xfffff8000000000000000000000000 0x830400000000000000000000000010 0x8800000000000000000000000000cc := by
  exact walk_sound 108 _ _ _ _ 0x161d265cd12288d48b4650b0f20950a51479191108daba242d02b1869a1620d50245488a0d 0 (by decide +kernel) 119
private theorem h37 : ¬Fits 119 0x74fffffffffffffffffffffffffd00 0xfff000000000000000000000000000 0x834582000000000000000000000010 0x8800000000000000000000000000cc := by
  exact walk_sound 108 _ _ _ _ 0x7383c9071240748a0625080c34846226e487222ec8b111a29aa22690a1f3e48eb12c3462536d490e40e86bb1c3c5086c7c71c344842334e8908148910846d088f1a808b13434935386c997443cda61a991211c308286e88b261e791981c4441f42392ae2c4860b 0 (by decide +kernel) 119
private theorem h38 : ¬Fits 119 0x74fffffffffffffffffffffffffd00 0xfff000000000000000000000000000 0x830400000000000000000000000010 0x8844000000000000000000000000cc := by
  exact walk_sound 108 _ _ _ _ 0x68c4c981ac4d983c6c88f18c8c15429460f446599420385b4425121b624870f3e889a4664c78b14ed21344797161a45aa22890f921c91b161829a9f1e8dc9420a1198645488c427071d645879e6455d8d1828588 0 (by decide +kernel) 119
private theorem h39 : ¬Fits 119 0x74ffffffffffffffffffffffffff00 0xfff000000000000000000000000000 0x830400000000000000000000000010 0x8800000000000000000000000000cc := by
  apply split (p:=9) (by decide)
  · intro bit; exact h36
  · intro e0 bit; exact h37
  · intro e0 e1 bit; exact h38
private theorem h40 : ¬Fits 119 0x75ffffffffffffffffffffffffff00 0xfff000000000000000000000000000 0x830400000000000000000000000010 0x880000000000000000000000000044 := by
  apply split (p:=112) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h39
private theorem h41 : ¬Fits 119 0x74effffffffffffffffffffffff700 0xfffffe000000000000000000000000 0x8200000000000000000000000008b2 0x891000000000000000000000000044 := by
  exact walk_sound 107 _ _ _ _ 0x13222a4cd192caca1f3ad0b9012e12124c806894cd8a8f10e9196505ce213c447085058f23403c6a732d8c11102509d286da141a9119148d0a8e107c934323d599449080918b49963ec49153a848272c7c6884a7da161e253276c84a0a 0 (by decide +kernel) 119
private theorem h42 : ¬Fits 119 0x74effffffffffffffffffffffff700 0xfff000000000000000000000000000 0x8200000000000000000000000008b2 0x891122000000000000000000000044 := by
  exact walk_sound 107 _ _ _ _ 0xd4c9d2478e912ec921468789a41a2989b26848a21878a8a109c89b4a9440c3e9489c625460a20e1b21183989c2a8888d70949201ea4b931a2189d2e948a13c350b722384224044f371a389a42ec8a9110305207080a1d3e5102222286b4364d31c22293352c40609 0 (by decide +kernel) 119
private theorem h43 : ¬Fits 119 0x74efffffffffffffffffffffffff00 0xfff000000000000000000000000000 0x8200000000000000000000000008b2 0x891000000000000000000000000044 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h41
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h42
private theorem h44 : ¬Fits 119 0x75efffffffffffffffffffffffff00 0xfff000000000000000000000000000 0x820000000000000000000000000830 0x891000000000000000000000000044 := by
  apply split (p:=112) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h43
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h45 : ¬Fits 119 0x75ffffffffffffffffffffffffff00 0xfff000000000000000000000000000 0x820000000000000000000000000010 0x891000000000000000000000000044 := by
  apply split (p:=108) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h44
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h46 : ¬Fits 119 0x75ffffffffffffffffffffffffff80 0xfff000000000000000000000000000 0x820000000000000000000000000010 0x880000000000000000000000000044 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h35
  · intro e0 bit; exact h40
  · intro e0 e1 bit; exact h45
private theorem h47 : ¬Fits 119 0x7dffffffffffffffffffffffffff80 0xfff000000000000000000000000000 0x820000000000000000000000000000 0x880000000000000000000000000044 := by
  apply split (p:=115) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h46
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h48 : ¬Fits 119 0x7dffffffffffffffffffffffffff90 0xfff000000000000000000000000000 0x820000000000000000000000000000 0x800000000000000000000000000040 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h23
  · intro e0 bit; exact h31
  · intro e0 e1 bit; exact h47
private theorem h49 : ¬Fits 119 0x79effffffffffffffffffffffff780 0xfffffc000000000000000000000000 0x861000000000000000000000000000 0x800000000000000000000000000860 := by
  exact walk_sound 109 _ _ _ _ 0xe91153e8071f3c4c48c3478a214e304a2665070d6844e213a3c82d4a759931e24f8f4c6488f3ccc90d181dba02a70d99288c69c464108d4e7090c0e78e1038e87924e995b926384a5207128e4658f0d1884e903accb110e8049d423ce98764c720428d92224217a52890d102a85c9b3ed08151e74d9638e87123a7929c103cc1e6e3c7094ae4f9a687cca222cce266684a0a 0 (by decide +kernel) 119
private theorem h50 : ¬Fits 119 0x79effffffffffffffffffffffff780 0xfe1fc0000000000000000000000000 0x8e7100000000000000000000000000 0x800000000000000000000000000860 := by
  exact walk_sound 109 _ _ _ _ 0x374045c1d2e90f8e1241a9d307928a36dc90d181d0ba5848a0e5c6cb9c74486115e60ca1464869f483941e26284887090b266c6049262711a92c3851e3c30bab3234db630b0e294824507407caa3685c8a23a94c943ac4c183e9d923122840f 0 (by decide +kernel) 119
private theorem h51 : ¬Fits 119 0x79effffffffffffffffffffffff780 0xfe1fc0000000000000000000000000 0x861000000000000000000000000000 0x8800000000000000000000000008e6 := by
  exact walk_sound 109 _ _ _ _ 0xecf0e6664b154a207ac2c5d10838c0b9120a4a1a2ec8d90387081c585888a385cda0344452348d490e1025a1d3094f8f207918e42cca10147528f444559814391a3442983b223043a4261a9a22597972028da118a130a3ee0a0e12a4e3b306d0967068687 0 (by decide +kernel) 119
private theorem h52 : ¬Fits 119 0x79effffffffffffffffffffffff790 0xfe1fc0000000000000000000000000 0x861000000000000000000000000000 0x800000000000000000000000000860 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h49
  · intro e0 bit; exact h50
  · intro e0 e1 bit; exact h51
private theorem h53 : ¬Fits 119 0x79fffffffffffffffffffffffff790 0xfe1fc0000000000000000000000000 0x861000000000000000000000000000 0x800000000000000000000000000060 := by
  apply split (p:=108) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h52
private theorem h54 : ¬Fits 119 0x79fffffffffffffffffffffffff790 0xfe0000000000000000000000000000 0x8610c2000000000000000000000000 0x800000000000000000000000000060 := by
  exact walk_sound 111 _ _ _ _ 0xd8f137494a0a3ea4c0e3e74aa636dcc8f1430fa82a7561d1e293b738818371e386a6305c896305cd154aad8b640d8a26426d5194c8513b74ad32722b4ba2389142d7444b10 0 (by decide +kernel) 119
private theorem h55 : ¬Fits 119 0x79fffffffffffffffffffffffff790 0xfe0000000000000000000000000000 0x861000000000000000000000000000 0x801000000000000000000000000060 := by
  exact walk_sound 111 _ _ _ _ 0x1d9f3a54f1d1e61da126dd1113c7c68c1c29b9d2094e11247cf1344793161c34609749493a44451221e386b74048f241c34ea01e795181a304b2445909a6e3c691467869f6e4088c1421134628088e2c748a4183d69e2678f121c7131546e090f1a29da73081010149508c42dc9921e217a428692141e8510f48dc911208cf8e40e888c40e490d50dd3a21028487 0 (by decide +kernel) 119
private theorem h56 : ¬Fits 119 0x79ffffffffffffffffffffffffff90 0xfe0000000000000000000000000000 0x861000000000000000000000000000 0x800000000000000000000000000060 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h53
  · intro e0 bit; exact h54
  · intro e0 e1 bit; exact h55
private theorem h57 : ¬Fits 119 0x7dffffffffffffffffffffffffff90 0xfe0000000000000000000000000000 0x861000000000000000000000000000 0x800000000000000000000000000040 := by
  apply split (p:=114) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h56
private theorem h58 : ¬Fits 119 0x79fffffffffffffffffffffffffb80 0xfffff8000000000000000000000000 0x820000000000000000000000000020 0x840000000000000000000000000042 := by
  exact walk_sound 110 _ _ _ _ 0x1cb8649c99f40413a11e2109b2a1c6204a2d01c2025da644aca900e80c126aec9881a9db9e463d0934c609144e44ea41679b9820a51b8283c49a76e8db94484eb93a5dc3536ece0e 0 (by decide +kernel) 119
private theorem h59 : ¬Fits 119 0x79dffffffffffffffffffffffff980 0xfffff0000000000000000000000000 0x822080000000000000000000000020 0x840000000000000000000000000462 := by
  exact walk_sound 108 _ _ _ _ 0x3a3e4d08e4084419726038d2270d9738a0d961870d923edca914c64724667880b 0 (by decide +kernel) 119
private theorem h60 : ¬Fits 119 0x79dffffffffffffffffffffffff980 0xffe000000000000000000000000000 0x826190400000000000000000000020 0x840000000000000000000000000462 := by
  exact walk_sound 108 _ _ _ _ 0x363a5111446211996858407166d09228d0c35104c7273ed43b4104da205494f2a3e691a81c2c8303a5d120483862142411b6283858f 0 (by decide +kernel) 119
private theorem h61 : ¬Fits 119 0x79dffffffffffffffffffffffff980 0xffe000000000000000000000000000 0x822080000000000000000000000020 0x844200000000000000000000000462 := by
  exact walk_sound 108 _ _ _ _ 0xd591b243da172c9478d6c78aa4665c78e668499e425110c1a812183cd0a121e219a01c3881e2c7519740cca101ed8f143a7890d44719172230e1d1e719941865917743470b6080930305113b243070848d8b1c4e34db02c3071d664871c6259b0e202c407 0 (by decide +kernel) 119
private theorem h62 : ¬Fits 119 0x79dffffffffffffffffffffffffb80 0xffe000000000000000000000000000 0x822080000000000000000000000020 0x840000000000000000000000000462 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h59
  · intro e0 bit; exact h60
  · intro e0 e1 bit; exact h61
private theorem h63 : ¬Fits 119 0x79fffffffffffffffffffffffffb80 0xffe000000000000000000000000000 0x822080000000000000000000000020 0x840000000000000000000000000042 := by
  apply split (p:=109) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h62
private theorem h64 : ¬Fits 119 0x79dffffffffffffffffffffffff980 0xfffff0000000000000000000000000 0x820000000000000000000000000430 0x842100000000000000000000000042 := by
  exact walk_sound 108 _ _ _ _ 0xd54a524b4b174a8080e16913966460712349881c423441e24a0c131c1d3a02098d944899d90168cfb92a40e1b64906986a653a5366c88b6a6838f 0 (by decide +kernel) 119
private theorem h65 : ¬Fits 119 0x79dffffffffffffffffffffffff980 0xffe000000000000000000000000000 0x824100000000000000000000000432 0x842100000000000000000000000042 := by
  exact walk_sound 108 _ _ _ _ 0x1c32246c7a5266929118d8f93466d91316407354a4d0a1203119e248db941c34432405509d423059046809a534405a4744c60e6c989a03a405954671b151c3531e684869a6455c8d1c30407 0 (by decide +kernel) 119
private theorem h66 : ¬Fits 119 0x79dffffffffffffffffffffffff980 0xffe000000000000000000000000000 0x820000000000000000000000000430 0x846310800000000000000000000042 := by
  exact walk_sound 108 _ _ _ _ 0x6dbb574e4a983c9038f3e8489770949b53c4d18d18c8d9544450323e48588645cc222088c332a405b9384ceb5243521e645c80b101da213064b9c4c790100e2d6123e84d900e918b8243440e 0 (by decide +kernel) 119
private theorem h67 : ¬Fits 119 0x79dffffffffffffffffffffffffb80 0xffe000000000000000000000000000 0x820000000000000000000000000430 0x842100000000000000000000000042 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h64
  · intro e0 bit; exact h65
  · intro e0 e1 bit; exact h66
private theorem h68 : ¬Fits 119 0x79fffffffffffffffffffffffffb80 0xffe000000000000000000000000000 0x820000000000000000000000000020 0x842100000000000000000000000042 := by
  apply split (p:=109) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h67
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h69 : ¬Fits 119 0x79ffffffffffffffffffffffffff80 0xffe000000000000000000000000000 0x820000000000000000000000000020 0x840000000000000000000000000042 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h58
  · intro e0 bit; exact h63
  · intro e0 e1 bit; exact h68
private theorem h70 : ¬Fits 119 0x71fffffffffffffffffffffffffb80 0xfe3f80000000000000000000000000 0x8a2000000000000000000000000022 0x840000000000000000000000000052 := by
  exact walk_sound 109 _ _ _ _ 0x1cba3c587b8425cf203e444906e70c22343c89e4250f3626447086888b3534590b62a344b2304cda51e24f39263441f50352371e452276c8c80c0ed4f913a34a196a9c8093c6c929405060e6a84a206c5869b765922b2a4060f708892744986873c91d92209499b42492a20e6d5961840b973a61d17767088b 0 (by decide +kernel) 119
private theorem h71 : ¬Fits 119 0x71fffffffffffffffffffffffffb80 0xfe0000000000000000000000000000 0x8a2288000000000000000000000022 0x840000000000000000000000000052 := by
  exact walk_sound 109 _ _ _ _ 0x1bae44484b03e4d2081644fa61e851103ee88871230f9f2489b901e84f0c42c48921035ca02e9ce1d60489987679c364e88e3b4a551221235b1f2c9cbaf262468b1eb0c934e906147480a9836683a22698c12102c69d4a50db92c30fbb308dd941e2c48e 0 (by decide +kernel) 119
private theorem h72 : ¬Fits 119 0x71fffffffffffffffffffffffffb80 0xfe0000000000000000000000000000 0x8a2000000000000000000000000022 0x842100000000000000000000000052 := by
  exact walk_sound 109 _ _ _ _ 0xd9cbb6c7481f24dd28c388880d2ad8f8f3c9c7106c58b9d765098b0edcf90428c8116c7082118705921ac9c25208910d188910d48d490c161c4343844f9d2e4931a2c8c927465db9620304393271039284d2164e6099a6c55c8d1820709 0 (by decide +kernel) 119
private theorem h73 : ¬Fits 119 0x71ffffffffffffffffffffffffff80 0xfe0000000000000000000000000000 0x8a2000000000000000000000000022 0x840000000000000000000000000052 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h70
  · intro e0 bit; exact h71
  · intro e0 e1 bit; exact h72
private theorem h74 : ¬Fits 119 0x79ffffffffffffffffffffffffff80 0xfe0000000000000000000000000000 0x8a2000000000000000000000000022 0x840000000000000000000000000042 := by
  apply split (p:=115) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h73
private theorem h75 : ¬Fits 119 0x71bffffffffffffffffffffffff980 0xfe7f9fc00000000000000000000000 0x820000000000000000000000000238 0x8c4000000000000000000000000046 := by
  exact walk_sound 107 _ _ _ _ 0xd9419448441e6e3c713647c99f3e487a448212976a4c40744d490c1a95d353add010 0 (by decide +kernel) 119
private theorem h76 : ¬Fits 119 0x71bffffffffffffffffffffffff980 0xfe7f00000000000000000000000000 0x822080000000000000000000000238 0x8c4000000000000000000000000046 := by
  exact walk_sound 107 _ _ _ _ 0x343a35b3726587a418711931c9899a4c491954e58a0c16e92964a495981e390a5268dc121c3043a4a59313387d10d1c20fa41a7da931c2d11e1e8dd121a8c9a82e35abb202c607 0 (by decide +kernel) 119
private theorem h77 : ¬Fits 119 0x71bffffffffffffffffffffffff980 0xfe7f00000000000000000000000000 0x820000000000000000000000000238 0x8c6310000000000000000000000046 := by
  exact walk_sound 107 _ _ _ _ 0x364a44d8e5c54b253e1c58f4230e2128553954c6c80b1aa4e172c5cd105c54f263c8080b0e8931124b0b351c4c688 0 (by decide +kernel) 119
private theorem h78 : ¬Fits 119 0x71bffffffffffffffffffffffffd80 0xfe7f00000000000000000000000000 0x820000000000000000000000000238 0x8c4000000000000000000000000046 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h75
  · intro e0 bit; exact h76
  · intro e0 e1 bit; exact h77
private theorem h79 : ¬Fits 119 0x71fffffffffffffffffffffffffd80 0xfe7f00000000000000000000000000 0x820000000000000000000000000030 0x8c4000000000000000000000000046 := by
  apply split (p:=110) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h78
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h80 : ¬Fits 119 0x71fffffffffffffffffffffffffd80 0xfe0000000000000000000000000000 0x824100000000000000000000000030 0x8c4000000000000000000000000046 := by
  exact walk_sound 109 _ _ _ _ 0xd91933039ba32031b9e188cd8c2235c25208918c148ce22305868b6c94aa3424061c4048fba282c6ae265118e444d3192231193486079f703c70b46b898a10d9015448458e3c8c8a43694a901631b9d2a8d00d168100b6e4478a6c68a1e3a3c59d3a34db628389204049aa43c78898706d28b208528a44dc98b2230407 0 (by decide +kernel) 119
private theorem h81 : ¬Fits 119 0x71fffffffffffffffffffffffffd80 0xfe0000000000000000000000000000 0x820000000000000000000000000030 0x8c4620000000000000000000000046 := by
  exact walk_sound 109 _ _ _ _ 0x36687cd223cb0f1230e1194323469e40407395234fa9364c7bb6074c114e64c193a508076c7c924385879b4248cb5263c38a16d90916c6ca10707489f3c4078e74748a03e387a43a94c13107d18a3eb8a0f42e08a16e447880e35c22246d2974074b8a20a0a193c70b13408c998566478a10e5019407881f2c5078b605099b62548166651b8d242038c 0 (by decide +kernel) 119
private theorem h82 : ¬Fits 119 0x71ffffffffffffffffffffffffff80 0xfe0000000000000000000000000000 0x820000000000000000000000000030 0x8c4000000000000000000000000046 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h79
  · intro e0 bit; exact h80
  · intro e0 e1 bit; exact h81
private theorem h83 : ¬Fits 119 0x79ffffffffffffffffffffffffff80 0xfe0000000000000000000000000000 0x820000000000000000000000000020 0x8c4000000000000000000000000046 := by
  apply split (p:=115) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h82
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h84 : ¬Fits 119 0x79ffffffffffffffffffffffffff90 0xfe0000000000000000000000000000 0x820000000000000000000000000020 0x840000000000000000000000000042 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h69
  · intro e0 bit; exact h74
  · intro e0 e1 bit; exact h83
private theorem h85 : ¬Fits 119 0x7dffffffffffffffffffffffffff90 0xfe0000000000000000000000000000 0x820000000000000000000000000000 0x840000000000000000000000000042 := by
  apply split (p:=114) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h84
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h86 : ¬Fits 119 0x7dffffffffffffffffffffffffffb0 0xfe0000000000000000000000000000 0x820000000000000000000000000000 0x800000000000000000000000000040 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h48
  · intro e0 bit; exact h57
  · intro e0 e1 bit; exact h85
private theorem h87 : ¬Fits 119 0x7fffffffffffffffffffffffffffb0 0xfe0000000000000000000000000000 0x820000000000000000000000000000 0x800000000000000000000000000000 := by
  apply split (p:=113) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h86
private theorem h88 : ¬Fits 119 0x7ffffffffffffffffffffffffffff0 0xfe0000000000000000000000000000 0x800000000000000000000000000000 0x800000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h15
  · intro e0 bit; exact h87
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h89 : ¬Fits 119 0x6ffffffffffffffffffffffffff760 0xffffffc00000000000000000000000 0x900000000000000000000000000000 0x800000000000000000000000000008 := by
  exact walk_sound 112 _ _ _ _ 0x9cd0a62a4f201a78da34c409284278d8e766172b10d8a930a44f36288dcaf44214ac5e7092a5ec4a9b6660c97569919926c8e36548522b50954a21488c2c1aa4f96 0 (by decide +kernel) 119
private theorem h90 : ¬Fits 119 0x6ffffffffffffffffffffffffff760 0xfffe00000000000000000000000000 0x901200000000000000000000000000 0x800000000000000000000000000008 := by
  exact walk_sound 112 _ _ _ _ 0x1d3881bba183442f601598610794176cccfa2288829356e51ad3e91619384531c188d2a020190a96e4c421725060932d87b6206911044e089460890b71e251b326912af441430a2c6dc9e26a199b206cf263a517171ee90333a6cc2a6a6868e 0 (by decide +kernel) 119
private theorem h91 : ¬Fits 119 0x6ffffffffffffffffffffffffff760 0xfffe00000000000000000000000000 0x900000000000000000000000000000 0x801000000000000000000000000008 := by
  exact walk_sound 112 _ _ _ _ 0x1db1382498e7690bae466cd1f28306ab3860d1d2e3d5254aa8c151a2951a14d0e9e2a3529a64546933698c353e3ceae444c8055c8ca203438a9e4a3d1312e386283470bb6323912544d8a110cc1296465dd941c3d2271c888a21c14e3b303451a4438e9a1c1920e506878a42807bb203531f2494fba1c44e123470e19766c28c46edca2329179c22c8f134880a8f4681c97188d31e2cc8cae4250488 0 (by decide +kernel) 119
private theorem h92 : ¬Fits 119 0x6fffffffffffffffffffffffffff60 0xfffe00000000000000000000000000 0x900000000000000000000000000000 0x800000000000000000000000000008 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h89
  · intro e0 bit; exact h90
  · intro e0 e1 bit; exact h91
private theorem h93 : ¬Fits 119 0x6effffffffffffffffffffffffff20 0xfffc00000000000000000000000000 0x912000000000000000000000000000 0x800000000000000000000000000088 := by
  exact walk_sound 111 _ _ _ _ 0x1c21403c81c402d09e1e308af5e5d6243479c9e302ceb542510ab42448083ee109730e8f2958b523922506b4405909c2468c93103528d38947a63248805428920834d4b923090d241081c8e24145a540a86a74a7c80b586c7b922394183c58d202ed1c990a258a22ca5d93246529f5e4cb0f588849e244d0ae24591b14070fa762ad432766460a 0 (by decide +kernel) 119
private theorem h94 : ¬Fits 119 0x6cfffffffffffffffffffffffffd20 0xff7f80000000000000000000000000 0x936480000000000000000000000000 0x8000000000000000000000000000c8 := by
  exact walk_sound 109 _ _ _ _ 0xdcf924ce1396322c99a4064521286d0113480e8a1ab4e9726a8e96408db9372ec72536b92b51628690 0 (by decide +kernel) 119
private theorem h95 : ¬Fits 119 0x6cfffffffffffffffffffffffffd20 0xff0000000000000000000000000000 0x936db2400000000000000000000000 0x8000000000000000000000000000c8 := by
  exact walk_sound 109 _ _ _ _ 0xc9c1f228d01016e4a164639114486470b10c8f9840e488f468c69d6c508080a88f1244e0a0844e890e72405a738dca113edc9a93e95208161451f4e354352c4d3ad665ddba6e7cf182c41c9f483499f4234b2f323c90c 0 (by decide +kernel) 119
private theorem h96 : ¬Fits 119 0x6cfffffffffffffffffffffffffd20 0xff0000000000000000000000000000 0x936480000000000000000000000000 0x8040000000000000000000000000c8 := by
  exact walk_sound 109 _ _ _ _ 0x1bb94a3880c3a8489e3e4850f5a949a02c8d1a0187da9414405ba3c4d09e1a451202089a921a2dc182c8c6a26e486232894c8f2894c361c3458a10e4d91428058f3e88923724058e428c6243e2c5227231d0e20d86a72c6cc251e94d26323c628709d13a3660d1a322d2a21688e961444405 0 (by decide +kernel) 119
private theorem h97 : ¬Fits 119 0x6cffffffffffffffffffffffffff20 0xff0000000000000000000000000000 0x936480000000000000000000000000 0x8000000000000000000000000000c8 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h94
  · intro e0 bit; exact h95
  · intro e0 e1 bit; exact h96
private theorem h98 : ¬Fits 119 0x6effffffffffffffffffffffffff20 0xff0000000000000000000000000000 0x936480000000000000000000000000 0x800000000000000000000000000088 := by
  apply split (p:=113) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h97
private theorem h99 : ¬Fits 119 0x6cffffffffffffffffffffffffff00 0xfff800000000000000000000000000 0x912000000000000000000000000048 0x82000000000000000000000000008a := by
  exact walk_sound 109 _ _ _ _ 0xdd212408071a726069b4040db0303c48c6a847a06a4c81d4638fba22344213a8c6882484d3032204b6707940e28a0c984a7c490387881e64587881898e971a9c81e3e40e3a323c4194255136225070b6e94b21428c80d4848f234a4119b665c80b129cb9d3a7480d34907aa34404a626cca0e2eccc36123c588687caa0404471d3e452b42c406a82668ab3365cda22ae8c923c5d425426060a 0 (by decide +kernel) 119
private theorem h100 : ¬Fits 119 0x68fffffffffffffffffffffffffe00 0xffff00000000000000000000000000 0x95a90000000000000000000000004a 0x8200000000000000000000000000aa := by
  exact walk_sound 107 _ _ _ _ 0x72e14983a396163c95d17163dca03270e9134a8c121a29ca13078f0e40ec90d166910d32c0a8e36ec83b143c609 0 (by decide +kernel) 119
private theorem h101 : ¬Fits 119 0x68fffffffffffffffffffffffffe00 0xff0000000000000000000000000000 0x95bda900000000000000000000004a 0x8200000000000000000000000000aa := by
  exact walk_sound 107 _ _ _ _ 0xdcb96484d2a1422520f486860b1c8918e40e8a0c30c8bb8183c6b24654d261285b9522c0a1674e511536ece173e8848c3668c1e744c48b20d97982e40f9e405c8a62268998384919c1679597223848a 0 (by decide +kernel) 119
private theorem h102 : ¬Fits 119 0x68fffffffffffffffffffffffffe00 0xff0000000000000000000000000000 0x95a90000000000000000000000004a 0x8282000000000000000000000000aa := by
  exact walk_sound 107 _ _ _ _ 0x1d386a68ba0122939d2a591124231d1b2c8510b148ce151ed86b03a48a9e2c411a21265b1818291974e6481f6c5db8a1835194645482264499b4143078e 0 (by decide +kernel) 119
private theorem h103 : ¬Fits 119 0x68ffffffffffffffffffffffffff00 0xff0000000000000000000000000000 0x95a90000000000000000000000004a 0x8200000000000000000000000000aa := by
  apply split (p:=8) (by decide)
  · intro bit; exact h100
  · intro e0 bit; exact h101
  · intro e0 e1 bit; exact h102
private theorem h104 : ¬Fits 119 0x6cffffffffffffffffffffffffff00 0xff0000000000000000000000000000 0x95a90000000000000000000000004a 0x82000000000000000000000000008a := by
  apply split (p:=114) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h103
private theorem h105 : ¬Fits 119 0x68fffffffffffffffffffffffffe00 0xffff00000000000000000000000000 0x91200000000000000000000000006c 0x86100000000000000000000000008e := by
  exact walk_sound 107 _ _ _ _ 0x17b212edb222a9482530487a128b4b9032ccabb183c48b7690aab4c699921834e9e1879a931a819931e2509a2e6dd9a766458a 0 (by decide +kernel) 119
private theorem h106 : ¬Fits 119 0x68fffffffffffffffffffffffffe00 0xff0000000000000000000000000000 0x91b12000000000000000000000006c 0x86100000000000000000000000008e := by
  exact walk_sound 107 _ _ _ _ 0x728c89f3e54836426913528486b7424d220203111c167db1226351a11e8dd151a8daa8442c48a 0 (by decide +kernel) 119
private theorem h107 : ¬Fits 119 0x68fffffffffffffffffffffffffe00 0xff0000000000000000000000000000 0x91200000000000000000000000006c 0x86961000000000000000000000008e := by
  exact walk_sound 107 _ _ _ _ 0x6a855234a4cc212898a194830e18342c90e728920b2671090406ca8c1ed4e8e3c8890f3a9061a665481114d4e12467c5914e48ba11e3d012525880b147900b46507236c4880c6878d217058822463d1b32640609 0 (by decide +kernel) 119
private theorem h108 : ¬Fits 119 0x68ffffffffffffffffffffffffff00 0xff0000000000000000000000000000 0x91200000000000000000000000006c 0x86100000000000000000000000008e := by
  apply split (p:=8) (by decide)
  · intro bit; exact h105
  · intro e0 bit; exact h106
  · intro e0 e1 bit; exact h107
private theorem h109 : ¬Fits 119 0x6cffffffffffffffffffffffffff00 0xff0000000000000000000000000000 0x912000000000000000000000000048 0x86100000000000000000000000008e := by
  apply split (p:=114) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h108
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h110 : ¬Fits 119 0x6cffffffffffffffffffffffffff20 0xff0000000000000000000000000000 0x912000000000000000000000000048 0x82000000000000000000000000008a := by
  apply split (p:=5) (by decide)
  · intro bit; exact h99
  · intro e0 bit; exact h104
  · intro e0 e1 bit; exact h109
private theorem h111 : ¬Fits 119 0x6effffffffffffffffffffffffff20 0xff0000000000000000000000000000 0x912000000000000000000000000000 0x82000000000000000000000000008a := by
  apply split (p:=113) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h110
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h112 : ¬Fits 119 0x6effffffffffffffffffffffffff60 0xff0000000000000000000000000000 0x912000000000000000000000000000 0x800000000000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h93
  · intro e0 bit; exact h98
  · intro e0 e1 bit; exact h111
private theorem h113 : ¬Fits 119 0x6fffffffffffffffffffffffffff60 0xff0000000000000000000000000000 0x912000000000000000000000000000 0x800000000000000000000000000008 := by
  apply split (p:=112) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h112
private theorem h114 : ¬Fits 119 0x6effffffffffffffffffffffffff00 0xffffe0000000000000000000000000 0x900000000000000000000000000090 0x810000000000000000000000000008 := by
  exact walk_sound 110 _ _ _ _ 0x1236569092a2e5909f20444a7226518d46e4b90189cc9a3c7ca093c78b8c3c74d284024c2d464878866e8c971a8d19422b8f9848e0915147520a368478c48eca0d5450d184e24a2736c8b8918a4f2a44407305a5cf2d344c69c482920e48851b5723c9294a8141d4c84b0b 0 (by decide +kernel) 119
private theorem h115 : ¬Fits 119 0x6effffffffffffffffffffffffff00 0xfffc00000000000000000000000000 0x948000000000000000000000000094 0x810000000000000000000000000008 := by
  exact walk_sound 110 _ _ _ _ 0x84e0e44d878a2c89ca83894b994a4462a3461023143cfa41879d911c245ba4068d24266d4192428f241475d9118858146aec5901235c374e490a41690aac2c2c48e6c68c95482d1bb242512212cdd911431c924854ea528948272e3c50b6270ba436506236c547093678c9d4688b337668688 0 (by decide +kernel) 119
private theorem h116 : ¬Fits 119 0x6effffffffffffffffffffffffff00 0xfffc00000000000000000000000000 0x900000000000000000000000000090 0x850800000000000000000000000008 := by
  exact walk_sound 110 _ _ _ _ 0xa8921407d337404853a3c5103b243c89a6a9cb1f22a0c921634db848611222628f271e8d59524346323c54d9e283502316797951c40ea23874d13349081c404442422ec90a4a90eab4258609 0 (by decide +kernel) 119
private theorem h117 : ¬Fits 119 0x6effffffffffffffffffffffffff20 0xfffc00000000000000000000000000 0x900000000000000000000000000090 0x810000000000000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h114
  · intro e0 bit; exact h115
  · intro e0 e1 bit; exact h116
private theorem h118 : ¬Fits 119 0x6cffffffffffffffffffffffffff00 0xfff800000000000000000000000000 0x924000000000000000000000000092 0x810000000000000000000000000048 := by
  exact walk_sound 109 _ _ _ _ 0xe120e489070d387071a626080a4890413425581a1029d363c3948d28a8e174080510447d28d3ee488e102d21930952173874d23764c68a3a90b232ea8b0d148908e68ec90b1031d374448fa016908282e2c50e42787124a21210446870b3870733764050d4e64a142c68ab034751bb203453034751a728c098d148d12314796151c2c41f28d0b193c68f174e812344460609 0 (by decide +kernel) 119
private theorem h119 : ¬Fits 119 0x68fffffffffffffffffffffffffe00 0xffff00000000000000000000000000 0x96d200000000000000000000000096 0x810000000000000000000000000068 := by
  exact walk_sound 107 _ _ _ _ 0x74a091b18a8d1d487468a1c8461e4484b942c68f292e4050f748cba04030ebb2a345294c5941924a5025442c709 0 (by decide +kernel) 119
private theorem h120 : ¬Fits 119 0x68fffffffffffffffffffffffffe00 0xff0000000000000000000000000000 0x96d6d2000000000000000000000096 0x810000000000000000000000000068 := by
  exact walk_sound 107 _ _ _ _ 0xd8d953c8488f40809a3704490c3e90924207478a3860b0a3ad478b1c35394365520f48d48923ac4fb63a5c99a66e942628bcb9428b0c151435cae2e546b02c550981e3071e3e60c992c794161e30809 0 (by decide +kernel) 119
private theorem h121 : ¬Fits 119 0x68fffffffffffffffffffffffffe00 0xff0000000000000000000000000000 0x96d200000000000000000000000096 0x818100000000000000000000000068 := by
  exact walk_sound 107 _ _ _ _ 0x729cd1638312962e9073b36586bb4655199625068c7680b226a5468b6a888a5448468e4490923744868b3a7c91d5e5468a6c88a9f46388224a410b91c306aa3068d1d202c9a32898c8b18888233430b2732d460e1a28b2464485373c8881c5e585205e59d8a1838589 0 (by decide +kernel) 119
private theorem h122 : ¬Fits 119 0x68ffffffffffffffffffffffffff00 0xff0000000000000000000000000000 0x96d200000000000000000000000096 0x810000000000000000000000000068 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h119
  · intro e0 bit; exact h120
  · intro e0 e1 bit; exact h121
private theorem h123 : ¬Fits 119 0x6cffffffffffffffffffffffffff00 0xff0000000000000000000000000000 0x96d200000000000000000000000096 0x810000000000000000000000000048 := by
  apply split (p:=114) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h122
private theorem h124 : ¬Fits 119 0x68fffffffffffffffffffffffffd00 0xff7f80000000000000000000000000 0x9240000000000000000000000000b6 0x85080000000000000000000000004a := by
  exact walk_sound 107 _ _ _ _ 0x1cb642406b34a48f1c202c5383c4109a20291bb24347a92c68c9d28395a624a8c8f14c899a48451bb28492246e8080c 0 (by decide +kernel) 119
private theorem h125 : ¬Fits 119 0x68fffffffffffffffffffffffffd00 0xff0000000000000000000000000000 0x9249200000000000000000000000b6 0x85080000000000000000000000004a := by
  exact walk_sound 107 _ _ _ _ 0xdd00e44885117070a1a6a6088d2ee529044657931c351201c89b161e284313a4111c1c4cea12481c131c34e212089a951e7db933ad5324103050b 0 (by decide +kernel) 119
private theorem h126 : ¬Fits 119 0x68fffffffffffffffffffffffffd00 0xff0000000000000000000000000000 0x9240000000000000000000000000b6 0x854a8400000000000000000000004a := by
  exact walk_sound 107 _ _ _ _ 0x1b37345128e6e7c6124834ab63c590211a3919f2075a131a2da212ce5097167d0174aec90b143da9d207d1901e909194a3113b243c6b73a5cf9d1a50ea22485b141e30508 0 (by decide +kernel) 119
private theorem h127 : ¬Fits 119 0x68ffffffffffffffffffffffffff00 0xff0000000000000000000000000000 0x9240000000000000000000000000b6 0x85080000000000000000000000004a := by
  apply split (p:=9) (by decide)
  · intro bit; exact h124
  · intro e0 bit; exact h125
  · intro e0 e1 bit; exact h126
private theorem h128 : ¬Fits 119 0x6cffffffffffffffffffffffffff00 0xff0000000000000000000000000000 0x924000000000000000000000000092 0x85080000000000000000000000004a := by
  apply split (p:=114) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h127
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h129 : ¬Fits 119 0x6cffffffffffffffffffffffffff20 0xff0000000000000000000000000000 0x924000000000000000000000000092 0x810000000000000000000000000048 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h118
  · intro e0 bit; exact h123
  · intro e0 e1 bit; exact h128
private theorem h130 : ¬Fits 119 0x6effffffffffffffffffffffffff20 0xff0000000000000000000000000000 0x924000000000000000000000000092 0x810000000000000000000000000008 := by
  apply split (p:=113) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h129
private theorem h131 : ¬Fits 119 0x6cfffffffffffffffffffffffffb20 0xff3fc0000000000000000000000000 0x9000000000000000000000000000d8 0x830400000000000000000000000008 := by
  exact walk_sound 109 _ _ _ _ 0x14b6766490f428138c5c78aa3222109b34a17112e41c1a3c98f0e2884e923c8481f66487853e7c83374505a94849d8f667088d 0 (by decide +kernel) 119
private theorem h132 : ¬Fits 119 0x6cfffffffffffffffffffffffffb20 0xff0000000000000000000000000000 0x9024000000000000000000000000d8 0x830400000000000000000000000008 := by
  exact walk_sound 109 _ _ _ _ 0x1db772d8f940a25b202a354193090823404870c6c7cba43430a273ccc613202dba42884f9522d0c1044311392c3c7203e453b72a392976a6479d6c55c091a30588 0 (by decide +kernel) 119
private theorem h133 : ¬Fits 119 0x6cfffffffffffffffffffffffffb20 0xff0000000000000000000000000000 0x9000000000000000000000000000d8 0x8324c1000000000000000000000008 := by
  exact walk_sound 109 _ _ _ _ 0x15b9b225d5233a3dd38305c72144388bb4850d1e1c5c8386c7888f6e74a1f445088b2079221287499448e478b2238eba3c511221644f1f3084d30284470d 0 (by decide +kernel) 119
private theorem h134 : ¬Fits 119 0x6cffffffffffffffffffffffffff20 0xff0000000000000000000000000000 0x9000000000000000000000000000d8 0x830400000000000000000000000008 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h131
  · intro e0 bit; exact h132
  · intro e0 e1 bit; exact h133
private theorem h135 : ¬Fits 119 0x6effffffffffffffffffffffffff20 0xff0000000000000000000000000000 0x900000000000000000000000000090 0x830400000000000000000000000008 := by
  apply split (p:=113) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h134
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h136 : ¬Fits 119 0x6effffffffffffffffffffffffff60 0xff0000000000000000000000000000 0x900000000000000000000000000090 0x810000000000000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h117
  · intro e0 bit; exact h130
  · intro e0 e1 bit; exact h135
private theorem h137 : ¬Fits 119 0x6fffffffffffffffffffffffffff60 0xff0000000000000000000000000000 0x900000000000000000000000000000 0x810000000000000000000000000008 := by
  apply split (p:=112) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h136
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h138 : ¬Fits 119 0x6fffffffffffffffffffffffffffe0 0xff0000000000000000000000000000 0x900000000000000000000000000000 0x800000000000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h92
  · intro e0 bit; exact h113
  · intro e0 e1 bit; exact h137
private theorem h139 : ¬Fits 119 0x6effffffffffffffffffffffffff00 0xf7ffbc000000000000000000000000 0x990000000000000000000000000000 0x800000000000000000000000000088 := by
  exact walk_sound 110 _ _ _ _ 0x3832491221440f221e89b121a397a7307510d149d1b9244441f1a78f8b3e8470a3a746b4724089f4c5ce9e2ae4d081289a27269900f287d30f2c88fb81e4c821443552628a5c142a80d9c3680f244484c0c 0 (by decide +kernel) 119
private theorem h140 : ¬Fits 119 0x6effffffffffffffffffffffffff00 0xf7ef00000000000000000000000000 0x9b6400000000000000000000000000 0x800000000000000000000000000088 := by
  exact walk_sound 110 _ _ _ _ 0x16e908c383581c30397162e65d14243d396327dd91286d29244b4b131a289ba4860fa1705889f424cf2d2e446136a711ad4028689 0 (by decide +kernel) 119
private theorem h141 : ¬Fits 119 0x6cfffffffffffffffffffffffffd00 0xf7fff7800000000000000000000000 0x99000000000000000000000000004c 0x82000000000000000000000000008a := by
  exact walk_sound 108 _ _ _ _ 0x273261023184509d208dd901629021209900d1c74e8a1cec88b10ace98464151a144510e4c2913a2c406997080e3a30e0f0f 0 (by decide +kernel) 119
private theorem h142 : ¬Fits 119 0x6cfffffffffffffffffffffffffd00 0xf7ef00000000000000000000000000 0x994c8000000000000000000000004c 0x82000000000000000000000000008a := by
  exact walk_sound 108 _ _ _ _ 0x3ad11103a3939032a470f4838da4208d18848e1c8e142c6292c70b323240fa12c89d14162122530e888e2498e3a184050d 0 (by decide +kernel) 119
private theorem h143 : ¬Fits 119 0x6cfffffffffffffffffffffffffd00 0xf7ef00000000000000000000000000 0x99000000000000000000000000004c 0x82410000000000000000000000008a := by
  exact walk_sound 108 _ _ _ _ 0x6e888191ccce971e9871b4641192546868b18ecd99468060b44786276c5069014d8f9640746903c6c7271475b161a31412389451f6c507287639a3b1e30588 0 (by decide +kernel) 119
private theorem h144 : ¬Fits 119 0x6cffffffffffffffffffffffffff00 0xf7ef00000000000000000000000000 0x99000000000000000000000000004c 0x82000000000000000000000000008a := by
  apply split (p:=9) (by decide)
  · intro bit; exact h141
  · intro e0 bit; exact h142
  · intro e0 e1 bit; exact h143
private theorem h145 : ¬Fits 119 0x6effffffffffffffffffffffffff00 0xf7ef00000000000000000000000000 0x990000000000000000000000000000 0x82000000000000000000000000008a := by
  apply split (p:=113) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h144
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h146 : ¬Fits 119 0x6effffffffffffffffffffffffff40 0xf7ef00000000000000000000000000 0x990000000000000000000000000000 0x800000000000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h139
  · intro e0 bit; exact h140
  · intro e0 e1 bit; exact h145
private theorem h147 : ¬Fits 119 0x6effffffffffffffffffffffffff40 0xf1e000000000000000000000000000 0x9dc800000000000000000000000000 0x800000000000000000000000000088 := by
  exact walk_sound 111 _ _ _ _ 0x4844db2449c30a448c515646c5061694d323228eb514d860d1c886ba2a846383c6cd175e80ca432e0a121e75c202284f912070c9d3cd089524214393650b137680ba23a3c68b40e13935091c132821694305dc162494838283d2a0422cf9c663c89c6e6c8b134918a12820609 0 (by decide +kernel) 119
private theorem h148 : ¬Fits 119 0x6efffffffffffffffffffffffffb40 0xf1fc78000000000000000000000000 0x990000000000000000000000000000 0x84000000000000000000000000008c := by
  exact walk_sound 110 _ _ _ _ 0x374251716387ce9012390252090d3b202c42048451362a3c48c6e50d251e6cd9132d8b0e187d30c2cd8c0f4a7460e763c48b0ccd1943e78a8e4a48d222a95198505c98b0cc4c153668c8c5e5cb105c589863cecba3765078b10a8b1a4c9032342204a66c5462d3864f1c1824e362a393286c8498d 0 (by decide +kernel) 119
private theorem h149 : ¬Fits 119 0x6efffffffffffffffffffffffffb40 0xf1e000000000000000000000000000 0x992640000000000000000000000000 0x84000000000000000000000000008c := by
  exact walk_sound 110 _ _ _ _ 0x1a9f22310201e41919309081b344d0b324306886e9099e3a40eb6222062344211b2244468b6a68c1e44405a23855038203441a44550b9204462750c8c1374a88994a40aa832610a51848e9d2a91b3b222058e74949aa28693881a6cf143680a064274a0b1cd4f1944d8a103e8879a5a4998d2220609 0 (by decide +kernel) 119
private theorem h150 : ¬Fits 119 0x6edffffffffffffffffffffffffb00 0xf3e780000000000000000000000000 0x9900000000000000000000000004c8 0x84210000000000000000000000008c := by
  exact walk_sound 108 _ _ _ _ 0xd8e8f3a80a106e7ca23428080c16c92944a8858c409c61f6c5080e12dcd18427c4914a9118c44d89891aa11a2423849e68506a03441b3b1e30588 0 (by decide +kernel) 119
private theorem h151 : ¬Fits 119 0x6edffffffffffffffffffffffffb00 0xf1e000000000000000000000000000 0x9900000000000000000000000004c8 0x86318400000000000000000000008e := by
  exact walk_sound 108 _ _ _ _ 0x6c993a06e90ab5344519a18384b6424d227442460f66848b22c4d3121ac881a444510e4a68a0c12b12153a886103054ea06c4460f16dd918283991a248c70c6450ba21e8ca362e4460d72887a328a0d11188118c3ec8a131c25c9d4238931485cf3b26385b44060f1e2824f3b2285b121c34608 0 (by decide +kernel) 119
private theorem h152 : ¬Fits 119 0x6edffffffffffffffffffffffffb40 0xf1e000000000000000000000000000 0x9900000000000000000000000004c8 0x84210000000000000000000000008c := by
  apply split (p:=6) (by decide)
  · intro bit; exact h150
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h151
private theorem h153 : ¬Fits 119 0x6efffffffffffffffffffffffffb40 0xf1e000000000000000000000000000 0x990000000000000000000000000000 0x84210000000000000000000000008c := by
  apply split (p:=109) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h152
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h154 : ¬Fits 119 0x6effffffffffffffffffffffffff40 0xf1e000000000000000000000000000 0x990000000000000000000000000000 0x84000000000000000000000000008c := by
  apply split (p:=10) (by decide)
  · intro bit; exact h148
  · intro e0 bit; exact h149
  · intro e0 e1 bit; exact h153
private theorem h155 : ¬Fits 119 0x6effffffffffffffffffffffffff60 0xf1e000000000000000000000000000 0x990000000000000000000000000000 0x800000000000000000000000000088 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h146
  · intro e0 bit; exact h147
  · intro e0 e1 bit; exact h154
private theorem h156 : ¬Fits 119 0x6fffffffffffffffffffffffffff60 0xf1e000000000000000000000000000 0x990000000000000000000000000000 0x800000000000000000000000000008 := by
  apply split (p:=112) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h155
private theorem h157 : ¬Fits 119 0x6ffffffffffffffffffffffffff760 0xf01e00000000000000000000000000 0x993200000000000000000000000000 0x800000000000000000000000000008 := by
  exact walk_sound 112 _ _ _ _ 0x1d0c1ae060d70e139018cd0117080a861a2442b2ce06107488ba74c64e1b1a89c232a917193028baf2cd469c46412b52228d373091b925eec48a1015319387951a1e78b1a704c8280ce42b376dc4861471418766c8a66841233343460e 0 (by decide +kernel) 119
private theorem h158 : ¬Fits 119 0x6ffffffffffffffffffffffffff760 0xf00000000000000000000000000000 0x993326400000000000000000000000 0x800000000000000000000000000008 := by
  exact walk_sound 112 _ _ _ _ 0x182520c9114388d3114e51c93249c9b928e878d6eedcb360c57182ce1c20282579a2e9559d1c34f175eb90ad6064b15 0 (by decide +kernel) 119
private theorem h159 : ¬Fits 119 0x6ffffffffffffffffffffffffff760 0xf00000000000000000000000000000 0x993200000000000000000000000000 0x801000000000000000000000000008 := by
  exact walk_sound 112 _ _ _ _ 0x69436728c90d5e54d22463c80e40d9211486171b204842a3e392903cddd14247d2144edc9921024fb72c84a9b345d3991c407a3306d21244e8893105100e4a4119168409267480f963c2048a 0 (by decide +kernel) 119
private theorem h160 : ¬Fits 119 0x6fffffffffffffffffffffffffff60 0xf00000000000000000000000000000 0x993200000000000000000000000000 0x800000000000000000000000000008 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h157
  · intro e0 bit; exact h158
  · intro e0 e1 bit; exact h159
private theorem h161 : ¬Fits 119 0x6effffffffffffffffffffffffff00 0xf000000000000000000000000000f0 0x9fff20000000000000000000000000 0x810000000000000000000000000008 := by
  exact walk_sound 110 _ _ _ _ 0x91ca020ace1b289850e5870d22725472738a8b8e123591e307900e4084709188d10e44e48901e20aad307dc9a2695ca74885d272290aa532389162cb8ea3566c9a7203159c268ca193c44928384040d5858aa4268862734484134c3151c107d7121e3470b 0 (by decide +kernel) 119
private theorem h162 : ¬Fits 119 0x6efffffffffffffffffffffffffd00 0xf078000000000000000000000000f0 0x9dc800000000000000000000000000 0x830400000000000000000000000008 := by
  exact walk_sound 109 _ _ _ _ 0xc0f164451b1d2e659962028f9d2479b141a7500e2ec0b0f109dd1036ccc241a69c96149991216ecd984a8450f3ae4b1f6c48510686cc9b66587a1705072538c4b8f46799221a2840c 0 (by decide +kernel) 119
private theorem h163 : ¬Fits 119 0x6efffffffffffffffffffffffffd00 0xf000000000000000000000000000f0 0x9dcee4000000000000000000000000 0x830400000000000000000000000008 := by
  exact walk_sound 109 _ _ _ _ 0xd4f13467c7145a54ca4208cc282c3878a746cb226a507273ca4b91147dc924aa4ab9143460b 0 (by decide +kernel) 119
private theorem h164 : ¬Fits 119 0x6efffffffffffffffffffffffffd00 0xf000000000000000000000000000f0 0x9dc800000000000000000000000000 0x834582000000000000000000000008 := by
  exact walk_sound 109 _ _ _ _ 0x102c70e4f941498c16367c69116a4f16484cd9b2e7d9941635c322c507243ca0f131ec4b19483d19b664c9101431c9f2890db2263092b2e64f391c44ea326695141c30588 0 (by decide +kernel) 119
private theorem h165 : ¬Fits 119 0x6effffffffffffffffffffffffff00 0xf000000000000000000000000000f0 0x9dc800000000000000000000000000 0x830400000000000000000000000008 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h162
  · intro e0 bit; exact h163
  · intro e0 e1 bit; exact h164
private theorem h166 : ¬Fits 119 0x6effffffffffffffffffffffffff40 0xf000000000000000000000000000f0 0x9dc800000000000000000000000000 0x810000000000000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h161
  · intro e0 e1 bit; exact h165
private theorem h167 : ¬Fits 119 0x6effffffffffffffffffffffffff00 0xf000000000000000000000000000f0 0x9b6400000000000000000000000000 0x850800000000000000000000000008 := by
  exact walk_sound 110 _ _ _ _ 0x3a5a80a8d566ca1f442480846e0f92408470f426c78a30dcd93428880d4298a22725880f48d0a8b5264c212868c9c4ae8809167d20d427870944e098b1078e1138e498e40e8a0d40907984e58723724cea11624532286511048719151e2d2ba2480e32442868c 0 (by decide +kernel) 119
private theorem h168 : ¬Fits 119 0x6effffffffffffffffffffffffff00 0xf000000000000000000000000000f0 0x990000000000000000000000000000 0x871c20000000000000000000000008 := by
  exact walk_sound 110 _ _ _ _ 0xe5bac266919172887124e40a3b46590372c51d9548496982880a8a667c9a27638a091ee4f1046886115654b222688b25304c40d4860b232678e1136e898e1084f0a18e891012e5d222235b962a68f122639b9c2e7cd111e7500f3ed8b912025c9c2c78f8c207cf913a5898e1e98818483d23628392224230fb822c870f142440b 0 (by decide +kernel) 119
private theorem h169 : ¬Fits 119 0x6effffffffffffffffffffffffff40 0xf000000000000000000000000000f0 0x990000000000000000000000000000 0x850800000000000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h167
  · intro e0 e1 bit; exact h168
private theorem h170 : ¬Fits 119 0x6effffffffffffffffffffffffff60 0xf000000000000000000000000000f0 0x990000000000000000000000000000 0x810000000000000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h166
  · intro e0 e1 bit; exact h169
private theorem h171 : ¬Fits 119 0x6fffffffffffffffffffffffffff60 0xf00000000000000000000000000000 0x990000000000000000000000000000 0x810000000000000000000000000008 := by
  apply split (p:=112) (by decide)
  · intro bit; exact h170
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h172 : ¬Fits 119 0x6fffffffffffffffffffffffffffe0 0xf00000000000000000000000000000 0x990000000000000000000000000000 0x800000000000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h156
  · intro e0 bit; exact h160
  · intro e0 e1 bit; exact h171
private theorem h173 : ¬Fits 119 0x6ffffffffffffffffffffffffffec0 0xf7f780000000000000000000000000 0x900000000000000000000000000000 0x880000000000000000000000000008 := by
  exact walk_sound 112 _ _ _ _ 0x13b72c9468f3c786a544243902e7ca1c645899a404ccad2c4838c5458ba6744c7a76c549215030c2d323d1165a816a11c1c5ba3c3dd9828593872061017402519b223859c7070c264e555981c2cc201a69b11167dd931e246314658aa434d8a0b22d8d113ceca0b4ae490f189071b4449036764c61a60811373e344866264ba47648b2534d14974ae48941851139426ce1f7280a8a 0 (by decide +kernel) 119
private theorem h174 : ¬Fits 119 0x6f7ffffffffffffffffffffffffe00 0xf7ffbc000000000000000000000000 0x909000000000000000000000000000 0x880000000000000000000000000118 := by
  exact walk_sound 109 _ _ _ _ 0x5094a9f3a408a83078f35284449e40353a51c953b7243c51e4440f9624351a31e817961c298292661a112850fa15e88a8b 0 (by decide +kernel) 119
private theorem h175 : ¬Fits 119 0x6f7ffffffffffffffffffffffffe00 0xf7ef00000000000000000000000000 0x92d240000000000000000000000000 0x880000000000000000000000000118 := by
  exact walk_sound 109 _ _ _ _ 0x13b95650c8e6a70996325c58f4864c24286cf132cb0b911825d3948514252cc0a0f1878f1520a0c331c4468a 0 (by decide +kernel) 119
private theorem h176 : ¬Fits 119 0x6f7ffffffffffffffffffffffffe00 0xf7ef00000000000000000000000000 0x909000000000000000000000000000 0x8a200000000000000000000000011c := by
  exact walk_sound 109 _ _ _ _ 0xe190d3a3990d327c90f12c881a4a5128d4a6890c646cc1b6c486226c4468916e5115403921b2434e9c2475a951a89c121824f3b3079217766458a 0 (by decide +kernel) 119
private theorem h177 : ¬Fits 119 0x6f7ffffffffffffffffffffffffe40 0xf7ef00000000000000000000000000 0x909000000000000000000000000000 0x880000000000000000000000000118 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h174
  · intro e0 bit; exact h175
  · intro e0 e1 bit; exact h176
private theorem h178 : ¬Fits 119 0x6e7ffffffffffffffffffffffffa40 0xf7bde0000000000000000000000000 0x91b120000000000000000000000000 0x880000000000000000000000000198 := by
  exact walk_sound 108 _ _ _ _ 0x364e909203e84b8e4234da12e94d2a30506092e61ba026788a338506a148450b31e48706 0 (by decide +kernel) 119
private theorem h179 : ¬Fits 119 0x6e7ffffffffffffffffffffffffa40 0xf78000000000000000000000000000 0x91b56c480000000000000000000000 0x880000000000000000000000000198 := by
  exact walk_sound 108 _ _ _ _ 0x1c3e4d11c1c40d9d2691a921c19020209cf8e0c7da1442d08061e2d0221685a951ce969330888147488a9d38585af3c68d1b2c311221c49618201848d 0 (by decide +kernel) 119
private theorem h180 : ¬Fits 119 0x6e7ffffffffffffffffffffffffa40 0xf78000000000000000000000000000 0x91b120000000000000000000000000 0x882200000000000000000000000198 := by
  exact walk_sound 108 _ _ _ _ 0xd111140886906c64a211a8c79c24307383c5cf1d24450a11885a16202d7920cd51954030e921c7d09242d898f1680920167db8f2091c1132d0c3516306986c68b312e34309 0 (by decide +kernel) 119
private theorem h181 : ¬Fits 119 0x6e7ffffffffffffffffffffffffe40 0xf78000000000000000000000000000 0x91b120000000000000000000000000 0x880000000000000000000000000198 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h178
  · intro e0 bit; exact h179
  · intro e0 e1 bit; exact h180
private theorem h182 : ¬Fits 119 0x6f7ffffffffffffffffffffffffe40 0xf78000000000000000000000000000 0x91b120000000000000000000000000 0x880000000000000000000000000118 := by
  apply split (p:=112) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h181
private theorem h183 : ¬Fits 119 0x6f7ffffffffffffffffffffffffe40 0xf78000000000000000000000000000 0x909000000000000000000000000000 0x89100000000000000000000000011a := by
  exact walk_sound 110 _ _ _ _ 0x35528d01d1e69ba52a8d08f1a2daa02680e8d248121040dcb121825a9e288500c226911434b8a911c8101144e0a0e4465b151c65a176a2468c16288b96c80a0d6e887a34234a1052689a5208871d24350212485b1320246373a511a01e45021186da132439424407488d44e4a0c48d129e1624506 0 (by decide +kernel) 119
private theorem h184 : ¬Fits 119 0x6f7ffffffffffffffffffffffffec0 0xf78000000000000000000000000000 0x909000000000000000000000000000 0x880000000000000000000000000118 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h177
  · intro e0 bit; exact h182
  · intro e0 e1 bit; exact h183
private theorem h185 : ¬Fits 119 0x6ffffffffffffffffffffffffffec0 0xf78000000000000000000000000000 0x909000000000000000000000000000 0x880000000000000000000000000008 := by
  apply split (p:=111) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h184
private theorem h186 : ¬Fits 119 0x6f7ffffffffffffffffffffffffe40 0xf7ef00000000000000000000000000 0x900000000000000000000000000120 0x888800000000000000000000000008 := by
  exact walk_sound 110 _ _ _ _ 0x708c81c1a906994a447a114751924ae4a101cacb953e9c8115854e1c685080b3c7c8203e3c5a4724870a0c75c1d30991251c28f221c9569522350bb309d224388430a48e490b3ee4cab445c609 0 (by decide +kernel) 119
private theorem h187 : ¬Fits 119 0x6e7ffffffffffffffffffffffffe00 0xf7de00000000000000000000000000 0x912000000000000000000000000122 0x888800000000000000000000000088 := by
  exact walk_sound 108 _ _ _ _ 0x76ccc171ae509516ed01642dca101cd8f93447d0121c850a3207db921c2c5213244ea31a2d0b32a3909c1e8500f1671a9420893334028609 0 (by decide +kernel) 119
private theorem h188 : ¬Fits 119 0x6e7ffffffffffffffffffffffffe00 0xf78000000000000000000000000000 0x936480000000000000000000000126 0x888800000000000000000000000088 := by
  exact walk_sound 108 _ _ _ _ 0xd8f0f6a74b8b38849a63c4c50e6850ba322847a830405a44c8c5a16c4c70a18cdda322890901c80f103ed8a0f168d01244d8b1148d899c688120c1629b203294b332a485a826cca8b34ccb331440689 0 (by decide +kernel) 119
private theorem h189 : ¬Fits 119 0x6e7ffffffffffffffffffffffffe00 0xf78000000000000000000000000000 0x912000000000000000000000000122 0x8aaa2000000000000000000000008a := by
  exact walk_sound 108 _ _ _ _ 0x688d4226e8c9213c306a5286520b428458d22d4d93468880f3e8861d365080e14d0e923a8c6106e6ca246e4078e6e849a13e406257440939223c589 0 (by decide +kernel) 119
private theorem h190 : ¬Fits 119 0x6e7ffffffffffffffffffffffffe40 0xf78000000000000000000000000000 0x912000000000000000000000000122 0x888800000000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h187
  · intro e0 bit; exact h188
  · intro e0 e1 bit; exact h189
private theorem h191 : ¬Fits 119 0x6f7ffffffffffffffffffffffffe40 0xf78000000000000000000000000000 0x912000000000000000000000000122 0x888800000000000000000000000008 := by
  apply split (p:=112) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h190
private theorem h192 : ¬Fits 119 0x6f7ffffffffffffffffffffffffe40 0xf78000000000000000000000000000 0x900000000000000000000000000120 0x899910000000000000000000000008 := by
  exact walk_sound 110 _ _ _ _ 0x2c6e4cc2440d8ea4266cf97366cb222e3830b1ea4c984c9471f1e90e151a41939687098e4e48c231c74d931635ba42474d921c78d1144d4b121629aa026790901c751104ce880d16d4e91482d1b82438ea32089a9124245067070a1b366480b3c88a23724870a6a8891e46446a25e71437264048c 0 (by decide +kernel) 119
private theorem h193 : ¬Fits 119 0x6f7ffffffffffffffffffffffffec0 0xf78000000000000000000000000000 0x900000000000000000000000000120 0x888800000000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h186
  · intro e0 bit; exact h191
  · intro e0 e1 bit; exact h192
private theorem h194 : ¬Fits 119 0x6ffffffffffffffffffffffffffec0 0xf78000000000000000000000000000 0x900000000000000000000000000000 0x888800000000000000000000000008 := by
  apply split (p:=111) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h193
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h195 : ¬Fits 119 0x6fffffffffffffffffffffffffffc0 0xf78000000000000000000000000000 0x900000000000000000000000000000 0x880000000000000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h173
  · intro e0 bit; exact h185
  · intro e0 e1 bit; exact h194
private theorem h196 : ¬Fits 119 0x6f7ffffffffffffffffffffffffe80 0xf3f3c0000000000000000000000000 0x948000000000000000000000000000 0x880000000000000000000000000118 := by
  exact walk_sound 110 _ _ _ _ 0xd4f906e7ca117088b2126d4a101230fb7484942438d490d1878f1442e090c121d8182c84b9222a12134a1d43528344a22094c9242d49bb0e3c60a6e7120a207d28d5080f8d1445d1f2e85a962260b9f42ec8893eec73b1e2838c7670a23481c61b463d135203851f4640fb524384b1425d0a22025422765490d3471027767c88b 0 (by decide +kernel) 119
private theorem h197 : ¬Fits 119 0x6f7ffffffffffffffffffffffffe80 0xf0f000000000000000000000000000 0x96d200000000000000000000000000 0x880000000000000000000000000118 := by
  exact walk_sound 110 _ _ _ _ 0x275a7d1ac4850da334344b67460f141e79c9c1c29c20228911524906993e5d21e505490a181dda02c61b1d1e7531038b4a911c989163e5d29b545088c449461a5c5469c764dd891c2838b 0 (by decide +kernel) 119
private theorem h198 : ¬Fits 119 0x6f7ffffffffffffffffffffffffe80 0xf0f000000000000000000000000000 0x948000000000000000000000000000 0x8a200000000000000000000000011c := by
  exact walk_sound 110 _ _ _ _ 0xd5c192090d3a46519133460c161e25a9c3064e132235a9e26651901c79014406098c1e29a992c70e8e206cd1846d490c1e8118e48e490c425d4161865414703070d142da9e227938d24d4f962494cb2242468c668cba23c486234031135223c68b402ce202c90eb62c4863a3c3941b6c5848d4c90fb3203503820245a532d488e44ec9362c3c507 0 (by decide +kernel) 119
private theorem h199 : ¬Fits 119 0x6f7ffffffffffffffffffffffffec0 0xf0f000000000000000000000000000 0x948000000000000000000000000000 0x880000000000000000000000000118 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h196
  · intro e0 bit; exact h197
  · intro e0 e1 bit; exact h198
private theorem h200 : ¬Fits 119 0x6ffffffffffffffffffffffffffec0 0xf0f000000000000000000000000000 0x948000000000000000000000000000 0x880000000000000000000000000008 := by
  apply split (p:=111) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h199
private theorem h201 : ¬Fits 119 0x6ffffffffffffffffffffffffffec0 0xf00000000000000000000000000000 0x949480000000000000000000000000 0x880000000000000000000000000008 := by
  exact walk_sound 112 _ _ _ _ 0x1d1d207ce094e2c7994e693a0605c58a1c89c1f2688d152089dba2ca5d0f6c4050b18658162abcc971c5cf1954ad8992c698192c6909a2250c3a72e501320adc9e28850a3221c5a42068f1d224d39036455972a19024268dd95241c53b424d23b224920c3488a25744c7066c8891a5e549a83a3dd90181c48d 0 (by decide +kernel) 119
private theorem h202 : ¬Fits 119 0x6f7ffffffffffffffffffffffffe40 0xf000000000000000000000000001e0 0x95a900000000000000000000000000 0x888800000000000000000000000008 := by
  exact walk_sound 110 _ _ _ _ 0x1d2a2e547a2146d1131abd01938d4b121ce90943e7c6237450490627cc1f704871d4a410ab2c3848a0cacd193ab4d16408069c724480f6274ba0665081f38352a92a404a040410ac2848fb92ce5c0c122830b 0 (by decide +kernel) 119
private theorem h203 : ¬Fits 119 0x6f7ffffffffffffffffffffffffe40 0xf000000000000000000000000001e0 0x948000000000000000000000000000 0x899910000000000000000000000008 := by
  exact walk_sound 110 _ _ _ _ 0x394e54e21728c91c5c689b54240aa636b8d091e513383c845911a71110327cb8b18bcf94385cd0b4ae4b1012d5a9e1e25aa0202daa02469c152235b9a247d2092091d94223053a586ca8e7488a1f385448d3cdd113428469d60504901894e1728908a32ea4b121cc8f9738c8b0e1e91b921a24506 0 (by decide +kernel) 119
private theorem h204 : ¬Fits 119 0x6f7ffffffffffffffffffffffffec0 0xf000000000000000000000000001e0 0x948000000000000000000000000000 0x888800000000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h202
  · intro e0 e1 bit; exact h203
private theorem h205 : ¬Fits 119 0x6ffffffffffffffffffffffffffec0 0xf00000000000000000000000000000 0x948000000000000000000000000000 0x888800000000000000000000000008 := by
  apply split (p:=111) (by decide)
  · intro bit; exact h204
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h206 : ¬Fits 119 0x6fffffffffffffffffffffffffffc0 0xf00000000000000000000000000000 0x948000000000000000000000000000 0x880000000000000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h200
  · intro e0 bit; exact h201
  · intro e0 e1 bit; exact h205
private theorem h207 : ¬Fits 119 0x6fbffffffffffffffffffffffffd00 0xf3fff3c00000000000000000000000 0x900000000000000000000000000240 0x8c4000000000000000000000000008 := by
  exact walk_sound 109 _ _ _ _ 0x28728ca373a550b822344223e3523628405b7485101f28311221a95c901828da31861a952488a2a3028c2a2cd450c1a20eb93278d9f34ece0e 0 (by decide +kernel) 119
private theorem h208 : ¬Fits 119 0x6fbffffffffffffffffffffffffd00 0xf3f9e0000000000000000000000000 0x912000000000000000000000000244 0x8c4000000000000000000000000008 := by
  exact walk_sound 109 _ _ _ _ 0x1b1e228120c24ecf9338dc9901ad4d95388080d4a90c362e3859e3e410b5203c608667cb25428068e3e7479e723c423664870b3860aa73e2c7233845237242c6a32adc90e3e50f0f726060a 0 (by decide +kernel) 119
private theorem h209 : ¬Fits 119 0x6fbffffffffffffffffffffffffd00 0xf3f9e0000000000000000000000000 0x900000000000000000000000000240 0x8d5880000000000000000000000008 := by
  exact walk_sound 109 _ _ _ _ 0x708c8a44a4092d3668a1838292352a3869e7084a2046eca8e407d01122a0cbb1840688 0 (by decide +kernel) 119
private theorem h210 : ¬Fits 119 0x6fbffffffffffffffffffffffffd80 0xf3f9e0000000000000000000000000 0x900000000000000000000000000240 0x8c4000000000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h207
  · intro e0 bit; exact h208
  · intro e0 e1 bit; exact h209
private theorem h211 : ¬Fits 119 0x6fbffffffffffffffffffffffffd80 0xf3c000000000000000000000000000 0x900000000000000000000000000240 0x8c4620000000000000000000000008 := by
  exact walk_sound 110 _ _ _ _ 0x45934668892322d8e9732dd9922a8438f4e40d261c8d08e0e31ba2287ce1318e51934a3ce111c1c42932590241845c203488724344440a1ae19a42a20c9f2835994325928d6c80a9c745868818cd1143e7498f6c988a31e91cb8263040a6674a221c7c5136a846a12259199684c78a18cc998424520e446c80d4685d111881b911e284074ee52114074a903c7c89b605081b665113b243878b 0 (by decide +kernel) 119
private theorem h212 : ¬Fits 119 0x6fbfffffffffffffffffffffffff80 0xf3c000000000000000000000000000 0x900000000000000000000000000240 0x8c4000000000000000000000000008 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h210
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h211
private theorem h213 : ¬Fits 119 0x6fffffffffffffffffffffffffff80 0xf3c000000000000000000000000000 0x900000000000000000000000000000 0x8c4000000000000000000000000008 := by
  apply split (p:=110) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h212
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h214 : ¬Fits 119 0x6fbfffffffffffffffffffffffff00 0xf000000000000000000000000003c0 0x936480000000000000000000000000 0x8c4000000000000000000000000008 := by
  exact walk_sound 110 _ _ _ _ 0x395e5ca0f7470997326060e42dd115485d316243c525246509f144cd193888aa52c385094a85c0e148d03a1e4060b4e70ba62870f972ec0a911870e1740e888c1c89b911e2d09d1e79c93249dd173a85827222918f46890911854488 0 (by decide +kernel) 119
private theorem h215 : ¬Fits 119 0x6fbfffffffffffffffffffffffff00 0xf000000000000000000000000003c0 0x924000000000000000000000000000 0x8d5880000000000000000000000008 := by
  exact walk_sound 110 _ _ _ _ 0x7295a1e44e939544e0a12687879f44286a0402ceb7242871376e4ea31a44da22071c151a2d79a2880e152258d1c3aacb8e16284b840412204a407b93c50f9d2c3111d28755971c246a7325d1943668b9b545c78c3a8489f6e347a47035c8f1c24508 0 (by decide +kernel) 119
private theorem h216 : ¬Fits 119 0x6fbfffffffffffffffffffffffff80 0xf000000000000000000000000003c0 0x924000000000000000000000000000 0x8c4000000000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h214
  · intro e0 e1 bit; exact h215
private theorem h217 : ¬Fits 119 0x6fffffffffffffffffffffffffff80 0xf00000000000000000000000000000 0x924000000000000000000000000000 0x8c4000000000000000000000000008 := by
  apply split (p:=110) (by decide)
  · intro bit; exact h216
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h218 : ¬Fits 119 0x6ffffffffffffffffffffffffffe80 0xf0f000000000000000000000000000 0x900000000000000000000000000000 0x8e7100000000000000000000000008 := by
  exact walk_sound 111 _ _ _ _ 0x5a6512240bd3943e9498e128dca420907a9304870b6e88aa23e446a244906a342ec98e1e28e323e451a01a48da32e8d13b283859b485c8a4329cb8e1a8c5213648ea92c99a8a1e2c607 0 (by decide +kernel) 119
private theorem h219 : ¬Fits 119 0x6ffffffffffffffffffffffffffe80 0xf00000000000000000000000000000 0x909000000000000000000000000000 0x8e7100000000000000000000000008 := by
  exact walk_sound 111 _ _ _ _ 0x727531e3a44e3a6e8c91c3a54e1c243460b7078a2140408ae2e511114499d11182c53b4648f1c20699941a3d612349082340d8a0f14a0a993c8858d4629d141c888a336550b3203da8e1a30389 0 (by decide +kernel) 119
private theorem h220 : ¬Fits 119 0x6ffffffffffffffffffffffffffe80 0xf00000000000000000000000000000 0x900000000000000000000000000000 0x8eff71000000000000000000000008 := by
  exact walk_sound 111 _ _ _ _ 0x4acd8234e910ad32597b12c70d2f2e596ac3654c365464c0a6880b8d64808261a8511e202872e2a6518d3e849a0404038a2c906b92a3c5b64e50b8e3c7490f5050ca032409aa2a68a2b324c38a52e13124455317263dda0328dd94201c48c 0 (by decide +kernel) 119
private theorem h221 : ¬Fits 119 0x6fffffffffffffffffffffffffff80 0xf00000000000000000000000000000 0x900000000000000000000000000000 0x8e7100000000000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h218
  · intro e0 bit; exact h219
  · intro e0 e1 bit; exact h220
private theorem h222 : ¬Fits 119 0x6fffffffffffffffffffffffffffc0 0xf00000000000000000000000000000 0x900000000000000000000000000000 0x8c4000000000000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h213
  · intro e0 bit; exact h217
  · intro e0 e1 bit; exact h221
private theorem h223 : ¬Fits 119 0x6fffffffffffffffffffffffffffe0 0xf00000000000000000000000000000 0x900000000000000000000000000000 0x880000000000000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h195
  · intro e0 bit; exact h206
  · intro e0 e1 bit; exact h222
private theorem h224 : ¬Fits 119 0x6ffffffffffffffffffffffffffff0 0xf00000000000000000000000000000 0x900000000000000000000000000000 0x800000000000000000000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h138
  · intro e0 bit; exact h172
  · intro e0 e1 bit; exact h223
private theorem h225 : ¬Fits 119 0x7ffffffffffffffffffffffffffff0 0xf00000000000000000000000000000 0x900000000000000000000000000000 0x800000000000000000000000000000 := by
  apply split (p:=116) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h224
private theorem h226 : ¬Fits 119 0x7ffffffffffffffffffffffffffff8 0xf00000000000000000000000000000 0x800000000000000000000000000000 0x800000000000000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h88
  · intro e0 bit; exact h225
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h227 : ¬Fits 119 0x7ffffffffffffffffffffffffffbc0 0xdffffb000000000000000000000000 0xa00000000000000000000000000000 0x800000000000000000000000000000 := by
  exact walk_sound 113 _ _ _ _ 0xea742806333e450221c98e9f44d92104e7510e44b4d871c5d62b6c8119a383cd2036e462b3c2492264e8f983e34fb54634daf666599a42b0c0b347961c3e8469f6c34b9a3a8d2a1165921c5c81d3b1cddb1d2444dad5ec598b6adda212ad8f94 0 (by decide +kernel) 119
private theorem h228 : ¬Fits 119 0x7fd7ffffffffffffffffffffffebc0 0xdfedfec00000000000000000000000 0xa02800000000000000000000000000 0x800000000000000000000000001400 := by
  exact walk_sound 110 _ _ _ _ 0x6e9cbba3a50c382e4049b3e4ce342e38f271c85a161e244203c491a124212b824251246e8468b4850c9a7248b244634db928385b22e58fa416349ad2cec59212c481c4224e9d2020aa752d0b901ae8f1128885a234aca8b1a9d23944483226e90a2626e0a923e7c89d4835b112624e201c8518632e0812408879f3cbdc381a444ac3a5d0a73e54a97587d3a35084987 0 (by decide +kernel) 119
private theorem h229 : ¬Fits 119 0x7fd7ffffffffffffffffffffffebc0 0xdfec00000000000000000000000000 0xa02a02800000000000000000000000 0x800000000000000000000000001400 := by
  exact walk_sound 110 _ _ _ _ 0x627089e0e859121acd11548d478d347c7a40c897941ee9d860e344883c45a0d0e74f171a18e351a24413345959c1ec5ba3508139e16ddaad4c7082b26b5bab4c692a46258c0e 0 (by decide +kernel) 119
private theorem h230 : ¬Fits 119 0x7fd7fffffffffffffffffffffffbc0 0xdfec00000000000000000000000000 0xa02800000000000000000000000000 0x800000000000000000000000001400 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h228
  · intro e0 bit; exact h229
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h231 : ¬Fits 119 0x7ff7fffffffffffffffffffffffbc0 0xdfec00000000000000000000000000 0xa02800000000000000000000000000 0x800000000000000000000000001000 := by
  apply split (p:=109) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h230
private theorem h232 : ¬Fits 119 0x7ffffffffffffffffffffffffffbc0 0xdfec00000000000000000000000000 0xa02800000000000000000000000000 0x800000000000000000000000000000 := by
  apply split (p:=107) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h231
private theorem h233 : ¬Fits 119 0x7fdffffffffffffffffffffffffac0 0xdfffec000000000000000000000000 0xa00000000000000000000000000500 0x802000000000000000000000000000 := by
  exact walk_sound 111 _ _ _ _ 0xc4d153c6c7935c8cca270449074468e284c4531e6e549896e650924e60ca71c1d223387488650d47101e90a2c2a391a266447a14230eba24512a51c79434361c6a774ed39c24753343c511ba66ace123a6911f389030c367979a3a708293030727525cb994a84b0b 0 (by decide +kernel) 119
private theorem h234 : ¬Fits 119 0x7fdffffffffffffffffffffffffac0 0xdfec00000000000000000000000000 0xa00000000000000000000000000500 0x80a020000000000000000000000000 := by
  exact walk_sound 111 _ _ _ _ 0x2762dcb2446b1134421d2a31a8dd3b42a0e1b58bce1024dda20242599d281cca0287d7971e354ba76a51182aa989a2c853a212911182c38617527cb9e18d4f9740b50161c64d9c44aca2e2c3892332891a844614b02ee5d0f54654bb0e48806 0 (by decide +kernel) 119
private theorem h235 : ¬Fits 119 0x7fdffffffffffffffffffffffffbc0 0xdfec00000000000000000000000000 0xa00000000000000000000000000500 0x802000000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h233
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h234
private theorem h236 : ¬Fits 119 0x7ffffffffffffffffffffffffffbc0 0xdfec00000000000000000000000000 0xa00000000000000000000000000000 0x802000000000000000000000000000 := by
  apply split (p:=109) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h235
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h237 : ¬Fits 119 0x7fffffffffffffffffffffffffffc0 0xdfec00000000000000000000000000 0xa00000000000000000000000000000 0x800000000000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h227
  · intro e0 bit; exact h232
  · intro e0 e1 bit; exact h236
private theorem h238 : ¬Fits 119 0x7afffffffffffffffffffffffffe40 0xddffbb000000000000000000000000 0xa50000000000000000000000000000 0x8000000000000000000000000000a0 := by
  exact walk_sound 110 _ _ _ _ 0x5058ba3289901540290bb22304a0443cbbb28d86111c3cea11885b932279197524cb093c84b223a55b9b161961924b54165699d301e48a322abc996404191530b0a233e8532d686163376e4d0d 0 (by decide +kernel) 119
private theorem h239 : ¬Fits 119 0x7afffffffffffffffffffffffffe40 0xddbb00000000000000000000000000 0xa5a500000000000000000000000000 0x8000000000000000000000000000a0 := by
  exact walk_sound 110 _ _ _ _ 0x4cd581b2639a1e2081d931c3d31334946a156e0a111890f164248e38323509e4470a2e62511b0423478a 0 (by decide +kernel) 119
private theorem h240 : ¬Fits 119 0x7afffffffffffffffffffffffffe40 0xddbb00000000000000000000000000 0xa50000000000000000000000000000 0x8080000000000000000000000000a0 := by
  exact walk_sound 110 _ _ _ _ 0xe9c26225d10a1e71c23248d0901435310328491f3e505aa4869c12169dc101a286264c5921240805996e6080f3c848a176486a24add18e1825134465459e3e30c3a223849d4238ebb2230a23764c5907090aa64e2893642594b92c2c4b930715372c255266ee0a0a1888aa026e90ac7448a337668686 0 (by decide +kernel) 119
private theorem h241 : ¬Fits 119 0x7affffffffffffffffffffffffff40 0xddbb00000000000000000000000000 0xa50000000000000000000000000000 0x8000000000000000000000000000a0 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h238
  · intro e0 bit; exact h239
  · intro e0 e1 bit; exact h240
private theorem h242 : ¬Fits 119 0x7afffffffffffffffffffffffffe40 0xdddd80000000000000000000000000 0xa54a00000000000000000000000000 0x8000000000000000000000000000a0 := by
  exact walk_sound 110 _ _ _ _ 0x2e743dca01e41b9d24952201c306ac346151c24411271c8181724305af4c48ba820a131f4c6888e328091a5e5c8175a813b14438609 0 (by decide +kernel) 119
private theorem h243 : ¬Fits 119 0x7afffffffffffffffffffffffffe40 0xdd8000000000000000000000000000 0xa5ef4a000000000000000000000000 0x8000000000000000000000000000a0 := by
  exact walk_sound 110 _ _ _ _ 0x6e64aa04c289a34490718344cdb52e3050d725ca1b6850722744862526d0c0c329cbb4183850b4e50d193a3c61e6e5899d6e85d9f404ce3240591221434d17289451e685858c1c1999d2e6d28b1490ab534307213ad0c0c40d4b36163479a5c7d6a540b15174c50b952085ba34240da01880d941445d163061b1622912382c34709 0 (by decide +kernel) 119
private theorem h244 : ¬Fits 119 0x7afffffffffffffffffffffffffe40 0xdd8000000000000000000000000000 0xa54a00000000000000000000000000 0x8080000000000000000000000000a0 := by
  exact walk_sound 110 _ _ _ _ 0x366864a0e18e10911690c954245122404060d6e84a214e8460b3870699684c91014d4f16468060d3e7c61d6a5c88f42947a26e3c8242edcc0c2ad0c351c3458a12d5d3632586a3207118c4c850111439c1d2c94f8a2294e8e3ae8b8f1a2dd232e9938a32e8a0d1e8110b48ec90d4685d221838486 0 (by decide +kernel) 119
private theorem h245 : ¬Fits 119 0x7affffffffffffffffffffffffff40 0xdd8000000000000000000000000000 0xa54a00000000000000000000000000 0x8000000000000000000000000000a0 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h242
  · intro e0 bit; exact h243
  · intro e0 e1 bit; exact h244
private theorem h246 : ¬Fits 119 0x7affffffffffffffffffffffffffc0 0xdd8000000000000000000000000000 0xa50000000000000000000000000000 0x8000000000000000000000000000a0 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h241
  · intro e0 bit; exact h245
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h247 : ¬Fits 119 0x7effffffffffffffffffffffffffc0 0xdd8000000000000000000000000000 0xa50000000000000000000000000000 0x800000000000000000000000000080 := by
  apply split (p:=114) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h246
private theorem h248 : ¬Fits 119 0x7fffffffffffffffffffffffffffc0 0xdd8000000000000000000000000000 0xa50000000000000000000000000000 0x800000000000000000000000000000 := by
  apply split (p:=112) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h247
private theorem h249 : ¬Fits 119 0x7bfffffffffffffffffffffffffec0 0xdddd80000000000000000000000000 0xa00000000000000000000000000028 0x840000000000000000000000000000 := by
  exact walk_sound 112 _ _ _ _ 0xd4f8f4a8140d20b4e97427861314b8b954c51123147181718483af46510251e294a426a8e111884f134074faa444070962a08992081b2122197982c8500e127929452748060e31a1d2a7cf3a18407204041435265430a4e44d262068e9632b0c0f0e78f906eec98c3c7ca1d744c53740809264ed50950c35d9b2ab54125ebcc9444b491a565513a2260ea04465a9c507cb0b 0 (by decide +kernel) 119
private theorem h250 : ¬Fits 119 0x7b7ffffffffffffffffffffffffe40 0xddbb00000000000000000000000000 0xa0a000000000000000000000000028 0x840000000000000000000000000108 := by
  exact walk_sound 110 _ _ _ _ 0x99aac38505ba4251022201871930d90924e61c93223c4ac40490992258e1b22e8a0f18d0e154e4cf1f1691d131a250231a91912169dc13744448f4864c232c8d3894ea4b111e75b9b406ce93746060a 0 (by decide +kernel) 119
private theorem h251 : ¬Fits 119 0x7b7ffffffffffffffffffffffffe40 0xdd8000000000000000000000000000 0xa1e140000000000000000000000028 0x840000000000000000000000000108 := by
  exact walk_sound 110 _ _ _ _ 0x1cb544504a232588a61e690933e749a368405891cb0d9846d4896248ce34304513726ddc0b1238630305cf1444dcb0f508108e44d48901a80f104480a0644d88123281c253cd14134e44ca2202472e445111d224d11f20799961a3863b40498972a54d191634e3746552144c6080e12d0f9550e8a8e40e89ba1e4460a 0 (by decide +kernel) 119
private theorem h252 : ¬Fits 119 0x7a7ffffffffffffffffffffffffc40 0xddeec0000000000000000000000000 0xa0a0000000000000000000000000a8 0x85080000000000000000000000010a := by
  exact walk_sound 108 _ _ _ _ 0xc182e6d392168ce0e40c0b0b1e7cea21c8901466ecc0c 0 (by decide +kernel) 119
private theorem h253 : ¬Fits 119 0x7a7ffffffffffffffffffffffffc40 0xdd8000000000000000000000000000 0xa0f0500000000000000000000000a8 0x85080000000000000000000000010a := by
  exact walk_sound 108 _ _ _ _ 0x1c974a4069f42507b24c3511648dca0f1434fa22080c342a3472338ec98e4635d8f1418e2022d0e2120645b22e551a42494fb2284859c3a48d342434fb2263830c 0 (by decide +kernel) 119
private theorem h254 : ¬Fits 119 0x7a7ffffffffffffffffffffffffc40 0xdd8000000000000000000000000000 0xa0a0000000000000000000000000a8 0x854a8400000000000000000000010a := by
  exact walk_sound 108 _ _ _ _ 0x343e891b42e4d32422e520e409470b28d8f936848b211e2db1626a110b4ad890d1ccd2123894910728caa6724c70c14e4e9f1a41b9e2c9459c1a407b844552241a2d1252469a94223c530423528b1ccd1983a8091c703c68b147cf0d22a4bb61a4c606 0 (by decide +kernel) 119
private theorem h255 : ¬Fits 119 0x7a7ffffffffffffffffffffffffe40 0xdd8000000000000000000000000000 0xa0a0000000000000000000000000a8 0x85080000000000000000000000010a := by
  apply split (p:=9) (by decide)
  · intro bit; exact h252
  · intro e0 bit; exact h253
  · intro e0 e1 bit; exact h254
private theorem h256 : ¬Fits 119 0x7b7ffffffffffffffffffffffffe40 0xdd8000000000000000000000000000 0xa0a000000000000000000000000028 0x85080000000000000000000000010a := by
  apply split (p:=112) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h255
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h257 : ¬Fits 119 0x7b7ffffffffffffffffffffffffec0 0xdd8000000000000000000000000000 0xa0a000000000000000000000000028 0x840000000000000000000000000108 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h250
  · intro e0 bit; exact h251
  · intro e0 e1 bit; exact h256
private theorem h258 : ¬Fits 119 0x7bfffffffffffffffffffffffffec0 0xdd8000000000000000000000000000 0xa0a000000000000000000000000028 0x840000000000000000000000000000 := by
  apply split (p:=111) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h257
private theorem h259 : ¬Fits 119 0x7b7ffffffffffffffffffffffffe80 0xdff600000000000000000000000000 0xa00000000000000000000000000168 0x848400000000000000000000000000 := by
  exact walk_sound 110 _ _ _ _ 0x769881a18ccf151aa8a19409850c42890920e395242a7938d1e9930e46a8b1022253b94a4521a744899a385d2254c9c3a7645863a766468b 0 (by decide +kernel) 119
private theorem h260 : ¬Fits 119 0x7b7ffffffffffffffffffffffffe80 0xdd8000000000000000000000000000 0xa00000000000000000000000000168 0x869610000000000000000000000000 := by
  exact walk_sound 110 _ _ _ _ 0x1d3628e12903e64a976a7c9a1482493940411a11c1d2a33e30e35241c48d40cce9746e0b8f22c5a232a25b232235a1b2c950962231a1f2c790921c7ce114271b111240534404cea21c3c69e4a38eb62a40527306d10f40e4913181d7a1269118922c4f174e7479014c4d15467478d368523b264460b 0 (by decide +kernel) 119
private theorem h261 : ¬Fits 119 0x7b7ffffffffffffffffffffffffec0 0xdd8000000000000000000000000000 0xa00000000000000000000000000168 0x848400000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h259
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h260
private theorem h262 : ¬Fits 119 0x7bfffffffffffffffffffffffffec0 0xdd8000000000000000000000000000 0xa00000000000000000000000000028 0x848400000000000000000000000000 := by
  apply split (p:=111) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h261
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h263 : ¬Fits 119 0x7bffffffffffffffffffffffffffc0 0xdd8000000000000000000000000000 0xa00000000000000000000000000028 0x840000000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h249
  · intro e0 bit; exact h258
  · intro e0 e1 bit; exact h262
private theorem h264 : ¬Fits 119 0x7fffffffffffffffffffffffffffc0 0xdd8000000000000000000000000000 0xa00000000000000000000000000000 0x840000000000000000000000000000 := by
  apply split (p:=114) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h263
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h265 : ¬Fits 119 0x7fffffffffffffffffffffffffffe0 0xdd8000000000000000000000000000 0xa00000000000000000000000000000 0x800000000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h237
  · intro e0 bit; exact h248
  · intro e0 e1 bit; exact h264
private theorem h266 : ¬Fits 119 0x75fffffffffffffffffffffffff720 0xdbfffed80000000000000000000000 0xaa0000000000000000000000000000 0x800000000000000000000000000050 := by
  exact walk_sound 110 _ _ _ _ 0x2736719973068b1b3488d9a40386274a9949a3064f0a1894c084871a8c1c40d9866bcdae38a4f313058ca170e559e5e855261ee1012 0 (by decide +kernel) 119
private theorem h267 : ¬Fits 119 0x75fffffffffffffffffffffffff720 0xdbf6c0000000000000000000000000 0xaa1540000000000000000000000000 0x800000000000000000000000000050 := by
  exact walk_sound 110 _ _ _ _ 0x3a206303c418a02e3971c3680b8d4c892ba38e9a311e2111928550321e38691 0 (by decide +kernel) 119
private theorem h268 : ¬Fits 119 0x75fffffffffffffffffffffffff720 0xdbf6c0000000000000000000000000 0xaa0000000000000000000000000000 0x801000000000000000000000000050 := by
  exact walk_sound 110 _ _ _ _ 0xdcfa3183ce212489d1214419a0289512318351a2463503a2a305085a6cc2242845083e8851e764468c449051e744c41c7259bba143070940d92133e8841d484c60a468920c3ce0712203cc29349dc0f22a8b9c3adc910488ca2170385084e48eb8444c485 0 (by decide +kernel) 119
private theorem h269 : ¬Fits 119 0x75ffffffffffffffffffffffffff20 0xdbf6c0000000000000000000000000 0xaa0000000000000000000000000000 0x800000000000000000000000000050 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h266
  · intro e0 bit; exact h267
  · intro e0 e1 bit; exact h268
private theorem h270 : ¬Fits 119 0x75ffffffffffffffffffffffffff20 0xdb6000000000000000000000000000 0xab5400000000000000000000000000 0x800000000000000000000000000050 := by
  exact walk_sound 111 _ _ _ _ 0x49b94424d0a02085b151a3d11f2c94d101665c94724478c74888a34e509374260e3a2c446394450f22223d0a342390ba2c3c6051078d8e3ee0b123e65a981a4d91c703478c34c8fad488151434698943240eb73c51a2536acd0d22b089624948253adcb0f16288192c894bb3898b0f3894a1852687933ac8ab72074d9832ecc0c4a7dd22162101e289113726411a36a61735288d9211628689 0 (by decide +kernel) 119
private theorem h271 : ¬Fits 119 0x74ffffffffffffffffffffffffff00 0xdffb00000000000000000000000000 0xaa00000000000000000000000000aa 0x810000000000000000000000000050 := by
  exact walk_sound 109 _ _ _ _ 0x1cb85678b095868c9e4a3848d6e808a03a344a33498c10183dc20308d10e1a9110e4ce8a0c148d18a44d090e3cd49391e3448b30d9d21223d39732953091e29b3a3e60d9b388dc8f162462b2a68b9b383521f127dc931a2d1a11295c911aa1139422860e3ae10944879d0d143cf1f1e7dd152631b9f2e79489428448c147d2893ee4c0a2c95c8f1634fba3469d1d7480808 0 (by decide +kernel) 119
private theorem h272 : ¬Fits 119 0x74fffffffffffffffffffffffffe00 0xdbfb60000000000000000000000000 0xaa00000000000000000000000000aa 0x850800000000000000000000000052 := by
  exact walk_sound 108 _ _ _ _ 0x6ee4f0e20e4f944a846891e8071b3e412a11c2521f286d49420345ae305d223122d2ba243cc3b2a61c9c746c60a 0 (by decide +kernel) 119
private theorem h273 : ¬Fits 119 0x74fffffffffffffffffffffffffe00 0xdb6000000000000000000000000000 0xaaaa000000000000000000000000aa 0x850800000000000000000000000052 := by
  exact walk_sound 108 _ _ _ _ 0x646cba5463542348345a24c2ccb328447b7326118e4ad098f4a79917207991e46305896e84a0a 0 (by decide +kernel) 119
private theorem h274 : ¬Fits 119 0x74fffffffffffffffffffffffffe00 0xdb6000000000000000000000000000 0xaa00000000000000000000000000aa 0x858d08000000000000000000000052 := by
  exact walk_sound 108 _ _ _ _ 0x6ea4f23668c8a04834638384118f28cc89e20e51121ad0f9430e4c921edce14468060f7478b985a6490b14d5919243d99b286cc9316319932c548941e948a7304058e708892228cca911c8d1a122999131c2c537344cd982c4581c2e88e8e2229d9f2a7ce12149533a2438589 0 (by decide +kernel) 119
private theorem h275 : ¬Fits 119 0x74ffffffffffffffffffffffffff00 0xdb6000000000000000000000000000 0xaa00000000000000000000000000aa 0x850800000000000000000000000052 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h272
  · intro e0 bit; exact h273
  · intro e0 e1 bit; exact h274
private theorem h276 : ¬Fits 119 0x74ffffffffffffffffffffffffff20 0xdb6000000000000000000000000000 0xaa00000000000000000000000000aa 0x810000000000000000000000000050 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h271
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h275
private theorem h277 : ¬Fits 119 0x75ffffffffffffffffffffffffff20 0xdb6000000000000000000000000000 0xaa0000000000000000000000000000 0x810000000000000000000000000050 := by
  apply split (p:=112) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h276
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h278 : ¬Fits 119 0x75ffffffffffffffffffffffffffa0 0xdb6000000000000000000000000000 0xaa0000000000000000000000000000 0x800000000000000000000000000050 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h269
  · intro e0 bit; exact h270
  · intro e0 e1 bit; exact h277
private theorem h279 : ¬Fits 119 0x77ffffffffffffffffffffffffffa0 0xdb6000000000000000000000000000 0xaa0000000000000000000000000000 0x800000000000000000000000000010 := by
  apply split (p:=113) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h278
private theorem h280 : ¬Fits 119 0x7777ffffffffffffffffffffffeea0 0xd8dd8d800000000000000000000000 0xaaa800000000000000000000000000 0x800000000000000000000000001110 := by
  exact walk_sound 109 _ _ _ _ 0x1aa3208128f1a5519a6c6090b4869a941e59a146a4070a3ea09a134c0c0b32b8c3b16342a530ccb0d3c7d9a11c911b8421450734e51173c8098f4080aa83ad8a8d166cca04ea092b50bca163089731744d5ad46bcf2a6c5c509 0 (by decide +kernel) 119
private theorem h281 : ¬Fits 119 0x7777ffffffffffffffffffffffeea0 0xd8d800000000000000000000000000 0xaaaaaa800000000000000000000000 0x800000000000000000000000001110 := by
  exact walk_sound 109 _ _ _ _ 0xd559b305981a2a7dd1a4ee078d16143a068dca286e65d213065c9f2e8cd961e2d6a826d579d4c48ea64edd01228952056eed3ac2c6582c3050509 0 (by decide +kernel) 119
private theorem h282 : ¬Fits 119 0x7777fffffffffffffffffffffffea0 0xd8d800000000000000000000000000 0xaaa800000000000000000000000000 0x800000000000000000000000001110 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h280
  · intro e0 bit; exact h281
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h283 : ¬Fits 119 0x77f7fffffffffffffffffffffffea0 0xd8d800000000000000000000000000 0xaaa800000000000000000000000000 0x800000000000000000000000001010 := by
  apply split (p:=111) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h282
private theorem h284 : ¬Fits 119 0x77fffffffffffffffffffffffffea0 0xd8d800000000000000000000000000 0xaaa800000000000000000000000000 0x800000000000000000000000000010 := by
  apply split (p:=107) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h283
private theorem h285 : ¬Fits 119 0x77fffffffffffffffffffffffffea0 0xd80000000000000000000000000000 0xaaaaa8000000000000000000000000 0x800000000000000000000000000010 := by
  exact walk_sound 112 _ _ _ _ 0x4ed12135884921282d7a0287128a166cd981a25918329991c1e7562638396ac68e1d8f1a3149760d0b324881c9a22a4e135e8d1ac2c284996a4dcad5025ab9288d98d1ad91b44479cb814c489616d930e4e94ba80a2c39172a121346882b77675a1a46a530c12d0905129d2934ad531b6ebdcad2444a10 0 (by decide +kernel) 119
private theorem h286 : ¬Fits 119 0x777ffffffffffffffffffffffffe80 0xd800000000000000000000000001b0 0xaffd40000000000000000000000000 0x808000000000000000000000000010 := by
  exact walk_sound 110 _ _ _ _ 0x95ab8346481f4034f23242c72428652913090d2b30407095a78d224e3449b4840f38262c5223098c9134e0a381e2c70c6278ba1383c99b503cab82e5062770e4c1b40e53945a60a9c38389097090b1e325472732b8c13122c807 0 (by decide +kernel) 119
private theorem h287 : ¬Fits 119 0x777ffffffffffffffffffffffffe80 0xd800000000000000000000000001b0 0xaaa800000000000000000000000000 0x848400000000000000000000000010 := by
  exact walk_sound 110 _ _ _ _ 0x383e9d1b83a511a214385b94244c1c34357133455499242c62472909324460e1e242c51e305923922287a526e088b1c252365058e0e3a80a9d6c545901a751123a7098b448071e705858914c8e1a408080b3e708a372585894674921725459d7059c0d1228607 0 (by decide +kernel) 119
private theorem h288 : ¬Fits 119 0x777ffffffffffffffffffffffffea0 0xd800000000000000000000000001b0 0xaaa800000000000000000000000000 0x808000000000000000000000000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h286
  · intro e0 e1 bit; exact h287
private theorem h289 : ¬Fits 119 0x77fffffffffffffffffffffffffea0 0xd80000000000000000000000000000 0xaaa800000000000000000000000000 0x808000000000000000000000000010 := by
  apply split (p:=111) (by decide)
  · intro bit; exact h288
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h290 : ¬Fits 119 0x77ffffffffffffffffffffffffffa0 0xd80000000000000000000000000000 0xaaa800000000000000000000000000 0x800000000000000000000000000010 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h284
  · intro e0 bit; exact h285
  · intro e0 e1 bit; exact h289
private theorem h291 : ¬Fits 119 0x74effffffffffffffffffffffff700 0xd9bb3600000000000000000000006c 0xaf5000000000000000000000000000 0x8200000000000000000000000008b2 := by
  exact walk_sound 107 _ _ _ _ 0x668ca1f424112020286363268e3428312bb24286ac3258c933434fbb2c4111e484501a2c291a114755141e304352e553251c70f9034d0c8c148d00c42e071110e8d99366cd084865598203111c2264d947068689 0 (by decide +kernel) 119
private theorem h292 : ¬Fits 119 0x74effffffffffffffffffffffff700 0xd9b00000000000000000000000006c 0xaf55ea000000000000000000000000 0x8200000000000000000000000008b2 := by
  exact walk_sound 107 _ _ _ _ 0xdd2137284c1b685068c6a64aa51881c0f222591e4240f382630fa61a698942220a2c46e531e4e48d1f4a206ac2274cae303848f5690aa04a247aa245ccae3050439346131a30213b7223860a 0 (by decide +kernel) 119
private theorem h293 : ¬Fits 119 0x74efffffffffffffffffffffffff00 0xd9b00000000000000000000000006c 0xaf5000000000000000000000000000 0x8200000000000000000000000008b2 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h291
  · intro e0 bit; exact h292
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h294 : ¬Fits 119 0x75efffffffffffffffffffffffff00 0xd9b00000000000000000000000006c 0xaf5000000000000000000000000000 0x820000000000000000000000000830 := by
  apply split (p:=112) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h293
private theorem h295 : ¬Fits 119 0x75ffffffffffffffffffffffffff00 0xd9b00000000000000000000000006c 0xaf5000000000000000000000000000 0x820000000000000000000000000010 := by
  apply split (p:=108) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h294
private theorem h296 : ¬Fits 119 0x75ffffffffffffffffffffffffff00 0xd8000000000000000000000000006c 0xaf5ea0000000000000000000000000 0x820000000000000000000000000010 := by
  exact walk_sound 110 _ _ _ _ 0xe10915e6cb9b424050f667caa14a405232e90c9016352903298aa33ee47901498e382824f391e447083894a20444452736a8a8b44d09091e6cc1e76e901738e979a262dc9c30813091645ca3269c4a03c487881aed8162835d232c88d12164121432889973e4482338486897270a1b3a6089f424501a2a384a34290894604dd90242050c 0 (by decide +kernel) 119
private theorem h297 : ¬Fits 119 0x74fffffffffffffffffffffffffd00 0xd86c000000000000000000000000fc 0xaf5000000000000000000000000000 0x830400000000000000000000000010 := by
  exact walk_sound 108 _ _ _ _ 0x323874cb2344931e183c69c46405374044c9c245d994184111d1c886a4684c88a6c748a1443c52534ccc0f189110c42785362e3440b 0 (by decide +kernel) 119
private theorem h298 : ¬Fits 119 0x74fffffffffffffffffffffffffd00 0xd800000000000000000000000000fc 0xaf57a8000000000000000000000000 0x830400000000000000000000000010 := by
  exact walk_sound 108 _ _ _ _ 0x769089d3450c37283c7374a5109e1e212a2525480b14c8f1238e090f465d3192029225165d4961e7d526462868c 0 (by decide +kernel) 119
private theorem h299 : ¬Fits 119 0x74fffffffffffffffffffffffffd00 0xd800000000000000000000000000fc 0xaf5000000000000000000000000000 0x834582000000000000000000000010 := by
  exact walk_sound 108 _ _ _ _ 0x767dcba3c80b344440fa83e305955870a1d422c9392e68fb528306b6424cc922e6d99318405136e9091f443129f182c72e3e691a0182d2372a38508 0 (by decide +kernel) 119
private theorem h300 : ¬Fits 119 0x74ffffffffffffffffffffffffff00 0xd800000000000000000000000000fc 0xaf5000000000000000000000000000 0x830400000000000000000000000010 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h297
  · intro e0 bit; exact h298
  · intro e0 e1 bit; exact h299
private theorem h301 : ¬Fits 119 0x75ffffffffffffffffffffffffff00 0xd8000000000000000000000000006c 0xaf5000000000000000000000000000 0x830400000000000000000000000010 := by
  apply split (p:=112) (by decide)
  · intro bit; exact h300
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h302 : ¬Fits 119 0x75ffffffffffffffffffffffffff80 0xd8000000000000000000000000006c 0xaf5000000000000000000000000000 0x820000000000000000000000000010 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h295
  · intro e0 bit; exact h296
  · intro e0 e1 bit; exact h301
private theorem h303 : ¬Fits 119 0x75ffffffffffffffffffffffffff00 0xd9b00000000000000000000000006c 0xaa0000000000000000000000000000 0x861000000000000000000000000010 := by
  exact walk_sound 110 _ _ _ _ 0xddc152694db66c90a90624cb21242959c2c8908a1e3591f2a907a542558972435c1f3e289b9444d01b2430688545cb25287d19048ec80c1a8cf242290daf26345234829d9218205b948490201070f121435020184d18d3ed8a0f1c9c7994a39094486078d6a54c9b66589232ecc9104ee0908148d4394444589 0 (by decide +kernel) 119
private theorem h304 : ¬Fits 119 0x75ffffffffffffffffffffffffff00 0xd8000000000000000000000000006c 0xab5400000000000000000000000000 0x861000000000000000000000000010 := by
  exact walk_sound 110 _ _ _ _ 0x3b707098b5260b952a7070d26dd214425d416223c63b3e4902316698961240e9e2074f901281c10243052e3650f221a41d9e24719922230ba02888e1118591b8283449e4a4509e1c253b776486a57070f173a2c508 0 (by decide +kernel) 119
private theorem h305 : ¬Fits 119 0x75fffffffffffffffffffffffffd00 0xd86c0000000000000000000000006c 0xaa0000000000000000000000000000 0x871c20000000000000000000000010 := by
  exact walk_sound 109 _ _ _ _ 0x6e9ca1918d910f14e11923874a0f1adcd12326098f2860b19486889016e4ca01c4ce172a79d931c3cf211e75d1318952372440508 0 (by decide +kernel) 119
private theorem h306 : ¬Fits 119 0x75fffffffffffffffffffffffffd00 0xd8000000000000000000000000006c 0xaa5500000000000000000000000000 0x871c20000000000000000000000010 := by
  exact walk_sound 109 _ _ _ _ 0x1db93a4471b4638d1f28307a73e58c1538411124a64a0e10a0b9848489a4389cb11207d10e48ec90b3ee4738223c40a 0 (by decide +kernel) 119
private theorem h307 : ¬Fits 119 0x75fffffffffffffffffffffffffd00 0xd8000000000000000000000000006c 0xaa0000000000000000000000000000 0x875fae100000000000000000000010 := by
  exact walk_sound 109 _ _ _ _ 0x3b705cf1d3c55c192694d0d2461d222270d9442847081ee51163880a0a38946a05c4c88816ece2514418162a891941cd50954885493224840c 0 (by decide +kernel) 119
private theorem h308 : ¬Fits 119 0x75ffffffffffffffffffffffffff00 0xd8000000000000000000000000006c 0xaa0000000000000000000000000000 0x871c20000000000000000000000010 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h305
  · intro e0 bit; exact h306
  · intro e0 e1 bit; exact h307
private theorem h309 : ¬Fits 119 0x75ffffffffffffffffffffffffff80 0xd8000000000000000000000000006c 0xaa0000000000000000000000000000 0x861000000000000000000000000010 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h303
  · intro e0 bit; exact h304
  · intro e0 e1 bit; exact h308
private theorem h310 : ¬Fits 119 0x75ffffffffffffffffffffffffffa0 0xd8000000000000000000000000006c 0xaa0000000000000000000000000000 0x820000000000000000000000000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h302
  · intro e0 e1 bit; exact h309
private theorem h311 : ¬Fits 119 0x77ffffffffffffffffffffffffffa0 0xd80000000000000000000000000000 0xaa0000000000000000000000000000 0x820000000000000000000000000010 := by
  apply split (p:=113) (by decide)
  · intro bit; exact h310
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h312 : ¬Fits 119 0x77ffffffffffffffffffffffffffe0 0xd80000000000000000000000000000 0xaa0000000000000000000000000000 0x800000000000000000000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h279
  · intro e0 bit; exact h290
  · intro e0 e1 bit; exact h311
private theorem h313 : ¬Fits 119 0x7fffffffffffffffffffffffffffe0 0xd80000000000000000000000000000 0xaa0000000000000000000000000000 0x800000000000000000000000000000 := by
  apply split (p:=115) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h312
private theorem h314 : ¬Fits 119 0x77fffffffffffffffffffffffffb80 0xdffffec00000000000000000000000 0xa00000000000000000000000000014 0x880000000000000000000000000000 := by
  exact walk_sound 111 _ _ _ _ 0x15ba76856186e54c242c8541f6e58923401c5b56e75018467911636893274cb4b12209d2a84cc51251a84c2f38d1014 0 (by decide +kernel) 119
private theorem h315 : ¬Fits 119 0x77fffffffffffffffffffffffffb80 0xdffb00000000000000000000000000 0xa02800000000000000000000000014 0x880000000000000000000000000000 := by
  exact walk_sound 111 _ _ _ _ 0x165e2c79f62e9ca54698c156ead1a62c8532140509084a4038b6ed56a03460b9a38dca121c9dd395670c173888d1d3098f9e5640a0e3a71aa32450823383941430451a25a711122664fa5425840c 0 (by decide +kernel) 119
private theorem h316 : ¬Fits 119 0x77fffffffffffffffffffffffffb80 0xdffb00000000000000000000000000 0xa00000000000000000000000000014 0x882200000000000000000000000000 := by
  exact walk_sound 111 _ _ _ _ 0x1d3c458b55e3ca0d4298d2974edc9d5870daa667080e3ecd2b034e48b14060ea9486ce272c5080c2aad1ac2cdcc9c48485a540d0c14265d12f38588b12870b104a9d02520a4f274438608 0 (by decide +kernel) 119
private theorem h317 : ¬Fits 119 0x77ffffffffffffffffffffffffff80 0xdffb00000000000000000000000000 0xa00000000000000000000000000014 0x880000000000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h314
  · intro e0 bit; exact h315
  · intro e0 e1 bit; exact h316
private theorem h318 : ¬Fits 119 0x757ffffffffffffffffffffffffc80 0xdeffef600000000000000000000000 0xa28000000000000000000000000014 0x880000000000000000000000000154 := by
  exact walk_sound 108 _ _ _ _ 0xa5d3b36c0c1d4088a2342918905060a0a3e98da02c2d592706051d30797922031696524d81a3ab881c286d1a4366910c5a81716202919d4050f194280da430cce0e 0 (by decide +kernel) 119
private theorem h319 : ¬Fits 119 0x757ffffffffffffffffffffffffc80 0xdedec0000000000000000000000000 0xa2d140000000000000000000000014 0x880000000000000000000000000154 := by
  exact walk_sound 108 _ _ _ _ 0xe91a12070e92406cc0a22c4c96367898a42ddc141c3171d308cd122a78f162eb4a381e44687 0 (by decide +kernel) 119
private theorem h320 : ¬Fits 119 0x757ffffffffffffffffffffffffc80 0xdedec0000000000000000000000000 0xa28000000000000000000000000014 0x884400000000000000000000000154 := by
  exact walk_sound 108 _ _ _ _ 0xdd82030459992684f131e35b1b2a85c0f246133a28287373e58fa21449222147dc9620311a2187dc941c7d2b94634587 0 (by decide +kernel) 119
private theorem h321 : ¬Fits 119 0x757ffffffffffffffffffffffffe80 0xdedec0000000000000000000000000 0xa28000000000000000000000000014 0x880000000000000000000000000154 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h318
  · intro e0 bit; exact h319
  · intro e0 e1 bit; exact h320
private theorem h322 : ¬Fits 119 0x757ffffffffffffffffffffffffe80 0xdec000000000000000000000000000 0xa2a280000000000000000000000014 0x880000000000000000000000000154 := by
  exact walk_sound 109 _ _ _ _ 0xd999a243d0221e41ba22488d92282c6b9484901e281d01a2475a162031124443d0b8281d2a36e3cbb32ccc7071a2c4b3305ce192c3521e684870b4668a1e6c587231c90d0d20e878b128098e40488165645bba729dd393480c2d74e5ba1469891f4c75b9a28316ba72dce99408531a1c64da43670d12326d02d485969a687091b5c68c0f54756ba183880a 0 (by decide +kernel) 119
private theorem h323 : ¬Fits 119 0x757fffffffffffffffffffffffff80 0xdec000000000000000000000000000 0xa28000000000000000000000000014 0x880000000000000000000000000154 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h321
  · intro e0 bit; exact h322
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h324 : ¬Fits 119 0x777fffffffffffffffffffffffff80 0xdec000000000000000000000000000 0xa28000000000000000000000000014 0x880000000000000000000000000110 := by
  apply split (p:=113) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h323
private theorem h325 : ¬Fits 119 0x77ffffffffffffffffffffffffff80 0xdec000000000000000000000000000 0xa28000000000000000000000000014 0x880000000000000000000000000000 := by
  apply split (p:=111) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h324
private theorem h326 : ¬Fits 119 0x75fffffffffffffffffffffffffd80 0xdeef60000000000000000000000000 0xa00000000000000000000000000054 0x8a2000000000000000000000000000 := by
  exact walk_sound 110 _ _ _ _ 0x29383d8a33c39b9736911ac144919f3ce50b540706133688b944078e2358c510a4a39c1218414ba76e4bac346d51a2460da63250d2f40bca121874ba43288c2938d528e284968c20a8a160ec12af7268508 0 (by decide +kernel) 119
private theorem h327 : ¬Fits 119 0x75bffffffffffffffffffffffffc80 0xdedec0000000000000000000000000 0xa05000000000000000000000000054 0x8a2000000000000000000000000228 := by
  exact walk_sound 108 _ _ _ _ 0x1a1c208928b22d0c94463d2ba282c6b93e4d191526068f40747a0703890c148d0a42289d901c849a21a91a9424952383e28587 0 (by decide +kernel) 119
private theorem h328 : ¬Fits 119 0x75bffffffffffffffffffffffffc80 0xdec000000000000000000000000000 0xa0f050000000000000000000000054 0x8a2000000000000000000000000228 := by
  exact walk_sound 108 _ _ _ _ 0x353e41b21302d1241870d15163d61c3471b931e819933acc80b2235a9d287908f16512a06c4458d4a65a121a99a9316312114631136282c921686ca9134cd195449110e163c507 0 (by decide +kernel) 119
private theorem h329 : ¬Fits 119 0x75bffffffffffffffffffffffffc80 0xdec000000000000000000000000000 0xa05000000000000000000000000054 0x8aaa2000000000000000000000022a := by
  exact walk_sound 108 _ _ _ _ 0x688cf9d206d99b2485114221d99f208d1071a95107427088d1ed1c212c9c9a7343c68b6884a21404469f3250eb828407b5325130e4265996203519d76446a3664470b0e8ccb71e346a2764880a 0 (by decide +kernel) 119
private theorem h330 : ¬Fits 119 0x75bffffffffffffffffffffffffd80 0xdec000000000000000000000000000 0xa05000000000000000000000000054 0x8a2000000000000000000000000228 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h327
  · intro e0 bit; exact h328
  · intro e0 e1 bit; exact h329
private theorem h331 : ¬Fits 119 0x75fffffffffffffffffffffffffd80 0xdec000000000000000000000000000 0xa05000000000000000000000000054 0x8a2000000000000000000000000000 := by
  apply split (p:=110) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h330
private theorem h332 : ¬Fits 119 0x75fffffffffffffffffffffffffd80 0xdec000000000000000000000000000 0xa00000000000000000000000000054 0x8a6510000000000000000000000000 := by
  exact walk_sound 110 _ _ _ _ 0xed8a52678cb24e4ce211c7101110356953269a192049c33305c6b84844538444cd3a2c4063334492943e8c61d665070f10b4e143e886923664b9d586090e1695cab24747a71e692101ad0f9844d0c90165cc394858d9b264d7162428e9f2489a191491a93222c407 0 (by decide +kernel) 119
private theorem h333 : ¬Fits 119 0x75ffffffffffffffffffffffffff80 0xdec000000000000000000000000000 0xa00000000000000000000000000054 0x8a2000000000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h326
  · intro e0 bit; exact h331
  · intro e0 e1 bit; exact h332
private theorem h334 : ¬Fits 119 0x77ffffffffffffffffffffffffff80 0xdec000000000000000000000000000 0xa00000000000000000000000000014 0x8a2000000000000000000000000000 := by
  apply split (p:=113) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h333
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h335 : ¬Fits 119 0x77ffffffffffffffffffffffffffc0 0xdec000000000000000000000000000 0xa00000000000000000000000000014 0x880000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h317
  · intro e0 bit; exact h325
  · intro e0 e1 bit; exact h334
private theorem h336 : ¬Fits 119 0x76ffffffffffffffffffffffffff00 0xdbf6c0000000000000000000000000 0xa50000000000000000000000000014 0x880000000000000000000000000088 := by
  exact walk_sound 110 _ _ _ _ 0xdcd913e8090e4640d211e88ab8263850b627cc23344871a4c410b8204c58c728ca233c486224a30fab2c4c52240410b52828fa6708468b10e922222ccb934468c0c1c75ca32e952ba28345a532590954088415645868b407d01122a0c391c4060a6884d1c4a2949e1a3042140350b322407ac3a5509e143d1954c6498e32e10267284909 0 (by decide +kernel) 119
private theorem h337 : ¬Fits 119 0x76ffffffffffffffffffffffffff00 0xd9b000000000000000000000000000 0xa79400000000000000000000000014 0x880000000000000000000000000088 := by
  exact walk_sound 110 _ _ _ _ 0x1191626493b3c80a182ae5312467c820344848e14aca96388c8113464b145c5888c5e5cb23484121e685478a16c11124c90713306c8a33e2871e40390ac283c48c6e908374cc49b718344a8246519142e098e3270b9b60584a35859c891a28588 0 (by decide +kernel) 119
private theorem h338 : ¬Fits 119 0x76ffffffffffffffffffffffffff00 0xd9b000000000000000000000000000 0xa50000000000000000000000000014 0x8a200000000000000000000000008a := by
  exact walk_sound 110 _ _ _ _ 0x6ca0f226a9491f48485b7483d2a516308b7424529d6e546936c7c922405071f3a591954a5c78d1625c1d2a9138b1ee0e9836e0b10189c9984a3d0954e5880c463100d22a0b381a4058914d8f9346986113e80921744860d4c3cd9248391996e4860d3c8c9266e4878b12aca964835037286d3971841a9f2e9061d2039322442ceba20384a86ed8eb73c3c508 0 (by decide +kernel) 119
private theorem h339 : ¬Fits 119 0x76ffffffffffffffffffffffffff40 0xd9b000000000000000000000000000 0xa50000000000000000000000000014 0x880000000000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h336
  · intro e0 bit; exact h337
  · intro e0 e1 bit; exact h338
private theorem h340 : ¬Fits 119 0x77ffffffffffffffffffffffffff40 0xd9b000000000000000000000000000 0xa50000000000000000000000000014 0x880000000000000000000000000000 := by
  apply split (p:=112) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h339
private theorem h341 : ¬Fits 119 0x77fffffffffffffffffffffffffe40 0xd8d800000000000000000000000000 0xa54a00000000000000000000000014 0x880000000000000000000000000000 := by
  exact walk_sound 111 _ _ _ _ 0x255ae48363a8089528d51104a7ca0f16cd117388491d3c4450d3e98922585c88b18bd3953c8c80e42949a8402c322705050d4270f8d30b8b913a74925584859534796221438609 0 (by decide +kernel) 119
private theorem h342 : ¬Fits 119 0x77fffffffffffffffffffffffffe40 0xd80000000000000000000000000000 0xa5ef4a000000000000000000000014 0x880000000000000000000000000000 := by
  exact walk_sound 111 _ _ _ _ 0x3a404cf9c2480b90183979e3284f94168938e34b0b901418ea126699141c8d20a3ce4b0b0c89c943ae4939741850c1a8ccaa2ca5b1126750374c950b73660ea122a8b8f2051b3a5a709862ce530f1465d222284e1248787061631a1f2a8051c2e48ea62885c122018689 0 (by decide +kernel) 119
private theorem h343 : ¬Fits 119 0x77fffffffffffffffffffffffffe40 0xd80000000000000000000000000000 0xa54a00000000000000000000000014 0x888800000000000000000000000000 := by
  exact walk_sound 111 _ _ _ _ 0x386edd29214b8d96466880f1ca8c95484cfa2168571420286aa3a40e9c224d99d2a71c94202dc1f2a90c921c7118f32bca12162831f6c887a338c880d22c4d941e906a2704870a72747a4423c51a705c6a570e10113a30589 0 (by decide +kernel) 119
private theorem h344 : ¬Fits 119 0x77ffffffffffffffffffffffffff40 0xd80000000000000000000000000000 0xa54a00000000000000000000000014 0x880000000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h341
  · intro e0 bit; exact h342
  · intro e0 e1 bit; exact h343
private theorem h345 : ¬Fits 119 0x76ffffffffffffffffffffffffff00 0xd800000000000000000000000000d8 0xa79400000000000000000000000014 0x891000000000000000000000000000 := by
  exact walk_sound 110 _ _ _ _ 0x6ce0d16607898d5878b254e246a03e4062a385d11d2630d9b2281b1018345aa3e58b2522908a732487353844fba1a408a472487091449b222864d9626acb121e2cd9f2498f92186dd1244b4a101a259a32880f8d18994382a447173a61b38384540e322c508 0 (by decide +kernel) 119
private theorem h346 : ¬Fits 119 0x76ffffffffffffffffffffffffff00 0xd800000000000000000000000000d8 0xa50000000000000000000000000014 0x8b3440000000000000000000000000 := by
  exact walk_sound 110 _ _ _ _ 0xe58267058d207288b1d34508b94058fb426346384e51b192e8d3091031c212ca10081890ca72c4c48b20e91116074b1f3e4c6104848ca5284d1954c6490c168c99944491a3725083b3a5cf982a392ba1ee1c9018204b772d1191189cb984868b9116d8b9634bcc933c6c91f565c8091cd92144090710408c8a36a4870c6c6caa0403c723723dd8c222440a 0 (by decide +kernel) 119
private theorem h347 : ¬Fits 119 0x76ffffffffffffffffffffffffff40 0xd800000000000000000000000000d8 0xa50000000000000000000000000014 0x891000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h345
  · intro e0 e1 bit; exact h346
private theorem h348 : ¬Fits 119 0x77ffffffffffffffffffffffffff40 0xd80000000000000000000000000000 0xa50000000000000000000000000014 0x891000000000000000000000000000 := by
  apply split (p:=112) (by decide)
  · intro bit; exact h347
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h349 : ¬Fits 119 0x77ffffffffffffffffffffffffffc0 0xd80000000000000000000000000000 0xa50000000000000000000000000014 0x880000000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h340
  · intro e0 bit; exact h344
  · intro e0 e1 bit; exact h348
private theorem h350 : ¬Fits 119 0x77bffffffffffffffffffffffffd40 0xd9fcd8000000000000000000000000 0xa00000000000000000000000000294 0x8c4000000000000000000000000000 := by
  exact walk_sound 110 _ _ _ _ 0x95c974a4cf9f1c65815243d99e327da15206cf103ecca863ce888f142da9b2880f911e6d18c32d488f1c7cd914ae488e42847226a3878d169069b42451bb243128d505c7976a55a8c202d21e1c81c1218811903ee078d4a85aa22818526227101e1640a243e98b121a9cb964c38e1d28193915858721704830b464518642dcb0b2ec4a86742c60a4e80a9a7078788 0 (by decide +kernel) 119
private theorem h351 : ¬Fits 119 0x77bffffffffffffffffffffffffd40 0xd86c00000000000000000000000000 0xa00000000000000000000000000294 0x8d5880000000000000000000000000 := by
  exact walk_sound 110 _ _ _ _ 0x1da4286461e6c9890b7678a25383c88d7290aa142347a4409c8243edca0d1620fb63e5139c56587913e9881b56608985869336203860a 0 (by decide +kernel) 119
private theorem h352 : ¬Fits 119 0x77bffffffffffffffffffffffffdc0 0xd86c00000000000000000000000000 0xa00000000000000000000000000294 0x8c4000000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h350
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h351
private theorem h353 : ¬Fits 119 0x77fffffffffffffffffffffffffdc0 0xd86c00000000000000000000000000 0xa00000000000000000000000000014 0x8c4000000000000000000000000000 := by
  apply split (p:=110) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h352
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h354 : ¬Fits 119 0x77bffffffffffffffffffffffffd80 0xd80000000000000000000000000360 0xa2d140000000000000000000000014 0x8c4000000000000000000000000000 := by
  exact walk_sound 110 _ _ _ _ 0x1ca2227110c468058a20e0e122c68c0c465159724386b93e54f1b2638e203488eb8202c61f4630f9c243909d1ce9c91202c507768cb1c3e6129b58486871878d924a8c6a26e4880b40a0718585c8a57254d227268715423d0211c90f8e0e30a3370e50921add08f409461016d4d134a909253ad4a921a38508 0 (by decide +kernel) 119
private theorem h355 : ¬Fits 119 0x77bffffffffffffffffffffffffd80 0xd80000000000000000000000000360 0xa05000000000000000000000000014 0x8e7100000000000000000000000000 := by
  exact walk_sound 110 _ _ _ _ 0x383e991b8383d1a018443b74a551a3423c80b5680aa03c348a8489920b40e4b0d1e29c2220952221c49c9b2484f12189d1296e4870d4660ba42899199545888c3c88520704861d5851d8c1e38388 0 (by decide +kernel) 119
private theorem h356 : ¬Fits 119 0x77bffffffffffffffffffffffffdc0 0xd80000000000000000000000000360 0xa05000000000000000000000000014 0x8c4000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h354
  · intro e0 e1 bit; exact h355
private theorem h357 : ¬Fits 119 0x77fffffffffffffffffffffffffdc0 0xd80000000000000000000000000000 0xa05000000000000000000000000014 0x8c4000000000000000000000000000 := by
  apply split (p:=110) (by decide)
  · intro bit; exact h356
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h358 : ¬Fits 119 0x77fffffffffffffffffffffffffdc0 0xd80000000000000000000000000000 0xa00000000000000000000000000014 0x8c4620000000000000000000000000 := by
  exact walk_sound 112 _ _ _ _ 0x253ac8b993e70c932e597173460f9e50a4c9a36ccd1e20e5299527060a1ec0e18466880a4c88b205c5850c1ac0d9a4e3d4a22aacb92145911440b4b0d485c9b56ee468a182dd9f2470d8d207d19244789911e78e914ae890d544979b1a79692164060e 0 (by decide +kernel) 119
private theorem h359 : ¬Fits 119 0x77ffffffffffffffffffffffffffc0 0xd80000000000000000000000000000 0xa00000000000000000000000000014 0x8c4000000000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h353
  · intro e0 bit; exact h357
  · intro e0 e1 bit; exact h358
private theorem h360 : ¬Fits 119 0x77ffffffffffffffffffffffffffe0 0xd80000000000000000000000000000 0xa00000000000000000000000000014 0x880000000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h335
  · intro e0 bit; exact h349
  · intro e0 e1 bit; exact h359
private theorem h361 : ¬Fits 119 0x7fffffffffffffffffffffffffffe0 0xd80000000000000000000000000000 0xa00000000000000000000000000000 0x880000000000000000000000000000 := by
  apply split (p:=115) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h360
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h362 : ¬Fits 119 0x7ffffffffffffffffffffffffffff0 0xd80000000000000000000000000000 0xa00000000000000000000000000000 0x800000000000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h265
  · intro e0 bit; exact h313
  · intro e0 e1 bit; exact h361
private theorem h363 : ¬Fits 119 0x7bffffffffffffffffffffffffff10 0xc79e30000000000000000000000000 0xb40000000000000000000000000000 0x800000000000000000000000000020 := by
  exact walk_sound 112 _ _ _ _ 0x5c8373c7c48c7091117124099c4024d22208d0b3264472a445909b1e451bb2848ea4287d18a36e48936cc593b322443272497263034c263cb8d8d26ecd8f30607925a742256a404a354e0b0d1c64f9536dca94348469d7250421725c51b2e89c20182549e3059310428c8b6204d4ae3029c9a4ce90926e7070b 0 (by decide +kernel) 119
private theorem h364 : ¬Fits 119 0x7bffffffffffffffffffffffffff10 0xc71800000000000000000000000000 0xb56800000000000000000000000000 0x800000000000000000000000000020 := by
  exact walk_sound 112 _ _ _ _ 0xda21a78b8e145d81a74288273ac0a8e32ccc241aa5d23421141c2e688971ce8e951ca500a1a2c42c3c20fb32a3cf8a6ce1cb8445982d2c70f182e2d7a92a81c952874fa41c7d5982a284b95474c1f46407114e65498283c4044874c2626492925e5470d38788203cd881316810134e75c161a852312a4d51a4239bb9302848c 0 (by decide +kernel) 119
private theorem h365 : ¬Fits 119 0x7affffffffffffffffffffffffff00 0xcf7980000000000000000000000000 0xb400000000000000000000000000b4 0x810000000000000000000000000020 := by
  exact walk_sound 110 _ _ _ _ 0x7078837404472d386521e1a3861e6ca4a954c697181c4441b506519e524c90e42413992651796704070d16dcf906c8498b30708a03e4868f486cc2522811123ee498a202159c28988262a90c901e7d31b1e79c1314a0e39463858c7068b164c40eab1869c931e28f211c79c921881d8f724450b4a60c9250413a62498d0e22d8e9530c4a11409073272485883ce4f983eecb397668689 0 (by decide +kernel) 119
private theorem h366 : ¬Fits 119 0x7affffffffffffffffffffffffff00 0xc71800000000000000000000000000 0xb400000000000000000000000000b4 0x891000000000000000000000000022 := by
  exact walk_sound 110 _ _ _ _ 0x386ce9c22282dc1e2a7d18e1e312952c55313326cd256a4870d14a8e913a846123c8c899625080d3e8462572389224639d901a2849f6e908a242ec50e208930b448088a42d488e1ed4e93468450c4a9dd131a6d3973edcc3b382c488 0 (by decide +kernel) 119
private theorem h367 : ¬Fits 119 0x7affffffffffffffffffffffffff10 0xc71800000000000000000000000000 0xb400000000000000000000000000b4 0x810000000000000000000000000020 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h365
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h366
private theorem h368 : ¬Fits 119 0x7bffffffffffffffffffffffffff10 0xc71800000000000000000000000000 0xb40000000000000000000000000000 0x810000000000000000000000000020 := by
  apply split (p:=112) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h367
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h369 : ¬Fits 119 0x7bffffffffffffffffffffffffff90 0xc71800000000000000000000000000 0xb40000000000000000000000000000 0x800000000000000000000000000020 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h363
  · intro e0 bit; exact h364
  · intro e0 e1 bit; exact h368
private theorem h370 : ¬Fits 119 0x79fffffffffffffffffffffffffe90 0xc6c600000000000000000000000000 0xb6d000000000000000000000000000 0x800000000000000000000000000060 := by
  exact walk_sound 111 _ _ _ _ 0x3ac0a045cc8ea34240da41e345116465722426dba82634c38445121c26445ab2c6cb261e75c974aedcb81e507384650d9e1a7d08d087da90183d910348491a3c50eb22c306877270ba544487ba4a4cd3a2a3861e464ceba2c4838a32e0f163c7488f3e908a4605898d3688820343451f645061a4c6991918999166a30687688cc2360508935c791ac403c589 0 (by decide +kernel) 119
private theorem h371 : ¬Fits 119 0x79fffffffffffffffffffffffffe90 0xc60000000000000000000000000000 0xb6f6d0000000000000000000000000 0x800000000000000000000000000060 := by
  exact walk_sound 111 _ _ _ _ 0xedba3402491f3260db2343c71c6a84a1e3c445195648f38304c5873c8051e46288214224fb8263879e3c59ab874e0e90442d3232828b8718750094e293b82e2d0266c28595566db0b2030a9b2e719b754a519d60b4b2d6658b9172c1d92668c80a366d00e3278c14546512f2879710143898d 0 (by decide +kernel) 119
private theorem h372 : ¬Fits 119 0x797ffffffffffffffffffffffffe10 0xc6000000000000000000000000018c 0xb7fda0000000000000000000000000 0x808000000000000000000000000060 := by
  exact walk_sound 109 _ _ _ _ 0xd4f121a6d110167908940e068f22dcd9a4455514202d0272085d101a11395545881344e888d1231095328891f745c7a76c990383e492261889d962251a1c58ed09f423078f368c922665c6904e3c921269dd941a891211c7da921e3058a 0 (by decide +kernel) 119
private theorem h373 : ¬Fits 119 0x797ffffffffffffffffffffffffe10 0xc6000000000000000000000000018c 0xb6d000000000000000000000000000 0x818100000000000000000000000060 := by
  exact walk_sound 109 _ _ _ _ 0x1b272888fb846550a030305b9707c61d462c7ac40712a11834704747c9ad3460ea01c305a8429080b4c69b141c306b4648088f6660ba32631b1e4c388b33659225202da9b2e81d101c6cf1338c8a0d16302096a8ca213e30aab2e389153861221182cea32481b17183821f1e75191484529c203519e24613196ee858f1c25922248cd1338c8b3b183458a 0 (by decide +kernel) 119
private theorem h374 : ¬Fits 119 0x797ffffffffffffffffffffffffe90 0xc6000000000000000000000000018c 0xb6d000000000000000000000000000 0x808000000000000000000000000060 := by
  apply split (p:=7) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h372
  · intro e0 e1 bit; exact h373
private theorem h375 : ¬Fits 119 0x79fffffffffffffffffffffffffe90 0xc60000000000000000000000000000 0xb6d000000000000000000000000000 0x808000000000000000000000000060 := by
  apply split (p:=111) (by decide)
  · intro bit; exact h374
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h376 : ¬Fits 119 0x79ffffffffffffffffffffffffff90 0xc60000000000000000000000000000 0xb6d000000000000000000000000000 0x800000000000000000000000000060 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h370
  · intro e0 bit; exact h371
  · intro e0 e1 bit; exact h375
private theorem h377 : ¬Fits 119 0x7bffffffffffffffffffffffffff90 0xc60000000000000000000000000000 0xb6d000000000000000000000000000 0x800000000000000000000000000020 := by
  apply split (p:=113) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h376
private theorem h378 : ¬Fits 119 0x79ffffffffffffffffffffffffff00 0xcffcc0000000000000000000000000 0xb4000000000000000000000000005a 0x820000000000000000000000000020 := by
  exact walk_sound 110 _ _ _ _ 0xe4f1044886915268c25483481c4a3cdb8283448a6084b223e2879f4440eac2e3c4a2366c71030c0d351c3c40c72a8b961880f9120793934c55c911e3521036949aa62ec90f3a74b1e3a3c61a6251d8d20205133098bab7654b343c593a5468c688148d323108dd9718393b8466dd19767c90b 0 (by decide +kernel) 119
private theorem h379 : ¬Fits 119 0x79ffffffffffffffffffffffffff00 0xce6000000000000000000000000000 0xb5680000000000000000000000005a 0x820000000000000000000000000020 := by
  exact walk_sound 110 _ _ _ _ 0x790904e4d9161c2d32320e888d44749b43a80b186a80b20407ca0f18d5113707499d3c4c58c6a64a1a5a6c7a74c69396202c689729ca394054f372e306b12c54f1c2a44e9a2e955151e344373e44bb52c4108d3a848a73e8080b4278c2574485883898e31303d2a14039b3b283048a 0 (by decide +kernel) 119
private theorem h380 : ¬Fits 119 0x79fffffffffffffffffffffffffe00 0xceee60000000000000000000000000 0xb4000000000000000000000000005a 0x830400000000000000000000000020 := by
  exact walk_sound 109 _ _ _ _ 0x99c16424072828690a2263daa32a8d0211c310271c85d961e245304258db92839222127dc151c30c1d24654981e79339463450b 0 (by decide +kernel) 119
private theorem h381 : ¬Fits 119 0x79fffffffffffffffffffffffffe00 0xce6000000000000000000000000000 0xb4b40000000000000000000000005a 0x830400000000000000000000000020 := by
  exact walk_sound 109 _ _ _ _ 0x7490b342868f3b262c6182470ebb222d03822307374444535325d1ba1e3929b646080b485d399206d91c48346344250509 0 (by decide +kernel) 119
private theorem h382 : ¬Fits 119 0x79fffffffffffffffffffffffffe00 0xce6000000000000000000000000000 0xb4000000000000000000000000005a 0x838704000000000000000000000020 := by
  exact walk_sound 109 _ _ _ _ 0x1c274089bb32a5c4b5324c9a5122d21a2c9888f648891d3a548b220690114665a1628304b83851c17342cf221c7da9416306b8667090e665c9a31c3da232891d93222dc202e89d161ea5195645c8226e4460b12b0e944088491504cba01c88f10122cb1e309501012944bb242c60a 0 (by decide +kernel) 119
private theorem h383 : ¬Fits 119 0x79ffffffffffffffffffffffffff00 0xce6000000000000000000000000000 0xb4000000000000000000000000005a 0x830400000000000000000000000020 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h380
  · intro e0 bit; exact h381
  · intro e0 e1 bit; exact h382
private theorem h384 : ¬Fits 119 0x79ffffffffffffffffffffffffff80 0xce6000000000000000000000000000 0xb4000000000000000000000000005a 0x820000000000000000000000000020 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h378
  · intro e0 bit; exact h379
  · intro e0 e1 bit; exact h383
private theorem h385 : ¬Fits 119 0x79fffffffffffffffffffffffffb80 0xc63180000000000000000000000000 0xb4000000000000000000000000005a 0x8a2000000000000000000000000022 := by
  exact walk_sound 110 _ _ _ _ 0xd9baf38546ac2c551911ccce9436e4a8e3868c1b565c80918e1015468070b345ce195e5c70c666ca165e5c81c6259db91c3c4884e60a242664a9c3ae0a101ce0e9636e0a10468058f76406893c9081d72547a71e6d30c42d9d8e20893384250407 0 (by decide +kernel) 119
private theorem h386 : ¬Fits 119 0x79fffffffffffffffffffffffffb80 0xc60000000000000000000000000000 0xb42d0000000000000000000000005a 0x8a2000000000000000000000000022 := by
  exact walk_sound 110 _ _ _ _ 0xd17192a3db1f249c80c6c68a1b64589203c50f362a3040e6c8c9211ea0c11208529040e8b084cd898e181d399306ce9022d4e1740757911a2c3ba3c410a0163123b2234420308493a6a9489e3c3c697689ca3938445a04a886233e8068720d11114c9468b4ce5d121e20709 0 (by decide +kernel) 119
private theorem h387 : ¬Fits 119 0x79fffffffffffffffffffffffffb80 0xc60000000000000000000000000000 0xb4000000000000000000000000005a 0x8a2288000000000000000000000022 := by
  exact walk_sound 110 _ _ _ _ 0x6ce8e983e7cd1c4249aa33c3089940984a4425c58f6c651903c94c1f724c48f1ad8f93408c4925e84a9d40309087478aa1464842424a4c110e74f1242d888746d49881235b21288110c20e12153ad89111664e0b2a9061e4a34db924203a3462c6b9243c48e 0 (by decide +kernel) 119
private theorem h388 : ¬Fits 119 0x79ffffffffffffffffffffffffff80 0xc60000000000000000000000000000 0xb4000000000000000000000000005a 0x8a2000000000000000000000000022 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h385
  · intro e0 bit; exact h386
  · intro e0 e1 bit; exact h387
private theorem h389 : ¬Fits 119 0x79ffffffffffffffffffffffffff90 0xc60000000000000000000000000000 0xb4000000000000000000000000005a 0x820000000000000000000000000020 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h384
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h388
private theorem h390 : ¬Fits 119 0x7bffffffffffffffffffffffffff90 0xc60000000000000000000000000000 0xb40000000000000000000000000000 0x820000000000000000000000000020 := by
  apply split (p:=113) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h389
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h391 : ¬Fits 119 0x7bffffffffffffffffffffffffffd0 0xc60000000000000000000000000000 0xb40000000000000000000000000000 0x800000000000000000000000000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h369
  · intro e0 bit; exact h377
  · intro e0 e1 bit; exact h390
private theorem h392 : ¬Fits 119 0x7fffffffffffffffffffffffffffd0 0xc60000000000000000000000000000 0xb40000000000000000000000000000 0x800000000000000000000000000000 := by
  apply split (p:=114) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h391
private theorem h393 : ¬Fits 119 0x7e7ffffffffffffffffffffffffc50 0xc1e1e0c00000000000000000000000 0xb5a000000000000000000000000000 0x800000000000000000000000000180 := by
  exact walk_sound 110 _ _ _ _ 0x2a44651222648cb336799921e45a142c7861b5e606a46869c0e1e911145264daa6c51523666488a 0 (by decide +kernel) 119
private theorem h394 : ¬Fits 119 0x7e7ffffffffffffffffffffffffc50 0xc1c180000000000000000000000000 0xb5fad0000000000000000000000000 0x800000000000000000000000000180 := by
  exact walk_sound 110 _ _ _ _ 0x81d0a722c91f38287a060957396e80c0f5454e1a685498c3e84d193c746a85868c2e2630890 0 (by decide +kernel) 119
private theorem h395 : ¬Fits 119 0x7e7ffffffffffffffffffffffffc50 0xc1c180000000000000000000000000 0xb5a000000000000000000000000000 0x804000000000000000000000000180 := by
  exact walk_sound 110 _ _ _ _ 0x1b3534545b3286521118d5012367c70b4e55a9624306bb4245b192e8520b1835a1b309520d42d8a1d665c60b1c1199d2e7900e184d31b685460b387881b66585996651a8f18345372884939325ceb528385a12ab4b124ed8a0b18cc89b2c8862274547a43eccb0e38759a41634536385903b2c4529c1c91c12282cfa62a719931c8d10c347480d527d9a32c28206 0 (by decide +kernel) 119
private theorem h396 : ¬Fits 119 0x7e7ffffffffffffffffffffffffe50 0xc1c180000000000000000000000000 0xb5a000000000000000000000000000 0x800000000000000000000000000180 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h393
  · intro e0 bit; exact h394
  · intro e0 e1 bit; exact h395
private theorem h397 : ¬Fits 119 0x7e7ffffffffffffffffffffffffe50 0xc18000000000000000000000000000 0xb5b5a0000000000000000000000000 0x800000000000000000000000000180 := by
  exact walk_sound 111 _ _ _ _ 0xd10912e8890e6094a9d403c9046a98a233e5078b5454e9e2a2ca1d7434f37262c90c466cd26463109d6e688134099bb7346ceb7346502718393a84234e36261879112bcd1938907a6327c98b4ad8c9f5e4c68c2e54b960ce97253cd1815369191538519ba22cdd11328078e4870e9c7274a8b489569d34ec22548e5b35262c90a 0 (by decide +kernel) 119
private theorem h398 : ¬Fits 119 0x7e7fffffffffffffffffffffffff50 0xc18000000000000000000000000000 0xb5a000000000000000000000000000 0x800000000000000000000000000180 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h396
  · intro e0 bit; exact h397
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h399 : ¬Fits 119 0x7f7fffffffffffffffffffffffff50 0xc18000000000000000000000000000 0xb5a000000000000000000000000000 0x800000000000000000000000000100 := by
  apply split (p:=112) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h398
private theorem h400 : ¬Fits 119 0x7fffffffffffffffffffffffffff50 0xc18000000000000000000000000000 0xb5a000000000000000000000000000 0x800000000000000000000000000000 := by
  apply split (p:=111) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h399
private theorem h401 : ¬Fits 119 0x7fffffffffffffffffffffffffbf50 0xc00300000000000000000000000000 0xb5eb40000000000000000000000000 0x800000000000000000000000000000 := by
  exact walk_sound 113 _ _ _ _ 0x11202e8058a44cc89048dc9142a7cda366ed0101421aaa2a8508a103179b2c9860b0c850934210a965a5c5276e2832f709d39a32616b52e9cc2b4c60ca33c505096ad488a0c104a534c84af706dd9e5a74c203e85134248998676e58ba704480f 0 (by decide +kernel) 119
private theorem h402 : ¬Fits 119 0x7fffffffffffffffffffffffffbf50 0xc00000000000000000000000000000 0xb5ebd7ad0000000000000000000000 0x800000000000000000000000000000 := by
  exact walk_sound 113 _ _ _ _ 0x5a94e6532e2495b06344cc9a3ee90aa2a650ba3e78d942ac57a52460b9644a539e3a407ad3c58cb840b0fbb2ca0c1b4078e9c 0 (by decide +kernel) 119
private theorem h403 : ¬Fits 119 0x7fffffffffffffffffffffffffbf50 0xc00000000000000000000000000000 0xb5eb40000000000000000000000000 0x800200000000000000000000000000 := by
  exact walk_sound 113 _ _ _ _ 0x42ed7992c257242e28f8474e13993698c0b686d4a7329dd1b341062d3c74f2d3a3cf1f56cc936424d01d7058f2f2681a99343d30c12899a2288448a084480d 0 (by decide +kernel) 119
private theorem h404 : ¬Fits 119 0x7fffffffffffffffffffffffffff50 0xc00000000000000000000000000000 0xb5eb40000000000000000000000000 0x800000000000000000000000000000 := by
  apply split (p:=14) (by decide)
  · intro bit; exact h401
  · intro e0 bit; exact h402
  · intro e0 e1 bit; exact h403
private theorem h405 : ¬Fits 119 0x7efffffffffffffffffffffffffd10 0xc060000000000000000000000000c0 0xb7f680000000000000000000000000 0x810000000000000000000000000000 := by
  exact walk_sound 111 _ _ _ _ 0x199e2c99226482068f387c8a24234584388482572404206a5058c3e68cba3e7cb1c4c7cc1838488294651130262c88e729ca19343d01d1c406362c40e361e45120685070d4830c272094a282e3c8a54a40b2e3030fb028d9d0b1c3420a 0 (by decide +kernel) 119
private theorem h406 : ¬Fits 119 0x7efffffffffffffffffffffffffd10 0xc000000000000000000000000000c0 0xb7fffb400000000000000000000000 0x810000000000000000000000000000 := by
  exact walk_sound 111 _ _ _ _ 0x2746594a32e4179e48d4c114c91a9e28d4c384064fb63e786933c6cbba46411221a2020b407ce973e68cb82634612 0 (by decide +kernel) 119
private theorem h407 : ¬Fits 119 0x7efffffffffffffffffffffffffd10 0xc000000000000000000000000000c0 0xb7f680000000000000000000000000 0x814080000000000000000000000000 := by
  exact walk_sound 111 _ _ _ _ 0x48ed59f2a7c68c3c74a906060da51a94dba2e387956690ba42c94f151c74f9632b8d2468e5c305e4c88c1640788 0 (by decide +kernel) 119
private theorem h408 : ¬Fits 119 0x7effffffffffffffffffffffffff10 0xc000000000000000000000000000c0 0xb7f680000000000000000000000000 0x810000000000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h405
  · intro e0 bit; exact h406
  · intro e0 e1 bit; exact h407
private theorem h409 : ¬Fits 119 0x7efffffffffffffffffffffffffb10 0xc030000000000000000000000000c0 0xb5a000000000000000000000000000 0x830400000000000000000000000000 := by
  exact walk_sound 111 _ _ _ _ 0x3b4660e1e1c558972220e1b2265a11208cdb130444093e789207244426724849f629918d18e5d0f289483538413251e71a171a210a53ad87371a2048c16cd21e1eccc14463c6b73844db32c547362c5cd1d26354a334d08901281322128999026305b4642da0e6a7488f665ca2320cca9c30ccb8e18a4999463cfb42a3849b4248e3624391996660809489199d1a2c404 0 (by decide +kernel) 119
private theorem h410 : ¬Fits 119 0x7efffffffffffffffffffffffffb10 0xc000000000000000000000000000c0 0xb5ad68000000000000000000000000 0x830400000000000000000000000000 := by
  exact walk_sound 111 _ _ _ _ 0x7db1c1a754962084f1046c8c0b22753173cb0c924edc9aa52547285268815427d924442468c 0 (by decide +kernel) 119
private theorem h411 : ¬Fits 119 0x7efffffffffffffffffffffffffb10 0xc000000000000000000000000000c0 0xb5a000000000000000000000000000 0x8324c1000000000000000000000000 := by
  exact walk_sound 111 _ _ _ _ 0x4ee0e1930cd19542887173cd8e933e7cc0e6ecca9a1ce101720d10913e80892103cf363a44d1b28410262a8ccb62c40789 0 (by decide +kernel) 119
private theorem h412 : ¬Fits 119 0x7effffffffffffffffffffffffff10 0xc000000000000000000000000000c0 0xb5a000000000000000000000000000 0x830400000000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h409
  · intro e0 bit; exact h410
  · intro e0 e1 bit; exact h411
private theorem h413 : ¬Fits 119 0x7effffffffffffffffffffffffff50 0xc000000000000000000000000000c0 0xb5a000000000000000000000000000 0x810000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h408
  · intro e0 e1 bit; exact h412
private theorem h414 : ¬Fits 119 0x7fffffffffffffffffffffffffff50 0xc00000000000000000000000000000 0xb5a000000000000000000000000000 0x810000000000000000000000000000 := by
  apply split (p:=112) (by decide)
  · intro bit; exact h413
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h415 : ¬Fits 119 0x7fffffffffffffffffffffffffffd0 0xc00000000000000000000000000000 0xb5a000000000000000000000000000 0x800000000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h400
  · intro e0 bit; exact h404
  · intro e0 e1 bit; exact h414
private theorem h416 : ¬Fits 119 0x78fffffffffffffffffffffffffd00 0xc3e7c3000000000000000000000030 0xbf4000000000000000000000000000 0x8400000000000000000000000000c6 := by
  exact walk_sound 108 _ _ _ _ 0xd92934e88d381c405a126d0b1142e488b18d4b143a8470b4661a161c3111a6e4c71a6861b8b1e3442a365cca52848e1d3089b9610312221e88d98366c938744c40b3e8c79f38445a03c31c101cecf9446bcd8c488063b2620dbb28d9aa16a6868a 0 (by decide +kernel) 119
private theorem h417 : ¬Fits 119 0x78fffffffffffffffffffffffffd00 0xc38600000000000000000000000030 0xbf5fa0000000000000000000000000 0x8400000000000000000000000000c6 := by
  exact walk_sound 108 _ _ _ _ 0x4ea4f23566cb274a4069b3c452a416413a5309cb9314395a02c7910c22d909634b0c9116d4e93428068b28c0ab62048508 0 (by decide +kernel) 119
private theorem h418 : ¬Fits 119 0x78fffffffffffffffffffffffffd00 0xc38600000000000000000000000030 0xbf4000000000000000000000000000 0x8442000000000000000000000000c6 := by
  exact walk_sound 108 _ _ _ _ 0xd121c2c2db252031ba2229520c2035a122e8c8213e4851f4030f342c4c58e 0 (by decide +kernel) 119
private theorem h419 : ¬Fits 119 0x78ffffffffffffffffffffffffff00 0xc38600000000000000000000000030 0xbf4000000000000000000000000000 0x8400000000000000000000000000c6 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h416
  · intro e0 bit; exact h417
  · intro e0 e1 bit; exact h418
private theorem h420 : ¬Fits 119 0x78ffffffffffffffffffffffffff00 0xc30000000000000000000000000030 0xbf7e80000000000000000000000000 0x8400000000000000000000000000c6 := by
  exact walk_sound 109 _ _ _ _ 0x4ad5a993640c232660f13142dc1c288d308148518838e0a8f1630d252a512956a5058c469459b705478a3e8c59a6a546216a9118e1035ca7228c9202230f201099c121899a931c34d3838e9c193479d2722e0e11406470c14d8c12309862246e088d163d9ae345450a3ea488f427d1924ae1d11184131b2c98927208cd121a45395566068f4c69d0d2030589 0 (by decide +kernel) 119
private theorem h421 : ¬Fits 119 0x78ffffffffffffffffffffffffff80 0xc30000000000000000000000000030 0xbf4000000000000000000000000000 0x8400000000000000000000000000c6 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h419
  · intro e0 bit; exact h420
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h422 : ¬Fits 119 0x7affffffffffffffffffffffffff80 0xc30000000000000000000000000030 0xbf4000000000000000000000000000 0x840000000000000000000000000084 := by
  apply split (p:=113) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h421
private theorem h423 : ¬Fits 119 0x7bffffffffffffffffffffffffff80 0xc30000000000000000000000000030 0xbf4000000000000000000000000000 0x840000000000000000000000000000 := by
  apply split (p:=112) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h422
private theorem h424 : ¬Fits 119 0x7bfffffffffffffffffffffffffb80 0xc03000000000000000000000000030 0xbffd00000000000000000000000000 0x840000000000000000000000000000 := by
  exact walk_sound 111 _ _ _ _ 0x376c88ba224c4c1112cce904a390ae72446073898822703c724441dc111820c1f3ce8f9b2c699212690f8e24813913abcc101035b2020890a144348aa2a5c7a41c8ca25323c68742988a43e40424228ce0f0e8d4b7247d693363dc87103460b 0 (by decide +kernel) 119
private theorem h425 : ¬Fits 119 0x7bfffffffffffffffffffffffffb80 0xc00000000000000000000000000030 0xbfffff400000000000000000000000 0x840000000000000000000000000000 := by
  exact walk_sound 111 _ _ _ _ 0xcb94c4979c36dcc134aa52076ee8e9c40cd2153e9058f42952272c54814 0 (by decide +kernel) 119
private theorem h426 : ¬Fits 119 0x7bfffffffffffffffffffffffffb80 0xc00000000000000000000000000030 0xbffd00000000000000000000000000 0x842100000000000000000000000000 := by
  exact walk_sound 111 _ _ _ _ 0xfba422ce0f5e90e0e38d8e1a3870a1860548071879d9e286901518650113ebcb921a2149b309089c489959724350a128609ab5e552325889dba0e3c709 0 (by decide +kernel) 119
private theorem h427 : ¬Fits 119 0x7bffffffffffffffffffffffffff80 0xc00000000000000000000000000030 0xbffd00000000000000000000000000 0x840000000000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h424
  · intro e0 bit; exact h425
  · intro e0 e1 bit; exact h426
private theorem h428 : ¬Fits 119 0x79bffffffffffffffffffffffffd00 0xc1e0c0000000000000000000000070 0xbf4000000000000000000000000000 0x861000000000000000000000000218 := by
  exact walk_sound 108 _ _ _ _ 0x1a363248735285ce201e305251e60f9248614971e286ae2045a903290622404472328e4a8a3ed08111a2db1d34348b32a5d11c24386343458fa31c28f221e6d00f1430f21248db921e3599e2878d931a8118e28d8b0d188d18d4235c8c1c90a372a38e3130289a13c78735323c588 0 (by decide +kernel) 119
private theorem h429 : ¬Fits 119 0x79bffffffffffffffffffffffffd00 0xc06000000000000000000000000070 0xbf7e80000000000000000000000000 0x861000000000000000000000000218 := by
  exact walk_sound 108 _ _ _ _ 0x1b22326cf0e4c906883e58aab645468f48847a240306a34695138364501a2030b0b 0 (by decide +kernel) 119
private theorem h430 : ¬Fits 119 0x79bffffffffffffffffffffffffd00 0xc06000000000000000000000000070 0xbf4000000000000000000000000000 0x871c2000000000000000000000021c := by
  exact walk_sound 108 _ _ _ _ 0x1a284881917308c62340585344248f1e1c308323850c35364db222c91d102229aa224851121a74d1242e8b911c2d9223088a272c407a2443923224446343a34f221e493102e887a730d4a8f1c31b201e986a520e898e4661d91187d9101e28588 0 (by decide +kernel) 119
private theorem h431 : ¬Fits 119 0x79bffffffffffffffffffffffffd80 0xc06000000000000000000000000070 0xbf4000000000000000000000000000 0x861000000000000000000000000218 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h428
  · intro e0 bit; exact h429
  · intro e0 e1 bit; exact h430
private theorem h432 : ¬Fits 119 0x79fffffffffffffffffffffffffd80 0xc06000000000000000000000000070 0xbf4000000000000000000000000000 0x861000000000000000000000000000 := by
  apply split (p:=110) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h431
private theorem h433 : ¬Fits 119 0x79fffffffffffffffffffffffffd80 0xc00000000000000000000000000070 0xbf5fa0000000000000000000000000 0x861000000000000000000000000000 := by
  exact walk_sound 110 _ _ _ _ 0x24ed0a1184591c2475b122035024207d8952839921249cf931c908392a3d2b6408063624e929d307058a 0 (by decide +kernel) 119
private theorem h434 : ¬Fits 119 0x79fffffffffffffffffffffffffd80 0xc00000000000000000000000000070 0xbf4000000000000000000000000000 0x865308000000000000000000000000 := by
  exact walk_sound 110 _ _ _ _ 0x8519b34890394069b9c1c8508e244551a2a78b182074e1340c8a9018c5a1e2a29ca4262db20268d09d242c7353a491a21c410241451598203c38d5c7889f44288241671091428488a18d90913664b924e716132828688 0 (by decide +kernel) 119
private theorem h435 : ¬Fits 119 0x79ffffffffffffffffffffffffff80 0xc00000000000000000000000000070 0xbf4000000000000000000000000000 0x861000000000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h432
  · intro e0 bit; exact h433
  · intro e0 e1 bit; exact h434
private theorem h436 : ¬Fits 119 0x7bffffffffffffffffffffffffff80 0xc00000000000000000000000000030 0xbf4000000000000000000000000000 0x861000000000000000000000000000 := by
  apply split (p:=113) (by decide)
  · intro bit; exact h435
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h437 : ¬Fits 119 0x7bffffffffffffffffffffffffffc0 0xc00000000000000000000000000030 0xbf4000000000000000000000000000 0x840000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h423
  · intro e0 bit; exact h427
  · intro e0 e1 bit; exact h436
private theorem h438 : ¬Fits 119 0x7bbffffffffffffffffffffffffd80 0xc36180000000000000000000000030 0xb400000000000000000000000002d0 0x8c4000000000000000000000000000 := by
  exact walk_sound 110 _ _ _ _ 0x76ecd12208c79b4a4872c2c6121b303932536b0a91143181a307910e188cca62e4869e4a30d322834c3826d480e142c7384251b9b285d815202dd212a84e8c108da141e29c222664d984c9450c44849a1704460b442cd20268dd931488e1668e890c108d28b46e498e364cc1c74545a16e489a92ad840b14953b84444687 0 (by decide +kernel) 119
private theorem h439 : ¬Fits 119 0x7bbffffffffffffffffffffffffd80 0xc06000000000000000000000000030 0xb400000000000000000000000002d0 0x8e7100000000000000000000000000 := by
  exact walk_sound 110 _ _ _ _ 0x72e0d9e3e7ca9a707868c3a9458e3e8c6a13c3458f10e0c1d1a45718248498e4640c241c5da1a1a8530c407da911a205877090a2040348964844f21181d0392a40725728062646406a53a30cb8283479e4a391b8203109724e9c0f1a1c40a 0 (by decide +kernel) 119
private theorem h440 : ¬Fits 119 0x7bbffffffffffffffffffffffffdc0 0xc06000000000000000000000000030 0xb400000000000000000000000002d0 0x8c4000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h438
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h439
private theorem h441 : ¬Fits 119 0x7bfffffffffffffffffffffffffdc0 0xc06000000000000000000000000030 0xb40000000000000000000000000000 0x8c4000000000000000000000000000 := by
  apply split (p:=110) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h440
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h442 : ¬Fits 119 0x7bfffffffffffffffffffffffffdc0 0xc00000000000000000000000000030 0xb45a00000000000000000000000000 0x8c4000000000000000000000000000 := by
  exact walk_sound 112 _ _ _ _ 0x108c6cc8f121ca891a426ca911aa0d97484919b525890e145cc384e4d1184a5c98f42848a04485d1120305ad4c55021184d0a0443d11b70546103c6911d308d89b5e5d012748511038748a2424861540845b94098c37405cea13c2c90e6e78a21363c9ba4655298525c70b0cdcd1944e090f48e0b0b0e28688 0 (by decide +kernel) 119
private theorem h443 : ¬Fits 119 0x7bfffffffffffffffffffffffffdc0 0xc00000000000000000000000000030 0xb40000000000000000000000000000 0x8c4620000000000000000000000000 := by
  exact walk_sound 112 _ _ _ _ 0xb833676e8ea33e6cf1f3a71c1f3c64cad2c5d4bb1844a9a5c80939266871d484ce3528407b2404169f1c48fa32a8150e244462662e1aa12c390b6405191a209910f0e2db992c75db72254639485071d4841122181851f3c4101e6a4c78b5a689153e4851e32548a622b0b8c3cdc80f161c40d 0 (by decide +kernel) 119
private theorem h444 : ¬Fits 119 0x7bffffffffffffffffffffffffffc0 0xc00000000000000000000000000030 0xb40000000000000000000000000000 0x8c4000000000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h441
  · intro e0 bit; exact h442
  · intro e0 e1 bit; exact h443
private theorem h445 : ¬Fits 119 0x7bffffffffffffffffffffffffffd0 0xc00000000000000000000000000030 0xb40000000000000000000000000000 0x840000000000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h437
  · intro e0 e1 bit; exact h444
private theorem h446 : ¬Fits 119 0x7fffffffffffffffffffffffffffd0 0xc00000000000000000000000000000 0xb40000000000000000000000000000 0x840000000000000000000000000000 := by
  apply split (p:=114) (by decide)
  · intro bit; exact h445
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h447 : ¬Fits 119 0x7ffffffffffffffffffffffffffff0 0xc00000000000000000000000000000 0xb40000000000000000000000000000 0x800000000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h392
  · intro e0 bit; exact h415
  · intro e0 e1 bit; exact h446
private theorem h448 : ¬Fits 119 0x7ffffffffffffffffffffffffffd80 0xcf7fbcc00000000000000000000000 0xa00000000000000000000000000000 0x900000000000000000000000000000 := by
  exact walk_sound 112 _ _ _ _ 0x4cb1f2a9110e24e509c423c623764c71140e1091409cb074098b1e767060a327c59e5a70621764878d64c48a27684e3b3aed010 0 (by decide +kernel) 119
private theorem h449 : ¬Fits 119 0x7ffffffffffffffffffffffffffd80 0xcf7980000000000000000000000000 0xa05000000000000000000000000000 0x900000000000000000000000000000 := by
  exact walk_sound 112 _ _ _ _ 0x3b64609104e4cd2420351923290a204ce4a8d18ed314388c69d684c510446db151a91c1320383ae3c550a7183cfa21e81011201d1a148393bb264453a4670b8d1c9dd921874e1032ec8932e891ae4250588 0 (by decide +kernel) 119
private theorem h450 : ¬Fits 119 0x7ffffffffffffffffffffffffffd80 0xcf7980000000000000000000000000 0xa00000000000000000000000000000 0x904800000000000000000000000000 := by
  exact walk_sound 112 _ _ _ _ 0xed20a3638fa6244051d4c551b62c386b94254dba2c3cda42491713223841f6c88a232294e101e5d10f3a849115aa9d2d22505884068820303859d76586a130b0fab4030507 0 (by decide +kernel) 119
private theorem h451 : ¬Fits 119 0x7fffffffffffffffffffffffffff80 0xcf7980000000000000000000000000 0xa00000000000000000000000000000 0x900000000000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h448
  · intro e0 bit; exact h449
  · intro e0 e1 bit; exact h450
private theorem h452 : ¬Fits 119 0x7dffffffffffffffffffffffffff00 0xcffcc0000000000000000000000000 0xa28000000000000000000000000000 0x900000000000000000000000000048 := by
  exact walk_sound 111 _ _ _ _ 0x143922acc9c1ca4d964a444a16c90c271e9cc1218294933664d941c9c9a530485262cb498f26a4ab81c4058d7078b1f443c91c4e49038243049d4a3ceae763c49a7245b101c2cfb74a58fa61685d9014250281c81d94129dd921430f3b366dc997068688 0 (by decide +kernel) 119
private theorem h453 : ¬Fits 119 0x7dffffffffffffffffffffffffff00 0xce6000000000000000000000000000 0xa3c500000000000000000000000000 0x900000000000000000000000000048 := by
  exact walk_sound 111 _ _ _ _ 0x3546311a3204d02016819142238da61c8500e1078d885ce069034855a43ed910f40c4d902460a3a2e84c115644c10506ca0c4c48ca34850d231c7d395263040a767c9993a5d32414415142c8892526a0c0f142cfa42e8cbbb283928e46649144c65c0d1e28609 0 (by decide +kernel) 119
private theorem h454 : ¬Fits 119 0x7dffffffffffffffffffffffffff00 0xce6000000000000000000000000000 0xa28000000000000000000000000000 0x912000000000000000000000000048 := by
  exact walk_sound 111 _ _ _ _ 0x354891033424d29e1235ba0182538d28ccf903e7c7126680aa418e081312ecf124a8918e1ad4f1646ec990122daa0288928e22790153ee0b0e1a9cb95424529f262d31d1c85b12203448a22e4f1e183cf1e1e84b2d2630490443cd1f247c7282e484a530e07094cd890f182da252a9500e1694f8b46d8a0e1a2dca528847a6304069f4240eb62c2d035223449d40410996c4c7383030508 0 (by decide +kernel) 119
private theorem h455 : ¬Fits 119 0x7dffffffffffffffffffffffffff80 0xce6000000000000000000000000000 0xa28000000000000000000000000000 0x900000000000000000000000000048 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h452
  · intro e0 bit; exact h453
  · intro e0 e1 bit; exact h454
private theorem h456 : ¬Fits 119 0x7fffffffffffffffffffffffffff80 0xce6000000000000000000000000000 0xa28000000000000000000000000000 0x900000000000000000000000000000 := by
  apply split (p:=113) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h455
private theorem h457 : ¬Fits 119 0x7dbfffffffffffffffffffffffff00 0xcffcc0000000000000000000000000 0xa000000000000000000000000002d0 0x924000000000000000000000000000 := by
  exact walk_sound 110 _ _ _ _ 0x3b4045a1b383961b3260c971c7d01540d088e102cd253070e952cc0a0e169510e3eb89101a2921f2e88925349cb8e22d91964c71a141a3d2a34c2d4134a607884244d8b703c60a486ce1f7480809 0 (by decide +kernel) 119
private theorem h458 : ¬Fits 119 0x7dbfffffffffffffffffffffffff00 0xce6000000000000000000000000000 0xa000000000000000000000000002d0 0x936480000000000000000000000000 := by
  exact walk_sound 110 _ _ _ _ 0xed99e38ecc1936ace142e58c11544cc105464a0c14ed2133280b9e365c5104434d9f2c88aa52c4c60b12b90923c8c7103a6cb23764c60f3488b222aec98c5680a924a61c8d2038588 0 (by decide +kernel) 119
private theorem h459 : ¬Fits 119 0x7dbfffffffffffffffffffffffff80 0xce6000000000000000000000000000 0xa000000000000000000000000002d0 0x924000000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h457
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h458
private theorem h460 : ¬Fits 119 0x7fbfffffffffffffffffffffffff80 0xce6000000000000000000000000000 0xa00000000000000000000000000280 0x924000000000000000000000000000 := by
  apply split (p:=113) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h459
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h461 : ¬Fits 119 0x7fffffffffffffffffffffffffff80 0xce6000000000000000000000000000 0xa00000000000000000000000000000 0x924000000000000000000000000000 := by
  apply split (p:=110) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h460
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h462 : ¬Fits 119 0x7fffffffffffffffffffffffffffc0 0xce6000000000000000000000000000 0xa00000000000000000000000000000 0x900000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h451
  · intro e0 bit; exact h456
  · intro e0 e1 bit; exact h461
private theorem h463 : ¬Fits 119 0x7afffffffffffffffffffffffffe40 0xcddd98000000000000000000000000 0xa50000000000000000000000000000 0x9000000000000000000000000000b4 := by
  exact walk_sound 110 _ _ _ _ 0x6e80a234a288b3405d29f1e304af38610a4182503b28445ba7094a954e694171c45d1e2681a141889d916aec58e1218d2e46512251c40d1f2c88b131284f33283089b3e254a1183d2bb2838f241ea96972460fa8708498d 0 (by decide +kernel) 119
private theorem h464 : ¬Fits 119 0x7afffffffffffffffffffffffffe40 0xcd9800000000000000000000000000 0xa5a500000000000000000000000000 0x9000000000000000000000000000b4 := by
  exact walk_sound 110 _ _ _ _ 0x1b323c48735423d1b82250f26249dc921c1859a3c4dca738ed2143040d1c364850d16d90123684c0e6660c9f5e6080b12e52955654d241624f202a79d961239ca12471a131c95a915219bb91a3c50c 0 (by decide +kernel) 119
private theorem h465 : ¬Fits 119 0x7afffffffffffffffffffffffffe40 0xcd9800000000000000000000000000 0xa50000000000000000000000000000 0x9090000000000000000000000000b4 := by
  exact walk_sound 110 _ _ _ _ 0x12a63a91c1e2419b1b2895006202dba42c98d38202c98a70909993c5d19c1e187224240f381e4868c6e60aa2463091b3a64eb72c307353a611bb20351a34034db7223c60a2a70c2434e090a1a7cf8d3edc8941879296387ccbb342c309 0 (by decide +kernel) 119
private theorem h466 : ¬Fits 119 0x7affffffffffffffffffffffffff40 0xcd9800000000000000000000000000 0xa50000000000000000000000000000 0x9000000000000000000000000000b4 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h463
  · intro e0 bit; exact h464
  · intro e0 e1 bit; exact h465
private theorem h467 : ¬Fits 119 0x7bffffffffffffffffffffffffff40 0xcd9800000000000000000000000000 0xa50000000000000000000000000000 0x900000000000000000000000000024 := by
  apply split (p:=112) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h466
private theorem h468 : ¬Fits 119 0x7bfffffffffffffffffffffffffd40 0xcc6600000000000000000000000000 0xa54a00000000000000000000000000 0x900000000000000000000000000024 := by
  exact walk_sound 111 _ _ _ _ 0x38506488642dd38f1ae11904e60a1c365830c1ca4b154445220424862f3664e332a40f1c206d596221840a5668b2a4c49497343529b2c20da41a8910e1085d942228fa42c69797244d2205650690327d8a21c3030b 0 (by decide +kernel) 119
private theorem h469 : ¬Fits 119 0x7bfffffffffffffffffffffffffd40 0xcc0000000000000000000000000000 0xa55aa5000000000000000000000000 0x900000000000000000000000000024 := by
  exact walk_sound 111 _ _ _ _ 0xe519442806223c3030f44904253240325745060d407ca29383c6134c71b961e1948c466c81f6e4db861c3452d3494c263048a1a42953213eb971432c89982ce4f8f769c9104c54b22248882a2e3c50d5278aa52288825344c6a8226d2a61c91d941e1840b 0 (by decide +kernel) 119
private theorem h470 : ¬Fits 119 0x7bfffffffffffffffffffffffffd40 0xcc0000000000000000000000000000 0xa54a00000000000000000000000000 0x904800000000000000000000000024 := by
  exact walk_sound 111 _ _ _ _ 0x344c60b8c4c54b291e39ca52678f8f2021c222688f921c954ba24406b73658f19204509b2c91b901a2991e2a8510a1a81d9344e498d1e1999a2894f111c94e2b2e4452172cca213e3040b 0 (by decide +kernel) 119
private theorem h471 : ¬Fits 119 0x7bffffffffffffffffffffffffff40 0xcc0000000000000000000000000000 0xa54a00000000000000000000000000 0x900000000000000000000000000024 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h468
  · intro e0 bit; exact h469
  · intro e0 e1 bit; exact h470
private theorem h472 : ¬Fits 119 0x7affffffffffffffffffffffffff00 0xcc00000000000000000000000000cc 0xa79400000000000000000000000000 0x912000000000000000000000000024 := by
  exact walk_sound 110 _ _ _ _ 0xedbb93e545ad345d38e1ae0e18488868e5e48e22724098918a8f9440806913a98920685470b6470b253e3c5a0664c80c10e92143e8c59a5c5c68e6268b2072587a43835c121c20ea51c89d921ea5ba644bcd1650986a41898d9216504b3385112112411a02494d272e3848c4880625665479f74391b3322c68a 0 (by decide +kernel) 119
private theorem h473 : ¬Fits 119 0x7afffffffffffffffffffffffffd00 0xcc66000000000000000000000000cc 0xa50000000000000000000000000000 0x936480000000000000000000000024 := by
  exact walk_sound 109 _ _ _ _ 0xd5d1a2835c162a9480e748c9a1764c78c4650ca42491b96227501234cca8e42ec6381c4040b 0 (by decide +kernel) 119
private theorem h474 : ¬Fits 119 0x7afffffffffffffffffffffffffd00 0xcc00000000000000000000000000cc 0xa55280000000000000000000000000 0x936480000000000000000000000024 := by
  exact walk_sound 109 _ _ _ _ 0x74e5d1c2635c222e9508d183d4982e68d962460c1438a0b931a2939b2e8500a2478e922cb8b9018c0d1734bca1142dc737203c588 0 (by decide +kernel) 119
private theorem h475 : ¬Fits 119 0x7afffffffffffffffffffffffffd00 0xcc00000000000000000000000000cc 0xa50000000000000000000000000000 0x936db2400000000000000000000024 := by
  exact walk_sound 109 _ _ _ _ 0x374c990b754553ba1c49ba41e91d8d2859d393e845114e44b221e90e141431ca02870d161888caa30507086c7083842586b94450e212a307373860e1d24351221459b991c4440b 0 (by decide +kernel) 119
private theorem h476 : ¬Fits 119 0x7affffffffffffffffffffffffff00 0xcc00000000000000000000000000cc 0xa50000000000000000000000000000 0x936480000000000000000000000024 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h473
  · intro e0 bit; exact h474
  · intro e0 e1 bit; exact h475
private theorem h477 : ¬Fits 119 0x7affffffffffffffffffffffffff40 0xcc00000000000000000000000000cc 0xa50000000000000000000000000000 0x912000000000000000000000000024 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h472
  · intro e0 e1 bit; exact h476
private theorem h478 : ¬Fits 119 0x7bffffffffffffffffffffffffff40 0xcc0000000000000000000000000000 0xa50000000000000000000000000000 0x912000000000000000000000000024 := by
  apply split (p:=112) (by decide)
  · intro bit; exact h477
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h479 : ¬Fits 119 0x7bffffffffffffffffffffffffffc0 0xcc0000000000000000000000000000 0xa50000000000000000000000000000 0x900000000000000000000000000024 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h467
  · intro e0 bit; exact h471
  · intro e0 e1 bit; exact h478
private theorem h480 : ¬Fits 119 0x7fffffffffffffffffffffffffffc0 0xcc0000000000000000000000000000 0xa50000000000000000000000000000 0x900000000000000000000000000000 := by
  apply split (p:=114) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h479
private theorem h481 : ¬Fits 119 0x7b7ffffffffffffffffffffffffe80 0xcfff30000000000000000000000000 0xa00000000000000000000000000168 0x948000000000000000000000000000 := by
  exact walk_sound 110 _ _ _ _ 0x2b464cfa41240f1e228d33b22247a9286ce9b2c4501f26ec91016d51133a9c7104840ea11679d141e3541b2c8500d2885d9248d490e201dc2232848a82c387a44234fb61c405a01a808a85ee880b46953363e303895860d2c6648ab340354904ee88934868e207484a0a 0 (by decide +kernel) 119
private theorem h482 : ¬Fits 119 0x7b7ffffffffffffffffffffffffe80 0xcccc00000000000000000000000000 0xa00000000000000000000000000168 0x96d200000000000000000000000000 := by
  exact walk_sound 110 _ _ _ _ 0x395468b0c4ee921116a8b1726907a43e6858d7688a2240507983671139263880a767ca2324a8d0e2284f1e2e94b2c2a4068a6c78b2330aca8c1e88b243040d2d2e9dc8b1838487 0 (by decide +kernel) 119
private theorem h483 : ¬Fits 119 0x7b7ffffffffffffffffffffffffec0 0xcccc00000000000000000000000000 0xa00000000000000000000000000168 0x948000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h481
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h482
private theorem h484 : ¬Fits 119 0x7bfffffffffffffffffffffffffec0 0xcccc00000000000000000000000000 0xa00000000000000000000000000028 0x948000000000000000000000000000 := by
  apply split (p:=111) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h483
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h485 : ¬Fits 119 0x7b7ffffffffffffffffffffffffe40 0xcc0000000000000000000000000198 0xa1e140000000000000000000000028 0x948000000000000000000000000000 := by
  exact walk_sound 110 _ _ _ _ 0xdd7152841c1e2494e8d163949730192904871594202c6383c510a31a39c21288dc111c19220188ce900c4d694743888b12c0e96448080c3c808a06e5880e4845c9a24d5d2f4255a9822a048b26d9090248910922e0e163ceca0d4c596181c2460f76dcf101c9c9174e8488f76949a54c619161234fa624847a630404861669da32891114505c90b46e8a9d3e2da91123860a 0 (by decide +kernel) 119
private theorem h486 : ¬Fits 119 0x7b7ffffffffffffffffffffffffe40 0xcc0000000000000000000000000198 0xa0a000000000000000000000000028 0x95a900000000000000000000000000 := by
  exact walk_sound 110 _ _ _ _ 0x72e4f167070e9b74e4da0243db97286d89724343384890692747c91f646060e7490921423461f3648f372a4058612dcf8e46807131e7cf8e46748093254b174c648861ab4d983accb0f3e7c83a72447234440fb92e35218505068c3adc78e121858a 0 (by decide +kernel) 119
private theorem h487 : ¬Fits 119 0x7b7ffffffffffffffffffffffffec0 0xcc0000000000000000000000000198 0xa0a000000000000000000000000028 0x948000000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h485
  · intro e0 e1 bit; exact h486
private theorem h488 : ¬Fits 119 0x7bfffffffffffffffffffffffffec0 0xcc0000000000000000000000000000 0xa0a000000000000000000000000028 0x948000000000000000000000000000 := by
  apply split (p:=111) (by decide)
  · intro bit; exact h487
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h489 : ¬Fits 119 0x7bfffffffffffffffffffffffffec0 0xcc0000000000000000000000000000 0xa00000000000000000000000000028 0x949480000000000000000000000000 := by
  exact walk_sound 112 _ _ _ _ 0x9b834b4c1c5e5cc926e9ca254261b891c44f9b32557193650b356e7cb0a4a4cca71c353193084c8f26d9096406480f0e31c212c7508c2690e990e311ac2c388897485307208500e28acd9322a08984441095704872734acb0e46e47361e2848c0cb0f106074b0d5a64b9c3c4c80e5c7cb9c383c69f4c40f2c2e3c60a50809a5246901234b0b8f1890aa63244c2e2c8dc0d203848b 0 (by decide +kernel) 119
private theorem h490 : ¬Fits 119 0x7bffffffffffffffffffffffffffc0 0xcc0000000000000000000000000000 0xa00000000000000000000000000028 0x948000000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h484
  · intro e0 bit; exact h488
  · intro e0 e1 bit; exact h489
private theorem h491 : ¬Fits 119 0x7fffffffffffffffffffffffffffc0 0xcc0000000000000000000000000000 0xa00000000000000000000000000000 0x948000000000000000000000000000 := by
  apply split (p:=114) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h490
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h492 : ¬Fits 119 0x7fffffffffffffffffffffffffffe0 0xcc0000000000000000000000000000 0xa00000000000000000000000000000 0x900000000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h462
  · intro e0 bit; exact h480
  · intro e0 e1 bit; exact h491
private theorem h493 : ¬Fits 119 0x7dfffffffffffffffffffffffffe20 0xc3c786000000000000000000000000 0xaa0000000000000000000000000000 0x900000000000000000000000000048 := by
  exact walk_sound 111 _ _ _ _ 0x1a20266d1114488885167909030c4a11447079a705c705183cfa224950341e2c51d7048c382ae860b1c255262680e902481010404d396202459c4a5511f242d2b926ec80c148120b467c58544495981e24f983c2dd8f148139240ec791388531f768080d 0 (by decide +kernel) 119
private theorem h494 : ¬Fits 119 0x7dfffffffffffffffffffffffffe20 0xc38600000000000000000000000000 0xaaaa00000000000000000000000000 0x900000000000000000000000000048 := by
  exact walk_sound 111 _ _ _ _ 0x1b2a285c6a422651921ced215406c994546c60e14a0d164c9450e3eeca0f428cb9f764c8091649bae286482d2e6092a34447a21c68f944695c12202911232909a14ce49103054f1d604c69b5a55d8c1c2c485 0 (by decide +kernel) 119
private theorem h495 : ¬Fits 119 0x7dfffffffffffffffffffffffffe20 0xc38600000000000000000000000000 0xaa0000000000000000000000000000 0x909000000000000000000000000048 := by
  exact walk_sound 111 _ _ _ _ 0x1db73c4473a50446ac325928f4c8cbb8284448c6e8caa44834621465503b1e304ae2c68fa1123520e7444785147191948c891830749091ad91123cdc9911c29ca31c74e931e7ce9038908053cdc7921a8508e3e68a8a44787bb1c30eba2c90eb228419392e1448b 0 (by decide +kernel) 119
private theorem h496 : ¬Fits 119 0x7dffffffffffffffffffffffffff20 0xc38600000000000000000000000000 0xaa0000000000000000000000000000 0x900000000000000000000000000048 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h493
  · intro e0 bit; exact h494
  · intro e0 e1 bit; exact h495
private theorem h497 : ¬Fits 119 0x7cfffffffffffffffffffffffffe20 0xc3c300000000000000000000000000 0xab5400000000000000000000000000 0x9000000000000000000000000000d8 := by
  exact walk_sound 110 _ _ _ _ 0x6c888991ce50931ebce17447c68f16c909744e4a103a90729764c88a18c10146898a244a9050d3c789a3765450c7070a9b664c72242591182ee870c4aec90f32815231434589 0 (by decide +kernel) 119
private theorem h498 : ¬Fits 119 0x7cfffffffffffffffffffffffffe20 0xc30000000000000000000000000000 0xabff54000000000000000000000000 0x9000000000000000000000000000d8 := by
  exact walk_sound 110 _ _ _ _ 0x189f246d312209c89c4a2cf1e1e152104a6890918b4b944e3cf1d2851a951e250174030db5224068a58b8d246854c1a46952215aa89995c60a1650809262281296468108d122cf241250a9c1488fb4244060e 0 (by decide +kernel) 119
private theorem h499 : ¬Fits 119 0x7cfffffffffffffffffffffffffe20 0xc30000000000000000000000000000 0xab5400000000000000000000000000 0x9090000000000000000000000000d8 := by
  exact walk_sound 110 _ _ _ _ 0x1cb536442a83654aa31c35d1e268cd102a2d41b2c892184e6da931271a941a3c637728893948490201e304a0404911b22151381e306ab2274c2d2a4d09e1c41d0f1879096766d096341458a 0 (by decide +kernel) 119
private theorem h500 : ¬Fits 119 0x7cffffffffffffffffffffffffff20 0xc30000000000000000000000000000 0xab5400000000000000000000000000 0x9000000000000000000000000000d8 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h497
  · intro e0 bit; exact h498
  · intro e0 e1 bit; exact h499
private theorem h501 : ¬Fits 119 0x7dffffffffffffffffffffffffff20 0xc30000000000000000000000000000 0xab5400000000000000000000000000 0x900000000000000000000000000048 := by
  apply split (p:=112) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h500
private theorem h502 : ¬Fits 119 0x7cffffffffffffffffffffffffff00 0xc71800000000000000000000000000 0xaa00000000000000000000000000aa 0x912000000000000000000000000048 := by
  exact walk_sound 110 _ _ _ _ 0x386aedb21262db98268910d24286b94a510a11a756961c3c63a46905926e74b25704c58c3a9062536385197451b8e20344a6743dc9042ccd2314ccd14407c68e16e510f40810901c31ba1208120f22e921246e090e16cce994c59593203119c208dc121e2c4b33c510a41e4501f246da16284169c349118d128908b349cb8d1cdd0943274a22462c4a5724872528cd0b83c3c508 0 (by decide +kernel) 119
private theorem h503 : ¬Fits 119 0x7cfffffffffffffffffffffffffe00 0xc3c300000000000000000000000000 0xaa00000000000000000000000000aa 0x95a90000000000000000000000004a := by
  exact walk_sound 109 _ _ _ _ 0x6e84f0f708c88d5c68b9b765c80c7280b22448c68c3e748a05258a0b14a0c984080694488c51f585888c3870aa1744c72520707391e34589 0 (by decide +kernel) 119
private theorem h504 : ¬Fits 119 0x7cfffffffffffffffffffffffffe00 0xc30000000000000000000000000000 0xaaaa000000000000000000000000aa 0x95a90000000000000000000000004a := by
  exact walk_sound 109 _ _ _ _ 0x396c8888e6e78a1f3c5890d6a7492244348182478d2b2c447096e80b2436e0a0d2494f8a32e0a893ad4937183c70b 0 (by decide +kernel) 119
private theorem h505 : ¬Fits 119 0x7cfffffffffffffffffffffffffe00 0xc30000000000000000000000000000 0xaa00000000000000000000000000aa 0x95bda900000000000000000000004a := by
  exact walk_sound 109 _ _ _ _ 0xdd32644d4e17468450d747899f725c50b729c821428080e24d561d203dca32429b1d287d0131631b9e308dc912c39b9c20e11111a650133c7088d18dcf163464b8d3a8453b2638589 0 (by decide +kernel) 119
private theorem h506 : ¬Fits 119 0x7cffffffffffffffffffffffffff00 0xc30000000000000000000000000000 0xaa00000000000000000000000000aa 0x95a90000000000000000000000004a := by
  apply split (p:=8) (by decide)
  · intro bit; exact h503
  · intro e0 bit; exact h504
  · intro e0 e1 bit; exact h505
private theorem h507 : ¬Fits 119 0x7cffffffffffffffffffffffffff20 0xc30000000000000000000000000000 0xaa00000000000000000000000000aa 0x912000000000000000000000000048 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h502
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h506
private theorem h508 : ¬Fits 119 0x7dffffffffffffffffffffffffff20 0xc30000000000000000000000000000 0xaa0000000000000000000000000000 0x912000000000000000000000000048 := by
  apply split (p:=112) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h507
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h509 : ¬Fits 119 0x7dffffffffffffffffffffffffffa0 0xc30000000000000000000000000000 0xaa0000000000000000000000000000 0x900000000000000000000000000048 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h496
  · intro e0 bit; exact h501
  · intro e0 e1 bit; exact h508
private theorem h510 : ¬Fits 119 0x7fffffffffffffffffffffffffffa0 0xc30000000000000000000000000000 0xaa0000000000000000000000000000 0x900000000000000000000000000000 := by
  apply split (p:=113) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h509
private theorem h511 : ¬Fits 119 0x7f7fffffffffffffffffffffffff00 0xc78c00000000000000000000000000 0xaaa800000000000000000000000000 0x900000000000000000000000000120 := by
  exact walk_sound 111 _ _ _ _ 0x3aa9bad4048426345928f189dca22069b181e359a22860f9a1a9d2a64a21238244070a62709a0765091b3c61026704468b3c84b2346e488b3070b1f16e88b43a816231028609 0 (by decide +kernel) 119
private theorem h512 : ¬Fits 119 0x7f7fffffffffffffffffffffffff00 0xc18000000000000000000000000000 0xaffd40000000000000000000000000 0x900000000000000000000000000120 := by
  exact walk_sound 111 _ _ _ _ 0x141d2c99c93247531336e4a0e16892914c413181624f342a75a10123c61f7271c9e3660d394c498972a70e131e28e1f2068e911e88a382c2458d704cf8f4084a906c708a73e245a36e6850d5650c9e3c3889d4834cac30384a524a0e0d4289d911c28608 0 (by decide +kernel) 119
private theorem h513 : ¬Fits 119 0x7f7fffffffffffffffffffffffff20 0xc18000000000000000000000000000 0xaaa800000000000000000000000000 0x900000000000000000000000000120 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h511
  · intro e0 bit; exact h512
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h514 : ¬Fits 119 0x7fffffffffffffffffffffffffff20 0xc18000000000000000000000000000 0xaaa800000000000000000000000000 0x900000000000000000000000000000 := by
  apply split (p:=111) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h513
private theorem h515 : ¬Fits 119 0x7fffffffffffffffffffffffffff20 0xc00000000000000000000000000000 0xabfd50000000000000000000000000 0x900000000000000000000000000000 := by
  exact walk_sound 113 _ _ _ _ 0x31384cea0164913a4828d32322c81e42494a4282542320694961a28fad3a450ac688110f1639717525ce16605cd1d407929c3474faf3254c911cd1a942c60fb526a8f206064bb442586b94e48a252e94c11262561b2898e10267121142c4b10129089c463d2a328c0a8e0a69818344dd0e202050c 0 (by decide +kernel) 119
private theorem h516 : ¬Fits 119 0x7fffffffffffffffffffffffffff20 0xc00000000000000000000000000000 0xaaa800000000000000000000000000 0x912000000000000000000000000000 := by
  exact walk_sound 113 _ _ _ _ 0x3a4289d9d72749b5667c80e109d1954c4452c3260c173434e1c2c65816143c627708892050511b4282872d2868caf2e392a1724878c1688a37469891a48410b42a2c72c286118f4c81c932031596309d0101aacfb92a392086650e9c3cdd9ba10dcf1118cca964e2d1a546905881acd212685c8a7163520e348c8a272585880a3c509 0 (by decide +kernel) 119
private theorem h517 : ¬Fits 119 0x7fffffffffffffffffffffffffffa0 0xc00000000000000000000000000000 0xaaa800000000000000000000000000 0x900000000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h514
  · intro e0 bit; exact h515
  · intro e0 e1 bit; exact h516
private theorem h518 : ¬Fits 119 0x7dffffffffffffffffffffffffff80 0xc00000000000000000000000000060 0xaf5000000000000000000000000000 0x924000000000000000000000000000 := by
  exact walk_sound 112 _ _ _ _ 0x5a94a182e7971b2a8918e262d79e2688b17227d11238c8a1118255364650fa324988272e3048f7268a195e5c7995e611b8224068a38dd0123858c90186d19540392192034535405509f2034e9a20916922238590328caa632e08134cb0b973c81bb42e5061b36353a3181c7b4305958e407469e605038f1644488 0 (by decide +kernel) 119
private theorem h519 : ¬Fits 119 0x7dfffffffffffffffffffffffffe80 0xc0c000000000000000000000000060 0xaa0000000000000000000000000000 0x96d200000000000000000000000000 := by
  exact walk_sound 111 _ _ _ _ 0xdd4a34c819a32a8540a1a7111346e0a0a16acd163a8850d387c5a1644860e20e4e2216390241a8ce8d163d71b2e79c921e80e901aec88e1825ba6206063946486a6305910c40eca8d14e4c153e7488e3470a9a54546901694d16443519e263111f1a857171e2981c268910d48d888c7070b222c90c0d3a4d19a3ee070c142c487 0 (by decide +kernel) 119
private theorem h520 : ¬Fits 119 0x7dfffffffffffffffffffffffffe80 0xc00000000000000000000000000060 0xaaaa00000000000000000000000000 0x96d200000000000000000000000000 := by
  exact walk_sound 111 _ _ _ _ 0x95c2a265c729748490b3ee921242d4b901ab8f963068e10447c99b5e5088e126dc21286cd1d20d0b9a4471c142231c9d348882534446236c54ca5303dc8b1c34507 0 (by decide +kernel) 119
private theorem h521 : ¬Fits 119 0x7dfffffffffffffffffffffffffe80 0xc00000000000000000000000000060 0xaa0000000000000000000000000000 0x96d6d2000000000000000000000000 := by
  exact walk_sound 111 _ _ _ _ 0x1b28bda3a3e78caf246169b1c5c9153485c212480f152038ea02688e372a486396e58a8e68e929216dd59642ec81318dd1144c49ba32469716222dd212480e911680f1134a4a12141c48d 0 (by decide +kernel) 119
private theorem h522 : ¬Fits 119 0x7dffffffffffffffffffffffffff80 0xc00000000000000000000000000060 0xaa0000000000000000000000000000 0x96d200000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h519
  · intro e0 bit; exact h520
  · intro e0 e1 bit; exact h521
private theorem h523 : ¬Fits 119 0x7dffffffffffffffffffffffffffa0 0xc00000000000000000000000000060 0xaa0000000000000000000000000000 0x924000000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h518
  · intro e0 e1 bit; exact h522
private theorem h524 : ¬Fits 119 0x7fffffffffffffffffffffffffffa0 0xc00000000000000000000000000000 0xaa0000000000000000000000000000 0x924000000000000000000000000000 := by
  apply split (p:=113) (by decide)
  · intro bit; exact h523
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h525 : ¬Fits 119 0x7fffffffffffffffffffffffffffe0 0xc00000000000000000000000000000 0xaa0000000000000000000000000000 0x900000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h510
  · intro e0 bit; exact h517
  · intro e0 e1 bit; exact h524
private theorem h526 : ¬Fits 119 0x7effffffffffffffffffffffffff00 0xc79e30000000000000000000000000 0xa000000000000000000000000000a0 0x990000000000000000000000000000 := by
  exact walk_sound 111 _ _ _ _ 0x587c99e44288a24a4cdb12a3881e748892528a8b0f1869c9540b49101a25b23207d09f1239c9f2289b911c3db1f2680f0e1891c921e29b22228118c1474f0e44d898f2074f1248dca0e46655971895025483450910acc1b605cc145274aa520957bb2444e2036b4c147464b0b 0 (by decide +kernel) 119
private theorem h527 : ¬Fits 119 0x7effffffffffffffffffffffffff00 0xc78c00000000000000000000000000 0xa280000000000000000000000000a2 0x990000000000000000000000000000 := by
  exact walk_sound 111 _ _ _ _ 0xe46303a4911d1e7da9370d1dbb708880d709099c3c5868a6e7872340347a04634fb6284850c525899f442c939365caab30486233e411b9242909e1ee480b1a25b992a94f0924e9292426898c147d30e428450944ec90f16e519136e4c123c9499e724490c6278c1c70508a0422c73b2228ea3148cf901689b111e6dd143cdc9b83430688 0 (by decide +kernel) 119
private theorem h528 : ¬Fits 119 0x7effffffffffffffffffffffffff00 0xc78c00000000000000000000000000 0xa000000000000000000000000000a0 0x9b6400000000000000000000000000 := by
  exact walk_sound 111 _ _ _ _ 0x161e308113b4040bb844406186869ca228bcc173060c8c1029d394840c13364491c1028fa01e7d59620306a77494a9a345cfad2a3c720403d39c6c546363258fb4203903a26696143aa9c09102868b 0 (by decide +kernel) 119
private theorem h529 : ¬Fits 119 0x7effffffffffffffffffffffffff40 0xc78c00000000000000000000000000 0xa000000000000000000000000000a0 0x990000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h526
  · intro e0 bit; exact h527
  · intro e0 e1 bit; exact h528
private theorem h530 : ¬Fits 119 0x7e7ffffffffffffffffffffffffe40 0xc1c180000000000000000000000000 0xa000000000000000000000000001e0 0x9dc800000000000000000000000000 := by
  exact walk_sound 110 _ _ _ _ 0xedd0f427938c1ce4e0e1ca0d15209071b4448d9c2651698182538e50745205c4880b1aed1164c808933e70b24744c78b68789a4365c5a344ecb0d62809a4464929f625090a285cc2350508212a756231430486 0 (by decide +kernel) 119
private theorem h531 : ¬Fits 119 0x7e7ffffffffffffffffffffffffe40 0xc18000000000000000000000000000 0xa000000000000000000000000001e0 0x9dddc8000000000000000000000000 := by
  exact walk_sound 110 _ _ _ _ 0x383a68fb83470f36246910b20dcd183e7490a1cdcc175478590489459e665070a1294e174268914468459a526090d1ee589f22351962e9080c5a70ca43e4090e728cb251a84d931e68c97366cc0a4295d921c24586 0 (by decide +kernel) 119
private theorem h532 : ¬Fits 119 0x7e7fffffffffffffffffffffffff40 0xc18000000000000000000000000000 0xa000000000000000000000000001e0 0x9dc800000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h530
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h531
private theorem h533 : ¬Fits 119 0x7effffffffffffffffffffffffff40 0xc18000000000000000000000000000 0xa000000000000000000000000000a0 0x9dc800000000000000000000000000 := by
  apply split (p:=111) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h532
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h534 : ¬Fits 119 0x7effffffffffffffffffffffffff60 0xc18000000000000000000000000000 0xa000000000000000000000000000a0 0x990000000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h529
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h533
private theorem h535 : ¬Fits 119 0x7fffffffffffffffffffffffffff60 0xc18000000000000000000000000000 0xa00000000000000000000000000000 0x990000000000000000000000000000 := by
  apply split (p:=112) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h534
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h536 : ¬Fits 119 0x7efffffffffffffffffffffffffe20 0xc0c0000000000000000000000000c0 0xa3c500000000000000000000000000 0x990000000000000000000000000000 := by
  exact walk_sound 111 _ _ _ _ 0x2b20693281895b9528e5aa26ee8e9a38d90123c8c80b3c88918585c88c1cd881c1a8520d1ee10144e907a5382860e728c6a03e5879c3c4dd911c2c4a038d929030399a02a2db3a42412a1443858d6c909a3443861a3c592b828385896c6cc1f443881c4a54e362e4062044511b976444a26c49c8f182c505 0 (by decide +kernel) 119
private theorem h537 : ¬Fits 119 0x7efffffffffffffffffffffffffe20 0xc000000000000000000000000000c0 0xa3e7c5000000000000000000000000 0x990000000000000000000000000000 := by
  exact walk_sound 111 _ _ _ _ 0x182c9c8a44058a2646354b0284881e26acd9a54911312668f384244ea5729449028d8d22123dd242c29db8524d124227ce910a245b63a5109d20250212080f10121521c2495c94202860e 0 (by decide +kernel) 119
private theorem h538 : ¬Fits 119 0x7efffffffffffffffffffffffffe20 0xc000000000000000000000000000c0 0xa3c500000000000000000000000000 0x999900000000000000000000000000 := by
  exact walk_sound 111 _ _ _ _ 0x46e53153235213348c88c6c84a24305080f5464d1b5668aa634e099c54552ba163078e 0 (by decide +kernel) 119
private theorem h539 : ¬Fits 119 0x7effffffffffffffffffffffffff20 0xc000000000000000000000000000c0 0xa3c500000000000000000000000000 0x990000000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h536
  · intro e0 bit; exact h537
  · intro e0 e1 bit; exact h538
private theorem h540 : ¬Fits 119 0x7effffffffffffffffffffffffff20 0xc000000000000000000000000000c0 0xa14000000000000000000000000000 0x9b6400000000000000000000000000 := by
  exact walk_sound 112 _ _ _ _ 0x344cd8c9e4081ba3208881d2e482bb6858a0b6e805a842347b2364cc2f325051124edd202445c242a70a941c3cd19288cf8c1e88ab728405095c608b7425883b36510372444713708c82342305a6402d22a2a4470a609499d3c5072f5291316243d0a11c8cf36282d1322ae50ae74c4f161a8508f1828488 0 (by decide +kernel) 119
private theorem h541 : ¬Fits 119 0x7effffffffffffffffffffffffff60 0xc000000000000000000000000000c0 0xa14000000000000000000000000000 0x990000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h539
  · intro e0 e1 bit; exact h540
private theorem h542 : ¬Fits 119 0x7fffffffffffffffffffffffffff60 0xc00000000000000000000000000000 0xa14000000000000000000000000000 0x990000000000000000000000000000 := by
  apply split (p:=112) (by decide)
  · intro bit; exact h541
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h543 : ¬Fits 119 0x7ffffffffffffffffffffffffffb60 0xc03000000000000000000000000000 0xa00000000000000000000000000000 0x993200000000000000000000000000 := by
  exact walk_sound 113 _ _ _ _ 0x383c78e9a4e71c1d2885298565c81112ed3944c3d19a224d496387c9224c95b9022245b9484dd9e2c75d931c41191368c8243edc89216b910f4a4551a32d0b90289cca830455a126ec89e6648aa82ee4705182c488 0 (by decide +kernel) 119
private theorem h544 : ¬Fits 119 0x7ffffffffffffffffffffffffffb60 0xc00000000000000000000000000000 0xa02800000000000000000000000000 0x993200000000000000000000000000 := by
  exact walk_sound 113 _ _ _ _ 0x1076917962e3d28e3269d232e8cd951a315a12e7cf142cbcb1944351a02cdc78e182d52570d4b9e2c553a64eb0b1528812923e7c808428071e583898c388879a5e5081f683cd287034f231e38c231e8900f207d09136dc90e1a18589 0 (by decide +kernel) 119
private theorem h545 : ¬Fits 119 0x7ffffffffffffffffffffffffffb60 0xc00000000000000000000000000000 0xa00000000000000000000000000000 0x99364c800000000000000000000000 := by
  exact walk_sound 113 _ _ _ _ 0x11896a556365678ba72e250b67081c9e3a7d72f2e59da154855162ae94264e9879276e4a9326ed43a265542736ad23a2a4c914 0 (by decide +kernel) 119
private theorem h546 : ¬Fits 119 0x7fffffffffffffffffffffffffff60 0xc00000000000000000000000000000 0xa00000000000000000000000000000 0x993200000000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h543
  · intro e0 bit; exact h544
  · intro e0 e1 bit; exact h545
private theorem h547 : ¬Fits 119 0x7fffffffffffffffffffffffffffe0 0xc00000000000000000000000000000 0xa00000000000000000000000000000 0x990000000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h535
  · intro e0 bit; exact h542
  · intro e0 e1 bit; exact h546
private theorem h548 : ¬Fits 119 0x7ffffffffffffffffffffffffffff0 0xc00000000000000000000000000000 0xa00000000000000000000000000000 0x900000000000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h492
  · intro e0 bit; exact h525
  · intro e0 e1 bit; exact h547
private theorem h549 : ¬Fits 119 0x7ffffffffffffffffffffffffffff8 0xc00000000000000000000000000000 0xa00000000000000000000000000000 0x800000000000000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h362
  · intro e0 bit; exact h447
  · intro e0 e1 bit; exact h548
private theorem h550 : ¬Fits 119 0x7ffffffffffffffffffffffffffffc 0xc00000000000000000000000000000 0x800000000000000000000000000000 0x800000000000000000000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h226
  · intro e0 bit; exact h549
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h551 : ¬Fits 119 0x7ffffffffffffffffffffffffffffe 0x800000000000000000000000000000 0x800000000000000000000000000000 0x800000000000000000000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h550
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬TargetSums.Avoidable 119 3 := initial h551
end KG119At119

namespace KB119
theorem forced_119 : ¬TargetSums.Avoidable 119 3 := KG119At119.result
end KB119


theorem TargetSums.composite_119 : TargetSums.composite_119.Statement := KB119.forced_119
