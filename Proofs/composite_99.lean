import TargetSums.Statements

namespace KS99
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
end KS99

namespace KS99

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

end KS99

namespace KS99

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
end KS99

namespace KG99At99
open KS99
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 99 0x7ffffffffffffffffffffefb0 0xffffff8000000000000000000 0x8000000000000000000000000 0x8000000000000000000000000 := by
  exact walk_sound 94 _ _ _ _ 0xb502254250a41a80f895a5529d3cb509f585108b56b58a05249214504cb265289199209491d1cbc391428959c4068a882ca96aa5c3491d3cb0e0f1e9138d1c247a93e4971e4eb55162e74d13329938d3628f9c16b82a340bc59a0e9420e628889d5654f18 0 (by decide +kernel) 99
private theorem h1 : ¬Fits 99 0x7ff7fffffffffffffffffe7b0 0xffffff0000000000000000000 0x8008000000000000000000000 0x8000000000000000000001000 := by
  exact walk_sound 92 _ _ _ _ 0x5260c0f427179a223cb971a716122068f8d4cc0989566ce11346ce10464cd1f2c5081b2ca8a082694f154888da0241c49f2a851ad2a807af1cbc39d4ebc896306d8126274ba3448102e2824f165a5d7a1329471a4cc479e084c3a662b4a8a 0 (by decide +kernel) 99
private theorem h2 : ¬Fits 99 0x7ff7fffffffffffffffffe7b0 0xfff8000000000000000000000 0x8018010000000000000000000 0x8000000000000000000001000 := by
  exact walk_sound 92 _ _ _ _ 0x544cc8f2a88b0e38a8a942a4478d54b0a161e296891a5560e40b93a228a139c4e4d4a344649191e44f26403482c32a909d1a516894c80517 0 (by decide +kernel) 99
private theorem h3 : ¬Fits 99 0x7ff7fffffffffffffffffe7b0 0xfff8000000000000000000000 0x8008000000000000000000000 0x8010000000000000000001002 := by
  exact walk_sound 92 _ _ _ _ 0x2a2e64d9928749ad361489b3a7840724ad2912aa0b8f36a8b98623c70d40689191c1189c3c4c3995a483aa20544933c50ca02a6d1212e80ea24a606ab42c4b964654896422492f1e382a56254ea21c98f931e14d9e4295893081ce93288ce953a44e2762504a3207119a3a450933c10a1f564c394327d0a7404840a 0 (by decide +kernel) 99
private theorem h4 : ¬Fits 99 0x7ff7fffffffffffffffffefb0 0xfff8000000000000000000000 0x8008000000000000000000000 0x8000000000000000000001000 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h1
  · intro e0 bit; exact h2
  · intro e0 e1 bit; exact h3
private theorem h5 : ¬Fits 99 0x7ffffffffffffffffffffefb0 0xfff8000000000000000000000 0x8008000000000000000000000 0x8000000000000000000000000 := by
  apply split (p:=87) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h4
private theorem h6 : ¬Fits 99 0x7ffffffffffffffffffffffb0 0xfff8000000000000000000000 0x8000000000000000000000000 0x8000000000000000000000000 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h5
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h7 : ¬Fits 99 0x7dffffffffffffffffffffd80 0xffffff8000000000000000000 0x8200000000000000000000000 0x8000000000000000000000040 := by
  exact walk_sound 91 _ _ _ _ 0x14a9227c7191a64f9f30343872a84f27546059d1c6cc1e3a417972e8cc9038b888c1a1ca911e6d68f3c5482822bd6973094a8728a509a426ca2f1e5ce9f4c9d012 0 (by decide +kernel) 99
private theorem h8 : ¬Fits 99 0x7dffffffffffffffffffffd80 0xffff000000000000000000000 0x8241000000000000000000000 0x8000000000000000000000040 := by
  exact walk_sound 91 _ _ _ _ 0x325950d1c78db1606109e2a755311a6ce272c2069b2e74a184eb4621546c70f 0 (by decide +kernel) 99
private theorem h9 : ¬Fits 99 0x7dffffffffffffffffffffd80 0xffff000000000000000000000 0x8200000000000000000000000 0x8040000000000000000000040 := by
  exact walk_sound 91 _ _ _ _ 0xb55973c4171f2268d0e3ab490b1ec0b112eb070f386c71b5c3051416c0e17583879d6030e28222858d4868b22205870d2eb8a2158c488b0e40d9b1e7158f5e48e13387c51b624c58d346069d382c3975c48c2e241c52f3a5d8941884eab3c3c7211e5cb1a166c8971c28b1d1475016201ce0f2a6c71b2a90a0e0e75027604c5183cc0918606c688 0 (by decide +kernel) 99
private theorem h10 : ¬Fits 99 0x7dfffffffffffffffffffff80 0xffff000000000000000000000 0x8200000000000000000000000 0x8000000000000000000000040 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h7
  · intro e0 bit; exact h8
  · intro e0 e1 bit; exact h9
private theorem h11 : ¬Fits 99 0x75dfffffffffffffffffffb80 0xfffffc0000000000000000000 0x8a20000000000000000000000 0x8000000000000000000000450 := by
  exact walk_sound 89 _ _ _ _ 0x15902a7472c3a596901c24b9c1e34d30183841b38392af30357971e6d88c20610a8444439d5c68a9f36a8a8f3e6cc273a78425189c812324d02d344521946b8b0b 0 (by decide +kernel) 99
private theorem h12 : ¬Fits 99 0x75dfffffffffffffffffffb80 0xfff0000000000000000000000 0x8a22880000000000000000000 0x8000000000000000000000450 := by
  exact walk_sound 89 _ _ _ _ 0x9cd92346478e389cd9110acd0e2c7068838b070f5c2083028254af327892d3e5d792107571412383b03c8178c127ce8c34a09891078ca72624c2826b04880e8138f5088c1b2064d941c450b15e5d0163658f0e2e68c1c545080b 0 (by decide +kernel) 99
private theorem h13 : ¬Fits 99 0x75dffffffffffffffffffff80 0xfff0000000000000000000000 0x8a20000000000000000000000 0x8000000000000000000000450 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h11
  · intro e0 bit; exact h12
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h14 : ¬Fits 99 0x7ddffffffffffffffffffff80 0xfff0000000000000000000000 0x8a20000000000000000000000 0x8000000000000000000000440 := by
  apply split (p:=95) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h13
private theorem h15 : ¬Fits 99 0x7dfffffffffffffffffffff80 0xfff0000000000000000000000 0x8a20000000000000000000000 0x8000000000000000000000040 := by
  apply split (p:=89) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h14
private theorem h16 : ¬Fits 99 0x75fffffffffffffffffffff00 0xffffe00000000000000000000 0x8200000000000000000000010 0x8800000000000000000000044 := by
  exact walk_sound 90 _ _ _ _ 0x5d0ae5e54a22248572f2a38d2156392902820ead3854c1a1c6509c364051d1e9cba220b449f4048c9a56b579c426179620291ae624ce1a3660ba02028a9634a890e10c4d9a2ebcb1b5cc4b9a28a938950b4c0c 0 (by decide +kernel) 99
private theorem h17 : ¬Fits 99 0x75fffffffffffffffffffff00 0xfff0000000000000000000000 0x8304000000000000000000010 0x8800000000000000000000044 := by
  exact walk_sound 90 _ _ _ _ 0x2d548078c566879e1c2d495287479b324cda9263c58a4e6499b2264c0e34a0b0c1468b1036b088c3ac47a95a3050b10a0f92306480c547ceab22345173a50f2c1a30eac1e2841e2e28c2d1e34d22405d09b42308232a58d222220eaf24305985674a1e603c8213e595121674b905e50689 0 (by decide +kernel) 99
private theorem h18 : ¬Fits 99 0x75fffffffffffffffffffff00 0xfff0000000000000000000000 0x8200000000000000000000010 0x8910000000000000000000044 := by
  exact walk_sound 90 _ _ _ _ 0x263088ba72c50e8a5e70b2e2a2842e3830d18182882e547c88d505c918364c6885858899323841a3838cab222060a405ca1c2e286953e3d19620304af4058e9d2024c1a124d1951e214952c74f0e106d20d36b08881270e8d3cb470840a88091860c153074415583c4a85e5050b 0 (by decide +kernel) 99
private theorem h19 : ¬Fits 99 0x75fffffffffffffffffffff80 0xfff0000000000000000000000 0x8200000000000000000000010 0x8800000000000000000000044 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h16
  · intro e0 bit; exact h17
  · intro e0 e1 bit; exact h18
private theorem h20 : ¬Fits 99 0x7dfffffffffffffffffffff80 0xfff0000000000000000000000 0x8200000000000000000000000 0x8800000000000000000000044 := by
  apply split (p:=95) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h19
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h21 : ¬Fits 99 0x7dfffffffffffffffffffff90 0xfff0000000000000000000000 0x8200000000000000000000000 0x8000000000000000000000040 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h10
  · intro e0 bit; exact h15
  · intro e0 e1 bit; exact h20
private theorem h22 : ¬Fits 99 0x79efffffffffffffffffff780 0xfffffc0000000000000000000 0x8610000000000000000000000 0x8000000000000000000000860 := by
  exact walk_sound 89 _ _ _ _ 0xac8953c30e905c5070d387481b623c4955a4570d181d89d285cc102cbc90c0e64c9238a498e1270e8c3cb88874074a2f2638e1c36849083abcf9540996151e5cd972494e255a3849f2478d193e392a350c0a0a 0 (by decide +kernel) 99
private theorem h23 : ¬Fits 99 0x79efffffffffffffffffff780 0xfe1fc00000000000000000000 0x8e71000000000000000000000 0x8000000000000000000000860 := by
  exact walk_sound 89 _ _ _ _ 0x2e40410933070d0d181cdac44457a21a64c8a1220d1a127d58e146d80d1870c2a122839b2474b91309ca0d38606ad122840f 0 (by decide +kernel) 99
private theorem h24 : ¬Fits 99 0x79efffffffffffffffffff780 0xfe1fc00000000000000000000 0x8610000000000000000000000 0x88000000000000000000008e6 := by
  exact walk_sound 89 _ _ _ _ 0x2f303cd162240d202068b11146cb8a408890e1025489307881962405193a38e29223042024611162029095425070922a4c215c68687 0 (by decide +kernel) 99
private theorem h25 : ¬Fits 99 0x79efffffffffffffffffff790 0xfe1fc00000000000000000000 0x8610000000000000000000000 0x8000000000000000000000860 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h22
  · intro e0 bit; exact h23
  · intro e0 e1 bit; exact h24
private theorem h26 : ¬Fits 99 0x79ffffffffffffffffffff790 0xfe1fc00000000000000000000 0x8610000000000000000000000 0x8000000000000000000000060 := by
  apply split (p:=88) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h25
private theorem h27 : ¬Fits 99 0x79ffffffffffffffffffff790 0xfe00000000000000000000000 0x8610c20000000000000000000 0x8000000000000000000000060 := by
  exact walk_sound 91 _ _ _ _ 0x1117146072a387050c3a7451c5c3c70d1e68d15468488f0e7538d5a45084406d62622b0e214c44b10 0 (by decide +kernel) 99
private theorem h28 : ¬Fits 99 0x79ffffffffffffffffffff790 0xfe00000000000000000000000 0x8610000000000000000000000 0x8010000000000000000000060 := by
  exact walk_sound 91 _ _ _ _ 0x16a24674c2d304cf8e14615a02470d2e1c34609587c91f34386923e34c131a3049d2e44fa922305085c6871c343079b3e390971e3452d24611a02028d2d243c419363cdad224089e42b490d40b4ca21028487 0 (by decide +kernel) 99
private theorem h29 : ¬Fits 99 0x79fffffffffffffffffffff90 0xfe00000000000000000000000 0x8610000000000000000000000 0x8000000000000000000000060 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h26
  · intro e0 bit; exact h27
  · intro e0 e1 bit; exact h28
private theorem h30 : ¬Fits 99 0x7dfffffffffffffffffffff90 0xfe00000000000000000000000 0x8610000000000000000000000 0x8000000000000000000000040 := by
  apply split (p:=94) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h29
private theorem h31 : ¬Fits 99 0x79ffffffffffffffffffffb80 0xfffff80000000000000000000 0x8200000000000000000000020 0x8400000000000000000000042 := by
  exact walk_sound 90 _ _ _ _ 0x243e4ce2044c4a871874b8940ac807346d59310354951e70c122844a9e20756941e24a152c6cc2b2eb8e0e 0 (by decide +kernel) 99
private theorem h32 : ¬Fits 99 0x79ffffffffffffffffffffb80 0xffe0000000000000000000000 0x8220800000000000000000020 0x8400000000000000000000042 := by
  exact walk_sound 90 _ _ _ _ 0x566c69c323c728324ce0d3ca890f10a0b963cc56901e60c8d32b888c424862b1c2cb95285d31218384154e58db0183949756c480b101d1112878e8716786af2639428265d6ac62acf9a442c81c1c5cd8c3c7988e163d11c26b0e0d2e1cd96185cd152274fa13c40589 0 (by decide +kernel) 99
private theorem h33 : ¬Fits 99 0x79ffffffffffffffffffffb80 0xffe0000000000000000000000 0x8200000000000000000000020 0x8421000000000000000000042 := by
  exact walk_sound 90 _ _ _ _ 0xbc9991e70ba9364ca1c18a11113a2c4282640e8b3e6159016203a0246101a0e2d1a0304c90d103982b244461a324072b2c4cf8c36555141c3440b5c7881c2aa498c1c3ce9c543869c56386080e84d122a7870b36c472f3820e3126383955a50e31202caaa20c06983258da5341c789 0 (by decide +kernel) 99
private theorem h34 : ¬Fits 99 0x79fffffffffffffffffffff80 0xffe0000000000000000000000 0x8200000000000000000000020 0x8400000000000000000000042 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h31
  · intro e0 bit; exact h32
  · intro e0 e1 bit; exact h33
private theorem h35 : ¬Fits 99 0x79fffffffffffffffffffff80 0xfe00000000000000000000000 0x8a20000000000000000000022 0x8400000000000000000000042 := by
  exact walk_sound 91 _ _ _ _ 0x2e3abcd0d2ab4d90327498b0eb5191386490d486881c188ca2c243058710b0f92505891d3440608383d79334ac98d5c3040e12b0d8b366c48c386879f584840d40417133e792a23850f8d346468b1ec4b94467cbab242059d3e30f311e2c48e586c79b186c4905a7889f62447085638b2c3e24e15584c6882a5c8b120303ac3224f1f1838e211a95610183d2132480e87449c9104c5892162308125e38f31304458a 0 (by decide +kernel) 99
private theorem h36 : ¬Fits 99 0x71ffffffffffffffffffffd80 0xfe7f000000000000000000000 0x8200000000000000000000030 0x8c40000000000000000000046 := by
  exact walk_sound 89 _ _ _ _ 0x5874f0f5270a16624058d2a6481a342c3a15a4c6885ac4e0e5854918565060b3834b1d1c40d97564870c10b0896366c7083c34c0e16749a32434e2b202c6073c3cc995a3899e2c4ce8f26754b11834fa15a8080a 0 (by decide +kernel) 99
private theorem h37 : ¬Fits 99 0x71ffffffffffffffffffffd80 0xfe00000000000000000000000 0x8241000000000000000000030 0x8c40000000000000000000046 := by
  exact walk_sound 89 _ _ _ _ 0x181b184cc911ab0a903628da62c3459f2254e8c3a80d0b1a68c8e426c61e5e385af14205ae3038fa1362c618302cd2d223c52e3c8528e24856a13c6169a2078b8b2230407 0 (by decide +kernel) 99
private theorem h38 : ¬Fits 99 0x71ffffffffffffffffffffd80 0xfe00000000000000000000000 0x8200000000000000000000030 0x8c46200000000000000000046 := by
  exact walk_sound 89 _ _ _ _ 0x2d3878b1e30b0c8e3c6098f46808ab2e40399403cd1e1e1c50b567081b323c717323cfa92620eae1e7d60f101c6a03848e211441699267188f14212913268b0f167d6b0242038c 0 (by decide +kernel) 99
private theorem h39 : ¬Fits 99 0x71fffffffffffffffffffff80 0xfe00000000000000000000000 0x8200000000000000000000030 0x8c40000000000000000000046 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h36
  · intro e0 bit; exact h37
  · intro e0 e1 bit; exact h38
private theorem h40 : ¬Fits 99 0x79fffffffffffffffffffff80 0xfe00000000000000000000000 0x8200000000000000000000020 0x8c40000000000000000000046 := by
  apply split (p:=95) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h39
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h41 : ¬Fits 99 0x79fffffffffffffffffffff90 0xfe00000000000000000000000 0x8200000000000000000000020 0x8400000000000000000000042 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h34
  · intro e0 bit; exact h35
  · intro e0 e1 bit; exact h40
private theorem h42 : ¬Fits 99 0x7dfffffffffffffffffffff90 0xfe00000000000000000000000 0x8200000000000000000000000 0x8400000000000000000000042 := by
  apply split (p:=94) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h41
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h43 : ¬Fits 99 0x7dfffffffffffffffffffffb0 0xfe00000000000000000000000 0x8200000000000000000000000 0x8000000000000000000000040 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h21
  · intro e0 bit; exact h30
  · intro e0 e1 bit; exact h42
private theorem h44 : ¬Fits 99 0x7ffffffffffffffffffffffb0 0xfe00000000000000000000000 0x8200000000000000000000000 0x8000000000000000000000000 := by
  apply split (p:=93) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h43
private theorem h45 : ¬Fits 99 0x7fffffffffffffffffffffff0 0xfe00000000000000000000000 0x8000000000000000000000000 0x8000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h6
  · intro e0 bit; exact h44
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h46 : ¬Fits 99 0x6fffffffffffffffffffff760 0xffffffc000000000000000000 0x9000000000000000000000000 0x8000000000000000000000008 := by
  exact walk_sound 92 _ _ _ _ 0xea01a450234c41408368cc282a4c9245478ea53e70a975ec4d181c2162f6264a9256a121c2a48e2b50a92a44490f96 0 (by decide +kernel) 99
private theorem h47 : ¬Fits 99 0x6fffffffffffffffffffff760 0xfffe000000000000000000000 0x9012000000000000000000000 0x8000000000000000000000008 := by
  exact walk_sound 92 _ _ _ _ 0x7905c3068854143085a7ca22147d72b18a8e113a74312405d29418252b14aa4a31129579f44912a30a1851b304d5a43640ba6623d01d526868e 0 (by decide +kernel) 99
private theorem h48 : ¬Fits 99 0x6fffffffffffffffffffff760 0xfffe000000000000000000000 0x9000000000000000000000000 0x8010000000000000000000008 := by
  exact walk_sound 92 _ _ _ _ 0x13981868b9a3a306af443cb932a345151ab469b2660d9a5e4c8055ec51953274e971c30b991c7d1142218e132c7c79b38147a4303451d3428a272034fb022693a73614625327ce113c807a04c5c60a4e746266250488 0 (by decide +kernel) 99
private theorem h49 : ¬Fits 99 0x6ffffffffffffffffffffff60 0xfffe000000000000000000000 0x9000000000000000000000000 0x8000000000000000000000008 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h46
  · intro e0 bit; exact h47
  · intro e0 e1 bit; exact h48
private theorem h50 : ¬Fits 99 0x6efffffffffffffffffffff20 0xfffc000000000000000000000 0x9120000000000000000000000 0x8000000000000000000000088 := by
  exact walk_sound 91 _ _ _ _ 0x4860821283089e3abd114302d42428848084884b985644a0d523cb2a3a34d9d2014c9a24616120a2cd1c16894911c591205e642892cb0c923aa4b0f5048f135459021566460a 0 (by decide +kernel) 99
private theorem h51 : ¬Fits 99 0x6efffffffffffffffffffff20 0xff00000000000000000000000 0x9364800000000000000000000 0x8000000000000000000000088 := by
  exact walk_sound 91 _ _ _ _ 0xace901a68d8a1e9ce1640b851016bd1113c515921a2d69c26ac90c3c6d60d1628415383cd181638d97187d5901c9469d403cd2b1e30dae3288e0d308459356585111015718227059f2cb070b1060c8f34b48080a68b1220c0a0832ac80b32b48ac60bc40b0a28695284ca30447cc283e4cc991e4861610b179d266452d3a7450d2eb4b16464d1ad1434809 0 (by decide +kernel) 99
private theorem h52 : ¬Fits 99 0x6cfffffffffffffffffffff00 0xfff8000000000000000000000 0x9120000000000000000000048 0x820000000000000000000008a := by
  exact walk_sound 89 _ _ _ _ 0x159b2470d0d42ac7891870c102ebc688385c4ae3851618207cc8f1030919206510f107d6141c2d48f2c746b13e554901624e171a69610126d60f1620e932a7471a2cc480d2cb0b9f586060a 0 (by decide +kernel) 99
private theorem h53 : ¬Fits 99 0x6cfffffffffffffffffffff00 0xff00000000000000000000000 0x95a900000000000000000004a 0x820000000000000000000008a := by
  exact walk_sound 89 _ _ _ _ 0x2d60bca97182d59c248ca8f4834d9b207980c14556105a30693544162a183c725324cd191638d9b18b180f1a6ca2b2a44faf406d71f1880b8916417972048a1722bcf122cac88e122981b1c78d8b1e94a9934c490d1494e183a6068b346c7311e30488 0 (by decide +kernel) 99
private theorem h54 : ¬Fits 99 0x6cfffffffffffffffffffff00 0xff00000000000000000000000 0x9120000000000000000000048 0x861000000000000000000008e := by
  exact walk_sound 89 _ _ _ _ 0x305e4ca2932805925c6499e30307ac3a3cc31204452e3844e9c162961528695922030f9a3e4102e20304ab4244f90583cd175a5090d3868620624c69238495951a71597442c48a4a2548e2a78e8f3ac478916888153c7c69c2ca498f126cea9322c508 0 (by decide +kernel) 99
private theorem h55 : ¬Fits 99 0x6cfffffffffffffffffffff20 0xff00000000000000000000000 0x9120000000000000000000048 0x820000000000000000000008a := by
  apply split (p:=5) (by decide)
  · intro bit; exact h52
  · intro e0 bit; exact h53
  · intro e0 e1 bit; exact h54
private theorem h56 : ¬Fits 99 0x6efffffffffffffffffffff20 0xff00000000000000000000000 0x9120000000000000000000000 0x820000000000000000000008a := by
  apply split (p:=93) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h55
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h57 : ¬Fits 99 0x6efffffffffffffffffffff60 0xff00000000000000000000000 0x9120000000000000000000000 0x8000000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h50
  · intro e0 bit; exact h51
  · intro e0 e1 bit; exact h56
private theorem h58 : ¬Fits 99 0x6ffffffffffffffffffffff60 0xff00000000000000000000000 0x9120000000000000000000000 0x8000000000000000000000008 := by
  apply split (p:=92) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h57
private theorem h59 : ¬Fits 99 0x6efffffffffffffffffffff00 0xffffe00000000000000000000 0x9000000000000000000000090 0x8100000000000000000000008 := by
  exact walk_sound 90 _ _ _ _ 0x222e4891e222571b1e7cb9018b5109427861a584878838b181b227091c2a28b19185d2941a68b9b187d2a04440726285d09a2664a8e429479224ac9a354c4b0b 0 (by decide +kernel) 99
private theorem h60 : ¬Fits 99 0x6efffffffffffffffffffff00 0xfffc000000000000000000000 0x9480000000000000000000094 0x8100000000000000000000008 := by
  exact walk_sound 90 _ _ _ _ 0x60e0a5eb4b111828c1a1e60d0e122d890346ca12148502b624048d46689203624731363cd8940a488a18a0a15367850b3a6461e24547092eacc9f5668688 0 (by decide +kernel) 99
private theorem h61 : ¬Fits 99 0x6efffffffffffffffffffff00 0xfffc000000000000000000000 0x9000000000000000000000090 0x8508000000000000000000008 := by
  exact walk_sound 90 _ _ _ _ 0xf2b464c90a38547b1205899e1634f90307c51e564868c34b8c0d38b580e207d6a02a9490a5c58609 0 (by decide +kernel) 99
private theorem h62 : ¬Fits 99 0x6efffffffffffffffffffff20 0xfffc000000000000000000000 0x9000000000000000000000090 0x8100000000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h59
  · intro e0 bit; exact h60
  · intro e0 e1 bit; exact h61
private theorem h63 : ¬Fits 99 0x6cfffffffffffffffffffff00 0xfff8000000000000000000000 0x9240000000000000000000092 0x8100000000000000000000048 := by
  exact walk_sound 89 _ _ _ _ 0x1c2e34e2b2028e1514bce945a6881a303840b5c68b9b1e8498d1480e1c3a28f2a242c40c546891e402871d3a2cd2d20286af3054d1a1a28e1d147568e1620baf32658975460609 0 (by decide +kernel) 99
private theorem h64 : ¬Fits 99 0x6cfffffffffffffffffffff00 0xff00000000000000000000000 0x96d2000000000000000000096 0x8100000000000000000000048 := by
  exact walk_sound 89 _ _ _ _ 0x6088d991a807153e30e171a2d614227871b2cac90d168188d145cf90347158e183500e3430c2c1c3452e1498e3114c460e16255981e70a121874c0a34b058e1a78cac224902b3c695972858b95143579a34307122460f311e308095e74d0a1c5491730b480a1e98c174030c8d146169236712231638488 0 (by decide +kernel) 99
private theorem h65 : ¬Fits 99 0x6cfffffffffffffffffffff00 0xff00000000000000000000000 0x9240000000000000000000092 0x850800000000000000000004a := by
  exact walk_sound 89 _ _ _ _ 0x159e1870a9640390981a2d50d2c8059b367458a1eb4d0f367478d2670a215a3c60a10acc11387488d4a5481b1a716b01e284122e4cdab1c34dad1eb580c142d51b1a78f8d1ec4b8e26b490b40395151e2052f3838d991e29393223d414245cbad4040609 0 (by decide +kernel) 99
private theorem h66 : ¬Fits 99 0x6cfffffffffffffffffffff20 0xff00000000000000000000000 0x9240000000000000000000092 0x8100000000000000000000048 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h63
  · intro e0 bit; exact h64
  · intro e0 e1 bit; exact h65
private theorem h67 : ¬Fits 99 0x6efffffffffffffffffffff20 0xff00000000000000000000000 0x9240000000000000000000092 0x8100000000000000000000008 := by
  apply split (p:=93) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h66
private theorem h68 : ¬Fits 99 0x6efffffffffffffffffffff20 0xff00000000000000000000000 0x9000000000000000000000090 0x8304000000000000000000008 := by
  exact walk_sound 91 _ _ _ _ 0x367973140b57a75c788ae285c8313a3d698222c59e2a4d48b223882d3e44fa0604470d54b49951ab0b90305890e184ce9430ac99016b1091384d6161e38e8f5654718603d68d182c431343cc1a505888828acb903c60a1e2a4878544a4a0b3e6cc28384468a 0 (by decide +kernel) 99
private theorem h69 : ¬Fits 99 0x6efffffffffffffffffffff60 0xff00000000000000000000000 0x9000000000000000000000090 0x8100000000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h62
  · intro e0 bit; exact h67
  · intro e0 e1 bit; exact h68
private theorem h70 : ¬Fits 99 0x6ffffffffffffffffffffff60 0xff00000000000000000000000 0x9000000000000000000000000 0x8100000000000000000000008 := by
  apply split (p:=92) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h69
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h71 : ¬Fits 99 0x6ffffffffffffffffffffffe0 0xff00000000000000000000000 0x9000000000000000000000000 0x8000000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h49
  · intro e0 bit; exact h58
  · intro e0 e1 bit; exact h70
private theorem h72 : ¬Fits 99 0x6efffffffffffffffffffff00 0xf7ffbc0000000000000000000 0x9900000000000000000000000 0x8000000000000000000000088 := by
  exact walk_sound 90 _ _ _ _ 0x2aa0e903c6868e36885205a4888832845215a4089742b4d081270c135870a233cb899044a4a275c54f1136a4e214ab0c0c 0 (by decide +kernel) 99
private theorem h73 : ¬Fits 99 0x6efffffffffffffffffffff00 0xf7ef000000000000000000000 0x9b64000000000000000000000 0x8000000000000000000000088 := by
  exact walk_sound 90 _ _ _ _ 0xc302e38d9a243d82328696131a29210304d2162269711205d4ab4028689 0 (by decide +kernel) 99
private theorem h74 : ¬Fits 99 0x6efffffffffffffffffffff00 0xf7ef000000000000000000000 0x9900000000000000000000000 0x820000000000000000000008a := by
  exact walk_sound 90 _ _ _ _ 0x169c1ec4b903a2c619362d0ae1a40516444108e3a5868c406c718583c60b10bd79c1ebcb103a6850b1858c1044390141620eae20286973644e9d1628c971c75611162172f464512e203501c5878789 0 (by decide +kernel) 99
private theorem h75 : ¬Fits 99 0x6efffffffffffffffffffff40 0xf7ef000000000000000000000 0x9900000000000000000000000 0x8000000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h72
  · intro e0 bit; exact h73
  · intro e0 e1 bit; exact h74
private theorem h76 : ¬Fits 99 0x6efffffffffffffffffffff40 0xf1e0000000000000000000000 0x9dc8000000000000000000000 0x8000000000000000000000088 := by
  exact walk_sound 91 _ _ _ _ 0x626051938185a838ac68e449caa83c5d0103241614243ceb03e40e9c54549084a6899b30345a4204caa426504144048da1283d0ab2274e2b2820609 0 (by decide +kernel) 99
private theorem h77 : ¬Fits 99 0x6effffffffffffffffffffb40 0xf1fc780000000000000000000 0x9900000000000000000000000 0x840000000000000000000008c := by
  exact walk_sound 90 _ _ _ _ 0x1d3050da01238f1a106960f123159c1e6ca0e1870b0f38a07891618f95287c7273054d2c262c3163c310162618f945e3c588306c4aa5e5461a229ca8e58c498d 0 (by decide +kernel) 99
private theorem h78 : ¬Fits 99 0x6effffffffffffffffffffb40 0xf1e0000000000000000000000 0x9926400000000000000000000 0x840000000000000000000008c := by
  exact walk_sound 90 _ _ _ _ 0xb0e90585c82b3c3441c3430ca9223458d306c5982a3441e6044628504d81f2ac0e12204ca904e4440b1c6d7191a68e8b1c708a02840fab2220609 0 (by decide +kernel) 99
private theorem h79 : ¬Fits 99 0x6effffffffffffffffffffb40 0xf1e0000000000000000000000 0x9900000000000000000000000 0x842100000000000000000008c := by
  exact walk_sound 90 _ _ _ _ 0x315040a9a34384af3a307a8424581424358972261794182569d2070b8c1e2d8aa3038617343ccad22306aa363c81c18795131c2559a246d08e1674d0938b470d182189b20bc8143a3059e327461d5840709266889b22889891a607181a6960f182c406 0 (by decide +kernel) 99
private theorem h80 : ¬Fits 99 0x6efffffffffffffffffffff40 0xf1e0000000000000000000000 0x9900000000000000000000000 0x840000000000000000000008c := by
  apply split (p:=10) (by decide)
  · intro bit; exact h77
  · intro e0 bit; exact h78
  · intro e0 e1 bit; exact h79
private theorem h81 : ¬Fits 99 0x6efffffffffffffffffffff60 0xf1e0000000000000000000000 0x9900000000000000000000000 0x8000000000000000000000088 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h75
  · intro e0 bit; exact h76
  · intro e0 e1 bit; exact h80
private theorem h82 : ¬Fits 99 0x6ffffffffffffffffffffff60 0xf1e0000000000000000000000 0x9900000000000000000000000 0x8000000000000000000000008 := by
  apply split (p:=92) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h81
private theorem h83 : ¬Fits 99 0x6ffffffffffffffffffffff60 0xf000000000000000000000000 0x9932000000000000000000000 0x8000000000000000000000008 := by
  exact walk_sound 93 _ _ _ _ 0x546469136407223044e921090c902aa8a123840a1d4e4c908128cf95386880f32711a3224c41544410232048e2f407840914a4dab284ca114ca099226a0a211ca12a35690c982cb10895c946af5c38e192c555125e41498401868910411b16094e1b1a6941f2abcc9814b8ea14e445315ec45080aa8d0f3490990209588a4aac89b206831b52bcbae1a3070b 0 (by decide +kernel) 99
private theorem h84 : ¬Fits 99 0x6efffffffffffffffffffff40 0xf0000000000000000000000f0 0x9dc8000000000000000000000 0x8100000000000000000000008 := by
  exact walk_sound 91 _ _ _ _ 0xc0a5ca0e111694a133c6c58d58a0b131eb0a8f387880a188cb143e48b94226ca0e182c41a5a6ca1b3840ea71c3c51b3638b2822289a824bc68c16ace142c6880a327869e5c3c4154c4160d302968b165ce8f3ec45102c6c793525071a543d68d142060938b8f8e366c71a323848d3c40c1f186d7901e20b94344d6b160bc8112e547122cbd491203179c28850081abce132c58908387960f1a38586 0 (by decide +kernel) 99
private theorem h85 : ¬Fits 99 0x6efffffffffffffffffffff40 0xf0000000000000000000000f0 0x9900000000000000000000000 0x8508000000000000000000008 := by
  exact walk_sound 91 _ _ _ _ 0x3058488a74040a212458a9c2c5161c24b4c95145cb94123d7a1225d19330a49881a48a13424c7083abc91012b0b8d5a6c98e5e707972444809526481c603879d347071d583c509102d0ae4c6c8083e5c9211e805174034fac203d80b4c58a1b322459b3e24b24262c4212638b222834f291cc0589144ca902eac78b30b492d1434606 0 (by decide +kernel) 99
private theorem h86 : ¬Fits 99 0x6efffffffffffffffffffff60 0xf0000000000000000000000f0 0x9900000000000000000000000 0x8100000000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h84
  · intro e0 e1 bit; exact h85
private theorem h87 : ¬Fits 99 0x6ffffffffffffffffffffff60 0xf000000000000000000000000 0x9900000000000000000000000 0x8100000000000000000000008 := by
  apply split (p:=92) (by decide)
  · intro bit; exact h86
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h88 : ¬Fits 99 0x6ffffffffffffffffffffffe0 0xf000000000000000000000000 0x9900000000000000000000000 0x8000000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h82
  · intro e0 bit; exact h83
  · intro e0 e1 bit; exact h87
private theorem h89 : ¬Fits 99 0x6fffffffffffffffffffffec0 0xf7f7800000000000000000000 0x9000000000000000000000000 0x8800000000000000000000008 := by
  exact walk_sound 92 _ _ _ _ 0x14971e68b87205ca9340549071868c8f2c88a9234647ac409d08e0e2d4a02078d9c1c2d8133060c8e167d88f123181f2270b25243c6163448b26263119b4c7c6890c7961a50bc916204c99730bc894428cd9c3c80a8a 0 (by decide +kernel) 99
private theorem h90 : ¬Fits 99 0x6f7fffffffffffffffffffe40 0xf7ef000000000000000000000 0x9090000000000000000000000 0x8800000000000000000000118 := by
  exact walk_sound 90 _ _ _ _ 0x17ac3c3c4ac2a50c2b2430ca118754111a245aa2254d2b2434f9656486093a7959916298163c2c7a83050e2f22304a52450d2f1e30fac22345143844e1c2224e1d1c4d2921e28b9b1a6090e146c8946254586 0 (by decide +kernel) 99
private theorem h91 : ¬Fits 99 0x6f7fffffffffffffffffffe40 0xf780000000000000000000000 0x91b1200000000000000000000 0x8800000000000000000000118 := by
  exact walk_sound 90 _ _ _ _ 0xb0e90347060e5430b9b228181016b832b366c71d60b878b3468812544560c1a7578d0c24c982068c0e0c8062d1e2d12c1cb8b182050f112aa0f0b38686182a403091a94a9262c4b8e6058b975250609465099e4034d2d243830a 0 (by decide +kernel) 99
private theorem h92 : ¬Fits 99 0x6f7fffffffffffffffffffe40 0xf780000000000000000000000 0x9090000000000000000000000 0x891000000000000000000011a := by
  exact walk_sound 90 _ _ _ _ 0xacb2032a8815567468b547491c3448609506c89b364471f3038cad1a3058a627069d305081d3834e2d202461a3044eab243951d26a8a0c2ca8c1e1624506 0 (by decide +kernel) 99
private theorem h93 : ¬Fits 99 0x6f7fffffffffffffffffffec0 0xf780000000000000000000000 0x9090000000000000000000000 0x8800000000000000000000118 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h90
  · intro e0 bit; exact h91
  · intro e0 e1 bit; exact h92
private theorem h94 : ¬Fits 99 0x6fffffffffffffffffffffec0 0xf780000000000000000000000 0x9090000000000000000000000 0x8800000000000000000000008 := by
  apply split (p:=91) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h93
private theorem h95 : ¬Fits 99 0x6f7fffffffffffffffffffe40 0xf7ef000000000000000000000 0x9000000000000000000000120 0x8888000000000000000000008 := by
  exact walk_sound 90 _ _ _ _ 0xeaf3c7079b386c80e507089738405963e2cc262438506403cc1d14616911a70a9e1cac90b5e5c609 0 (by decide +kernel) 99
private theorem h96 : ¬Fits 99 0x6f7fffffffffffffffffffe40 0xf780000000000000000000000 0x9120000000000000000000122 0x8888000000000000000000008 := by
  exact walk_sound 90 _ _ _ _ 0x5a6908d32846915e7079e344070a5c6c819363c71d3c30dac223c589526c59d40287302644c2f202ceb05e3850c565489b1c8180f167862f2245593583058a5038c95564859d52406895ea8695166cf901cac9133a396a03aa490e162969e1aa4a8e58758902c6d4a01430486 0 (by decide +kernel) 99
private theorem h97 : ¬Fits 99 0x6f7fffffffffffffffffffe40 0xf780000000000000000000000 0x9000000000000000000000120 0x8999100000000000000000008 := by
  exact walk_sound 90 _ _ _ _ 0x4e74ea0547099a322c7913a38d292a3482b2c3891a587058d1a64d8e38b490b142589c1c70d0d1674d0e3eb09091418d2d3e40f1b38385184034fa8264048c 0 (by decide +kernel) 99
private theorem h98 : ¬Fits 99 0x6f7fffffffffffffffffffec0 0xf780000000000000000000000 0x9000000000000000000000120 0x8888000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h95
  · intro e0 bit; exact h96
  · intro e0 e1 bit; exact h97
private theorem h99 : ¬Fits 99 0x6fffffffffffffffffffffec0 0xf780000000000000000000000 0x9000000000000000000000000 0x8888000000000000000000008 := by
  apply split (p:=91) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h98
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h100 : ¬Fits 99 0x6ffffffffffffffffffffffc0 0xf780000000000000000000000 0x9000000000000000000000000 0x8800000000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h89
  · intro e0 bit; exact h94
  · intro e0 e1 bit; exact h99
private theorem h101 : ¬Fits 99 0x6f7fffffffffffffffffffe80 0xf3f3c00000000000000000000 0x9480000000000000000000000 0x8800000000000000000000118 := by
  exact walk_sound 90 _ _ _ _ 0x990115a38b123a2462c2848f8c28788ab24304875c708971e606892cac9301e305262a40f9c1444d8e3e5889c3424fb11e2838c2e706145e3851e62384993c24aab243501b627c88b 0 (by decide +kernel) 99
private theorem h102 : ¬Fits 99 0x6f7fffffffffffffffffffe80 0xf0f0000000000000000000000 0x96d2000000000000000000000 0x8800000000000000000000118 := by
  exact walk_sound 90 _ _ _ _ 0xb182c30344a6383d1a01c2989c24c49172aa490a181cf0c2c7479f5ab888e6254b945244619623562e1c2838b 0 (by decide +kernel) 99
private theorem h103 : ¬Fits 99 0x6f7fffffffffffffffffffe80 0xf0f0000000000000000000000 0x9480000000000000000000000 0x8a2000000000000000000011c := by
  exact walk_sound 90 _ _ _ _ 0x2b52c13952868c8f12b11911ab8d0e3a6460f14a4c903c6c60f386461b563868a16b0f12387068c386461d543c68b5074b17564861b3634e98564048b4050d2c2c3c507 0 (by decide +kernel) 99
private theorem h104 : ¬Fits 99 0x6f7fffffffffffffffffffec0 0xf0f0000000000000000000000 0x9480000000000000000000000 0x8800000000000000000000118 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h101
  · intro e0 bit; exact h102
  · intro e0 e1 bit; exact h103
private theorem h105 : ¬Fits 99 0x6fffffffffffffffffffffec0 0xf0f0000000000000000000000 0x9480000000000000000000000 0x8800000000000000000000008 := by
  apply split (p:=91) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h104
private theorem h106 : ¬Fits 99 0x6fffffffffffffffffffffec0 0xf000000000000000000000000 0x9494800000000000000000000 0x8800000000000000000000008 := by
  exact walk_sound 92 _ _ _ _ 0xd2d3c3ca91346580b1438d9b2064d1642c080a1630b152e5ccb06290c9a286181b20c0c94208038b605c9962854319624838a423899b3a4899728492931c18b302681890181c48d 0 (by decide +kernel) 99
private theorem h107 : ¬Fits 99 0x6fffffffffffffffffffffec0 0xf000000000000000000000000 0x9480000000000000000000000 0x8888000000000000000000008 := by
  exact walk_sound 92 _ _ _ _ 0x1812304d79720787945e608993c2c62f3e2c8a22c404ad5c5080b5a7488d5a688134c5088c148169b3e246a3224cd1a12406282e44d192438e1b1c611921a245061ead01c1a5cc121c78a94427481e4038e961c24506586cb1b5a407973c40db02024caf24c58091418587 0 (by decide +kernel) 99
private theorem h108 : ¬Fits 99 0x6ffffffffffffffffffffffc0 0xf000000000000000000000000 0x9480000000000000000000000 0x8800000000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h105
  · intro e0 bit; exact h106
  · intro e0 e1 bit; exact h107
private theorem h109 : ¬Fits 99 0x6fbfffffffffffffffffffd80 0xf3f9e00000000000000000000 0x9000000000000000000000240 0x8c40000000000000000000008 := by
  exact walk_sound 90 _ _ _ _ 0xe588491e2084a8e1ac48942c98a8e3ab880d10ace123a6480d566c6963a385a0623c608327471e62385974038eb1163509e566060a4a4ca163e3441e58c480b403ca1b18acf14564060a3c5491d56306883a4561a4470707 0 (by decide +kernel) 99
private theorem h110 : ¬Fits 99 0x6fbfffffffffffffffffffd80 0xf3c0000000000000000000000 0x9000000000000000000000240 0x8c46200000000000000000008 := by
  exact walk_sound 90 _ _ _ _ 0x17142444f19565479c3c1c62a1c50f0c36647071054c11243cd19544440a1ab889b1a68c0d5e7840c5438a2b363d69e22b098c102971b266c99134a478a18b8d112ac080d368460d603c5080e84d911c7881f6040fa2243878b 0 (by decide +kernel) 99
private theorem h111 : ¬Fits 99 0x6fbffffffffffffffffffff80 0xf3c0000000000000000000000 0x9000000000000000000000240 0x8c40000000000000000000008 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h109
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h110
private theorem h112 : ¬Fits 99 0x6ffffffffffffffffffffff80 0xf3c0000000000000000000000 0x9000000000000000000000000 0x8c40000000000000000000008 := by
  apply split (p:=90) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h111
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h113 : ¬Fits 99 0x6ffffffffffffffffffffff80 0xf000000000000000000000000 0x9240000000000000000000000 0x8c40000000000000000000008 := by
  exact walk_sound 92 _ _ _ _ 0x315e6cd12566868f3c389af4244c1c1a2d799226d70e16284af5a7c79d3630dae1c246aa2c50fad1e30d191e6d78f1c2450862bcd9c18394162a50c921e295202660c8a126d790182d3152864e91186508c428c88f166981262c17981e6108c2a24407 0 (by decide +kernel) 99
private theorem h114 : ¬Fits 99 0x6ffffffffffffffffffffff80 0xf000000000000000000000000 0x9000000000000000000000000 0x8e71000000000000000000008 := by
  exact walk_sound 92 _ _ _ _ 0xc0c963464d1530b0b8d3654e0a1c64f0a2ea0a8f16bcf0f325c9972c4c38a564491f3c3ce95405080712317991c5ce232c48f8c16c57a022bcf964c4460b144cd92347068f3454815445078a366c6956250718605472f1a3038932917af40384a53240e1524385a1225500d364588e1e286af3e4909d1e90a0e1688f17563869d3c7558f1630388 0 (by decide +kernel) 99
private theorem h115 : ¬Fits 99 0x6ffffffffffffffffffffffc0 0xf000000000000000000000000 0x9000000000000000000000000 0x8c40000000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h112
  · intro e0 bit; exact h113
  · intro e0 e1 bit; exact h114
private theorem h116 : ¬Fits 99 0x6ffffffffffffffffffffffe0 0xf000000000000000000000000 0x9000000000000000000000000 0x8800000000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h100
  · intro e0 bit; exact h108
  · intro e0 e1 bit; exact h115
private theorem h117 : ¬Fits 99 0x6fffffffffffffffffffffff0 0xf000000000000000000000000 0x9000000000000000000000000 0x8000000000000000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h71
  · intro e0 bit; exact h88
  · intro e0 e1 bit; exact h116
private theorem h118 : ¬Fits 99 0x7fffffffffffffffffffffff0 0xf000000000000000000000000 0x9000000000000000000000000 0x8000000000000000000000000 := by
  apply split (p:=96) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h117
private theorem h119 : ¬Fits 99 0x7fffffffffffffffffffffff8 0xf000000000000000000000000 0x8000000000000000000000000 0x8000000000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h45
  · intro e0 bit; exact h118
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h120 : ¬Fits 99 0x7fffffffffffffffffffffbc0 0xdffffb0000000000000000000 0xa000000000000000000000000 0x8000000000000000000000000 := by
  exact walk_sound 93 _ _ _ _ 0xf9e0ebd68f3a8072d329081d326c3ad36bc89e2c2ceb11248f98426069f2a70d1816b50a61ea1521582cb2a20acda73c74e2c4290f94 0 (by decide +kernel) 99
private theorem h121 : ¬Fits 99 0x7fffffffffffffffffffffbc0 0xdfec000000000000000000000 0xa028000000000000000000000 0x8000000000000000000000000 := by
  exact walk_sound 93 _ _ _ _ 0x132e4869d2634dad1a2442d0e717091064d9f321d82f5cb529534bce1036bcd9a3a9159630394992e80c10125908e36a878910748aa2424a9a528468b3274b1d32385973cbc9094a7cc2a2034ca93c34c1d46889064640a115a5492338b92112624d1a24617111248c973a548a24894da7604c38c 0 (by decide +kernel) 99
private theorem h122 : ¬Fits 99 0x7fffffffffffffffffffffbc0 0xdfec000000000000000000000 0xa000000000000000000000000 0x8020000000000000000000000 := by
  exact walk_sound 93 _ _ _ _ 0x1d423d02d4e5c68f2e7929a20496190e6d48f1a8cc274668b234250c161c30da560c4c961c4cb202454c1c12b0faf244031d56649993c4839d508ca9312a0e925878707306080f3cbc79b6050d1d546c38d3a4cd9e4a78a132a71092383099234c060e42ac3af5c58588 0 (by decide +kernel) 99
private theorem h123 : ¬Fits 99 0x7ffffffffffffffffffffffc0 0xdfec000000000000000000000 0xa000000000000000000000000 0x8000000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h120
  · intro e0 bit; exact h121
  · intro e0 e1 bit; exact h122
private theorem h124 : ¬Fits 99 0x7afffffffffffffffffffff40 0xddbb000000000000000000000 0xa500000000000000000000000 0x80000000000000000000000a0 := by
  exact walk_sound 91 _ _ _ _ 0x161a1e70d0a1ab8892382cdb11a286282e48ead203cc9c1ac470c12a0c152a6c7092e79031262c82a3048d1e1624e1c12818941430d9f444569462686864cbc7143c387972c34b2428446262848e253234d2b288570d1e292952880d0c12758911c710913cb4b09428941b16192a32c9149228a4896506108b5c68688 0 (by decide +kernel) 99
private theorem h125 : ¬Fits 99 0x7affffffffffffffffffffe40 0xdddd800000000000000000000 0xa54a000000000000000000000 0x80000000000000000000000a0 := by
  exact walk_sound 90 _ _ _ _ 0x293240e221834ba32055712182cc952074d111c78d103a90ba56038609 0 (by decide +kernel) 99
private theorem h126 : ¬Fits 99 0x7affffffffffffffffffffe40 0xdd80000000000000000000000 0xa5ef4a0000000000000000000 0x80000000000000000000000a0 := by
  exact walk_sound 90 _ _ _ _ 0x29364ce9e5e3050d58789ab2430f1c543850b3464612545899e5480e21607869a342c60e0c70e0e226550d1e50da44280b972a4129420748953444a222c34709 0 (by decide +kernel) 99
private theorem h127 : ¬Fits 99 0x7affffffffffffffffffffe40 0xdd80000000000000000000000 0xa54a000000000000000000000 0x80800000000000000000000a0 := by
  exact walk_sound 90 _ _ _ _ 0x2a545888b546cc1e20306ab1c50e0b36ac91014b09163c34cac223cf19543c81b563160d16284a83634d9b1438a9b227988f1a2d0922e6980d1e7988d32b93a21838486 0 (by decide +kernel) 99
private theorem h128 : ¬Fits 99 0x7afffffffffffffffffffff40 0xdd80000000000000000000000 0xa54a000000000000000000000 0x80000000000000000000000a0 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h125
  · intro e0 bit; exact h126
  · intro e0 e1 bit; exact h127
private theorem h129 : ¬Fits 99 0x7afffffffffffffffffffffc0 0xdd80000000000000000000000 0xa500000000000000000000000 0x80000000000000000000000a0 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h124
  · intro e0 bit; exact h128
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h130 : ¬Fits 99 0x7efffffffffffffffffffffc0 0xdd80000000000000000000000 0xa500000000000000000000000 0x8000000000000000000000080 := by
  apply split (p:=94) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h129
private theorem h131 : ¬Fits 99 0x7ffffffffffffffffffffffc0 0xdd80000000000000000000000 0xa500000000000000000000000 0x8000000000000000000000000 := by
  apply split (p:=92) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h130
private theorem h132 : ¬Fits 99 0x7bffffffffffffffffffffec0 0xdddd800000000000000000000 0xa000000000000000000000028 0x8400000000000000000000000 := by
  exact walk_sound 92 _ _ _ _ 0x6571920650131490d943cb86120e58e8a3c4088c32b89b0203849220b51192218f1c3a1c6201e54d8e34c4a86145cc902cc078732c098c3a59413147d892565430d3664a1936a4d116060ea1367cb0b 0 (by decide +kernel) 99
private theorem h133 : ¬Fits 99 0x7b7fffffffffffffffffffe40 0xddbb000000000000000000000 0xa0a0000000000000000000028 0x8400000000000000000000108 := by
  exact walk_sound 90 _ _ _ _ 0x756253a3911624758111e2551b2c792941e316162670a0d126d80b30b88891ea0d96445888f2640da2606060a 0 (by decide +kernel) 99
private theorem h134 : ¬Fits 99 0x7b7fffffffffffffffffffe40 0xdd80000000000000000000000 0xa1e1400000000000000000028 0x8400000000000000000000108 := by
  exact walk_sound 90 _ _ _ _ 0xa4c1130909a1602c48e3050b165c447b1123862c36787a1564069954495a95c88913627848e5c8099a363470c5cc0f0d623ca9e3a384964038b2d1e4460a 0 (by decide +kernel) 99
private theorem h135 : ¬Fits 99 0x7b7fffffffffffffffffffe40 0xdd80000000000000000000000 0xa0a0000000000000000000028 0x850800000000000000000010a := by
  exact walk_sound 90 _ _ _ _ 0xbcd1a2270f0b28bd61c167ce1a1a398a02070925263860a587881834407ae2254f0b36ac88f14b890b1c7c8182a7068b147d793181951c1a7c7a622589ac283c51a3838c9c1c7558f1418e2d42645992c48b28242d0b11c18617442d0ae163d1225860609 0 (by decide +kernel) 99
private theorem h136 : ¬Fits 99 0x7b7fffffffffffffffffffec0 0xdd80000000000000000000000 0xa0a0000000000000000000028 0x8400000000000000000000108 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h133
  · intro e0 bit; exact h134
  · intro e0 e1 bit; exact h135
private theorem h137 : ¬Fits 99 0x7bffffffffffffffffffffec0 0xdd80000000000000000000000 0xa0a0000000000000000000028 0x8400000000000000000000000 := by
  apply split (p:=91) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h136
private theorem h138 : ¬Fits 99 0x7bffffffffffffffffffffec0 0xdd80000000000000000000000 0xa000000000000000000000028 0x8484000000000000000000000 := by
  exact walk_sound 92 _ _ _ _ 0x46a89902a5d59b2470e8738603891a90b172a90b8f22ac8191ab8c1118c4e0e3230c89202959f1e60c10147c7b026303985c708973e4051b3434ba1264460b5e646af3030f94241c72b323cc2b20444a53644828244ce1844586303234586 0 (by decide +kernel) 99
private theorem h139 : ¬Fits 99 0x7bfffffffffffffffffffffc0 0xdd80000000000000000000000 0xa000000000000000000000028 0x8400000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h132
  · intro e0 bit; exact h137
  · intro e0 e1 bit; exact h138
private theorem h140 : ¬Fits 99 0x7ffffffffffffffffffffffc0 0xdd80000000000000000000000 0xa000000000000000000000000 0x8400000000000000000000000 := by
  apply split (p:=94) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h139
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h141 : ¬Fits 99 0x7ffffffffffffffffffffffe0 0xdd80000000000000000000000 0xa000000000000000000000000 0x8000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h123
  · intro e0 bit; exact h131
  · intro e0 e1 bit; exact h140
private theorem h142 : ¬Fits 99 0x75fffffffffffffffffffff20 0xdbf6c00000000000000000000 0xaa00000000000000000000000 0x8000000000000000000000050 := by
  exact walk_sound 91 _ _ _ _ 0x626079a422881f2250e8d3c3929518284193420e9c1a31018102980c1c251192660d8c146d7122058e113c7c81f2e9070a109d631262429a18b0f0e5454b8d52b4e266020d95603869132a4e1f2c70623286942d1c40ead387cf2c30586a93465526328090b 0 (by decide +kernel) 99
private theorem h143 : ¬Fits 99 0x75fffffffffffffffffffff20 0xdb60000000000000000000000 0xab54000000000000000000000 0x8000000000000000000000050 := by
  exact walk_sound 91 _ _ _ _ 0x566899d3a347992c2cc2c223c6303c48d192230f0e286c7a3623c605105ce1236b878c585d52a40a8b992084b94407c8ac3e50f961e2c5185a587a2283c9985040eb018c05883a5d093204909832890af1628689 0 (by decide +kernel) 99
private theorem h144 : ¬Fits 99 0x74fffffffffffffffffffff00 0xdffb000000000000000000000 0xaa000000000000000000000aa 0x8100000000000000000000050 := by
  exact walk_sound 89 _ _ _ _ 0x8169b30246993c24b3020307a1347869b247ca0c1484e0e3cc478d122d5aa6264d8f1498b983e34e0b1230e191a5d88d166d70d602860e3a48a211e69813187c797347c60a3e7d80f163509d6080808 0 (by decide +kernel) 99
private theorem h145 : ¬Fits 99 0x74fffffffffffffffffffff00 0xdb60000000000000000000000 0xaa000000000000000000000aa 0x8508000000000000000000052 := by
  exact walk_sound 89 _ _ _ _ 0x5a6500c5a78a2a3a34d17243ca2c3a3cc99242c530586c58c2c6c7975e4058e525891a564471f36a098e162949e2264b11147100a38c490e162561a1a7059d56447a028a098f30a482b182c4a92c5052e2840d9f123ce9f12718901a2cb1c16517921e690af3630508 0 (by decide +kernel) 99
private theorem h146 : ¬Fits 99 0x74fffffffffffffffffffff20 0xdb60000000000000000000000 0xaa000000000000000000000aa 0x8100000000000000000000050 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h144
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h145
private theorem h147 : ¬Fits 99 0x75fffffffffffffffffffff20 0xdb60000000000000000000000 0xaa00000000000000000000000 0x8100000000000000000000050 := by
  apply split (p:=92) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h146
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h148 : ¬Fits 99 0x75fffffffffffffffffffffa0 0xdb60000000000000000000000 0xaa00000000000000000000000 0x8000000000000000000000050 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h142
  · intro e0 bit; exact h143
  · intro e0 e1 bit; exact h147
private theorem h149 : ¬Fits 99 0x77fffffffffffffffffffffa0 0xdb60000000000000000000000 0xaa00000000000000000000000 0x8000000000000000000000010 := by
  apply split (p:=93) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h148
private theorem h150 : ¬Fits 99 0x77ffffffffffffffffffffea0 0xd8d8000000000000000000000 0xaaa8000000000000000000000 0x8000000000000000000000010 := by
  exact walk_sound 92 _ _ _ _ 0x132d3e54e975c3c68b0a1d19528a0e183850b9d1e2d09c0eb57a1405129b386d8141424d1e1a6551216a8f2f1c2959f36b858d0a6968d6038f18568428a0e84697383c9972a5d1151a2cca02eb4b0f2a4cfa52e2848c 0 (by decide +kernel) 99
private theorem h151 : ¬Fits 99 0x77ffffffffffffffffffffea0 0xd800000000000000000000000 0xaaaaa80000000000000000000 0x8000000000000000000000010 := by
  exact walk_sound 92 _ _ _ _ 0x1497267129416a4e975e60689387479c5e3c68c5c595872cbcd0f2694491563d7953e251a23cbc298322c3a94c4cc9c5e6540c12b82894a2d3292444a10 0 (by decide +kernel) 99
private theorem h152 : ¬Fits 99 0x77ffffffffffffffffffffea0 0xd800000000000000000000000 0xaaa8000000000000000000000 0x8080000000000000000000010 := by
  exact walk_sound 92 _ _ _ _ 0x305e34b9d1c2d7201a68e9216312982468f8b1468d8a30bc88b1c257171c8881c342d08d3c585891474f8b3e390161624cab5e2c7175e3448a181d79f206118b1c3cc11386c80e1265009406458a2ab88b11638617464d02f2830e2e388171c28b8a921278e8e2eb09891640385 0 (by decide +kernel) 99
private theorem h153 : ¬Fits 99 0x77fffffffffffffffffffffa0 0xd800000000000000000000000 0xaaa8000000000000000000000 0x8000000000000000000000010 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h150
  · intro e0 bit; exact h151
  · intro e0 e1 bit; exact h152
private theorem h154 : ¬Fits 99 0x75fffffffffffffffffffff00 0xd9b000000000000000000006c 0xaf50000000000000000000000 0x8200000000000000000000010 := by
  exact walk_sound 90 _ _ _ _ 0x52609983a3461b3abc7911268e0c3abc88840bcc1e5e60698303848f5e707952e5041d3e20ba4223860a5048a1630286193830bab24286af4634c272c40d9b147d50f1820c191c5d70c1475591107cf8830c480c1c5ceae343448b 0 (by decide +kernel) 99
private theorem h155 : ¬Fits 99 0x75fffffffffffffffffffff00 0xd80000000000000000000006c 0xaf5ea00000000000000000000 0x8200000000000000000000010 := by
  exact walk_sound 90 _ _ _ _ 0x90991403d29f2ca480b1a90b151e7c5205e44708387851a38b448f42bd01c627c8a3204cbb1243c40d5ec0f2020acb93386090d12bcf913a2cc0e127d6b0242050c 0 (by decide +kernel) 99
private theorem h156 : ¬Fits 99 0x75fffffffffffffffffffff00 0xd80000000000000000000006c 0xaf50000000000000000000000 0x8304000000000000000000010 := by
  exact walk_sound 90 _ _ _ _ 0x179d185cf8b2a98d12445c60d505499c2029197246900b1c6ce0b2894a8e14210932284a8f1c750882ebc80b146d08f2aa480a3c9c7b0143462c627c78d3029512227481b604451d2eac78c44794971a20589 0 (by decide +kernel) 99
private theorem h157 : ¬Fits 99 0x75fffffffffffffffffffff80 0xd80000000000000000000006c 0xaf50000000000000000000000 0x8200000000000000000000010 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h154
  · intro e0 bit; exact h155
  · intro e0 e1 bit; exact h156
private theorem h158 : ¬Fits 99 0x75fffffffffffffffffffff00 0xd9b000000000000000000006c 0xaa00000000000000000000000 0x8610000000000000000000010 := by
  exact walk_sound 90 _ _ _ _ 0x2f4e6482f2e4852d3a3c6a8323d39f1a90d13366060d10b8b943a6060d3c7851c5e486081681012307450d2074aa1283c71e26c478d267091b2aa4908146cdac4244589 0 (by decide +kernel) 99
private theorem h159 : ¬Fits 99 0x75fffffffffffffffffffff00 0xd80000000000000000000006c 0xab54000000000000000000000 0x8610000000000000000000010 := by
  exact walk_sound 90 _ _ _ _ 0xc56b138386a32a50aae223c6222648f9f1240f2e24305293c40b1b2230d1f18597141a24d9d12617121a697213a2c508 0 (by decide +kernel) 99
private theorem h160 : ¬Fits 99 0x75fffffffffffffffffffff00 0xd80000000000000000000006c 0xaa00000000000000000000000 0x871c200000000000000000010 := by
  exact walk_sound 90 _ _ _ _ 0x2f2e5cab01c48c215c8079c3e28d9b22205ad3640d1528390942a55411242062e3a38c1e183d799207d5141c2139a24614912064e8b44b888f1029727303c52f323c6b1383cc2a22405af304ce311c3cd2218697922028409 0 (by decide +kernel) 99
private theorem h161 : ¬Fits 99 0x75fffffffffffffffffffff80 0xd80000000000000000000006c 0xaa00000000000000000000000 0x8610000000000000000000010 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h158
  · intro e0 bit; exact h159
  · intro e0 e1 bit; exact h160
private theorem h162 : ¬Fits 99 0x75fffffffffffffffffffffa0 0xd80000000000000000000006c 0xaa00000000000000000000000 0x8200000000000000000000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h157
  · intro e0 e1 bit; exact h161
private theorem h163 : ¬Fits 99 0x77fffffffffffffffffffffa0 0xd800000000000000000000000 0xaa00000000000000000000000 0x8200000000000000000000010 := by
  apply split (p:=93) (by decide)
  · intro bit; exact h162
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h164 : ¬Fits 99 0x77fffffffffffffffffffffe0 0xd800000000000000000000000 0xaa00000000000000000000000 0x8000000000000000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h149
  · intro e0 bit; exact h153
  · intro e0 e1 bit; exact h163
private theorem h165 : ¬Fits 99 0x7ffffffffffffffffffffffe0 0xd800000000000000000000000 0xaa00000000000000000000000 0x8000000000000000000000000 := by
  apply split (p:=95) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h164
private theorem h166 : ¬Fits 99 0x77ffffffffffffffffffffb80 0xdffffec000000000000000000 0xa000000000000000000000014 0x8800000000000000000000000 := by
  exact walk_sound 91 _ _ _ _ 0x10469d0982058f9a4a5890f4ea4a9a1c58da258488214a78798387d014 0 (by decide +kernel) 99
private theorem h167 : ¬Fits 99 0x77ffffffffffffffffffffb80 0xdffb000000000000000000000 0xa028000000000000000000014 0x8800000000000000000000000 := by
  exact walk_sound 91 _ _ _ _ 0x74e1d4ea4ba6308520716b559b20509082674e272080a121c757311a48d234a614941c54e1a3054d1e5a5840c 0 (by decide +kernel) 99
private theorem h168 : ¬Fits 99 0x77ffffffffffffffffffffb80 0xdffb000000000000000000000 0xa000000000000000000000014 0x8822000000000000000000000 := by
  exact walk_sound 91 _ _ _ _ 0x10a960c480f3298d1b2a7129c20392b062bcca0307cd1228406172c9d69b4e3892120bcc145e84b192c409a02668a154438608 0 (by decide +kernel) 99
private theorem h169 : ¬Fits 99 0x77fffffffffffffffffffff80 0xdffb000000000000000000000 0xa000000000000000000000014 0x8800000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h166
  · intro e0 bit; exact h167
  · intro e0 e1 bit; exact h168
private theorem h170 : ¬Fits 99 0x757fffffffffffffffffffe80 0xdedec00000000000000000000 0xa280000000000000000000014 0x8800000000000000000000154 := by
  exact walk_sound 89 _ _ _ _ 0x548889c3c3c69b3448daf282872d3648eb02030c903038d98528c68b0e397254444e9914592141c30c303054e2d22343a160c50ab2050a9c56505132c7091f5a4061d60bd39c28c519a2e8159620287963c4ca184670709 0 (by decide +kernel) 99
private theorem h171 : ¬Fits 99 0x757fffffffffffffffffffe80 0xdec0000000000000000000000 0xa2a2800000000000000000014 0x8800000000000000000000154 := by
  exact walk_sound 89 _ _ _ _ 0x2e3e40d9b282d6162454a940e64b10187c82b281cba91eb438d16255981a5cd0e1674d0e38b078b1238e16424582f56750182a8d59b4448fa86268a0c26955974038ba44a6891b4434a123ab8c27183880a 0 (by decide +kernel) 99
private theorem h172 : ¬Fits 99 0x757ffffffffffffffffffff80 0xdec0000000000000000000000 0xa280000000000000000000014 0x8800000000000000000000154 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h170
  · intro e0 bit; exact h171
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h173 : ¬Fits 99 0x777ffffffffffffffffffff80 0xdec0000000000000000000000 0xa280000000000000000000014 0x8800000000000000000000110 := by
  apply split (p:=93) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h172
private theorem h174 : ¬Fits 99 0x77fffffffffffffffffffff80 0xdec0000000000000000000000 0xa280000000000000000000014 0x8800000000000000000000000 := by
  apply split (p:=91) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h173
private theorem h175 : ¬Fits 99 0x75ffffffffffffffffffffd80 0xdeef600000000000000000000 0xa000000000000000000000054 0x8a20000000000000000000000 := by
  exact walk_sound 90 _ _ _ _ 0x3c8a75665212165cf2d3830ba25e70ea24e486103e803ab5e7c9184a8cd2058486153070c973870b1f5268508 0 (by decide +kernel) 99
private theorem h176 : ¬Fits 99 0x75ffffffffffffffffffffd80 0xdec0000000000000000000000 0xa050000000000000000000054 0x8a20000000000000000000000 := by
  exact walk_sound 90 _ _ _ _ 0x1499386d59f221ca9f1a70c0d1ea0a962ebc78d16b908d30c480f5e507293a34eae1c2c3a940b880b14c4c0b446458f347c799522c88d566059d1aa8f19524c58c363549416a582a1a5510b1e283ab384559e2abca0b1ab4d9e1e6d712182971e36b880e62697123a5d71f142c388 0 (by decide +kernel) 99
private theorem h177 : ¬Fits 99 0x75ffffffffffffffffffffd80 0xdec0000000000000000000000 0xa000000000000000000000054 0x8a65100000000000000000000 := by
  exact walk_sound 90 _ _ _ _ 0x2f60a4e1330786ae324092b545488a1464f1018a8d943c6870f10b4e92366890e1694d8f327480d4038c0e3e6480b4a5cb143448517385d293222c407 0 (by decide +kernel) 99
private theorem h178 : ¬Fits 99 0x75fffffffffffffffffffff80 0xdec0000000000000000000000 0xa000000000000000000000054 0x8a20000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h175
  · intro e0 bit; exact h176
  · intro e0 e1 bit; exact h177
private theorem h179 : ¬Fits 99 0x77fffffffffffffffffffff80 0xdec0000000000000000000000 0xa000000000000000000000014 0x8a20000000000000000000000 := by
  apply split (p:=93) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h178
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h180 : ¬Fits 99 0x77fffffffffffffffffffffc0 0xdec0000000000000000000000 0xa000000000000000000000014 0x8800000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h169
  · intro e0 bit; exact h174
  · intro e0 e1 bit; exact h179
private theorem h181 : ¬Fits 99 0x76fffffffffffffffffffff00 0xdbf6c00000000000000000000 0xa500000000000000000000014 0x8800000000000000000000088 := by
  exact walk_sound 90 _ _ _ _ 0xc4d8e624479d142cd981c5d8131631091287061a5c4c51d24a4a0a3e614a11a2c42f606cd8c1cc07172a9ca0d16b8b9538c068b38bc80c147069a427041b5c407ad383cba8263901d5e84909 0 (by decide +kernel) 99
private theorem h182 : ¬Fits 99 0x76fffffffffffffffffffff00 0xd9b0000000000000000000000 0xa794000000000000000000014 0x8800000000000000000000088 := by
  exact walk_sound 90 _ _ _ _ 0x3d3926078c252c48e1712385273244c162230d9d2058f951e2859e587499c4238bac1e2461b52bc689346c896484c7211c604ae1a28588 0 (by decide +kernel) 99
private theorem h183 : ¬Fits 99 0x76fffffffffffffffffffff00 0xd9b0000000000000000000000 0xa500000000000000000000014 0x8a2000000000000000000008a := by
  exact walk_sound 90 _ _ _ _ 0x2d4e4c91e1658c8c2264e1360b8e8e364d88f1a2c4ad3e3cd1b2030e1c3a30f31202c48a587889a363069b3634e301e2c4993234eae1840c9b1c7578e125cdad3c3c508 0 (by decide +kernel) 99
private theorem h184 : ¬Fits 99 0x76fffffffffffffffffffff40 0xd9b0000000000000000000000 0xa500000000000000000000014 0x8800000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h181
  · intro e0 bit; exact h182
  · intro e0 e1 bit; exact h183
private theorem h185 : ¬Fits 99 0x77fffffffffffffffffffff40 0xd9b0000000000000000000000 0xa500000000000000000000014 0x8800000000000000000000000 := by
  apply split (p:=92) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h184
private theorem h186 : ¬Fits 99 0x77fffffffffffffffffffff40 0xd800000000000000000000000 0xa54a000000000000000000014 0x8800000000000000000000000 := by
  exact walk_sound 92 _ _ _ _ 0x7d697363c72b384cdae20286ae384cc1e202cc9b1c657121628322343cf113c711121c28c9c227cb8d32b901d182c4a2324ce1a1838d9f16809901418c191c7d78b0c551145e2860d1e44b224e4499b2cbd72d6090c9830bc79028b12981e29894227458c6038a9b384901d34849100c344994e416982a98b103e3c59f205d10d36bc88b187171e1c7c72428286ad2a5489a542d68a1c30488 0 (by decide +kernel) 99
private theorem h187 : ¬Fits 99 0x77fffffffffffffffffffff40 0xd800000000000000000000000 0xa500000000000000000000014 0x8910000000000000000000000 := by
  exact walk_sound 92 _ _ _ _ 0x233a790314644d1a1a318172848f0c3668614624c48b20b8f105e6ca175c4860b58649164a508193438c2e2030409586061238445ae364cf31202472d364110f424870c347871d5430889102962f5c7c69a1860e8c386860d16a0c1138b890e2e588165c487091444b14445890f34846195c406892e686194a4471c5c4ce991628406 0 (by decide +kernel) 99
private theorem h188 : ¬Fits 99 0x77fffffffffffffffffffffc0 0xd800000000000000000000000 0xa500000000000000000000014 0x8800000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h185
  · intro e0 bit; exact h186
  · intro e0 e1 bit; exact h187
private theorem h189 : ¬Fits 99 0x77ffffffffffffffffffffdc0 0xd86c000000000000000000000 0xa000000000000000000000014 0x8c40000000000000000000000 := by
  exact walk_sound 92 _ _ _ _ 0x31444c90b326c88d22bd00f40411141a2c4223650c1a1e450b022792901c305252e4d01a243cc992068e2f1e28593363cb9b1e38d211c7d78f1a2cc17225959218816901670b8c32706ae281852e4040c292434dac3818e9f26ac906165ce8b2a9c58c148d0ab3e3c407 0 (by decide +kernel) 99
private theorem h190 : ¬Fits 99 0x77ffffffffffffffffffffdc0 0xd800000000000000000000000 0xa050000000000000000000014 0x8c40000000000000000000000 := by
  exact walk_sound 92 _ _ _ _ 0x40a0c2f60b8f910e74895427080b626889b2494b0d1e297222440f9c464870d6264a1c304461d3cb078e0e2171d207900c269c90e1ab8f8e3664d8b1870c0e32b880b141d1982c64e871848e9d464880b32c48ae5e6079d185161a1ab0e9016c4f9232a490d1c28406 0 (by decide +kernel) 99
private theorem h191 : ¬Fits 99 0x77ffffffffffffffffffffdc0 0xd800000000000000000000000 0xa000000000000000000000014 0x8c46200000000000000000000 := by
  exact walk_sound 92 _ _ _ _ 0x494ae586571a3084f8b0e54cae346cdaa383ce1a145980a1834c1c1e7d612146978d2ebc68a182cb2f4240d93223cd9c1a74d2e164060e 0 (by decide +kernel) 99
private theorem h192 : ¬Fits 99 0x77fffffffffffffffffffffc0 0xd800000000000000000000000 0xa000000000000000000000014 0x8c40000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h189
  · intro e0 bit; exact h190
  · intro e0 e1 bit; exact h191
private theorem h193 : ¬Fits 99 0x77fffffffffffffffffffffe0 0xd800000000000000000000000 0xa000000000000000000000014 0x8800000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h180
  · intro e0 bit; exact h188
  · intro e0 e1 bit; exact h192
private theorem h194 : ¬Fits 99 0x7ffffffffffffffffffffffe0 0xd800000000000000000000000 0xa000000000000000000000000 0x8800000000000000000000000 := by
  apply split (p:=95) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h193
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h195 : ¬Fits 99 0x7fffffffffffffffffffffff0 0xd800000000000000000000000 0xa000000000000000000000000 0x8000000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h141
  · intro e0 bit; exact h165
  · intro e0 e1 bit; exact h194
private theorem h196 : ¬Fits 99 0x7bfffffffffffffffffffff10 0xc79e300000000000000000000 0xb400000000000000000000000 0x8000000000000000000000020 := by
  exact walk_sound 92 _ _ _ _ 0xbcb0c3c4cf1f20597932239619227d514245cf985a4d69912212951a78d8d2668c123ec44994e5868e3a6d7152874c173028c245ac46092c8c8204e4099322a4b20486c70b 0 (by decide +kernel) 99
private theorem h197 : ¬Fits 99 0x7bfffffffffffffffffffff10 0xc718000000000000000000000 0xb568000000000000000000000 0x8000000000000000000000020 := by
  exact walk_sound 92 _ _ _ _ 0x2a6d8102eb07301a78e18421181e1c6c68b106550f4c84b2e385c59d2c54f943044e182a284a660647165050788088c9133c34e9c24b898b2a5899340586a1544cea7302848c 0 (by decide +kernel) 99
private theorem h198 : ¬Fits 99 0x7bfffffffffffffffffffff10 0xc718000000000000000000000 0xb400000000000000000000000 0x8100000000000000000000020 := by
  exact walk_sound 92 _ _ _ _ 0xb8e8e282cb1b1e31718266cc8e1a2979a246d8901a68e1242b880d1425195227481f408488e1e5d08c2abc98d368579c162442f3838e201c311122a6090e2220f9432617921c74f311c345b02e2cf1f1a3d51a227588a2020d9520597901e58d1914bc70b18a8c10426078a3a706195e4450b5448818583889b6244daf242c41f6054b2f3434484 0 (by decide +kernel) 99
private theorem h199 : ¬Fits 99 0x7bfffffffffffffffffffff90 0xc718000000000000000000000 0xb400000000000000000000000 0x8000000000000000000000020 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h196
  · intro e0 bit; exact h197
  · intro e0 e1 bit; exact h198
private theorem h200 : ¬Fits 99 0x79ffffffffffffffffffffe90 0xc6c6000000000000000000000 0xb6d0000000000000000000000 0x8000000000000000000000060 := by
  exact walk_sound 91 _ _ _ _ 0x3008c18101e345205c80d8d3a64f9116c510f3aa47941cacb94365460f565c91d58306875c6079d323861d1874b120e28d912c747a328b498d44c461f263168d0e88d11585d4a9403c589 0 (by decide +kernel) 99
private theorem h201 : ¬Fits 99 0x79ffffffffffffffffffffe90 0xc600000000000000000000000 0xb6f6d00000000000000000000 0x8000000000000000000000060 := by
  exact walk_sound 91 _ _ _ _ 0x20a8f92327c78e4244a133e2892e262c3983c40e941c3cb1e5c44c1c145c38c207561d166d6101860e253c756182e44e984cbd08e5c851315e3898d 0 (by decide +kernel) 99
private theorem h202 : ¬Fits 99 0x79ffffffffffffffffffffe90 0xc600000000000000000000000 0xb6d0000000000000000000000 0x8080000000000000000000060 := by
  exact walk_sound 91 _ _ _ _ 0xb0c993e8079542305ab343ce211a3822c304cf0b6074e301c306a95ea0c9318a8f91366480b306471f583458c08256162870d8e24686183c2d1b018382313878e0d266580f1c25394524d78d1628d29382d01e1e44d9b166ce1b1a10bae20b978d123121c32c0b8f36b8ea0586061244588945c7c79a343482e284d11e1a6d68f182c507 0 (by decide +kernel) 99
private theorem h203 : ¬Fits 99 0x79fffffffffffffffffffff90 0xc600000000000000000000000 0xb6d0000000000000000000000 0x8000000000000000000000060 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h200
  · intro e0 bit; exact h201
  · intro e0 e1 bit; exact h202
private theorem h204 : ¬Fits 99 0x7bfffffffffffffffffffff90 0xc600000000000000000000000 0xb6d0000000000000000000000 0x8000000000000000000000020 := by
  apply split (p:=93) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h203
private theorem h205 : ¬Fits 99 0x79fffffffffffffffffffff00 0xcffcc00000000000000000000 0xb40000000000000000000005a 0x8200000000000000000000020 := by
  exact walk_sound 90 _ _ _ _ 0xeab3644d99207cd0d1228c1c1e6cb0f124cf0e603c40c36b101c2070f14624478d56609944e4879b403163120205191ec4b183828eb1183901e627c90b 0 (by decide +kernel) 99
private theorem h206 : ¬Fits 99 0x79fffffffffffffffffffff00 0xce60000000000000000000000 0xb56800000000000000000005a 0x8200000000000000000000020 := by
  exact walk_sound 90 _ _ _ _ 0x1a3c2cf28223491a5e78c212058c15283c623304cf981630c931e7189016344af305101a1834c1d227980f1a20e192078e1d166c8a1242c41a563ceb1283048a 0 (by decide +kernel) 99
private theorem h207 : ¬Fits 99 0x79fffffffffffffffffffff00 0xce60000000000000000000000 0xb40000000000000000000005a 0x8304000000000000000000020 := by
  exact walk_sound 90 _ _ _ _ 0x5cb0e0b586488f626c8af3844cb1283048e2e6459f2c2c60d62707a8346888b5438b9156587993040ba82230589626889e362459e3424daf242c60a523cb283a30e1c564460e2a28d1a1c5d5101655510543462830505095e54719304c79a1a6c61b603c48a306c71b623861c623d8af1a28588 0 (by decide +kernel) 99
private theorem h208 : ¬Fits 99 0x79fffffffffffffffffffff80 0xce60000000000000000000000 0xb40000000000000000000005a 0x8200000000000000000000020 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h205
  · intro e0 bit; exact h206
  · intro e0 e1 bit; exact h207
private theorem h209 : ¬Fits 99 0x79ffffffffffffffffffffb80 0xc631800000000000000000000 0xb40000000000000000000005a 0x8a20000000000000000000022 := by
  exact walk_sound 90 _ _ _ _ 0xb8c0d307488e346c71c5c4048c3a3ca9d167588e1868d1036b870f122139726709901c5ce903ab880d1260d0f32646175c3882c6250407 0 (by decide +kernel) 99
private theorem h210 : ¬Fits 99 0x79ffffffffffffffffffffb80 0xc600000000000000000000000 0xb42d00000000000000000005a 0x8a20000000000000000000022 := by
  exact walk_sound 90 _ _ _ _ 0xd5ebcc1018bcd92422ce95182072c2e4879e207d08836b898e181d79a227900b0e68c8c369488d10718303a34bad342cf9a0e40b1a16517121e20709 0 (by decide +kernel) 99
private theorem h211 : ¬Fits 99 0x79ffffffffffffffffffffb80 0xc600000000000000000000000 0xb40000000000000000000005a 0x8a22880000000000000000022 := by
  exact walk_sound 90 _ _ _ _ 0x990213884c91326458f627881f1e3571d246cd12107ccb0221ce180e65613102469d567481c324459c3a1cea5243c48e 0 (by decide +kernel) 99
private theorem h212 : ¬Fits 99 0x79fffffffffffffffffffff80 0xc600000000000000000000000 0xb40000000000000000000005a 0x8a20000000000000000000022 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h209
  · intro e0 bit; exact h210
  · intro e0 e1 bit; exact h211
private theorem h213 : ¬Fits 99 0x79fffffffffffffffffffff90 0xc600000000000000000000000 0xb40000000000000000000005a 0x8200000000000000000000020 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h208
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h212
private theorem h214 : ¬Fits 99 0x7bfffffffffffffffffffff90 0xc600000000000000000000000 0xb400000000000000000000000 0x8200000000000000000000020 := by
  apply split (p:=93) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h213
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h215 : ¬Fits 99 0x7bfffffffffffffffffffffd0 0xc600000000000000000000000 0xb400000000000000000000000 0x8000000000000000000000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h199
  · intro e0 bit; exact h204
  · intro e0 e1 bit; exact h214
private theorem h216 : ¬Fits 99 0x7ffffffffffffffffffffffd0 0xc600000000000000000000000 0xb400000000000000000000000 0x8000000000000000000000000 := by
  apply split (p:=94) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h215
private theorem h217 : ¬Fits 99 0x7e7fffffffffffffffffffe50 0xc1c1800000000000000000000 0xb5a0000000000000000000000 0x8000000000000000000000180 := by
  exact walk_sound 91 _ _ _ _ 0x5ab0b91186cf0b28c090c1aacd913e350191a6d58c163822d3c6570c167cd8b603068a587091c423859f2ea4a0b18687262a3cda91cc458d1468e113cc4a0b244c71f40c4b0a08197931eb8f0f368098c3068caf28a50112064c92325950f2270f0d528188f3264d8f282d08444a58315e44509 0 (by decide +kernel) 99
private theorem h218 : ¬Fits 99 0x7e7fffffffffffffffffffe50 0xc180000000000000000000000 0xb5b5a00000000000000000000 0x8000000000000000000000180 := by
  exact walk_sound 91 _ _ _ _ 0xace8e4e849043648c0f165ca943ac0592186cd9a267169a3ab4a8e6084b061e44499323d21f167891a167d2931a3130f2c84f9e46c121d2aace14605d8201c70e95164cd9a4210ea9262c90a 0 (by decide +kernel) 99
private theorem h219 : ¬Fits 99 0x7e7ffffffffffffffffffff50 0xc180000000000000000000000 0xb5a0000000000000000000000 0x8000000000000000000000180 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h217
  · intro e0 bit; exact h218
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h220 : ¬Fits 99 0x7f7ffffffffffffffffffff50 0xc180000000000000000000000 0xb5a0000000000000000000000 0x8000000000000000000000100 := by
  apply split (p:=92) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h219
private theorem h221 : ¬Fits 99 0x7ffffffffffffffffffffff50 0xc180000000000000000000000 0xb5a0000000000000000000000 0x8000000000000000000000000 := by
  apply split (p:=91) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h220
private theorem h222 : ¬Fits 99 0x7ffffffffffffffffffffbf50 0xc003000000000000000000000 0xb5eb400000000000000000000 0x8000000000000000000000000 := by
  exact walk_sound 93 _ _ _ _ 0x46845256040b2324b8c1b202842c4230e1f16190a132c051a5ac4c984284c1932505095c1840412713972c7cf142c7cea252692144a4480f 0 (by decide +kernel) 99
private theorem h223 : ¬Fits 99 0x7ffffffffffffffffffffbf50 0xc000000000000000000000000 0xb5ebd7ad00000000000000000 0x8000000000000000000000000 := by
  exact walk_sound 93 _ _ _ _ 0x205c905095a550a620b051e5228f29566cb1158b57a8324942952b15b1428052c54103162ac580622486210820c90326952058a4e9c 0 (by decide +kernel) 99
private theorem h224 : ¬Fits 99 0x7ffffffffffffffffffffbf50 0xc000000000000000000000000 0xb5eb400000000000000000000 0x8002000000000000000000000 := by
  exact walk_sound 93 _ _ _ _ 0x605cc314898c0b301181332b94135c6820c3810d1d3cace8f2c7d22b428170a3aad41718250a60c50c16084480d 0 (by decide +kernel) 99
private theorem h225 : ¬Fits 99 0x7ffffffffffffffffffffff50 0xc000000000000000000000000 0xb5eb400000000000000000000 0x8000000000000000000000000 := by
  apply split (p:=14) (by decide)
  · intro bit; exact h222
  · intro e0 bit; exact h223
  · intro e0 e1 bit; exact h224
private theorem h226 : ¬Fits 99 0x7efffffffffffffffffffff10 0xc0000000000000000000000c0 0xb7f6800000000000000000000 0x8100000000000000000000000 := by
  exact walk_sound 92 _ _ _ _ 0x3ab0f903c590971c3cf982e7c71640797101e214972065498228d2245064c1e50789a23a7820b267cbb12634612347469e2264584287cc28282c61032b0f1c508481a342c88e5874a1f3a406302844ba028386a52840a971e44f1b18b180e1a10509 0 (by decide +kernel) 99
private theorem h227 : ¬Fits 99 0x7efffffffffffffffffffff10 0xc0000000000000000000000c0 0xb5a0000000000000000000000 0x8304000000000000000000000 := by
  exact walk_sound 92 _ _ _ _ 0x90b2c3038ba92a4cf8e5678e9052508a7344840f3c456943640e11545880f125949c20712a2302c89f3060c9236a87215a85415442468c4e54c1936444223440b2a222049c22a890958a188d18a0c101a80f0e2e3442a229980812305ae3834e182a3961c1a64c101281513182d6a81c607ac2c4111a1c30e915854709326471652404952ea4e8d162020a 0 (by decide +kernel) 99
private theorem h228 : ¬Fits 99 0x7efffffffffffffffffffff50 0xc0000000000000000000000c0 0xb5a0000000000000000000000 0x8100000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h226
  · intro e0 e1 bit; exact h227
private theorem h229 : ¬Fits 99 0x7ffffffffffffffffffffff50 0xc000000000000000000000000 0xb5a0000000000000000000000 0x8100000000000000000000000 := by
  apply split (p:=92) (by decide)
  · intro bit; exact h228
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h230 : ¬Fits 99 0x7ffffffffffffffffffffffd0 0xc000000000000000000000000 0xb5a0000000000000000000000 0x8000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h221
  · intro e0 bit; exact h225
  · intro e0 e1 bit; exact h229
private theorem h231 : ¬Fits 99 0x78fffffffffffffffffffff00 0xc386000000000000000000030 0xbf40000000000000000000000 0x84000000000000000000000c6 := by
  exact walk_sound 89 _ _ _ _ 0x5c6061432406aa38615921475513163982e32406b13440c2b262872b3845019222c7a0624850858509a2364059f30a888b1874f2b3830e311e344273048f1a1030ba9306d893102cd1d16716101c60c0c2ec49881e58fb03434509 0 (by decide +kernel) 99
private theorem h232 : ¬Fits 99 0x78fffffffffffffffffffff00 0xc300000000000000000000030 0xbf7e800000000000000000000 0x84000000000000000000000c6 := by
  exact walk_sound 89 _ _ _ _ 0x179c2068d0a165ce0a346c78b1874d0c3cc078a3a3cb0c603840d4a5089140310ab623869d5c7cf263644aa01484a24223458f52787951e48926223082e2c48a172434e2c2030589 0 (by decide +kernel) 99
private theorem h233 : ¬Fits 99 0x78fffffffffffffffffffff80 0xc300000000000000000000030 0xbf40000000000000000000000 0x84000000000000000000000c6 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h231
  · intro e0 bit; exact h232
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h234 : ¬Fits 99 0x7afffffffffffffffffffff80 0xc300000000000000000000030 0xbf40000000000000000000000 0x8400000000000000000000084 := by
  apply split (p:=93) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h233
private theorem h235 : ¬Fits 99 0x7bfffffffffffffffffffff80 0xc300000000000000000000030 0xbf40000000000000000000000 0x8400000000000000000000000 := by
  apply split (p:=92) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h234
private theorem h236 : ¬Fits 99 0x7bfffffffffffffffffffff80 0xc000000000000000000000030 0xbffd000000000000000000000 0x8400000000000000000000000 := by
  exact walk_sound 92 _ _ _ _ 0x1a62747221c69096201c61e245089c1858b921a2141a22757121a70c9342c078e129531232a0c133e650a04cb4f8f3ea4a90289ca1740688893a49391181cc1d1c8939118211273cb8d9a5e6c91b32688081a990902e748953438b2b1e343963a2092c1e1cd22247d6081a3058a 0 (by decide +kernel) 99
private theorem h237 : ¬Fits 99 0x79ffffffffffffffffffffd80 0xc060000000000000000000070 0xbf40000000000000000000000 0x8610000000000000000000000 := by
  exact walk_sound 90 _ _ _ _ 0x5cb4d8c3c28c1c184161b2674e1a222971d1a757911c2d41b3a3ceaf223169e2478d0e183ce2b383909b36b478a162140c327841d5e3479c40b091e18585ae586860a3c50c0f1435413347471b624468b526c8af363862a2e2951b188962e1e356181a68c8d1878b8e547469d30296b01e2c407 0 (by decide +kernel) 99
private theorem h238 : ¬Fits 99 0x79ffffffffffffffffffffd80 0xc000000000000000000000070 0xbf5fa00000000000000000000 0x8610000000000000000000000 := by
  exact walk_sound 90 _ _ _ _ 0x89011285c80d34417941c68f0e2898a8f3691491307058a 0 (by decide +kernel) 99
private theorem h239 : ¬Fits 99 0x79ffffffffffffffffffffd80 0xc000000000000000000000070 0xbf40000000000000000000000 0x8653080000000000000000000 := by
  exact walk_sound 90 _ _ _ _ 0x40c501034b4f1222ace90307080c4e7cc8b186571c163969c2070d101e1c696625481b422861b3a48c272828688 0 (by decide +kernel) 99
private theorem h240 : ¬Fits 99 0x79fffffffffffffffffffff80 0xc000000000000000000000070 0xbf40000000000000000000000 0x8610000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h237
  · intro e0 bit; exact h238
  · intro e0 e1 bit; exact h239
private theorem h241 : ¬Fits 99 0x7bfffffffffffffffffffff80 0xc000000000000000000000030 0xbf40000000000000000000000 0x8610000000000000000000000 := by
  apply split (p:=93) (by decide)
  · intro bit; exact h240
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h242 : ¬Fits 99 0x7bfffffffffffffffffffffc0 0xc000000000000000000000030 0xbf40000000000000000000000 0x8400000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h235
  · intro e0 bit; exact h236
  · intro e0 e1 bit; exact h241
private theorem h243 : ¬Fits 99 0x7bffffffffffffffffffffdc0 0xc060000000000000000000030 0xb400000000000000000000000 0x8c40000000000000000000000 := by
  exact walk_sound 92 _ _ _ _ 0x5c84f1f34bcb8e427058f10bd011624898e386469b268488d102c3ad3244e312038b981a68aab1a3cf18185d88f1a1c40a5cb8f0e2e74719244450c3670615544869d30346301c285a82c5101b202ce933e5078a485499b187092b22305ab3c7051d5848608485c71e3c2ce14162982e2234386 0 (by decide +kernel) 99
private theorem h244 : ¬Fits 99 0x7bffffffffffffffffffffdc0 0xc000000000000000000000030 0xb45a000000000000000000000 0x8c40000000000000000000000 := by
  exact walk_sound 92 _ _ _ _ 0x13181c60d111ab0a1236b890e14a481330b498f386489f604060b2a50e132874f1e2a308175a60d8a5ca4e10306490c2a8569c3058b121cc0b933ab4e8b0c78e8f2eacb0b0e28688 0 (by decide +kernel) 99
private theorem h245 : ¬Fits 99 0x7bffffffffffffffffffffdc0 0xc000000000000000000000030 0xb400000000000000000000000 0x8c46200000000000000000000 := by
  exact walk_sound 92 _ _ _ _ 0x6249952e227900f3c64c943654d195a687203a4079a4448b27244462c2c391152870a0f0e2cf1e2c9cd151884814228051c288098f1668d91346960f161c40d 0 (by decide +kernel) 99
private theorem h246 : ¬Fits 99 0x7bfffffffffffffffffffffc0 0xc000000000000000000000030 0xb400000000000000000000000 0x8c40000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h243
  · intro e0 bit; exact h244
  · intro e0 e1 bit; exact h245
private theorem h247 : ¬Fits 99 0x7bfffffffffffffffffffffd0 0xc000000000000000000000030 0xb400000000000000000000000 0x8400000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h242
  · intro e0 e1 bit; exact h246
private theorem h248 : ¬Fits 99 0x7ffffffffffffffffffffffd0 0xc000000000000000000000000 0xb400000000000000000000000 0x8400000000000000000000000 := by
  apply split (p:=94) (by decide)
  · intro bit; exact h247
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h249 : ¬Fits 99 0x7fffffffffffffffffffffff0 0xc000000000000000000000000 0xb400000000000000000000000 0x8000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h216
  · intro e0 bit; exact h230
  · intro e0 e1 bit; exact h248
private theorem h250 : ¬Fits 99 0x7ffffffffffffffffffffff80 0xcf79800000000000000000000 0xa000000000000000000000000 0x9000000000000000000000000 := by
  exact walk_sound 93 _ _ _ _ 0x1b5c708203a451961c34f102a7079f60447084454a18624079a2444d96282c414322c99f2c3551f448060a0e548302e7080d2c5ca17625468c3c54a1c206d7101c1d79c1e54b900e50d9c3c4c88a3e853292430cae26c4a0b1080aa224850311c451142274f87387460a32715ae1e3509f6280809 0 (by decide +kernel) 99
private theorem h251 : ¬Fits 99 0x7dfffffffffffffffffffff00 0xcffcc00000000000000000000 0xa280000000000000000000000 0x9000000000000000000000048 := by
  exact walk_sound 91 _ _ _ _ 0x12981cacb91128899832c490c146cd8e30c490a40b880b1a50f125a687ac24304a236245311c2d1912c68e0a1294f97444850c289cd9f5c68688 0 (by decide +kernel) 99
private theorem h252 : ¬Fits 99 0x7dfffffffffffffffffffff00 0xce60000000000000000000000 0xa3c5000000000000000000000 0x9000000000000000000000048 := by
  exact walk_sound 91 _ _ _ _ 0x5a6c99e58447213ea86905cc179c3e409263444c162830b18286549318205215e748172e48b9b1e285a03c3d1141c706ab1e28609 0 (by decide +kernel) 99
private theorem h253 : ¬Fits 99 0x7dfffffffffffffffffffff00 0xce60000000000000000000000 0xa280000000000000000000000 0x9120000000000000000000048 := by
  exact walk_sound 91 _ _ _ _ 0x2b2e6469c3a34a2f4048c9b2625596248069a324048b5a748a0363869c3a2cd2f203448a5e7079f322482d3a7849b583c60b347459d62386b12250f1d1a7988d127502c3030508 0 (by decide +kernel) 99
private theorem h254 : ¬Fits 99 0x7dfffffffffffffffffffff80 0xce60000000000000000000000 0xa280000000000000000000000 0x9000000000000000000000048 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h251
  · intro e0 bit; exact h252
  · intro e0 e1 bit; exact h253
private theorem h255 : ¬Fits 99 0x7ffffffffffffffffffffff80 0xce60000000000000000000000 0xa280000000000000000000000 0x9000000000000000000000000 := by
  apply split (p:=93) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h254
private theorem h256 : ¬Fits 99 0x7ffffffffffffffffffffff80 0xce60000000000000000000000 0xa000000000000000000000000 0x9240000000000000000000000 := by
  exact walk_sound 93 _ _ _ _ 0x12242270d1b4a688992a5060a42c0e90623cb164c4c60b12bd0903670d8c1e70e0c30b080e1620f915ca4f0e2c7871e2c3840b6248c223e2d03120345272a490ab1c452122c7568d1e84e0836a878c1478fa54040487 0 (by decide +kernel) 99
private theorem h257 : ¬Fits 99 0x7ffffffffffffffffffffffc0 0xce60000000000000000000000 0xa000000000000000000000000 0x9000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h250
  · intro e0 bit; exact h255
  · intro e0 e1 bit; exact h256
private theorem h258 : ¬Fits 99 0x7bfffffffffffffffffffff40 0xcd98000000000000000000000 0xa500000000000000000000000 0x9000000000000000000000024 := by
  exact walk_sound 92 _ _ _ _ 0x182e247480b6038d9314b4a133c38f2d243462e3248f8b323071a343502e1e305194034e2d2830f215a6858612c0b1928a8c1228a490e0c2cc1e4664e1e245108d164979e1c64c9016250112aa50093634f161238e9b1c6588d1e2862e3c44c99182579e2ac4a1116c491530b87113678618582c7090c7181d2078c22283089c3e492941c64d1240196ac5e4c688 0 (by decide +kernel) 99
private theorem h259 : ¬Fits 99 0x7bfffffffffffffffffffff40 0xcc00000000000000000000000 0xa54a000000000000000000000 0x9000000000000000000000024 := by
  exact walk_sound 92 _ _ _ _ 0x161c1cc1799202171c1c653122034b192280c8d1464f0d30a868f0c70b0e30b088a34bce1f18205b05e6479f2c84a0c1a70c8c34b478636c470d145cc18287442a56c1714305979b207ce9f3a286ad2c44d172634b1c1c591141e1840b5e6c69b36307252c44a952430c1520756910c2052b38489982c20f0e5e445191c60918583588e1818589 0 (by decide +kernel) 99
private theorem h260 : ¬Fits 99 0x7afffffffffffffffffffff00 0xcc000000000000000000000cc 0xa794000000000000000000000 0x9120000000000000000000024 := by
  exact walk_sound 90 _ _ _ _ 0x171434386b03838a9926246273844d9d1c2ce1f1661693203042d2a50f981a38f1e1e717921c20e9b1ec17ad3634e19242ca095a7882030a47091870c301e8cea9322c68a 0 (by decide +kernel) 99
private theorem h261 : ¬Fits 99 0x7afffffffffffffffffffff00 0xcc000000000000000000000cc 0xa500000000000000000000000 0x9364800000000000000000024 := by
  exact walk_sound 90 _ _ _ _ 0x30606892e3250b2d3e44d1e143181e18613941c216971a68d8c1cb0e8d36b4711102d7961a74f0c1ebce9234c098d14a8e123abc80c3ebc89a5e4078b102972c344072d324cab0263c62e3248a232c44d1e1c6568e2020589 0 (by decide +kernel) 99
private theorem h262 : ¬Fits 99 0x7afffffffffffffffffffff40 0xcc000000000000000000000cc 0xa500000000000000000000000 0x9120000000000000000000024 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h260
  · intro e0 e1 bit; exact h261
private theorem h263 : ¬Fits 99 0x7bfffffffffffffffffffff40 0xcc00000000000000000000000 0xa500000000000000000000000 0x9120000000000000000000024 := by
  apply split (p:=92) (by decide)
  · intro bit; exact h262
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h264 : ¬Fits 99 0x7bfffffffffffffffffffffc0 0xcc00000000000000000000000 0xa500000000000000000000000 0x9000000000000000000000024 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h258
  · intro e0 bit; exact h259
  · intro e0 e1 bit; exact h263
private theorem h265 : ¬Fits 99 0x7ffffffffffffffffffffffc0 0xcc00000000000000000000000 0xa500000000000000000000000 0x9000000000000000000000000 := by
  apply split (p:=94) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h264
private theorem h266 : ¬Fits 99 0x7bffffffffffffffffffffec0 0xcccc000000000000000000000 0xa000000000000000000000028 0x9480000000000000000000000 := by
  exact walk_sound 92 _ _ _ _ 0xc5595222d8971e3921a1634d8928707a140b87101480a943c44a912e614101a28d9658307925040f3018384875e6081c36247993e44ea724405ac3640e991e35619287958e201ce9b3c3cdad202d01556405982eb0f8c0e24d992a2caa6209d41126891ab4250506 0 (by decide +kernel) 99
private theorem h267 : ¬Fits 99 0x7bffffffffffffffffffffec0 0xcc00000000000000000000000 0xa0a0000000000000000000028 0x9480000000000000000000000 := by
  exact walk_sound 92 _ _ _ _ 0xb4f2036b4f8f385890d0cb4d92407060e423c91a1878618202c3095c7499a3a24eab221869e443caad223900c385c6985e38486162971d1c58d102a6c80b1830c1b1c78c8e0c6d02d222c49b4030d142038a3024b532e3a2c9ab3a44d191a5988e12307ac3a3cd1c1a78f9e3a2430b5858a19584859662558891c30507 0 (by decide +kernel) 99
private theorem h268 : ¬Fits 99 0x7bffffffffffffffffffffec0 0xcc00000000000000000000000 0xa000000000000000000000028 0x9494800000000000000000000 := by
  exact walk_sound 92 _ _ _ _ 0x3860b995040a1234507113264a165cbca8e1ab4c1338607871854e133aad70e22257182078d932274f91544871b5a38e2d1e2848c0cc4c8d608080e307469b5c3c60a545091b323c6163044e2c203848b 0 (by decide +kernel) 99
private theorem h269 : ¬Fits 99 0x7bfffffffffffffffffffffc0 0xcc00000000000000000000000 0xa000000000000000000000028 0x9480000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h266
  · intro e0 bit; exact h267
  · intro e0 e1 bit; exact h268
private theorem h270 : ¬Fits 99 0x7ffffffffffffffffffffffc0 0xcc00000000000000000000000 0xa000000000000000000000000 0x9480000000000000000000000 := by
  apply split (p:=94) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h269
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h271 : ¬Fits 99 0x7ffffffffffffffffffffffe0 0xcc00000000000000000000000 0xa000000000000000000000000 0x9000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h257
  · intro e0 bit; exact h265
  · intro e0 e1 bit; exact h270
private theorem h272 : ¬Fits 99 0x7dffffffffffffffffffffe20 0xc3c7860000000000000000000 0xaa00000000000000000000000 0x9000000000000000000000048 := by
  exact walk_sound 91 _ _ _ _ 0x2f344d0990a2cab1227970e0a3061c3828ba524ac58e12a4c923a70e891668c8b3ec480c1474d893ac478a40787b022597ae62c080d 0 (by decide +kernel) 99
private theorem h273 : ¬Fits 99 0x7dffffffffffffffffffffe20 0xc386000000000000000000000 0xaaaa000000000000000000000 0x9000000000000000000000048 := by
  exact walk_sound 91 _ _ _ _ 0x2f5e5490e4440a98343070a32587174e507913cc4809168cf102e5488f2a5ca154a4880a4e549914a4881b5e3502e1c2c485 0 (by decide +kernel) 99
private theorem h274 : ¬Fits 99 0x7dffffffffffffffffffffe20 0xc386000000000000000000000 0xaa00000000000000000000000 0x9090000000000000000000048 := by
  exact walk_sound 91 _ _ _ _ 0x5aa49911aacc8f367888918788154430a0e2a5d80f1824d1e1a613111e1452c3434b1e223929b1c74797584869c367051b5c3861c32b482e2e1448b 0 (by decide +kernel) 99
private theorem h275 : ¬Fits 99 0x7dfffffffffffffffffffff20 0xc386000000000000000000000 0xaa00000000000000000000000 0x9000000000000000000000048 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h272
  · intro e0 bit; exact h273
  · intro e0 e1 bit; exact h274
private theorem h276 : ¬Fits 99 0x7dfffffffffffffffffffff20 0xc300000000000000000000000 0xab54000000000000000000000 0x9000000000000000000000048 := by
  exact walk_sound 92 _ _ _ _ 0x150f3238696325458e3c60fae1a3c6252e48e1a1825099563c60d44b899c5e3c61c5684d051628c2c2e40b202eac909185cc8f28744a0564068a2ea0c316064a162860899362459e36849101838c27363cd8e2e7c78b346881934b488a18b4f12286c691284c7a02a2861e3038d956238613424988a1a2c488 0 (by decide +kernel) 99
private theorem h277 : ¬Fits 99 0x7cfffffffffffffffffffff00 0xc718000000000000000000000 0xaa000000000000000000000aa 0x9120000000000000000000048 := by
  exact walk_sound 90 _ _ _ _ 0x5c7c81316c4f1214a0c9436b870f18b4d923c7c58c22818901a24f2920b452a34385a92c3ce0e18a9091326470b366c61d583c5895a78899565081b3c24d2a1a38ca112655121c691ae3a3c508 0 (by decide +kernel) 99
private theorem h278 : ¬Fits 99 0x7cfffffffffffffffffffff00 0xc300000000000000000000000 0xaa000000000000000000000aa 0x95a900000000000000000004a := by
  exact walk_sound 90 _ _ _ _ 0x5cad8ae3a34f9d142d69720707125a80892146508b18654b02c396981a64e8d185cf0d32a098e16256181cb8d921aacd103abc88e12786963c7091b3c2568f1c2d6991a5ce9018787163630e31282c5293450e1a2230f181c6d70f1a2c488 0 (by decide +kernel) 99
private theorem h279 : ¬Fits 99 0x7cfffffffffffffffffffff20 0xc300000000000000000000000 0xaa000000000000000000000aa 0x9120000000000000000000048 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h277
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h278
private theorem h280 : ¬Fits 99 0x7dfffffffffffffffffffff20 0xc300000000000000000000000 0xaa00000000000000000000000 0x9120000000000000000000048 := by
  apply split (p:=92) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h279
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h281 : ¬Fits 99 0x7dfffffffffffffffffffffa0 0xc300000000000000000000000 0xaa00000000000000000000000 0x9000000000000000000000048 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h275
  · intro e0 bit; exact h276
  · intro e0 e1 bit; exact h280
private theorem h282 : ¬Fits 99 0x7ffffffffffffffffffffffa0 0xc300000000000000000000000 0xaa00000000000000000000000 0x9000000000000000000000000 := by
  apply split (p:=93) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h281
private theorem h283 : ¬Fits 99 0x7ffffffffffffffffffffff20 0xc180000000000000000000000 0xaaa8000000000000000000000 0x9000000000000000000000000 := by
  exact walk_sound 93 _ _ _ _ 0x1518246ce0e1664f095e3c613507179e3494b12305878a3a5c792485848b1abcc902a6c58b446850d606489a363849e3e7c8b01c286083cb54181e313942078e8f1a7c9143e34c9f5c4070a2ab8f923c4d2111a2ca172c5d291166d8912e8d7881430485 0 (by decide +kernel) 99
private theorem h284 : ¬Fits 99 0x7ffffffffffffffffffffff20 0xc000000000000000000000000 0xabfd500000000000000000000 0x9000000000000000000000000 := by
  exact walk_sound 93 _ _ _ _ 0x303a48e1c1640a20306468a346d88f1638897385cd2f26994af5c644313258c1b3c71330624cb0d507c91e3a4c4ac364ce9b2024e1f0a6988e202050c 0 (by decide +kernel) 99
private theorem h285 : ¬Fits 99 0x7ffffffffffffffffffffff20 0xc000000000000000000000000 0xaaa8000000000000000000000 0x9120000000000000000000000 := by
  exact walk_sound 93 _ _ _ _ 0xd9c5ea0f1114a4d8d366850f1890d92387c50e2278d23243c60b466c91e2a2c7124065193203171d249ca8e3aa48983cace0c389040d1cbd08d38705880a3c509 0 (by decide +kernel) 99
private theorem h286 : ¬Fits 99 0x7ffffffffffffffffffffffa0 0xc000000000000000000000000 0xaaa8000000000000000000000 0x9000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h283
  · intro e0 bit; exact h284
  · intro e0 e1 bit; exact h285
private theorem h287 : ¬Fits 99 0x7dfffffffffffffffffffff80 0xc000000000000000000000060 0xaf50000000000000000000000 0x9240000000000000000000000 := by
  exact walk_sound 92 _ _ _ _ 0x90e942a7961b262cdae4244d1a22304a22a50e9b123d0981e512112034512588081c383451932351a8223859a24b48133e990a05a8479f3a6ce0f1644488 0 (by decide +kernel) 99
private theorem h288 : ¬Fits 99 0x7dffffffffffffffffffffe80 0xc0c0000000000000000000060 0xaa00000000000000000000000 0x96d2000000000000000000000 := by
  exact walk_sound 91 _ _ _ _ 0x2d326902d3a34d9a142d5181a7cf0e20b8f8e387058f2a7079d244470c12bce0d565c61f1a28aa01c6558d202d6981a6c61d623c52f4451111186cc291a3d80c142c487 0 (by decide +kernel) 99
private theorem h289 : ¬Fits 99 0x7dffffffffffffffffffffe80 0xc000000000000000000000060 0xaaaa000000000000000000000 0x96d2000000000000000000000 := by
  exact walk_sound 91 _ _ _ _ 0x85826264859b34406a260648203ab488e127979e208471d284461d3e4d391186cdaf1c34507 0 (by decide +kernel) 99
private theorem h290 : ¬Fits 99 0x7dffffffffffffffffffffe80 0xc000000000000000000000060 0xaa00000000000000000000000 0x96d6d20000000000000000000 := by
  exact walk_sound 91 _ _ _ _ 0x4171e387cc983254d253c48f10384ce9524316ae30485982e4c62e3649030222cd1a166d512141c48d 0 (by decide +kernel) 99
private theorem h291 : ¬Fits 99 0x7dfffffffffffffffffffff80 0xc000000000000000000000060 0xaa00000000000000000000000 0x96d2000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h288
  · intro e0 bit; exact h289
  · intro e0 e1 bit; exact h290
private theorem h292 : ¬Fits 99 0x7dfffffffffffffffffffffa0 0xc000000000000000000000060 0xaa00000000000000000000000 0x9240000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h287
  · intro e0 e1 bit; exact h291
private theorem h293 : ¬Fits 99 0x7ffffffffffffffffffffffa0 0xc000000000000000000000000 0xaa00000000000000000000000 0x9240000000000000000000000 := by
  apply split (p:=93) (by decide)
  · intro bit; exact h292
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h294 : ¬Fits 99 0x7ffffffffffffffffffffffe0 0xc000000000000000000000000 0xaa00000000000000000000000 0x9000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h282
  · intro e0 bit; exact h286
  · intro e0 e1 bit; exact h293
private theorem h295 : ¬Fits 99 0x7efffffffffffffffffffff00 0xc79e300000000000000000000 0xa0000000000000000000000a0 0x9900000000000000000000000 := by
  exact walk_sound 91 _ _ _ _ 0x165c7489c303881f3838e8c3ebc80d12a4e0e306470f346c617584878a346451f5c3c82354c47195c3168d142441b62505152640aa82444e8858bcb0b 0 (by decide +kernel) 99
private theorem h296 : ¬Fits 99 0x7efffffffffffffffffffff00 0xc78c000000000000000000000 0xa2800000000000000000000a2 0x9900000000000000000000000 := by
  exact walk_sound 91 _ _ _ _ 0x2518b8c9f5a70d0d3c4099b1a28c9e1e70a921430a99246179218748af2428f2c202c6895e6c91f323051e4224d2e243c5ac606c92156c490c40c089958445163c5d6911e50fac3430688 0 (by decide +kernel) 99
private theorem h297 : ¬Fits 99 0x7efffffffffffffffffffff00 0xc78c000000000000000000000 0xa0000000000000000000000a0 0x9b64000000000000000000000 := by
  exact walk_sound 91 _ _ _ _ 0x5e712122030e22265111f1029894206c51d2c4060d4c58a98283c71e1c74a8c3468716444cfb1102868b 0 (by decide +kernel) 99
private theorem h298 : ¬Fits 99 0x7efffffffffffffffffffff40 0xc78c000000000000000000000 0xa0000000000000000000000a0 0x9900000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h295
  · intro e0 bit; exact h296
  · intro e0 e1 bit; exact h297
private theorem h299 : ¬Fits 99 0x7efffffffffffffffffffff40 0xc180000000000000000000000 0xa0000000000000000000000a0 0x9dc8000000000000000000000 := by
  exact walk_sound 92 _ _ _ _ 0x222c74f9e5a8081e3c287183240b991c284ab3850e2d24347af624480c2c6090e4248b14504c79040691121c245865c6c7192c548313a48c191824e1d564058d3a30b1a2678b21263c59e322c9212c34e1f2465412147941040b178a1824308 0 (by decide +kernel) 99
private theorem h300 : ¬Fits 99 0x7efffffffffffffffffffff60 0xc180000000000000000000000 0xa0000000000000000000000a0 0x9900000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h298
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h299
private theorem h301 : ¬Fits 99 0x7ffffffffffffffffffffff60 0xc180000000000000000000000 0xa000000000000000000000000 0x9900000000000000000000000 := by
  apply split (p:=92) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h300
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h302 : ¬Fits 99 0x7efffffffffffffffffffff20 0xc0000000000000000000000c0 0xa3c5000000000000000000000 0x9900000000000000000000000 := by
  exact walk_sound 92 _ _ _ _ 0x10af344888c366080f385ca94484cfab183c7163a50b2a2440b2e34586b03a788a220515ad205852d2a4d00916b08943a24e9b1214d305e4050c1c60c0c26a4a9444b4e1b30bce8b3cbc88c1cb0a8f326060e3a7079d504470b124949f185459d367458d404099f187481f28385895a7081a5e4061f24b088930a878c1628288 0 (by decide +kernel) 99
private theorem h303 : ¬Fits 99 0x7efffffffffffffffffffff20 0xc0000000000000000000000c0 0xa140000000000000000000000 0x9b64000000000000000000000 := by
  exact walk_sound 92 _ _ _ _ 0x151f4280b99486892c423cd9528288a44444a981c3cd201e6919420284ac4040e952238d9c166d4911c28c1d1c614121e6c7a0282cc995a6c6a11828488 0 (by decide +kernel) 99
private theorem h304 : ¬Fits 99 0x7efffffffffffffffffffff60 0xc0000000000000000000000c0 0xa140000000000000000000000 0x9900000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h302
  · intro e0 e1 bit; exact h303
private theorem h305 : ¬Fits 99 0x7ffffffffffffffffffffff60 0xc000000000000000000000000 0xa140000000000000000000000 0x9900000000000000000000000 := by
  apply split (p:=92) (by decide)
  · intro bit; exact h304
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h306 : ¬Fits 99 0x7ffffffffffffffffffffff60 0xc000000000000000000000000 0xa000000000000000000000000 0x9932000000000000000000000 := by
  exact walk_sound 94 _ _ _ _ 0x18244ab102f109d31d3e8550d0c915155c9d40d4e549a72654aa8529ca93245139b30747194288b982c5468c545cb20348c78e182d5962a9d3952874f883c9898c3c6081a4834e8e3a7081a503868616254103660d1c4854a1926408895674a1b3e4ce9948408891694c93228081e30a8892166cc113eacb903aac89c50bd80c162440a 0 (by decide +kernel) 99
private theorem h307 : ¬Fits 99 0x7ffffffffffffffffffffffe0 0xc000000000000000000000000 0xa000000000000000000000000 0x9900000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h301
  · intro e0 bit; exact h305
  · intro e0 e1 bit; exact h306
private theorem h308 : ¬Fits 99 0x7fffffffffffffffffffffff0 0xc000000000000000000000000 0xa000000000000000000000000 0x9000000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h271
  · intro e0 bit; exact h294
  · intro e0 e1 bit; exact h307
private theorem h309 : ¬Fits 99 0x7fffffffffffffffffffffff8 0xc000000000000000000000000 0xa000000000000000000000000 0x8000000000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h195
  · intro e0 bit; exact h249
  · intro e0 e1 bit; exact h308
private theorem h310 : ¬Fits 99 0x7fffffffffffffffffffffffc 0xc000000000000000000000000 0x8000000000000000000000000 0x8000000000000000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h119
  · intro e0 bit; exact h309
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h311 : ¬Fits 99 0x7fffffffffffffffffffffffe 0x8000000000000000000000000 0x8000000000000000000000000 0x8000000000000000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h310
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬TargetSums.Avoidable 99 3 := initial h311
end KG99At99

namespace KB99
theorem forced_99 : ¬TargetSums.Avoidable 99 3 := KG99At99.result
end KB99


theorem TargetSums.composite_99 : TargetSums.composite_99.Statement := KB99.forced_99
