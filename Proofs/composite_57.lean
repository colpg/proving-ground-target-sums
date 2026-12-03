import TargetSums.Statements

namespace KS57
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
end KS57

namespace KS57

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

end KS57

namespace KS57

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
end KS57

namespace KG57At57
open KS57
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 57 0x1ffffffffffefb0 0x3fffffe00000000 0x200000000000000 0x200000000000000 := by
  exact walk_sound 52 _ _ _ _ 0x10241c2080a34a0f2a4840d28109041c249130e349852a3898e0a109930e48293124c20e2224707126cd19382880b2e50498 0 (by decide +kernel) 57
private theorem h1 : ¬Fits 57 0x1ffffffffffefb0 0x3ffe00000000000 0x200200000000000 0x200000000000000 := by
  exact walk_sound 52 _ _ _ _ 0x48e1b2240a1924544911c48d1c2a6488f2a1cc8d385ce162e3c99c0e44e091e4071c102870f1a48d8f2814a192638787263ce0e10682051414c84241cd961a10e0f1460b8f344481a1234793226c39a1c34789325cc163834d0d361c49c0850985366450b 0 (by decide +kernel) 57
private theorem h2 : ¬Fits 57 0x1ffffffffffffb0 0x3ffe00000000000 0x200000000000000 0x200000000000000 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h1
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h3 : ¬Fits 57 0x1f7ffffffffff80 0x3fffc0000000000 0x208000000000000 0x200000000000040 := by
  exact walk_sound 50 _ _ _ _ 0x3240791144c58d1a605870e54e133838b101c645143634413225070d386c9912e707872e28699104c78d2a34c11362c89c18349931464407225451b10647993058909 0 (by decide +kernel) 57
private theorem h4 : ¬Fits 57 0x1f7ffffffffff80 0x3ffc00000000000 0x228800000000000 0x200000000000040 := by
  exact walk_sound 50 _ _ _ _ 0x2234a152064707206868e202c98e1044d1c0e3c987246458a 0 (by decide +kernel) 57
private theorem h5 : ¬Fits 57 0x1f7ffffffffff80 0x3ffc00000000000 0x208000000000000 0x220000000000044 := by
  exact walk_sound 50 _ _ _ _ 0xe3268c971828c0f123c717186850b166870a2230c8b103850d1040c0d163cc0d122c799202c70f2028999243c50e104ca932e6c607 0 (by decide +kernel) 57
private theorem h6 : ¬Fits 57 0x1f7ffffffffff90 0x3ffc00000000000 0x208000000000000 0x200000000000040 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h3
  · intro e0 bit; exact h4
  · intro e0 e1 bit; exact h5
private theorem h7 : ¬Fits 57 0x1f7ffffffffff90 0x3f8000000000000 0x218400000000000 0x200000000000040 := by
  exact walk_sound 51 _ _ _ _ 0xd2c30491182488a106c60a1e2099a142438f386c68d323498d305c8901c3448f22207191a1ca9c3630a9b1864791241c993124ce081e24a93362820b 0 (by decide +kernel) 57
private theorem h8 : ¬Fits 57 0x1f7ffffffffff90 0x3f8000000000000 0x208000000000000 0x210000000000042 := by
  exact walk_sound 51 _ _ _ _ 0x3c698386c7901a4898e0e30d141644c0a105460a2a70d880e4c793102c7971034d8c0e38692202848732688071048c0e126498d2e4c7891c3c9082e706070e5480f2038d0b146099a385c58e1a2070d1c203923070d981e2458d1e20c0e2e30d8b101c90e325888c1870589244c69728407893838504 0 (by decide +kernel) 57
private theorem h9 : ¬Fits 57 0x1f7ffffffffffb0 0x3f8000000000000 0x208000000000000 0x200000000000040 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h6
  · intro e0 bit; exact h7
  · intro e0 e1 bit; exact h8
private theorem h10 : ¬Fits 57 0x1ffffffffffffb0 0x3f8000000000000 0x208000000000000 0x200000000000000 := by
  apply split (p:=51) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h9
private theorem h11 : ¬Fits 57 0x1fffffffffffff0 0x3f8000000000000 0x200000000000000 0x200000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h2
  · intro e0 bit; exact h10
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h12 : ¬Fits 57 0x1bfffffffffff60 0x3fff80000000000 0x240000000000000 0x200000000000008 := by
  exact walk_sound 51 _ _ _ _ 0x5c78d142450d34402911e48d0c0c5c91a1220610263c9153020b130a60e062050712283c9921e20510323cb0b 0 (by decide +kernel) 57
private theorem h13 : ¬Fits 57 0x1bfffffffffff60 0x3fc000000000000 0x244800000000000 0x200000000000008 := by
  exact walk_sound 51 _ _ _ _ 0x2a64d1a183049028348971228c0d265858a1068b912c3478e1e60698323848a343050d38304881e48c9a222c6891040e0c1414c0e163cb8a104cc0c1850b1c10148191438d8d186469a2024891366088d2838a1a126c7932c30506 0 (by decide +kernel) 57
private theorem h14 : ¬Fits 57 0x1bfffffffffff60 0x3fc000000000000 0x240000000000000 0x204000000000008 := by
  exact walk_sound 51 _ _ _ _ 0xb162024a9b1e6c7111c34c911638e0c1620b102838d8d145cb9c34445082440898142cc8e1038c0c125c80a226050f223c589266469a2630809262878d3838488363c60b2634798182428b30406133230491202c61812348922e34409184860f104851118707092c34895382c286 0 (by decide +kernel) 57
private theorem h15 : ¬Fits 57 0x1bfffffffffffe0 0x3fc000000000000 0x240000000000000 0x200000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h12
  · intro e0 bit; exact h13
  · intro e0 e1 bit; exact h14
private theorem h16 : ¬Fits 57 0x1bfffffffffff60 0x3c7800000000000 0x264000000000000 0x200000000000008 := by
  exact walk_sound 51 _ _ _ _ 0x162a70790124468c10388091a645880c6870b1c58b8b1c3048e123c3112050c0d14407903470d921044e1910304981c28897162098b184c80d2240b8f123898a20506891648e181024997205091c3030305 0 (by decide +kernel) 57
private theorem h17 : ¬Fits 57 0x1bfffffffffff60 0x3c0000000000000 0x264c80000000000 0x200000000000008 := by
  exact walk_sound 51 _ _ _ _ 0xd93104cd08124841812289952818c1c2830a8d1424c96361881a22449952e5870b 0 (by decide +kernel) 57
private theorem h18 : ¬Fits 57 0x1bfffffffffff60 0x3c0000000000000 0x264000000000000 0x204000000000008 := by
  exact walk_sound 51 _ _ _ _ 0x323cd1c1a3c49b222471212205912e385133428d8c0c64e1b163c411182c69a163cc88182468f103cb1a3864d0f1c2c305 0 (by decide +kernel) 57
private theorem h19 : ¬Fits 57 0x1bfffffffffffe0 0x3c0000000000000 0x264000000000000 0x200000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h16
  · intro e0 bit; exact h17
  · intro e0 e1 bit; exact h18
private theorem h20 : ¬Fits 57 0x1bfffffffffffc0 0x3de000000000000 0x240000000000000 0x220000000000008 := by
  exact walk_sound 51 _ _ _ _ 0x113260e1a2c5050e342830f26246181c2889b1624e0e1848e0a382458e1828b0c1218a8f2c4831534304872a3c4921a3058a204061036245061e38311302471c204830a18505902e2c5151c24791142879c16183941c30a970e2c8101834d090c48a933450508 0 (by decide +kernel) 57
private theorem h21 : ¬Fits 57 0x1bfffffffffffc0 0x3c0000000000000 0x252000000000000 0x220000000000008 := by
  exact walk_sound 51 _ _ _ _ 0x691324068c20283091a3430e226430b0e68e0f181ca192868e1b20287900e246971e28819142c61c1658e0a0e44c90221c71c0e2c48f1e6460a343c616382c308 0 (by decide +kernel) 57
private theorem h22 : ¬Fits 57 0x1bfffffffffffc0 0x3c0000000000000 0x240000000000000 0x231000000000008 := by
  exact walk_sound 51 _ _ _ _ 0x3268d961638589182ce10142878b2430389166470f144051c181c41a38487891e405081e3858f386c4880e34d122a70d0f143c7880e28c0f1640790102c608305850f14344131c1c486 0 (by decide +kernel) 57
private theorem h23 : ¬Fits 57 0x1bfffffffffffe0 0x3c0000000000000 0x240000000000000 0x220000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h20
  · intro e0 bit; exact h21
  · intro e0 e1 bit; exact h22
private theorem h24 : ¬Fits 57 0x1bffffffffffff0 0x3c0000000000000 0x240000000000000 0x200000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h15
  · intro e0 bit; exact h19
  · intro e0 e1 bit; exact h23
private theorem h25 : ¬Fits 57 0x1fffffffffffff0 0x3c0000000000000 0x240000000000000 0x200000000000000 := by
  apply split (p:=54) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h24
private theorem h26 : ¬Fits 57 0x1fffffffffffff8 0x3c0000000000000 0x200000000000000 0x200000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h11
  · intro e0 bit; exact h25
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h27 : ¬Fits 57 0x1ffffffffffffc0 0x37fb00000000000 0x280000000000000 0x200000000000000 := by
  exact walk_sound 52 _ _ _ _ 0xc152c5c697245c806223ca871e6868d2a2481b342c4131a547182e3cd0b164849a0c4cc911c4cd071870397204ca9212347992c44a0a 0 (by decide +kernel) 57
private theorem h28 : ¬Fits 57 0x1ffffffffffffc0 0x376000000000000 0x294000000000000 0x200000000000000 := by
  exact walk_sound 52 _ _ _ _ 0x30345113428497242c61c1c2430c342c81c2a1898c3668e0a1c248101654b8c12206911834e0c12388093030e0d0c6c68c225078a3244b1c16187863434407 0 (by decide +kernel) 57
private theorem h29 : ¬Fits 57 0x1ffffffffffffc0 0x376000000000000 0x280000000000000 0x210000000000000 := by
  exact walk_sound 52 _ _ _ _ 0x81a3864d951c28693181c99a182cc10124cb0d161871b343c5181818c0f1464d8b1c486092254e0c263cb13224460a1660494184478f2a305071c40c931c2488a263c6160c348142048588 0 (by decide +kernel) 57
private theorem h30 : ¬Fits 57 0x1ffffffffffffe0 0x376000000000000 0x280000000000000 0x200000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h27
  · intro e0 bit; exact h28
  · intro e0 e1 bit; exact h29
private theorem h31 : ¬Fits 57 0x1dfffffffffffa0 0x36d800000000000 0x2a8000000000000 0x200000000000010 := by
  exact walk_sound 51 _ _ _ _ 0x5cb1c1e3c70a1a6c5891e6048a1e4859234305082e3078c38245931630e0e263cd9010147111e48412325c80a2a4ca0c3434499203cd0e125480f34242973044a8830306962a40587 0 (by decide +kernel) 57
private theorem h32 : ¬Fits 57 0x1dfffffffffffa0 0x360000000000000 0x2aaa00000000000 0x200000000000010 := by
  exact walk_sound 51 _ _ _ _ 0x323460d163848e12686072038c9c1834c91201c28b1a2468f323068e163ca8b32248852a50814345c88d3054e1b0e3450a3024608 0 (by decide +kernel) 57
private theorem h33 : ¬Fits 57 0x1dfffffffffffa0 0x360000000000000 0x2a8000000000000 0x208000000000010 := by
  exact walk_sound 51 _ _ _ _ 0x4cd1b1e40e08146478b2648508126858c1e28a0b382841a244040b1e40d8b121ce16346c68e142071a3630c8f38205891a384113068d8d1c28611364450f183cc1b122c385 0 (by decide +kernel) 57
private theorem h34 : ¬Fits 57 0x1dfffffffffffe0 0x360000000000000 0x2a8000000000000 0x200000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h31
  · intro e0 bit; exact h32
  · intro e0 e1 bit; exact h33
private theorem h35 : ¬Fits 57 0x1ffffffffffffe0 0x360000000000000 0x2a8000000000000 0x200000000000000 := by
  apply split (p:=53) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h34
private theorem h36 : ¬Fits 57 0x1dfffffffffffc0 0x37b000000000000 0x280000000000014 0x220000000000000 := by
  exact walk_sound 51 _ _ _ _ 0xa0e2c4c791101c79c223838e1444d8d205c507184050c322c388262c912204cc8c0e645081238795162490b1e64d0f1248610143460e1a68587205088716308113228a8e1220a8d1c5c990183ca161820695262c90e265c716103048f24246102250506 0 (by decide +kernel) 57
private theorem h37 : ¬Fits 57 0x1dfffffffffffc0 0x360000000000000 0x294000000000014 0x220000000000000 := by
  exact walk_sound 51 _ _ _ _ 0x40d1b1c444981e3861b12205191c2c98f14649171e685080c4460d1a6c5062e64589202869b2e64d0c1c3448e2c4060d3830488267079b12285941270508363858e1c6c5882040618322c41020289963024307 0 (by decide +kernel) 57
private theorem h38 : ¬Fits 57 0x1dfffffffffffc0 0x360000000000000 0x280000000000014 0x231000000000000 := by
  exact walk_sound 51 _ _ _ _ 0x111670d0f323c313223458f203071c223c51c26347911c1c410201c80e306078e142030c2220a96182888a1634d8b36288183220389 0 (by decide +kernel) 57
private theorem h39 : ¬Fits 57 0x1dfffffffffffe0 0x360000000000000 0x280000000000014 0x220000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h36
  · intro e0 bit; exact h37
  · intro e0 e1 bit; exact h38
private theorem h40 : ¬Fits 57 0x1ffffffffffffe0 0x360000000000000 0x280000000000000 0x220000000000000 := by
  apply split (p:=53) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h39
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h41 : ¬Fits 57 0x1fffffffffffff0 0x360000000000000 0x280000000000000 0x200000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h30
  · intro e0 bit; exact h35
  · intro e0 e1 bit; exact h40
private theorem h42 : ¬Fits 57 0x1efffffffffff90 0x31c600000000000 0x2d0000000000000 0x200000000000020 := by
  exact walk_sound 51 _ _ _ _ 0x5c98a164c5092270488204870b243cb1316308923434484286c414202c7892e70b111c28b95184c48e226c4882624c8e26409171a64d933070587 0 (by decide +kernel) 57
private theorem h43 : ¬Fits 57 0x1efffffffffff90 0x318000000000000 0x2db400000000000 0x200000000000020 := by
  exact walk_sound 51 _ _ _ _ 0x71a324c70f12705111230d99203058a0e4cb0b0e1c39c1828b092e70d990e6ca131a4cc8f1c386871a287122e2c488 0 (by decide +kernel) 57
private theorem h44 : ¬Fits 57 0x1efffffffffff90 0x318000000000000 0x2d0000000000000 0x208000000000020 := by
  exact walk_sound 51 _ _ _ _ 0xb90203488e303070c241c7123024e101830789102c81c342038a3854d0f2024693182870a362848f30705882868693122c81c1228e1122307902028d91382c384 0 (by decide +kernel) 57
private theorem h45 : ¬Fits 57 0x1efffffffffffd0 0x318000000000000 0x2d0000000000000 0x200000000000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h42
  · intro e0 bit; exact h43
  · intro e0 e1 bit; exact h44
private theorem h46 : ¬Fits 57 0x1ffffffffffffd0 0x318000000000000 0x2d0000000000000 0x200000000000000 := by
  apply split (p:=52) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h45
private theorem h47 : ¬Fits 57 0x1ffffffffffffd0 0x300000000000000 0x2d6800000000000 0x200000000000000 := by
  exact walk_sound 53 _ _ _ _ 0xf32647891a64b0d1834d8c205c60b32305931c48b8b1010511204078e323c4162258b932438997265068e283420a1218b11284cc882c28c04224030a2e58e1b1a3c30f0c10d9912589861464e08166c806102cb9638684982c208992a10997224058b2670890363c7122e6858c226048c28609152a3ce12145880f146061a143ce0a081879730688901e30b961424407 0 (by decide +kernel) 57
private theorem h48 : ¬Fits 57 0x1ffffffffffffd0 0x300000000000000 0x2d0000000000000 0x210000000000000 := by
  exact walk_sound 53 _ _ _ _ 0x1014705882c6879b182858c1c703881a3878a205060b2c40c91362c50d1064c900e3860c0e2050c204058f263c41b1a1c3092a40b18363440f1638795162899a223050b1034d0b18305152e60c880e2438c26207981c249901e506122e58b8c1628a8e165840d265450f2640a101624d101c5468e1c345081e3c41b223cc0a121c304 0 (by decide +kernel) 57
private theorem h49 : ¬Fits 57 0x1fffffffffffff0 0x300000000000000 0x2d0000000000000 0x200000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h46
  · intro e0 bit; exact h47
  · intro e0 e1 bit; exact h48
private theorem h50 : ¬Fits 57 0x1ffffffffffffc0 0x339800000000000 0x280000000000000 0x240000000000000 := by
  exact walk_sound 52 _ _ _ _ 0x1e607891a34588203c51316644872c709121228911165cc8a1040c972668609244070b1a4070b24646880e407081a705071e288072270588244460f3840486 0 (by decide +kernel) 57
private theorem h51 : ¬Fits 57 0x1ffffffffffffc0 0x330000000000000 0x294000000000000 0x240000000000000 := by
  exact walk_sound 52 _ _ _ _ 0x1b1c3c688163c60a1c605883244619202c4991a305981820c1036247951a2830a1c3478c302058d302871a3868688166070a183030b126cc91184c88a1e6058612385951a2448d143088c1c243113834407 0 (by decide +kernel) 57
private theorem h52 : ¬Fits 57 0x1ffffffffffffc0 0x330000000000000 0x280000000000000 0x252000000000000 := by
  exact walk_sound 52 _ _ _ _ 0x58e1a361cd11122468e143030f1828b931c2459a202471b342c5101a247932c5c7111828396344850a24704871e48593241c8970e247143828308 0 (by decide +kernel) 57
private theorem h53 : ¬Fits 57 0x1ffffffffffffe0 0x330000000000000 0x280000000000000 0x240000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h50
  · intro e0 bit; exact h51
  · intro e0 e1 bit; exact h52
private theorem h54 : ¬Fits 57 0x1ffffffffffffe0 0x300000000000000 0x2a8000000000000 0x240000000000000 := by
  exact walk_sound 53 _ _ _ _ 0x122c4060c12346941248c9a141cd98203048d1a2c79614243882a3048f203450d182ca8f2e244051e6c812164c80e2a44d0a124478e1c4cb18345c989164040a184ca981a5478c1044d0d144ce0c121439a325c98e34405892c4048f2c3859a1c2889c162441a1c308181a24c0a2c486973628405303c612226458a204451a243858d183cb0b122078c1828c8f2e2458a1c345901c4c5890a28709184c51c1a20386 0 (by decide +kernel) 57
private theorem h55 : ¬Fits 57 0x1ffffffffffffe0 0x300000000000000 0x280000000000000 0x264000000000000 := by
  exact walk_sound 53 _ _ _ _ 0xa448101a489862c48a17182cb122870d120a6cc8b123cc10282c913204c5891028695246cd10142478b143cb8a1220a9c1e4c78e2034d9616307162a7088e1624b8f1238b8b14144062c48d1a1e2c3101c34999386cd090c20d0c1a40a8d166078a2070689344879c1a2070d126890a2268488325cd1b1618287 0 (by decide +kernel) 57
private theorem h56 : ¬Fits 57 0x1fffffffffffff0 0x300000000000000 0x280000000000000 0x240000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h53
  · intro e0 bit; exact h54
  · intro e0 e1 bit; exact h55
private theorem h57 : ¬Fits 57 0x1fffffffffffff8 0x300000000000000 0x280000000000000 0x200000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h41
  · intro e0 bit; exact h49
  · intro e0 e1 bit; exact h56
private theorem h58 : ¬Fits 57 0x1fffffffffffffc 0x300000000000000 0x200000000000000 0x200000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h26
  · intro e0 bit; exact h57
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h59 : ¬Fits 57 0x1fffffffffffffe 0x200000000000000 0x200000000000000 0x200000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h58
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬TargetSums.Avoidable 57 3 := initial h59
end KG57At57

namespace KB57
theorem forced_57 : ¬TargetSums.Avoidable 57 3 := KG57At57.result
end KB57


theorem TargetSums.composite_57 : TargetSums.composite_57.Statement := KB57.forced_57
