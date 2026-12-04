import TargetSums.Statements

namespace KS155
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
end KS155

namespace KS155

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

end KS155

namespace KS155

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
end KS155

namespace KA155
open KS155

def low (x : Nat) := (x ^^^ (x-1)).log2

def choose (l : Nat) : List Nat → Nat × List Nat
  | [] => (low l, [])
  | p::ps => if l.testBit p then (p,ps) else choose l ps

def nextSlot (l a b c : Nat) (ps : List Nat) : Nat × List Nat :=
  let f := forced l a b c
  if f=0 then choose l ps else (low f,ps)

def closes : Nat → Nat → Nat → Nat → Nat → List Nat → Bool
  | 0,_,_,_,_,_ => false
  | fuel+1,l,a,b,c,ps =>
    if l &&& a &&& b &&& c != 0 then true else
    let (p,rest) := nextSlot l a b c ps
    let newL := clear l p
    l.testBit p &&
      (a.testBit p || closes fuel newL (next a p) b c rest) &&
      (b==a || b.testBit p || closes fuel newL a (next b p) c rest) &&
      (c==a || c==b || c.testBit p || closes fuel newL a b (next c p) rest)

theorem sound (fuel l a b c : Nat) (ps : List Nat) (ok : closes fuel l a b c ps=true) (n : Nat) : ¬Fits n l a b c := by
  induction fuel generalizing l a b c ps with
  | zero => contradiction
  | succ fuel ih =>
    simp only [closes] at ok
    split at ok
    · apply conflict; intro e; simp [e] at *
    · cases slot : nextSlot l a b c ps with
      | mk p rest =>
        simp only [slot,Bool.and_eq_true] at ok
        obtain ⟨⟨⟨hp,aa⟩,bb⟩,cc⟩ := ok
        apply KS155.split hp
        · intro e; apply ih; simpa [e] using aa
        · intro ne e; apply ih; simpa [ne,e] using bb
        · intro ne ne' e; apply ih; simpa [ne,ne',e] using cc

def run (n : Nat) (ps : List Nat) := closes (n+1) (domain n) (2^n) (2^n) (2^n) ps

theorem run_sound (n : Nat) (ps : List Nat) (ok : run n ps = true) : ¬TargetSums.Avoidable n 3 :=
  initial (sound _ _ _ _ _ ps ok n)
end KA155

namespace KA155

def priority (n style : Nat) : List Nat :=
  let q := style % 100
  let m := n / q
  let mode := style / 100 - 2
  let last := if mode % 2 = 0 then q / 2 else q - 1
  let base := (List.range last).map (fun i => (i+1)*m)
  base ++ (List.range (n-1)).flatMap (fun j =>
    let i := j+1
    if mode / 2 = 0 then [i,i*m-1,i*m+1]
    else if mode / 2 = 1 then [i,i*q,i*m-1,i*m+1]
    else [i*q,i,i*q+1])

def verified (n style : Nat) := run n (priority n style)

theorem verified_sound {n style : Nat} (h : verified n style = true) : ¬TargetSums.Avoidable n 3 :=
  run_sound n _ h

end KA155
namespace KP155
open KS155 KA155
structure St where
  left : Nat
  a : Nat
  b : Nat
  c : Nat

def start (n : Nat) : St := ⟨domain n,2^n,2^n,2^n⟩
def Dead (n : Nat) (s : St) := ¬Fits n s.left s.a s.b s.c
def child (s : St) (p col : Nat) : St :=
  let l := clear s.left p
  if col=0 then ⟨l,next s.a p,s.b,s.c⟩ else if col=1 then ⟨l,s.a,next s.b p,s.c⟩ else ⟨l,s.a,s.b,next s.c p⟩
def allowed (s : St) (p col : Nat) : Bool :=
  if col=0 then !s.a.testBit p else if col=1 then s.b != s.a && !s.b.testBit p
  else s.c != s.a && s.c != s.b && !s.c.testBit p

theorem splitAt {n p : Nat} {s : St} (mem : s.left.testBit p=true)
    (h0 : allowed s p 0=true → Dead n (child s p 0))
    (h1 : allowed s p 1=true → Dead n (child s p 1))
    (h2 : allowed s p 2=true → Dead n (child s p 2)) : Dead n s := by
  apply KS155.split mem
  · intro bit; exact h0 (by simp [allowed,bit])
  · intro ne bit; exact h1 (by simp [allowed,ne,bit])
  · intro n1 n2 bit; exact h2 (by simp [allowed,n1,n2,bit])

def walkForced : Nat → St → St
  | 0,s => s
  | t+1,s =>
    let p := low (forced s.left s.a s.b s.c)
    if s.left.testBit p && s.a.testBit p && s.b.testBit p then walkForced t (child s p 2) else
    if s.left.testBit p && s.a.testBit p && s.c.testBit p then walkForced t (child s p 1) else
    if s.left.testBit p && s.b.testBit p && s.c.testBit p then walkForced t (child s p 0) else s

theorem forced_sound {n} (fuel : Nat) (s : St) (h : Dead n (walkForced fuel s)) : Dead n s := by
  induction fuel generalizing s with
  | zero => exact h
  | succ t ih =>
    simp only [walkForced] at h
    split at h
    · rename_i e
      simp only [Bool.and_eq_true] at e
      obtain ⟨⟨mem,a⟩,b⟩ := e
      apply splitAt mem
      · simp [allowed,a]
      · simp [allowed,b]
      · exact fun _ => ih _ h
    · split at h
      · rename_i e
        simp only [Bool.and_eq_true] at e
        obtain ⟨⟨mem,a⟩,c⟩ := e
        apply splitAt mem
        · simp [allowed,a]
        · exact fun _ => ih _ h
        · simp [allowed,c]
      · split at h
        · rename_i e
          simp only [Bool.and_eq_true] at e
          obtain ⟨⟨mem,b⟩,c⟩ := e
          apply splitAt mem
          · exact fun _ => ih _ h
          · simp [allowed,b]
          · simp [allowed,c]
        · exact h

theorem checked {n fuel : Nat} {s : St} {ps : List Nat}
    (ok : closes fuel s.left s.a s.b s.c ps = true) : Dead n s :=
  sound _ _ _ _ _ ps ok n
end KP155
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Composite155
open KP155 KA155
private def ps : List Nat := [5,10,15,20,25,30,35,40,45,50,1,4,6,2,8,12,3,18,16,24,36,7,28,42,14,32,48,9,54,60,11,44]
private def s0 : St := start 155
private def s1 : St := child s0 5 0
private def s2 : St := child s1 10 0
private def s3 : St := child s2 15 0
private def s4 : St := child s3 20 0
private def s5 : St := child s4 25 0
private def s6 : St := child s5 30 0
private def s7 : St := child s6 35 0
private theorem h7 : Dead 155 s7 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private def s8 : St := child s6 35 1
private def b8 : St := walkForced 1 s8
private def s9 : St := child b8 40 0
private theorem h9 : Dead 155 s9 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s10 : St := child b8 40 1
private theorem h10 : Dead 155 s10 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s11 : St := child b8 40 2
private def b11 : St := walkForced 1 s11
private def s12 : St := child b11 45 0
private theorem h12 : Dead 155 s12 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s13 : St := child b11 45 1
private theorem h13 : Dead 155 s13 := checked (fuel:=30) (ps:=ps) (by decide +kernel)
private def s14 : St := child b11 45 2
private theorem h14 : Dead 155 s14 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private theorem h11 : Dead 155 s11 := by
  apply forced_sound 1
  apply splitAt (p:=45) (by decide +kernel)
  · exact fun _ => h12
  · exact fun _ => h13
  · exact fun _ => h14
private theorem h8 : Dead 155 s8 := by
  apply forced_sound 1
  apply splitAt (p:=40) (by decide +kernel)
  · exact fun _ => h9
  · exact fun _ => h10
  · exact fun _ => h11
private theorem h6 : Dead 155 s6 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h7
  · exact fun _ => h8
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s6 35 2 ≠ true)=true)) h)
private def s15 : St := child s5 30 1
private def b15 : St := walkForced 1 s15
private def s16 : St := child b15 35 0
private def s17 : St := child s16 40 0
private theorem h17 : Dead 155 s17 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s18 : St := child s16 40 1
private theorem h18 : Dead 155 s18 := checked (fuel:=29) (ps:=ps) (by decide +kernel)
private def s19 : St := child s16 40 2
private theorem h19 : Dead 155 s19 := checked (fuel:=32) (ps:=ps) (by decide +kernel)
private theorem h16 : Dead 155 s16 := by
  apply splitAt (p:=40) (by decide +kernel)
  · exact fun _ => h17
  · exact fun _ => h18
  · exact fun _ => h19
private def s20 : St := child b15 35 1
private def b20 : St := walkForced 2 s20
private def s21 : St := child b20 40 0
private theorem h21 : Dead 155 s21 := checked (fuel:=29) (ps:=ps) (by decide +kernel)
private def s22 : St := child b20 40 1
private theorem h22 : Dead 155 s22 := checked (fuel:=31) (ps:=ps) (by decide +kernel)
private def s23 : St := child b20 40 2
private theorem h23 : Dead 155 s23 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private theorem h20 : Dead 155 s20 := by
  apply forced_sound 2
  apply splitAt (p:=40) (by decide +kernel)
  · exact fun _ => h21
  · exact fun _ => h22
  · exact fun _ => h23
private def s24 : St := child b15 35 2
private def b24 : St := walkForced 1 s24
private def s25 : St := child b24 40 0
private theorem h25 : Dead 155 s25 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private def s26 : St := child b24 40 1
private def b26 : St := walkForced 2 s26
private def s27 : St := child b26 45 0
private theorem h27 : Dead 155 s27 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private def s28 : St := child b26 45 1
private theorem h28 : Dead 155 s28 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private def s29 : St := child b26 45 2
private theorem h29 : Dead 155 s29 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private theorem h26 : Dead 155 s26 := by
  apply forced_sound 2
  apply splitAt (p:=45) (by decide +kernel)
  · exact fun _ => h27
  · exact fun _ => h28
  · exact fun _ => h29
private def s30 : St := child b24 40 2
private theorem h30 : Dead 155 s30 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private theorem h24 : Dead 155 s24 := by
  apply forced_sound 1
  apply splitAt (p:=40) (by decide +kernel)
  · exact fun _ => h25
  · exact fun _ => h26
  · exact fun _ => h30
private theorem h15 : Dead 155 s15 := by
  apply forced_sound 1
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h16
  · exact fun _ => h20
  · exact fun _ => h24
private theorem h5 : Dead 155 s5 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h6
  · exact fun _ => h15
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s5 30 2 ≠ true)=true)) h)
private def s31 : St := child s4 25 1
private def b31 : St := walkForced 1 s31
private def s32 : St := child b31 30 0
private def s33 : St := child s32 35 0
private theorem h33 : Dead 155 s33 := checked (fuel:=32) (ps:=ps) (by decide +kernel)
private def s34 : St := child s32 35 1
private def b34 : St := walkForced 2 s34
private def s35 : St := child b34 40 0
private theorem h35 : Dead 155 s35 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private def s36 : St := child b34 40 1
private def b36 : St := walkForced 4 s36
private def s37 : St := child b36 45 0
private theorem h37 : Dead 155 s37 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s38 : St := child b36 45 2
private theorem h38 : Dead 155 s38 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private theorem h36 : Dead 155 s36 := by
  apply forced_sound 4
  apply splitAt (p:=45) (by decide +kernel)
  · exact fun _ => h37
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed b36 45 1 ≠ true)=true)) h)
  · exact fun _ => h38
private def s39 : St := child b34 40 2
private def b39 : St := walkForced 1 s39
private def s40 : St := child b39 45 0
private theorem h40 : Dead 155 s40 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s41 : St := child b39 45 1
private theorem h41 : Dead 155 s41 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private def s42 : St := child b39 45 2
private theorem h42 : Dead 155 s42 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private theorem h39 : Dead 155 s39 := by
  apply forced_sound 1
  apply splitAt (p:=45) (by decide +kernel)
  · exact fun _ => h40
  · exact fun _ => h41
  · exact fun _ => h42
private theorem h34 : Dead 155 s34 := by
  apply forced_sound 2
  apply splitAt (p:=40) (by decide +kernel)
  · exact fun _ => h35
  · exact fun _ => h36
  · exact fun _ => h39
private def s43 : St := child s32 35 2
private def b43 : St := walkForced 1 s43
private def s44 : St := child b43 40 0
private theorem h44 : Dead 155 s44 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s45 : St := child b43 40 1
private def b45 : St := walkForced 2 s45
private def s46 : St := child b45 45 0
private theorem h46 : Dead 155 s46 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private def s47 : St := child b45 45 1
private theorem h47 : Dead 155 s47 := checked (fuel:=15) (ps:=ps) (by decide +kernel)
private def s48 : St := child b45 45 2
private theorem h48 : Dead 155 s48 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private theorem h45 : Dead 155 s45 := by
  apply forced_sound 2
  apply splitAt (p:=45) (by decide +kernel)
  · exact fun _ => h46
  · exact fun _ => h47
  · exact fun _ => h48
private def s49 : St := child b43 40 2
private theorem h49 : Dead 155 s49 := checked (fuel:=32) (ps:=ps) (by decide +kernel)
private theorem h43 : Dead 155 s43 := by
  apply forced_sound 1
  apply splitAt (p:=40) (by decide +kernel)
  · exact fun _ => h44
  · exact fun _ => h45
  · exact fun _ => h49
private theorem h32 : Dead 155 s32 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h33
  · exact fun _ => h34
  · exact fun _ => h43
private def s50 : St := child b31 30 1
private def b50 : St := walkForced 1 s50
private def s51 : St := child b50 35 0
private theorem h51 : Dead 155 s51 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s52 : St := child b50 35 1
private theorem h52 : Dead 155 s52 := checked (fuel:=32) (ps:=ps) (by decide +kernel)
private def s53 : St := child b50 35 2
private def b53 : St := walkForced 1 s53
private def s54 : St := child b53 40 0
private theorem h54 : Dead 155 s54 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s55 : St := child b53 40 1
private theorem h55 : Dead 155 s55 := checked (fuel:=30) (ps:=ps) (by decide +kernel)
private def s56 : St := child b53 40 2
private def b56 : St := walkForced 1 s56
private def s57 : St := child b56 45 0
private theorem h57 : Dead 155 s57 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s58 : St := child b56 45 1
private theorem h58 : Dead 155 s58 := checked (fuel:=5) (ps:=ps) (by decide +kernel)
private def s59 : St := child b56 45 2
private def b59 : St := walkForced 1 s59
private def s60 : St := child b59 50 0
private theorem h60 : Dead 155 s60 := checked (fuel:=4) (ps:=ps) (by decide +kernel)
private def s61 : St := child b59 50 1
private theorem h61 : Dead 155 s61 := checked (fuel:=3) (ps:=ps) (by decide +kernel)
private def s62 : St := child b59 50 2
private def b62 : St := walkForced 1 s62
private def s63 : St := child b62 1 0
private theorem h63 : Dead 155 s63 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private def s64 : St := child b62 1 1
private theorem h64 : Dead 155 s64 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private def s65 : St := child b62 1 2
private theorem h65 : Dead 155 s65 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private theorem h62 : Dead 155 s62 := by
  apply forced_sound 1
  apply splitAt (p:=1) (by decide +kernel)
  · exact fun _ => h63
  · exact fun _ => h64
  · exact fun _ => h65
private theorem h59 : Dead 155 s59 := by
  apply forced_sound 1
  apply splitAt (p:=50) (by decide +kernel)
  · exact fun _ => h60
  · exact fun _ => h61
  · exact fun _ => h62
private theorem h56 : Dead 155 s56 := by
  apply forced_sound 1
  apply splitAt (p:=45) (by decide +kernel)
  · exact fun _ => h57
  · exact fun _ => h58
  · exact fun _ => h59
private theorem h53 : Dead 155 s53 := by
  apply forced_sound 1
  apply splitAt (p:=40) (by decide +kernel)
  · exact fun _ => h54
  · exact fun _ => h55
  · exact fun _ => h56
private theorem h50 : Dead 155 s50 := by
  apply forced_sound 1
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h51
  · exact fun _ => h52
  · exact fun _ => h53
private def s66 : St := child b31 30 2
private def b66 : St := walkForced 1 s66
private def s67 : St := child b66 35 0
private theorem h67 : Dead 155 s67 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private def s68 : St := child b66 35 1
private def b68 : St := walkForced 1 s68
private def s69 : St := child b68 40 0
private theorem h69 : Dead 155 s69 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private def s70 : St := child b68 40 1
private theorem h70 : Dead 155 s70 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s71 : St := child b68 40 2
private def b71 : St := walkForced 1 s71
private def s72 : St := child b71 45 0
private theorem h72 : Dead 155 s72 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s73 : St := child b71 45 1
private theorem h73 : Dead 155 s73 := checked (fuel:=7) (ps:=ps) (by decide +kernel)
private def s74 : St := child b71 45 2
private theorem h74 : Dead 155 s74 := checked (fuel:=32) (ps:=ps) (by decide +kernel)
private theorem h71 : Dead 155 s71 := by
  apply forced_sound 1
  apply splitAt (p:=45) (by decide +kernel)
  · exact fun _ => h72
  · exact fun _ => h73
  · exact fun _ => h74
private theorem h68 : Dead 155 s68 := by
  apply forced_sound 1
  apply splitAt (p:=40) (by decide +kernel)
  · exact fun _ => h69
  · exact fun _ => h70
  · exact fun _ => h71
private def s75 : St := child b66 35 2
private theorem h75 : Dead 155 s75 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private theorem h66 : Dead 155 s66 := by
  apply forced_sound 1
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h67
  · exact fun _ => h68
  · exact fun _ => h75
private theorem h31 : Dead 155 s31 := by
  apply forced_sound 1
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h32
  · exact fun _ => h50
  · exact fun _ => h66
private theorem h4 : Dead 155 s4 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h5
  · exact fun _ => h31
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s4 25 2 ≠ true)=true)) h)
private def s76 : St := child s3 20 1
private def b76 : St := walkForced 1 s76
private def s77 : St := child b76 25 0
private def s78 : St := child s77 30 0
private def s79 : St := child s78 35 0
private def s80 : St := child s79 40 1
private theorem h80 : Dead 155 s80 := checked (fuel:=32) (ps:=ps) (by decide +kernel)
private def s81 : St := child s79 40 2
private theorem h81 : Dead 155 s81 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private theorem h79 : Dead 155 s79 := by
  apply splitAt (p:=40) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s79 40 0 ≠ true)=true)) h)
  · exact fun _ => h80
  · exact fun _ => h81
private def s82 : St := child s78 35 1
private theorem h82 : Dead 155 s82 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private def s83 : St := child s78 35 2
private def b83 : St := walkForced 1 s83
private def s84 : St := child b83 40 0
private theorem h84 : Dead 155 s84 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s85 : St := child b83 40 1
private theorem h85 : Dead 155 s85 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private def s86 : St := child b83 40 2
private theorem h86 : Dead 155 s86 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private theorem h83 : Dead 155 s83 := by
  apply forced_sound 1
  apply splitAt (p:=40) (by decide +kernel)
  · exact fun _ => h84
  · exact fun _ => h85
  · exact fun _ => h86
private theorem h78 : Dead 155 s78 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h79
  · exact fun _ => h82
  · exact fun _ => h83
private def s87 : St := child s77 30 1
private def b87 : St := walkForced 2 s87
private def s88 : St := child b87 35 0
private def s89 : St := child s88 40 0
private theorem h89 : Dead 155 s89 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private def s90 : St := child s88 40 1
private theorem h90 : Dead 155 s90 := checked (fuel:=36) (ps:=ps) (by decide +kernel)
private def s91 : St := child s88 40 2
private def b91 : St := walkForced 1 s91
private def s92 : St := child b91 45 0
private theorem h92 : Dead 155 s92 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s93 : St := child b91 45 1
private theorem h93 : Dead 155 s93 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s94 : St := child b91 45 2
private theorem h94 : Dead 155 s94 := checked (fuel:=33) (ps:=ps) (by decide +kernel)
private theorem h91 : Dead 155 s91 := by
  apply forced_sound 1
  apply splitAt (p:=45) (by decide +kernel)
  · exact fun _ => h92
  · exact fun _ => h93
  · exact fun _ => h94
private theorem h88 : Dead 155 s88 := by
  apply splitAt (p:=40) (by decide +kernel)
  · exact fun _ => h89
  · exact fun _ => h90
  · exact fun _ => h91
private def s95 : St := child b87 35 1
private theorem h95 : Dead 155 s95 := checked (fuel:=11) (ps:=ps) (by decide +kernel)
private def s96 : St := child b87 35 2
private theorem h96 : Dead 155 s96 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private theorem h87 : Dead 155 s87 := by
  apply forced_sound 2
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h88
  · exact fun _ => h95
  · exact fun _ => h96
private def s97 : St := child s77 30 2
private def b97 : St := walkForced 1 s97
private def s98 : St := child b97 35 0
private def s99 : St := child s98 40 0
private theorem h99 : Dead 155 s99 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private def s100 : St := child s98 40 1
private theorem h100 : Dead 155 s100 := checked (fuel:=36) (ps:=ps) (by decide +kernel)
private def s101 : St := child s98 40 2
private theorem h101 : Dead 155 s101 := checked (fuel:=36) (ps:=ps) (by decide +kernel)
private theorem h98 : Dead 155 s98 := by
  apply splitAt (p:=40) (by decide +kernel)
  · exact fun _ => h99
  · exact fun _ => h100
  · exact fun _ => h101
private def s102 : St := child b97 35 1
private theorem h102 : Dead 155 s102 := checked (fuel:=33) (ps:=ps) (by decide +kernel)
private def s103 : St := child b97 35 2
private def b103 : St := walkForced 1 s103
private def s104 : St := child b103 40 0
private theorem h104 : Dead 155 s104 := checked (fuel:=9) (ps:=ps) (by decide +kernel)
private def s105 : St := child b103 40 1
private def b105 : St := walkForced 1 s105
private def s106 : St := child b105 45 0
private theorem h106 : Dead 155 s106 := checked (fuel:=5) (ps:=ps) (by decide +kernel)
private def s107 : St := child b105 45 1
private theorem h107 : Dead 155 s107 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s108 : St := child b105 45 2
private def b108 : St := walkForced 1 s108
private def s109 : St := child b108 50 0
private theorem h109 : Dead 155 s109 := checked (fuel:=3) (ps:=ps) (by decide +kernel)
private def s110 : St := child b108 50 1
private theorem h110 : Dead 155 s110 := checked (fuel:=30) (ps:=ps) (by decide +kernel)
private def s111 : St := child b108 50 2
private theorem h111 : Dead 155 s111 := checked (fuel:=30) (ps:=ps) (by decide +kernel)
private theorem h108 : Dead 155 s108 := by
  apply forced_sound 1
  apply splitAt (p:=50) (by decide +kernel)
  · exact fun _ => h109
  · exact fun _ => h110
  · exact fun _ => h111
private theorem h105 : Dead 155 s105 := by
  apply forced_sound 1
  apply splitAt (p:=45) (by decide +kernel)
  · exact fun _ => h106
  · exact fun _ => h107
  · exact fun _ => h108
private def s112 : St := child b103 40 2
private theorem h112 : Dead 155 s112 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private theorem h103 : Dead 155 s103 := by
  apply forced_sound 1
  apply splitAt (p:=40) (by decide +kernel)
  · exact fun _ => h104
  · exact fun _ => h105
  · exact fun _ => h112
private theorem h97 : Dead 155 s97 := by
  apply forced_sound 1
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h98
  · exact fun _ => h102
  · exact fun _ => h103
private theorem h77 : Dead 155 s77 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h78
  · exact fun _ => h87
  · exact fun _ => h97
private def s113 : St := child b76 25 1
private def b113 : St := walkForced 1 s113
private def s114 : St := child b113 30 0
private theorem h114 : Dead 155 s114 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private def s115 : St := child b113 30 1
private theorem h115 : Dead 155 s115 := checked (fuel:=14) (ps:=ps) (by decide +kernel)
private def s116 : St := child b113 30 2
private theorem h116 : Dead 155 s116 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private theorem h113 : Dead 155 s113 := by
  apply forced_sound 1
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h114
  · exact fun _ => h115
  · exact fun _ => h116
private def s117 : St := child b76 25 2
private def b117 : St := walkForced 1 s117
private def s118 : St := child b117 30 0
private def s119 : St := child s118 35 0
private theorem h119 : Dead 155 s119 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private def s120 : St := child s118 35 1
private theorem h120 : Dead 155 s120 := checked (fuel:=32) (ps:=ps) (by decide +kernel)
private def s121 : St := child s118 35 2
private theorem h121 : Dead 155 s121 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private theorem h118 : Dead 155 s118 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h119
  · exact fun _ => h120
  · exact fun _ => h121
private def s122 : St := child b117 30 1
private def b122 : St := walkForced 1 s122
private def s123 : St := child b122 35 0
private theorem h123 : Dead 155 s123 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private def s124 : St := child b122 35 1
private theorem h124 : Dead 155 s124 := checked (fuel:=10) (ps:=ps) (by decide +kernel)
private def s125 : St := child b122 35 2
private theorem h125 : Dead 155 s125 := checked (fuel:=34) (ps:=ps) (by decide +kernel)
private theorem h122 : Dead 155 s122 := by
  apply forced_sound 1
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h123
  · exact fun _ => h124
  · exact fun _ => h125
private def s126 : St := child b117 30 2
private theorem h126 : Dead 155 s126 := checked (fuel:=35) (ps:=ps) (by decide +kernel)
private theorem h117 : Dead 155 s117 := by
  apply forced_sound 1
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h118
  · exact fun _ => h122
  · exact fun _ => h126
private theorem h76 : Dead 155 s76 := by
  apply forced_sound 1
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h77
  · exact fun _ => h113
  · exact fun _ => h117
private theorem h3 : Dead 155 s3 := by
  apply splitAt (p:=20) (by decide +kernel)
  · exact fun _ => h4
  · exact fun _ => h76
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s3 20 2 ≠ true)=true)) h)
private def s127 : St := child s2 15 1
private def b127 : St := walkForced 1 s127
private def s128 : St := child b127 20 0
private def s129 : St := child s128 25 0
private def s130 : St := child s129 30 0
private def s131 : St := child s130 35 0
private theorem h131 : Dead 155 s131 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private def s132 : St := child s130 35 1
private theorem h132 : Dead 155 s132 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private def s133 : St := child s130 35 2
private def b133 : St := walkForced 1 s133
private def s134 : St := child b133 40 0
private theorem h134 : Dead 155 s134 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private def s135 : St := child b133 40 1
private theorem h135 : Dead 155 s135 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private def s136 : St := child b133 40 2
private theorem h136 : Dead 155 s136 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private theorem h133 : Dead 155 s133 := by
  apply forced_sound 1
  apply splitAt (p:=40) (by decide +kernel)
  · exact fun _ => h134
  · exact fun _ => h135
  · exact fun _ => h136
private theorem h130 : Dead 155 s130 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h131
  · exact fun _ => h132
  · exact fun _ => h133
private def s137 : St := child s129 30 1
private theorem h137 : Dead 155 s137 := checked (fuel:=29) (ps:=ps) (by decide +kernel)
private def s138 : St := child s129 30 2
private def b138 : St := walkForced 1 s138
private def s139 : St := child b138 35 0
private theorem h139 : Dead 155 s139 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private def s140 : St := child b138 35 1
private theorem h140 : Dead 155 s140 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private def s141 : St := child b138 35 2
private def b141 : St := walkForced 1 s141
private def s142 : St := child b141 40 0
private theorem h142 : Dead 155 s142 := checked (fuel:=32) (ps:=ps) (by decide +kernel)
private def s143 : St := child b141 40 1
private theorem h143 : Dead 155 s143 := checked (fuel:=34) (ps:=ps) (by decide +kernel)
private def s144 : St := child b141 40 2
private theorem h144 : Dead 155 s144 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private theorem h141 : Dead 155 s141 := by
  apply forced_sound 1
  apply splitAt (p:=40) (by decide +kernel)
  · exact fun _ => h142
  · exact fun _ => h143
  · exact fun _ => h144
private theorem h138 : Dead 155 s138 := by
  apply forced_sound 1
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h139
  · exact fun _ => h140
  · exact fun _ => h141
private theorem h129 : Dead 155 s129 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h130
  · exact fun _ => h137
  · exact fun _ => h138
private def s145 : St := child s128 25 1
private def b145 : St := walkForced 1 s145
private def s146 : St := child b145 30 0
private theorem h146 : Dead 155 s146 := checked (fuel:=36) (ps:=ps) (by decide +kernel)
private def s147 : St := child b145 30 1
private theorem h147 : Dead 155 s147 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private def s148 : St := child b145 30 2
private theorem h148 : Dead 155 s148 := checked (fuel:=29) (ps:=ps) (by decide +kernel)
private theorem h145 : Dead 155 s145 := by
  apply forced_sound 1
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h146
  · exact fun _ => h147
  · exact fun _ => h148
private def s149 : St := child s128 25 2
private def b149 : St := walkForced 1 s149
private def s150 : St := child b149 30 0
private theorem h150 : Dead 155 s150 := checked (fuel:=31) (ps:=ps) (by decide +kernel)
private def s151 : St := child b149 30 1
private theorem h151 : Dead 155 s151 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private def s152 : St := child b149 30 2
private theorem h152 : Dead 155 s152 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private theorem h149 : Dead 155 s149 := by
  apply forced_sound 1
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h150
  · exact fun _ => h151
  · exact fun _ => h152
private theorem h128 : Dead 155 s128 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h129
  · exact fun _ => h145
  · exact fun _ => h149
private def s153 : St := child b127 20 1
private def s154 : St := child s153 25 0
private def b154 : St := walkForced 1 s154
private def s155 : St := child b154 30 0
private theorem h155 : Dead 155 s155 := checked (fuel:=30) (ps:=ps) (by decide +kernel)
private def s156 : St := child b154 30 1
private def b156 : St := walkForced 1 s156
private def s157 : St := child b156 35 0
private theorem h157 : Dead 155 s157 := checked (fuel:=13) (ps:=ps) (by decide +kernel)
private def s158 : St := child b156 35 1
private theorem h158 : Dead 155 s158 := checked (fuel:=34) (ps:=ps) (by decide +kernel)
private theorem h156 : Dead 155 s156 := by
  apply forced_sound 1
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h157
  · exact fun _ => h158
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed b156 35 2 ≠ true)=true)) h)
private def s159 : St := child b154 30 2
private theorem h159 : Dead 155 s159 := checked (fuel:=15) (ps:=ps) (by decide +kernel)
private theorem h154 : Dead 155 s154 := by
  apply forced_sound 1
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h155
  · exact fun _ => h156
  · exact fun _ => h159
private def s160 : St := child s153 25 1
private theorem h160 : Dead 155 s160 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s161 : St := child s153 25 2
private def s162 : St := child s161 30 0
private theorem h162 : Dead 155 s162 := checked (fuel:=29) (ps:=ps) (by decide +kernel)
private def s163 : St := child s161 30 1
private theorem h163 : Dead 155 s163 := checked (fuel:=13) (ps:=ps) (by decide +kernel)
private def s164 : St := child s161 30 2
private theorem h164 : Dead 155 s164 := checked (fuel:=29) (ps:=ps) (by decide +kernel)
private theorem h161 : Dead 155 s161 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h162
  · exact fun _ => h163
  · exact fun _ => h164
private theorem h153 : Dead 155 s153 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h154
  · exact fun _ => h160
  · exact fun _ => h161
private def s165 : St := child b127 20 2
private def s166 : St := child s165 25 0
private def s167 : St := child s166 30 0
private theorem h167 : Dead 155 s167 := checked (fuel:=31) (ps:=ps) (by decide +kernel)
private def s168 : St := child s166 30 1
private theorem h168 : Dead 155 s168 := checked (fuel:=30) (ps:=ps) (by decide +kernel)
private def s169 : St := child s166 30 2
private theorem h169 : Dead 155 s169 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private theorem h166 : Dead 155 s166 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h167
  · exact fun _ => h168
  · exact fun _ => h169
private def s170 : St := child s165 25 1
private theorem h170 : Dead 155 s170 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private def s171 : St := child s165 25 2
private def s172 : St := child s171 30 0
private theorem h172 : Dead 155 s172 := checked (fuel:=31) (ps:=ps) (by decide +kernel)
private def s173 : St := child s171 30 1
private theorem h173 : Dead 155 s173 := checked (fuel:=10) (ps:=ps) (by decide +kernel)
private def s174 : St := child s171 30 2
private theorem h174 : Dead 155 s174 := checked (fuel:=11) (ps:=ps) (by decide +kernel)
private theorem h171 : Dead 155 s171 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h172
  · exact fun _ => h173
  · exact fun _ => h174
private theorem h165 : Dead 155 s165 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h166
  · exact fun _ => h170
  · exact fun _ => h171
private theorem h127 : Dead 155 s127 := by
  apply forced_sound 1
  apply splitAt (p:=20) (by decide +kernel)
  · exact fun _ => h128
  · exact fun _ => h153
  · exact fun _ => h165
private theorem h2 : Dead 155 s2 := by
  apply splitAt (p:=15) (by decide +kernel)
  · exact fun _ => h3
  · exact fun _ => h127
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s2 15 2 ≠ true)=true)) h)
private def s175 : St := child s1 10 1
private def s176 : St := child s175 15 0
private def s177 : St := child s176 20 0
private def s178 : St := child s177 25 0
private def s179 : St := child s178 30 0
private def s180 : St := child s179 35 0
private theorem h180 : Dead 155 s180 := checked (fuel:=31) (ps:=ps) (by decide +kernel)
private def s181 : St := child s179 35 1
private theorem h181 : Dead 155 s181 := checked (fuel:=15) (ps:=ps) (by decide +kernel)
private def s182 : St := child s179 35 2
private theorem h182 : Dead 155 s182 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private theorem h179 : Dead 155 s179 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h180
  · exact fun _ => h181
  · exact fun _ => h182
private def s183 : St := child s178 30 1
private def b183 : St := walkForced 2 s183
private def s184 : St := child b183 35 0
private def s185 : St := child s184 40 0
private theorem h185 : Dead 155 s185 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s186 : St := child s184 40 1
private theorem h186 : Dead 155 s186 := checked (fuel:=33) (ps:=ps) (by decide +kernel)
private theorem h184 : Dead 155 s184 := by
  apply splitAt (p:=40) (by decide +kernel)
  · exact fun _ => h185
  · exact fun _ => h186
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s184 40 2 ≠ true)=true)) h)
private def s187 : St := child b183 35 1
private theorem h187 : Dead 155 s187 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private def s188 : St := child b183 35 2
private theorem h188 : Dead 155 s188 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private theorem h183 : Dead 155 s183 := by
  apply forced_sound 2
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h184
  · exact fun _ => h187
  · exact fun _ => h188
private def s189 : St := child s178 30 2
private def b189 : St := walkForced 1 s189
private def s190 : St := child b189 35 0
private def s191 : St := child s190 40 0
private theorem h191 : Dead 155 s191 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s192 : St := child s190 40 1
private theorem h192 : Dead 155 s192 := checked (fuel:=33) (ps:=ps) (by decide +kernel)
private def s193 : St := child s190 40 2
private theorem h193 : Dead 155 s193 := checked (fuel:=33) (ps:=ps) (by decide +kernel)
private theorem h190 : Dead 155 s190 := by
  apply splitAt (p:=40) (by decide +kernel)
  · exact fun _ => h191
  · exact fun _ => h192
  · exact fun _ => h193
private def s194 : St := child b189 35 1
private theorem h194 : Dead 155 s194 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s195 : St := child b189 35 2
private def b195 : St := walkForced 2 s195
private def s196 : St := child b195 40 0
private theorem h196 : Dead 155 s196 := checked (fuel:=3) (ps:=ps) (by decide +kernel)
private def s197 : St := child b195 40 1
private theorem h197 : Dead 155 s197 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private def s198 : St := child b195 40 2
private theorem h198 : Dead 155 s198 := checked (fuel:=30) (ps:=ps) (by decide +kernel)
private theorem h195 : Dead 155 s195 := by
  apply forced_sound 2
  apply splitAt (p:=40) (by decide +kernel)
  · exact fun _ => h196
  · exact fun _ => h197
  · exact fun _ => h198
private theorem h189 : Dead 155 s189 := by
  apply forced_sound 1
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h190
  · exact fun _ => h194
  · exact fun _ => h195
private theorem h178 : Dead 155 s178 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h179
  · exact fun _ => h183
  · exact fun _ => h189
private def s199 : St := child s177 25 1
private theorem h199 : Dead 155 s199 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private def s200 : St := child s177 25 2
private theorem h200 : Dead 155 s200 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private theorem h177 : Dead 155 s177 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h178
  · exact fun _ => h199
  · exact fun _ => h200
private def s201 : St := child s176 20 1
private def b201 : St := walkForced 1 s201
private def s202 : St := child b201 25 0
private def b202 : St := walkForced 1 s202
private def s203 : St := child b202 30 0
private def s204 : St := child s203 35 0
private def s205 : St := child s204 40 0
private theorem h205 : Dead 155 s205 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s206 : St := child s204 40 1
private theorem h206 : Dead 155 s206 := checked (fuel:=31) (ps:=ps) (by decide +kernel)
private def s207 : St := child s204 40 2
private theorem h207 : Dead 155 s207 := checked (fuel:=32) (ps:=ps) (by decide +kernel)
private theorem h204 : Dead 155 s204 := by
  apply splitAt (p:=40) (by decide +kernel)
  · exact fun _ => h205
  · exact fun _ => h206
  · exact fun _ => h207
private def s208 : St := child s203 35 1
private theorem h208 : Dead 155 s208 := checked (fuel:=12) (ps:=ps) (by decide +kernel)
private def s209 : St := child s203 35 2
private theorem h209 : Dead 155 s209 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private theorem h203 : Dead 155 s203 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h204
  · exact fun _ => h208
  · exact fun _ => h209
private def s210 : St := child b202 30 1
private def b210 : St := walkForced 1 s210
private def s211 : St := child b210 35 0
private def b211 : St := walkForced 2 s211
private def s212 : St := child b211 40 0
private theorem h212 : Dead 155 s212 := checked (fuel:=31) (ps:=ps) (by decide +kernel)
private def s213 : St := child b211 40 1
private def b213 : St := walkForced 2 s213
private def s214 : St := child b213 45 0
private theorem h214 : Dead 155 s214 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private def s215 : St := child b213 45 2
private theorem h215 : Dead 155 s215 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private theorem h213 : Dead 155 s213 := by
  apply forced_sound 2
  apply splitAt (p:=45) (by decide +kernel)
  · exact fun _ => h214
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed b213 45 1 ≠ true)=true)) h)
  · exact fun _ => h215
private theorem h211 : Dead 155 s211 := by
  apply forced_sound 2
  apply splitAt (p:=40) (by decide +kernel)
  · exact fun _ => h212
  · exact fun _ => h213
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed b211 40 2 ≠ true)=true)) h)
private def s216 : St := child b210 35 1
private theorem h216 : Dead 155 s216 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s217 : St := child b210 35 2
private theorem h217 : Dead 155 s217 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private theorem h210 : Dead 155 s210 := by
  apply forced_sound 1
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h211
  · exact fun _ => h216
  · exact fun _ => h217
private theorem h202 : Dead 155 s202 := by
  apply forced_sound 1
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h203
  · exact fun _ => h210
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed b202 30 2 ≠ true)=true)) h)
private def s218 : St := child b201 25 1
private theorem h218 : Dead 155 s218 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private def s219 : St := child b201 25 2
private theorem h219 : Dead 155 s219 := checked (fuel:=30) (ps:=ps) (by decide +kernel)
private theorem h201 : Dead 155 s201 := by
  apply forced_sound 1
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h202
  · exact fun _ => h218
  · exact fun _ => h219
private def s220 : St := child s176 20 2
private def b220 : St := walkForced 1 s220
private def s221 : St := child b220 25 0
private def s222 : St := child s221 30 0
private def s223 : St := child s222 35 0
private theorem h223 : Dead 155 s223 := checked (fuel:=31) (ps:=ps) (by decide +kernel)
private def s224 : St := child s222 35 1
private theorem h224 : Dead 155 s224 := checked (fuel:=15) (ps:=ps) (by decide +kernel)
private def s225 : St := child s222 35 2
private theorem h225 : Dead 155 s225 := checked (fuel:=12) (ps:=ps) (by decide +kernel)
private theorem h222 : Dead 155 s222 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h223
  · exact fun _ => h224
  · exact fun _ => h225
private def s226 : St := child s221 30 1
private def b226 : St := walkForced 2 s226
private def s227 : St := child b226 35 0
private def s228 : St := child s227 40 0
private theorem h228 : Dead 155 s228 := checked (fuel:=32) (ps:=ps) (by decide +kernel)
private def s229 : St := child s227 40 1
private theorem h229 : Dead 155 s229 := checked (fuel:=34) (ps:=ps) (by decide +kernel)
private theorem h227 : Dead 155 s227 := by
  apply splitAt (p:=40) (by decide +kernel)
  · exact fun _ => h228
  · exact fun _ => h229
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s227 40 2 ≠ true)=true)) h)
private def s230 : St := child b226 35 1
private theorem h230 : Dead 155 s230 := checked (fuel:=10) (ps:=ps) (by decide +kernel)
private def s231 : St := child b226 35 2
private theorem h231 : Dead 155 s231 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private theorem h226 : Dead 155 s226 := by
  apply forced_sound 2
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h227
  · exact fun _ => h230
  · exact fun _ => h231
private def s232 : St := child s221 30 2
private def b232 : St := walkForced 1 s232
private def s233 : St := child b232 35 0
private def b233 : St := walkForced 1 s233
private def s234 : St := child b233 40 0
private theorem h234 : Dead 155 s234 := checked (fuel:=30) (ps:=ps) (by decide +kernel)
private def s235 : St := child b233 40 2
private def b235 : St := walkForced 2 s235
private def s236 : St := child b235 45 0
private theorem h236 : Dead 155 s236 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private def s237 : St := child b235 45 1
private theorem h237 : Dead 155 s237 := checked (fuel:=30) (ps:=ps) (by decide +kernel)
private def s238 : St := child b235 45 2
private theorem h238 : Dead 155 s238 := checked (fuel:=3) (ps:=ps) (by decide +kernel)
private theorem h235 : Dead 155 s235 := by
  apply forced_sound 2
  apply splitAt (p:=45) (by decide +kernel)
  · exact fun _ => h236
  · exact fun _ => h237
  · exact fun _ => h238
private theorem h233 : Dead 155 s233 := by
  apply forced_sound 1
  apply splitAt (p:=40) (by decide +kernel)
  · exact fun _ => h234
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed b233 40 1 ≠ true)=true)) h)
  · exact fun _ => h235
private def s239 : St := child b232 35 1
private theorem h239 : Dead 155 s239 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private def s240 : St := child b232 35 2
private theorem h240 : Dead 155 s240 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private theorem h232 : Dead 155 s232 := by
  apply forced_sound 1
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h233
  · exact fun _ => h239
  · exact fun _ => h240
private theorem h221 : Dead 155 s221 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h222
  · exact fun _ => h226
  · exact fun _ => h232
private def s241 : St := child b220 25 1
private theorem h241 : Dead 155 s241 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private def s242 : St := child b220 25 2
private theorem h242 : Dead 155 s242 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private theorem h220 : Dead 155 s220 := by
  apply forced_sound 1
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h221
  · exact fun _ => h241
  · exact fun _ => h242
private theorem h176 : Dead 155 s176 := by
  apply splitAt (p:=20) (by decide +kernel)
  · exact fun _ => h177
  · exact fun _ => h201
  · exact fun _ => h220
private def s243 : St := child s175 15 1
private def s244 : St := child s243 20 0
private def b244 : St := walkForced 1 s244
private def s245 : St := child b244 25 0
private def s246 : St := child s245 30 0
private theorem h246 : Dead 155 s246 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s247 : St := child s245 30 1
private theorem h247 : Dead 155 s247 := checked (fuel:=31) (ps:=ps) (by decide +kernel)
private def s248 : St := child s245 30 2
private theorem h248 : Dead 155 s248 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private theorem h245 : Dead 155 s245 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h246
  · exact fun _ => h247
  · exact fun _ => h248
private def s249 : St := child b244 25 1
private theorem h249 : Dead 155 s249 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private theorem h244 : Dead 155 s244 := by
  apply forced_sound 1
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h245
  · exact fun _ => h249
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed b244 25 2 ≠ true)=true)) h)
private def s250 : St := child s243 20 1
private def s251 : St := child s250 25 0
private theorem h251 : Dead 155 s251 := checked (fuel:=36) (ps:=ps) (by decide +kernel)
private def s252 : St := child s250 25 1
private def s253 : St := child s252 30 0
private theorem h253 : Dead 155 s253 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private def s254 : St := child s252 30 1
private def s255 : St := child s254 35 0
private theorem h255 : Dead 155 s255 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private def s256 : St := child s254 35 1
private theorem h256 : Dead 155 s256 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private def s257 : St := child s254 35 2
private theorem h257 : Dead 155 s257 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private theorem h254 : Dead 155 s254 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h255
  · exact fun _ => h256
  · exact fun _ => h257
private def s258 : St := child s252 30 2
private theorem h258 : Dead 155 s258 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private theorem h252 : Dead 155 s252 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h253
  · exact fun _ => h254
  · exact fun _ => h258
private def s259 : St := child s250 25 2
private theorem h259 : Dead 155 s259 := checked (fuel:=32) (ps:=ps) (by decide +kernel)
private theorem h250 : Dead 155 s250 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h251
  · exact fun _ => h252
  · exact fun _ => h259
private def s260 : St := child s243 20 2
private def s261 : St := child s260 25 0
private theorem h261 : Dead 155 s261 := checked (fuel:=15) (ps:=ps) (by decide +kernel)
private def s262 : St := child s260 25 1
private theorem h262 : Dead 155 s262 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s263 : St := child s260 25 2
private theorem h263 : Dead 155 s263 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private theorem h260 : Dead 155 s260 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h261
  · exact fun _ => h262
  · exact fun _ => h263
private theorem h243 : Dead 155 s243 := by
  apply splitAt (p:=20) (by decide +kernel)
  · exact fun _ => h244
  · exact fun _ => h250
  · exact fun _ => h260
private def s264 : St := child s175 15 2
private def s265 : St := child s264 20 0
private def s266 : St := child s265 25 0
private theorem h266 : Dead 155 s266 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s267 : St := child s265 25 1
private theorem h267 : Dead 155 s267 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private def s268 : St := child s265 25 2
private theorem h268 : Dead 155 s268 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private theorem h265 : Dead 155 s265 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h266
  · exact fun _ => h267
  · exact fun _ => h268
private def s269 : St := child s264 20 1
private theorem h269 : Dead 155 s269 := checked (fuel:=32) (ps:=ps) (by decide +kernel)
private def s270 : St := child s264 20 2
private def s271 : St := child s270 25 0
private def s272 : St := child s271 30 0
private theorem h272 : Dead 155 s272 := checked (fuel:=13) (ps:=ps) (by decide +kernel)
private def s273 : St := child s271 30 1
private theorem h273 : Dead 155 s273 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s274 : St := child s271 30 2
private theorem h274 : Dead 155 s274 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private theorem h271 : Dead 155 s271 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h272
  · exact fun _ => h273
  · exact fun _ => h274
private def s275 : St := child s270 25 1
private theorem h275 : Dead 155 s275 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private def s276 : St := child s270 25 2
private theorem h276 : Dead 155 s276 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private theorem h270 : Dead 155 s270 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h271
  · exact fun _ => h275
  · exact fun _ => h276
private theorem h264 : Dead 155 s264 := by
  apply splitAt (p:=20) (by decide +kernel)
  · exact fun _ => h265
  · exact fun _ => h269
  · exact fun _ => h270
private theorem h175 : Dead 155 s175 := by
  apply splitAt (p:=15) (by decide +kernel)
  · exact fun _ => h176
  · exact fun _ => h243
  · exact fun _ => h264
private theorem h1 : Dead 155 s1 := by
  apply splitAt (p:=10) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h175
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s1 10 2 ≠ true)=true)) h)
private theorem h0 : Dead 155 s0 := by
  apply splitAt (p:=5) (by decide +kernel)
  · exact fun _ => h1
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 5 1 ≠ true)=true)) h)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 5 2 ≠ true)=true)) h)
theorem result : ¬TargetSums.Avoidable 155 3 := KS155.initial h0
end Composite155

theorem TargetSums.composite_155 : TargetSums.composite_155.Statement := Composite155.result
