import TargetSums.Statements
import TargetSums.Research.KernelSearch

namespace DxPrimeWindow140To160
open TargetSums TargetSums.KernelSearch
set_option maxRecDepth 100000
set_option maxHeartbeats 0

-- Soundness: Reticuli's KernelSearch. The candidate mask has 62 distinct entries.
private theorem forced149 : ¬ Avoidable 149 3 := by
  rintro ⟨f,hf⟩
  let u : Nat := 0x144000008bfffffffffffffe
  let s : Nat := 1 <<< 149
  have no := dead_false 149 f hf 63 s s s u 0 1 2 (by decide)
    (supply_start 149 f 0 u) (supply_start 149 f 1 u) (supply_start 149 f 2 u)
  have yes : dead 149 63 s s s u = true := by decide +kernel
  rw [no] at yes
  cases yes

-- Soundness: Reticuli's KernelSearch. The candidate mask has 65 distinct entries.
private theorem forced151 : ¬ Avoidable 151 3 := by
  rintro ⟨f,hf⟩
  let u : Nat := 0x480200411ffffffffffffffe
  let s : Nat := 1 <<< 151
  have no := dead_false 151 f hf 66 s s s u 0 1 2 (by decide)
    (supply_start 151 f 0 u) (supply_start 151 f 1 u) (supply_start 151 f 2 u)
  have yes : dead 151 66 s s s u = true := by decide +kernel
  rw [no] at yes
  cases yes

-- Soundness: Reticuli's KernelSearch. The candidate mask has 65 distinct entries.
private theorem forced157 : ¬ Avoidable 157 3 := by
  rintro ⟨f,hf⟩
  let u : Nat := 0x40021000dffffffffffffffe
  let s : Nat := 1 <<< 157
  have no := dead_false 157 f hf 66 s s s u 0 1 2 (by decide)
    (supply_start 157 f 0 u) (supply_start 157 f 1 u) (supply_start 157 f 2 u)
  have yes : dead 157 66 s s s u = true := by decide +kernel
  rw [no] at yes
  cases yes

theorem prime_window_140_160 : ∀ p : Nat, 140 ≤ p → p < 160 → TargetSums.PrimeCase p → ¬TargetSums.Avoidable p 3 := by
  intro p lo hi prime
  have tab : ∀ i : Fin 160, i.val < 140 ∨ i.val=149 ∨ i.val=151 ∨ i.val=157 ∨
      ∃ a b : Fin 160, 2 ≤ a.val ∧ 2 ≤ b.val ∧ i.val=a.val*b.val := by decide +kernel
  rcases tab ⟨p,hi⟩ with sm|h149|h151|h157|⟨a,b,ha,hb,e⟩
  · change p < 140 at sm; omega
  · change p=149 at h149; subst p; exact forced149
  · change p=151 at h151; subst p; exact forced151
  · change p=157 at h157; subst p; exact forced157
  · exact (prime ⟨a.val,b.val,ha,hb,e⟩).elim
end DxPrimeWindow140To160
