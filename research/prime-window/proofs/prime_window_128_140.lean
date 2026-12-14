import TargetSums.Statements
import TargetSums.Research.KernelSearch

namespace DxPrimeWindow128To140
open TargetSums TargetSums.KernelSearch
set_option maxRecDepth 100000
set_option maxHeartbeats 0

-- Soundness: Reticuli's KernelSearch. The candidate mask has 57 distinct entries.
private theorem forced131 : ¬ Avoidable 131 3 := by
  rintro ⟨f,hf⟩
  let u : Nat := 0x20050a067fffffffffffe
  let s : Nat := 1 <<< 131
  have no := dead_false 131 f hf 58 s s s u 0 1 2 (by decide)
    (supply_start 131 f 0 u) (supply_start 131 f 1 u) (supply_start 131 f 2 u)
  have yes : dead 131 58 s s s u = true := by decide +kernel
  rw [no] at yes
  cases yes

-- Soundness: Reticuli's KernelSearch. The candidate mask has 60 distinct entries.
private theorem forced137 : ¬ Avoidable 137 3 := by
  rintro ⟨f,hf⟩
  let u : Nat := 0x20004803fffffffffffffe
  let s : Nat := 1 <<< 137
  have no := dead_false 137 f hf 61 s s s u 0 1 2 (by decide)
    (supply_start 137 f 0 u) (supply_start 137 f 1 u) (supply_start 137 f 2 u)
  have yes : dead 137 61 s s s u = true := by decide +kernel
  rw [no] at yes
  cases yes

-- Soundness: Reticuli's KernelSearch. The candidate mask has 63 distinct entries.
private theorem forced139 : ¬ Avoidable 139 3 := by
  rintro ⟨f,hf⟩
  let u : Nat := 0x80a00057fffffffffffffe
  let s : Nat := 1 <<< 139
  have no := dead_false 139 f hf 64 s s s u 0 1 2 (by decide)
    (supply_start 139 f 0 u) (supply_start 139 f 1 u) (supply_start 139 f 2 u)
  have yes : dead 139 64 s s s u = true := by decide +kernel
  rw [no] at yes
  cases yes

theorem prime_window_128_140 : ∀ p : Nat, 128 ≤ p → p < 140 → TargetSums.PrimeCase p → ¬TargetSums.Avoidable p 3 := by
  intro p lo hi prime
  have tab : ∀ i : Fin 140, i.val < 128 ∨ i.val=131 ∨ i.val=137 ∨ i.val=139 ∨
      ∃ a b : Fin 140, 2 ≤ a.val ∧ 2 ≤ b.val ∧ i.val=a.val*b.val := by decide +kernel
  rcases tab ⟨p,hi⟩ with sm|h131|h137|h139|⟨a,b,ha,hb,e⟩
  · change p < 128 at sm; omega
  · change p=131 at h131; subst p; exact forced131
  · change p=137 at h137; subst p; exact forced137
  · change p=139 at h139; subst p; exact forced139
  · exact (prime ⟨a.val,b.val,ha,hb,e⟩).elim
end DxPrimeWindow128To140
