module

import ILeanSafeAutonomyCBF.Synthesis.AdaptiveComparison
import ILeanSafeAutonomyCBF.Synthesis.AdaptiveDimension
import Mathlib.Tactic.NormNum

/-! # Edge cases for the comparison in Section 6.3.2 -/

open Set SafeAutonomyCBF SafeAutonomyCBF.AdaptiveComparison

namespace Tests.AdaptiveComparison

noncomputable section

/-- The terminal multiplier cannot repair a missing joint auxiliary input. -/
def program (V : Set ℝ) (s : ℝ) : PACBF.Program (ℝ × ℝ) 1 :=
  ⟨{w | w.2 ∈ V}, fun w ↦ w.1, s, fun w _ ↦ w.2, fun z ↦ z.1.1 ^ 2⟩

example : penaltyCommands (program ∅ 1) univ = ∅ := by
  ext u
  rw [free_iff]
  simp [program]

example (u : ℝ) : u ∈ penaltyCommands (program univ 0) univ ↔ 0 ≤ u := by
  rw [free_iff]
  simp [program]

example : penaltyCommands (program univ (-1)) (Iic 2) = Ici 0 := by
  ext u
  rw [capped_iff _ _ (by norm_num)]
  norm_num [program]

example : cut 0 1 2 = cut 0 1 3 := by rw [cut_eq_iff]; norm_num
example : cut 0 1 2 ⊂ cut 0 1 1 := by rw [cut_strict_iff]; norm_num
example : cut 0 1 (-3) ⊆ cut 0 1 (-1) := by rw [cut_subset_iff]; norm_num

example : Module.finrank ℝ (PenaltyDecision ℝ 1) = 2 ∧
    Module.finrank ℝ ((ℝ × ℝ) × ℝ) = 3 ∧
    Module.finrank ℝ (PenaltyDecision ℝ 2) = 4 := by
  rw [penalty_finrank ℝ (by decide : 0 < 1), penalty_finrank ℝ (by decide : 0 < 2),
    RACBF.decision_finrank, Module.finrank_self]
  decide

/-- The same strictly increasing cubic model for both decision spaces. -/
example (m : ℕ) (hm : 0 < m) :
    (Module.finrank ℝ ((ℝ × ℝ) × ℝ) : ℝ) ^ 3 <
      (Module.finrank ℝ (PenaltyDecision ℝ m) : ℝ) ^ 3 ↔ 2 ≤ m := by
  apply model_order ℝ hm (f := fun n ↦ (n : ℝ) ^ 3)
  intro a b hab
  exact pow_lt_pow_left₀ (by exact_mod_cast hab) (Nat.cast_nonneg _) (by decide)

/-- Synthetic costs at q = 1, m = 2. The 37 units saved in the cubic term
are exactly canceled by 37 extra units, and reversed by 38. -/
example :
    let f : ℕ → ℝ := fun n ↦ (n : ℝ) ^ 3
    f 3 < f 4 ∧ f 3 + 37 = f 4 ∧ f 4 < f 3 + 38 ∧
    (∀ e : ℝ, f 3 + e < f 4 + 0 ↔ e < 37) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, fun e ↦ ?_⟩
  have h := total_cost_iff (fun n ↦ (n : ℝ) ^ 3) 4 3 0 e
  norm_num at h ⊢
  exact h

end

end Tests.AdaptiveComparison
