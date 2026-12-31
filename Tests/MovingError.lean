module

import ILeanSafeAutonomyCBF.CLF.MovingError
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Disturbance and slack boundaries for moving-reference estimates -/

open SafeAutonomyCBF.MovingError Set Filter Topology

namespace MovingErrorTests

/-- The nominal row holds with zero slack but a persistent disturbance
maintains an error of minus one. The bound with η = 1 is attained for every t. -/
theorem persistent {t : ℝ} (ht : 0 ≤ t) :
    (-1 : ℝ) ^ 2 ≤ envelope (-1) (2 - 1) (0 + 1 ^ 2 / 1) (t - 0) ∧
    envelope (-1) (2 - 1) (0 + 1 ^ 2 / 1) (t - 0) = 1 ∧
    ¬ (∀ d : ℝ, |d| ≤ 1 → 2 * (-1) * (1 + d) + 2 * (-1) ^ 2 ≤ 0) := by
  refine ⟨nominal_bound (y := fun _ ↦ -1) (v := fun _ ↦ 1) (d := fun _ ↦ -1)
    (δ := fun _ ↦ 0) one_pos (by norm_num) ?_ (by norm_num) (by norm_num)
    (by norm_num) ht, ?_, ?_⟩
  · intro s _
    simpa using hasDerivWithinAt_const s (Icc 0 t) (-1 : ℝ)
  · unfold envelope
    ring
  · rw [← robust_iff (by norm_num : (0 : ℝ) ≤ 1)]
    norm_num

/-- The robust row is sharp too. A permanent slack of two allows unit
error even with the full disturbance margin. -/
theorem slack_limit {t : ℝ} (ht : 0 ≤ t) :
    (1 : ℝ) ^ 2 ≤ envelope 1 2 2 (t - 0) ∧ envelope 1 2 2 (t - 0) = 1 := by
  refine ⟨robust_bound (y := fun _ ↦ 1) (v := fun _ ↦ -1) (d := fun _ ↦ 1)
    (δ := fun _ ↦ 2) (W := 1) (by norm_num) ?_ (by norm_num) (by norm_num)
    (by norm_num) ht, ?_⟩
  · intro s _
    simpa using hasDerivWithinAt_const s (Icc 0 t) (1 : ℝ)
  · unfold envelope
    ring

/-- A vanishing error does not require a zero rate at that instant. -/
theorem zero_error (v ε : ℝ) :
    ∀ d : ℝ, |d| ≤ 1 → 2 * 0 * (v + d) + ε * 0 ^ 2 ≤ 0 :=
  (robust_iff one_pos.le).mp (by simp)

/-- With y = exp(-t), the nominal rate -2y offsets a vanishing disturbance y. -/
theorem nominal_example : Tendsto (fun s : ℝ ↦ Real.exp (-s)) atTop (𝓝 0) := by
  refine nominal_tendsto (ε := 2) (a := 0) (v := fun s ↦ -2 * Real.exp (-s))
    (d := fun s ↦ Real.exp (-s)) (δ := fun _ ↦ 0) (by norm_num)
    ?_ ?_ tendsto_const_nhds (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  · intro s _
    convert (hasDerivAt_id' s).neg.exp.hasDerivWithinAt using 1
    simp only [Pi.neg_apply]
    ring
  · intro s _
    nlinarith only [sq_nonneg (Real.exp (-s))]

/-- A different rate -y-1 compensates a nonvanishing perturbation of one. -/
theorem robust_example : Tendsto (fun s : ℝ ↦ Real.exp (-s)) atTop (𝓝 0) := by
  refine robust_tendsto (ε := 2) (a := 0) (v := fun s ↦ -Real.exp (-s) - 1)
    (d := fun _ ↦ 1) (W := 1) (δ := fun _ ↦ 0) (by norm_num)
    ?_ ?_ tendsto_const_nhds (by norm_num)
  · intro s _
    convert (hasDerivAt_id' s).neg.exp.hasDerivWithinAt using 1
    simp only [Pi.neg_apply]
    ring
  · intro s _
    rw [abs_of_pos (Real.exp_pos _)]
    exact le_of_eq (by ring)

end MovingErrorTests
