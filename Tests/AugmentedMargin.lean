module

import all Tests.FeedbackPlant
import all Tests.FeedbackRounds
import all Tests.Counterexamples.StateLabels
import ILeanSafeAutonomyCBF.Learning.AugmentedMargin
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Two sufficient conditions for the augmented problem of counterexample 112

The finite cover uses one retained draw and quantitative information about
both rows. The closure argument instead uses the whole open ray.
-/

open Set Metric SafeAutonomyCBF.Learning FeedbackPlant FeedbackRounds
open StateLabelsCounterexample (O row)

namespace AugmentedMarginTest

noncomputable section

theorem center :
    5 ∈ second.rows ∧ second.state 5 = 3 ∧ second.sign 5 = 1 ∧ second.queries 5 = 1 := by
  norm_num [second]

/-- With u = 1 the residuals are x - 1 and x - 2, respectively. -/
theorem margin : O.AugmentedMargin () C (O.τ.tick 0) (second.state 5) 1 1 := by
  rw [center.2.1, C]
  refine ⟨⟨zero_le_one, le_rfl⟩, fun _ ↦ ⟨1, ?_, ?_⟩, fun _ ↦ ⟨1, ?_, ?_⟩⟩
  · apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x _ y _
    rw [row, row, Real.dist_eq, Real.dist_eq,
      show -2 + x + 1 - (-2 + y + 1) = x - y by linarith]
    norm_num
  · rw [row]
    norm_num
  · apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x _ y _
    rw [learned, learned, Real.dist_eq, Real.dist_eq,
      show -2 + 1 + (x - 1) - (-2 + 1 + (y - 1)) = x - y by linarith]
    norm_num
  · rw [learned]
    norm_num

theorem covered :
    ∀ x ∈ Icc (2 : ℝ) 4, (O.augmented () C (O.τ.tick 0, x)).IsFeasible := by
  apply Online.augmented_of_cover (centers := {5}) (s := second.state) (ρ := fun _ ↦ 1)
  · intro x hx
    refine ⟨5, Finset.mem_singleton_self _, ?_⟩
    rw [center.2.1, mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> linarith [hx.1, hx.2]
  · intro i hi
    obtain rfl := Finset.mem_singleton.mp hi
    exact ⟨1, margin⟩

/-- A new point certified without computing its label via the threshold. -/
theorem unseen :
    (∀ i ∈ first.pool, first.state i ≠ 5 / 2) ∧
    (∀ i ∈ second.pool, second.state i ≠ 5 / 2) ∧
    (O.augmented () C (O.τ.tick 0, 5 / 2)).IsFeasible := by
  refine ⟨?_, ?_, covered _ (by norm_num)⟩ <;> norm_num [first, second]

/-- Feasibility on the open ray comes from the analytic threshold,
independently of both finite pools. Compactness extends it to x = 2. -/
theorem dense :
    ∀ x ∈ Ici (2 : ℝ), (O.augmented () C (O.τ.tick 0, x)).IsFeasible := by
  apply Online.augmented_of_dense (A := Ioi 2) isCompact_Icc
  · rintro ⟨⟩
    simp only [row]
    exact (continuous_const.add continuous_fst).add continuous_snd
  · rintro ⟨⟩
    simp only [C, learned]
    exact (continuous_const.add continuous_snd).add (continuous_fst.sub continuous_const)
  · intro x hx
    exact (aug_iff x).mpr (le_of_lt hx)
  · rw [closure_Ioi]

end
end AugmentedMarginTest
