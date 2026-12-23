module

import ILeanSafeAutonomyCBF.Learning.ContinuousLabels
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Boundary cases of continuous exact label realization -/

open Set SafeAutonomyCBF.Learning

namespace ContinuousLabelsTests

noncomputable section

variable {E : Type*} [PseudoMetricSpace E]

/-- Empty positives must all be rejected, even though Mathlib's real-valued
distance to the empty set is zero. -/
theorem empty_score (x : E) : distanceScore ∅ x = -1 := by simp [distanceScore]

example : FitsStates id (distanceScore (∅ : Set E)) (· ∈ (∅ : Set E)) univ := by
  intro x _
  simp [empty_score]

example : FitsStates id (distanceScore (univ : Set E)) (· ∈ (univ : Set E)) univ := by
  intro x _
  simp only [distanceScore_nonneg_iff, closure_univ, mem_univ]

example (D : Set E) :
    ∃ H : E → ℝ, Continuous H ∧ FitsStates id H (· ∈ D) ∅ := by
  apply exists_continuous_fitsStates_id_on_iff.mpr
  have he : (Subtype.val : (∅ : Set E) → E) ⁻¹' D = ∅ :=
    eq_empty_of_forall_notMem fun x _ ↦ x.property
  rw [he]
  exact isClosed_empty

/-- For the closed singleton the particular distance witness is not
differentiable. This is not an obstruction to a different smooth score. -/
theorem singleton :
    FitsStates id (distanceScore ({0} : Set ℝ)) (· ∈ ({0} : Set ℝ)) univ ∧
    ¬ DifferentiableAt ℝ (distanceScore ({0} : Set ℝ)) 0 := by
  constructor
  · intro x _
    rw [distanceScore_nonneg_iff, isClosed_singleton.closure_eq]
    rfl
  · intro h
    have he : -(distanceScore ({0} : Set ℝ)) = (abs : ℝ → ℝ) := by
      funext x
      simp [distanceScore, Metric.infDist_singleton]
    have hd := h.neg
    rw [he] at hd
    exact not_differentiableAt_abs_zero hd

theorem smooth_singleton :
    ContDiff ℝ ⊤ (fun x : ℝ ↦ -(x ^ 2)) ∧
    FitsStates id (fun x : ℝ ↦ -(x ^ 2)) (· ∈ ({0} : Set ℝ)) univ := by
  refine ⟨(contDiff_id.pow 2).neg, ?_⟩
  intro x _
  simp only [id_eq, neg_nonneg, mem_singleton_iff]
  exact ⟨fun h ↦ sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg x)),
    fun h ↦ by rw [h, zero_pow (by decide)]⟩

end
end ContinuousLabelsTests
