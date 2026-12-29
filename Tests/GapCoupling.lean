module

import all Tests.Counterexamples.GapFlip
import ILeanSafeAutonomyCBF.EventDriven.GapRegular
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The role of coupling in counterexample 166

Compare a constant sample path with the reflected path. At the same
fixed unit gap and equal vehicle speeds, the reflection attains the
largest joint failure probability allowed by the outgoing uniform law.
-/

open MeasureTheory ProbabilityTheory Set Counterexamples.GapFlip
open SafeAutonomyCBF.EventDriven.Gap

namespace GapCoupling

noncomputable section

def lost {Ω : Type*} (X Y : Ω → ℝ) : Set Ω := {ω | 0 ≤ X ω + 1 ∧ Y ω + 1 < 0}

/-- No independence or uniformity of X is needed for the upper bound. -/
theorem upper {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (X : Ω → ℝ)
    {Y : Ω → ℝ} (hY : pdf.IsUniform Y support μ) :
    μ (lost X Y) ≤ 1 / 4 := by
  have sub : lost X Y ⊆ Y ⁻¹' Iio (-1) := by
    intro ω h
    exact show Y ω < -1 by linarith only [h.2]
  have eq : (fun u : ℝ ↦ -u) ⁻¹' Iio (-1) = failure := by
    rw [failure_eq]
    ext u
    simp
  have mass := one_quarter
  rw [← eq, uniform_neg.measure_preimage measurableSet_Iio] at mass
  exact (measure_mono sub).trans (le_of_eq ((hY.measure_preimage measurableSet_Iio).trans mass))

def constant (_t u : ℝ) := u

theorem regular (u : ℝ) :
    RegularRate (fun t ↦ constant t u) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) univ 0 0 := by
  constructor
  · exact fun t _ ↦ (hasDerivAt_const t _).hasDerivWithinAt
  · exact fun t _ ↦ (hasDerivAt_const t _).hasDerivWithinAt
  · simp
  · simp

theorem same_marginals (s : ℝ) :
    (∀ t, pdf.IsUniform (constant t) support law ∧ pdf.IsUniform (σ₂ s t) support law) ∧
    law (lost (constant (s-1)) (constant s)) = 0 ∧
    law (lost (σ₂ s (s-1)) (σ₂ s s)) = 1/4 := by
  refine ⟨fun t ↦ ⟨uniform_id, uniform_time s t⟩, ?_, ?_⟩
  · have he : lost (constant (s-1)) (constant s) = ∅ := by
      exact eq_empty_of_forall_notMem (fun _ h ↦ h.2.not_ge h.1)
    rw [he, measure_empty]
  · have left : σ₂ s (s-1) = id := by
      funext u
      simp [σ₂]
    have right : σ₂ s s = fun u ↦ -u := by funext u; simp [σ₂]
    rw [left, right]
    exact one_quarter

end

end GapCoupling
