module

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.NormNum

/-! # Sample path regularity in the gap equation (7.33)

These are deterministic tests of what a support bound on σ₂ implies. They
make no probabilistic assertion about the paths of a specified process.
-/

open Set
open scoped ContDiff

namespace GapRegularityTests

noncomputable section

/-- At the interior time one, any prescribed derivative is compatible with
the amplitude bound, even for a smooth disturbance. -/
theorem arbitrary_slope (r : ℝ) :
    ∃ σ₂ : ℝ → ℝ, ContDiff ℝ ∞ σ₂ ∧ (∀ t, |σ₂ t| ≤ 2) ∧ HasDerivAt σ₂ r 1 := by
  refine ⟨fun t ↦ Real.sin (r * (t - 1)), by fun_prop,
    fun _ ↦ (Real.abs_sin_le_one _).trans (by norm_num), ?_⟩
  simpa using (((hasDerivAt_id' (1 : ℝ)).sub_const 1).const_mul r).sin

def kink (t : ℝ) : ℝ := min 2 |t - 1|

/-- A continuous bounded disturbance may lack a derivative at a positive time. -/
theorem bounded_kink :
    Continuous kink ∧ (∀ t, |kink t| ≤ 2) ∧ ¬ DifferentiableAt ℝ kink 1 := by
  refine ⟨by unfold kink; fun_prop, fun t ↦ ?_, ?_⟩
  · unfold kink
    rw [abs_of_nonneg (le_min (by norm_num) (abs_nonneg _))]
    exact min_le_left _ _
  · intro h
    have he : DifferentiableAt ℝ kink ((fun t : ℝ ↦ t + 1) 0) := by simpa using h
    have ha : DifferentiableAt ℝ (fun t : ℝ ↦ t + 1) 0 := by fun_prop
    apply not_differentiableAt_abs_zero
    refine (he.comp 0 ha).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (by norm_num : (-2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 2)]
      with t ht
    simp [kink, min_eq_right (abs_lt.mpr ht).le]

/-- In (7.33) differentiability of speed cannot remove the corner from
the gap rate. A classical second derivative would require more regularity. -/
theorem gap_rate (vp : ℝ) {v : ℝ → ℝ} (hv : DifferentiableAt ℝ v 1) :
    ¬ DifferentiableAt ℝ (fun t ↦ kink t + vp - v t) 1 := by
  intro h
  apply bounded_kink.2.2
  simpa using (h.add hv).sub_const vp

end

end GapRegularityTests
