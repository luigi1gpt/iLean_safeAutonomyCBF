module

import all Tests.Counterexamples.HeldHOCBF
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Continuous trajectory for counterexample 54

Halve the initial state in counterexample 44, retaining its plant, box and
gains. The feedback making the final row zero stays strictly within the
box along this trajectory. The exponential tangent bound gives its exact
maximum without a discretization of time.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open Examples.DoubleIntegrator Counterexamples.HeldHOCBF

namespace Counterexamples.HeldComparison

noncomputable section

def flow (t : ℝ) : ℝ × ℝ :=
  ((7 / 12800 + 3 * t / 160) * Real.exp (-80 * t),
    (-1 / 40 - 3 * t / 2) * Real.exp (-80 * t))

def feedback (p : Point) : ℝ := -160 * p.2.2 - 6400 * p.2.1

theorem feedback_continuous : Continuous feedback :=
  (continuous_const.mul continuous_snd.snd).sub (continuous_const.mul continuous_snd.fst)

theorem flow_initial : flow 0 = (7 / 12800, -1 / 40) := by simp [flow]

theorem feedback_flow (t : ℝ) :
    feedback (t, flow t) = (1 / 2 + 120 * t) * Real.exp (-80 * t) := by
  simp only [feedback, flow]
  ring

theorem flow_solution : IsSolutionFrom (plant.closedLoop feedback) flow 0 := by
  intro t _
  have ht := (hasDerivAt_id' t).const_mul 3
  have he := ((hasDerivAt_id' t).const_mul (-80)).exp
  have hq := ((ht.div_const 160).const_add (7 / 12800)).mul he
  have hv := ((ht.div_const 2).const_sub (-1 / 40)).mul he
  convert (hq.prodMk hv).hasDerivWithinAt using 1
  · rfl
  · ext <;> simp [closedLoop, feedback, flow, plant, integrator] <;> ring

theorem feedback_peak :
    feedback (1 / 120, flow (1 / 120)) = 3 / 2 * Real.exp (-2 / 3) := by
  rw [feedback_flow]
  norm_num

/-- Strict away from the peak, since exp(s) exceeds 1+s for nonzero s. -/
theorem feedback_lt_peak {t : ℝ} (ht : t ≠ 1 / 120) :
    feedback (t, flow t) < feedback (1 / 120, flow (1 / 120)) := by
  have hs := Real.add_one_lt_exp (show 80 * t - 2 / 3 ≠ 0 from by
    intro h
    exact ht (by linarith))
  rw [feedback_peak, feedback_flow]
  calc
    _ < 3 / 2 * Real.exp (80 * t - 2 / 3) * Real.exp (-80 * t) :=
      mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos _)
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf

theorem feedback_le_peak (t : ℝ) :
    feedback (t, flow t) ≤ feedback (1 / 120, flow (1 / 120)) := by
  rcases eq_or_ne t (1 / 120) with rfl | ht
  · exact le_rfl
  · exact (feedback_lt_peak ht).le

theorem feedback_bounds {t : ℝ} (ht : 0 ≤ t) : feedback (t, flow t) ∈ Ioo (0 : ℝ) 1 := by
  constructor
  · rw [feedback_flow]
    exact mul_pos (by linarith) (Real.exp_pos _)
  · refine (feedback_le_peak t).trans_lt ?_
    rw [feedback_peak, neg_div, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (2 / 3)]

theorem flow_pos {t : ℝ} (ht : 0 ≤ t) : 0 < (flow t).1 :=
  mul_pos (by linarith) (Real.exp_pos _)

theorem flow_first (t : ℝ) :
    plant.hocbfPsi b gain 1 (t, flow t) = (3 / 160) * Real.exp (-80 * t) := by
  rw [first]
  simp only [flow]
  ring

theorem flow_strict {t : ℝ} (ht : 0 ≤ t) :
    ∀ i < 2, 0 < plant.hocbfPsi b gain i (t, flow t) := by
  intro i hi
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact flow_pos ht
  · rw [flow_first]
    exact mul_pos (by norm_num) (Real.exp_pos _)

theorem flow_region {t : ℝ} (ht : 0 ≤ t) : flow t ∈ plant.hocbfRegion b gain 2 t :=
  fun i hi ↦ (flow_strict ht i hi).le

theorem flow_row (t : ℝ) : plant.hocbfValue b gain 2 (t, flow t) (feedback (t, flow t)) = 0 := by
  rw [row, feedback]
  ring

end

end Counterexamples.HeldComparison
