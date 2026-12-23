module

import ILeanSafeAutonomyCBF.Learning.Online
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.NormNum

/-! # Fractional gain used in counterexample 108

The signed extension has a two-sided derivative at zero. The right secants
of the derivative and of the next HOCBF layer diverge, even if perturbations
are restricted to the nonnegative half-line.
-/

open Filter Set SafeAutonomyCBF.Learning
open scoped Topology

namespace FractionalPowerTests

noncomputable section

private theorem gain_nonpos {x : ℝ} (hx : x ≤ 0) :
    powerGain 1 (3 / 2) x = -((-x) ^ (3 / 2 : ℝ)) := by
  rcases hx.eq_or_lt with rfl | h
  · norm_num [powerGain, Real.zero_rpow]
  · simp [powerGain, h.not_ge]

theorem gain_deriv (x : ℝ) :
    HasDerivAt (powerGain 1 (3 / 2)) (3 / 2 * Real.sqrt |x|) x := by
  have right (h : 0 ≤ x) :
      HasDerivWithinAt (powerGain 1 (3 / 2)) (3 / 2 * Real.sqrt |x|) (Ici 0) x := by
    simpa only [one_mul, abs_of_nonneg h, Real.sqrt_eq_rpow,
      show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num] using
      powerGain_hasDerivWithinAt (p := 1) (q := 3 / 2) (by norm_num) h
  have left (h : x ≤ 0) :
      HasDerivWithinAt (powerGain 1 (3 / 2)) (3 / 2 * Real.sqrt |x|) (Iic 0) x := by
    have d := ((Real.hasDerivAt_rpow_const (x := -x) (p := 3 / 2)
      (.inr (by norm_num))).comp x (hasDerivAt_id' x).neg).neg
    have dn : HasDerivAt (fun z : ℝ ↦ -((-z) ^ (3 / 2 : ℝ))) (3 / 2 * Real.sqrt |x|) x := by
      simpa [Function.comp_def, abs_of_nonpos h, Real.sqrt_eq_rpow,
        show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num] using! d
    exact dn.hasDerivWithinAt.congr (fun _ hz ↦ gain_nonpos hz) (gain_nonpos h)
  rcases lt_trichotomy x 0 with h | rfl | h
  · exact (left h.le).hasDerivAt (Iic_mem_nhds h)
  · exact ((left le_rfl).union (right le_rfl)).hasDerivAt (by simp)
  · exact (right h.le).hasDerivAt (Ici_mem_nhds h)

theorem slope_limit :
    Tendsto (slope (fun x : ℝ ↦ 3 / 2 * Real.sqrt |x|) 0) (𝓝[>] 0) atTop := by
  have h := (tendsto_rpow_neg_nhdsGT_zero (show (1 / 2 : ℝ) - 1 < 0 by norm_num)).const_mul_atTop
    (show (0 : ℝ) < 3 / 2 by norm_num)
  apply tendsto_nhdsWithin_congr _ h
  intro x (hx : 0 < x)
  rw [slope_def_field, abs_of_pos hx, abs_zero, Real.sqrt_zero, mul_zero, sub_zero, sub_zero,
    Real.sqrt_eq_rpow, Real.rpow_sub hx, Real.rpow_one, mul_div_assoc]

theorem slope_not_diff : ¬ DifferentiableAt ℝ (fun x : ℝ ↦ 3 / 2 * Real.sqrt |x|) 0 :=
  fun h ↦ not_tendsto_nhds_of_tendsto_atTop slope_limit _
    (h.hasDerivAt.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0))

/-- The second layer on the line (x, 1, 0) adds a nonnegative right
difference quotient to the divergent term. -/
theorem psi_limit :
    Tendsto (slope (fun x : ℝ ↦ 3 / 2 * Real.sqrt |x| + (1 + powerGain 1 (3 / 2) x)) 0)
      (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' _ ?_ slope_limit
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [slope_def_field, slope_def_field, sub_zero, powerGain_of_nonneg hx.le,
    powerGain_of_nonneg le_rfl, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  apply div_le_div_of_nonneg_right _ hx.le
  rw [add_sub_add_comm]
  simpa using Real.rpow_nonneg hx.le (3 / 2)

theorem psi_not_diff_right :
    ¬ DifferentiableWithinAt ℝ
      (fun x : ℝ ↦ 3 / 2 * Real.sqrt |x| + (1 + powerGain 1 (3 / 2) x)) (Ici 0) 0 := by
  intro h
  have lim := (hasDerivWithinAt_iff_tendsto_slope' (show (0 : ℝ) ∉ Ioi 0 from lt_irrefl _)).mp
    (h.hasDerivWithinAt.mono Ioi_subset_Ici_self)
  exact not_tendsto_nhds_of_tendsto_atTop psi_limit _ lim

theorem psi_not_diff :
    ¬ DifferentiableAt ℝ (fun x : ℝ ↦ 3 / 2 * Real.sqrt |x| + (1 + powerGain 1 (3 / 2) x)) 0 :=
  fun h ↦ psi_not_diff_right h.differentiableWithinAt

end
end FractionalPowerTests
