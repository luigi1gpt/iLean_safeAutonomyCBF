module

import all Tests.RatePlant
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Sharp spatial Lipschitz constants at a fixed command

Moving one unit in the second state coordinate attains the bound for both
fields, including their scalar components. The command is arbitrary.
-/

open scoped NNReal
open Set SafeAutonomyCBF.ModelMatching

namespace RatePlant

noncomputable section

theorem least_of_dist {F : Type*} [PseudoMetricSpace F] (f : E → F) (a : ℝ≥0)
    (h : ∀ z w, dist (f z) (f w) = a * dist (z 1) (w 1)) :
    IsLeast {K : ℝ≥0 | LipschitzWith K f} a := by
  refine ⟨LipschitzWith.of_dist_le_mul ?_, ?_⟩
  · intro z w
    rw [h]
    exact mul_le_mul_of_nonneg_left (PiLp.dist_apply_le z w 1) a.coe_nonneg
  · intro K (hK : LipschitzWith K f)
    have hl := hK.dist_le_mul (vec 0 1) (vec 0 0)
    rw [h] at hl
    simpa [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq] using hl

theorem plant_dist (z w : E) (u : ℝ) :
    dist (plant z u) (plant w u) = 2 * dist (z 1) (w 1) := by
  rw [plant, plant, dist_vec, dist_add_left, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
  norm_num

theorem model_dist (z w : E) (u : ℝ) :
    dist (field model z u) (field model w u) = dist (z 1) (w 1) := by
  rw [field_eq, field_eq, dist_vec, sub_eq_add_neg, sub_eq_add_neg, dist_add_left, dist_neg_neg]

theorem plant_least (u : ℝ) (i : Fin 2) :
    IsLeast {K : ℝ≥0 | LipschitzWith K (fun z ↦ c i (plant z u))} (![2, 0] i) := by
  apply least_of_dist
  intro z w
  fin_cases i
  · simpa [plant, dist_vec] using plant_dist z w u
  · simp [plant]

theorem model_least (u : ℝ) (i : Fin 2) :
    IsLeast {K : ℝ≥0 | LipschitzWith K (fun z ↦ c i (field model z u))} (![1, 0] i) := by
  apply least_of_dist
  intro z w
  fin_cases i
  · simpa [field_eq, dist_vec] using model_dist z w u
  · simp [field_eq]

theorem plant_field_least (u : ℝ) :
    IsLeast {K : ℝ≥0 | LipschitzWith K (fun z ↦ plant z u)} 2 := by
  apply least_of_dist
  intro z w
  simpa using plant_dist z w u

theorem model_field_least (u : ℝ) :
    IsLeast {K : ℝ≥0 | LipschitzWith K (fun z ↦ field model z u)} 1 := by
  apply least_of_dist
  intro z w
  simpa using model_dist z w u

/-! On the first hold a common speed bound of two suffices for a conservative
time estimate. The squared speeds attain their maxima at opposite endpoints. -/

theorem plant_speed_sq (t : ℝ) : ‖plant (x t) 1‖ ^ 2 = (1 + 2 * t) ^ 2 + 1 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, plant, x]

theorem model_speed_sq (t : ℝ) : ‖field model (y t) 1‖ ^ 2 = (1 - t) ^ 2 + 1 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, field_eq, y]

theorem plant_speed_sq_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 3)) :
    ‖plant (x t) 1‖ ^ 2 ≤ 34 / 9 := by
  rw [plant_speed_sq]
  nlinarith [ht.1, ht.2, mul_le_mul_of_nonneg_left ht.2 ht.1]

theorem model_speed_sq_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 3)) :
    ‖field model (y t) 1‖ ^ 2 ≤ 2 := by
  rw [model_speed_sq]
  nlinarith [ht.1, mul_le_mul_of_nonneg_left ht.2 ht.1]

theorem plant_speed {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 3)) : ‖plant (x t) 1‖ ≤ 2 := by
  nlinarith [plant_speed_sq_le ht]

theorem model_speed {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 3)) : ‖field model (y t) 1‖ ≤ 2 := by
  nlinarith [model_speed_sq_le ht]

end

end RatePlant
