module

import Examples.ACCFeasibility
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 56: distance safety does not preserve positive speed

Apply maximum braking from the book's initial state. The trajectory solves
the equations on the ambient plane. Its first zero of speed already leaves
the physical domain. Values after that time describe only the extension
of those equations.
-/

open Set SafeAutonomyCBF Examples.ACC Examples.ACC.Book

namespace ACCSpeedEscape

noncomputable section

abbrev car := sys vp (-limit) limit

def feedback (_ : ℝ × ℝ × ℝ) : ℝ := -limit

def path (t : ℝ) : ℝ × ℝ :=
  (20 - 3.924 * t, 100 - 6.11 * t + 1.962 * t ^ 2)

def stop : ℝ := 5000 / 981

theorem start : path 0 = initial := by
  norm_num [path, initial]

theorem solution : IsSolutionFrom (car.closedLoop feedback) path 0 := by
  intro t _
  have h := hasDerivAt_id' t
  have hv := (h.const_mul 3.924).const_sub 20
  have hz := ((h.const_mul 6.11).const_sub 100).add ((h.pow 2).const_mul 1.962)
  rw [car, dynamics]
  convert (hv.prodMk hz).hasDerivWithinAt using 1
  · rfl
  · ext <;> dsimp [feedback, limit, path, rel, vp] <;> ring

/-- Completing the square bounds the distance margin even at closest approach. -/
theorem gap_strict (t : ℝ) : 85 < gap δ (path t) := by
  dsimp [gap, path, δ]
  nlinarith only [sq_nonneg (3.924 * t - 6.11)]

theorem gap_lower (t : ℝ) : 85 ≤ gap δ (path t) := (gap_strict t).le

theorem rel_lower {t : ℝ} (ht : 0 ≤ t) : -6.11 ≤ rel vp (path t) := by
  dsimp [rel, vp, path]
  linarith only [ht]

private theorem gap_sq (t : ℝ) : 85 * gap δ (path t) ≤ gap δ (path t) ^ 2 := by
  rw [sq]
  exact mul_le_mul_of_nonneg_right (gap_lower t) (by linarith only [gap_lower t])

theorem quadratic_first_lower {t : ℝ} (ht : 0 ≤ t) :
    gap δ (path t) ≤ rel vp (path t) + 0.02 * gap δ (path t) ^ 2 := by
  linarith only [gap_lower t, gap_sq t, rel_lower ht]

theorem regions (t : ℝ) (ht : 0 ≤ t) :
    path t ∈ car.hocbfRegion (output δ) (linear 1) 2 t ∧
    path t ∈ car.hocbfRegion (output δ) (quadratic 0.02) 2 t := by
  rw [car, linear_region, quadratic_region]
  have hg : 0 ≤ gap δ (path t) := by linarith only [gap_lower t]
  exact ⟨⟨hg, by linarith only [gap_lower t, rel_lower ht]⟩,
    hg, hg.trans (quadratic_first_lower ht)⟩

/-- Both upper bounds even allow zero acceleration along this path. -/
theorem bounds (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ linearBound vp δ 1 (path t) ∧ 0 ≤ quadraticBound vp δ 0.02 (path t) := by
  constructor
  · unfold linearBound
    linarith only [gap_lower t, rel_lower ht]
  · have hg : 0 ≤ gap δ (path t) := by linarith only [gap_lower t]
    have hm := mul_le_mul_of_nonneg_left (rel_lower ht) hg
    have hs := pow_le_pow_left₀ hg (quadratic_first_lower ht) 2
    unfold quadraticBound
    linarith only [hm, hs, gap_sq t, hg]

theorem box (q : ℝ × ℝ × ℝ) : feedback q ∈ car.inputs := by
  change -limit ∈ Icc (-limit) limit
  norm_num [limit]

theorem linear_control (t : ℝ) (ht : 0 ≤ t) :
    feedback (t, path t) ∈ car.hocbfInputs (output δ) (linear 1) 2 (t, path t) := by
  rw [car, linear_inputs]
  exact ⟨le_rfl, le_min (box (t, path t)).2
    (le_trans (by norm_num [feedback, limit]) (bounds t ht).1)⟩

theorem quadratic_control (t : ℝ) (ht : 0 ≤ t) :
    feedback (t, path t) ∈ car.hocbfInputs (output δ) (quadratic 0.02) 2 (t, path t) := by
  rw [car, quadratic_inputs]
  exact ⟨le_rfl, le_min (box (t, path t)).2
    (le_trans (by norm_num [feedback, limit]) (bounds t ht).2)⟩

theorem speed_pos_iff (t : ℝ) : 0 < (path t).1 ↔ t < stop := by
  dsimp [path, stop]
  constructor <;> intro h <;> linarith

theorem speed_zero_iff (t : ℝ) : (path t).1 = 0 ↔ t = stop := by
  dsimp [path, stop]
  constructor <;> intro h <;> linarith

theorem speed_neg_iff (t : ℝ) : (path t).1 < 0 ↔ stop < t := by
  dsimp [path, stop]
  constructor <;> intro h <;> linarith

theorem speed_at_six : (path 6).1 = -3.544 := by
  norm_num [path]

theorem speed_row_fails (κ : ℝ) : feedback (stop, path stop) < -κ * (path stop).1 := by
  rw [(speed_zero_iff stop).mpr rfl]
  norm_num [feedback, limit]

/-- All distance checks use the same state and input at the same instant. -/
structure DistanceTests (t : ℝ) : Prop where
  margin : 85 < gap δ (path t)
  linearRegion : path t ∈ car.hocbfRegion (output δ) (linear 1) 2 t
  quadraticRegion : path t ∈ car.hocbfRegion (output δ) (quadratic 0.02) 2 t
  linearInput : feedback (t, path t) ∈ car.hocbfInputs (output δ) (linear 1) 2 (t, path t)
  quadraticInput : feedback (t, path t) ∈
    car.hocbfInputs (output δ) (quadratic 0.02) 2 (t, path t)
  linearBook : feedback (t, path t) ∈ car.bookInputs (output δ) (linear 1) 2 (t, path t)
  quadraticBook : feedback (t, path t) ∈
    car.bookInputs (output δ) (quadratic 0.02) 2 (t, path t)

theorem distance_tests (t : ℝ) (ht : 0 ≤ t) : DistanceTests t := by
  obtain ⟨hl, hq⟩ := regions t ht
  refine ⟨gap_strict t, hl, hq, linear_control t ht, quadratic_control t ht, ?_, ?_⟩
  · simpa only [car, linear_inputs, linear_book_inputs] using linear_control t ht
  · simpa only [car, quadratic_inputs, quadratic_book_inputs] using quadratic_control t ht

/-- The two distance tests and the acceleration box hold on the entire ray,
yet the speed ceases to be positive at exactly 5000/981 seconds. -/
theorem braking_escape :
    path 0 = initial ∧ 0 < (path 0).1 ∧ LipschitzWith 0 feedback ∧
    (∀ q, feedback q ∈ car.inputs) ∧ IsSolutionFrom (car.closedLoop feedback) path 0 ∧
    (∀ t ≥ 0, DistanceTests t) ∧
    0 < stop ∧ (∀ t ∈ Ico 0 stop, 0 < (path t).1) ∧
    (path stop).1 = 0 ∧ (∀ t > stop, (path t).1 < 0) ∧
    (path 6).1 = -3.544 ∧ ¬ (∀ t ≥ 0, 0 < (path t).1) := by
  have ht : 0 < stop := by norm_num [stop]
  have hz := (speed_zero_iff stop).mpr rfl
  exact ⟨start, (speed_pos_iff 0).mpr ht, LipschitzWith.const _, box, solution, distance_tests,
    ht, fun t h ↦ (speed_pos_iff t).mpr h.2, hz, fun t ↦ (speed_neg_iff t).mpr, speed_at_six,
    fun h ↦ (h stop ht.le).ne' hz⟩

end
end ACCSpeedEscape
