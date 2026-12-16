module

import Examples.ACCSafety
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # An explicit safe ACC trajectory for both gain choices

The ego vehicle slows toward the lead speed under a continuous feedback.
This is an input witness starting from the book's data. It makes no
optimality or sampled-data claim and does not reproduce Figure 3.1.
-/

open Set SafeAutonomyCBF Examples.ACC Examples.ACC.Book

namespace ACCTrajectory

noncomputable section

def decay (t : ℝ) : ℝ := Real.exp (-t / 2)

def path (t : ℝ) : ℝ × ℝ :=
  (vp + 6.11 * decay t, 100 - 12.22 * (1 - decay t))

def feedback (p : ℝ × ℝ × ℝ) : ℝ := (vp - p.2.1) / 2

/-- Globally Lipschitz as a function of time and state. -/
theorem feedback_lipschitz : LipschitzWith (Real.toNNReal (1 / 2)) feedback := by
  apply LipschitzWith.of_dist_le'
  intro p q
  have h : dist p.2.1 q.2.1 ≤ dist p q :=
    (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).dist_le_mul p q |>.trans
      (by simp)
  rw [feedback, feedback, Real.dist_eq, ← sub_div, sub_sub_sub_cancel_left, abs_div,
    ← Real.dist_eq, dist_comm]
  norm_num
  linarith only [h]

theorem start : path 0 = initial := by
  norm_num [path, initial, vp, decay]

theorem rel_path (t : ℝ) : rel vp (path t) = -6.11 * decay t := by
  simp [rel, path]

theorem acceleration (t : ℝ) : feedback (t, path t) = -3.055 * decay t := by
  change rel vp (path t) / 2 = _
  rw [rel_path]
  ring

theorem solution : IsSolutionFrom ((sys vp (-limit) limit).closedLoop feedback) path 0 := by
  intro t _
  have he : HasDerivAt decay (decay t * (-1 / 2)) t :=
    ((hasDerivAt_id' t).neg.div_const 2).exp
  have hv := (he.const_mul 6.11).const_add vp
  have hz := ((he.const_sub 1).const_mul 12.22).const_sub 100
  rw [dynamics, acceleration, rel_path]
  convert (hv.prodMk hz).hasDerivWithinAt using 1
  · rfl
  · ext <;> dsimp <;> ring

theorem decay_bounds {t : ℝ} (ht : 0 ≤ t) : 0 < decay t ∧ decay t ≤ 1 :=
  ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr ht) zero_le_two)⟩

/-- Speed remains positive but never reaches the requested speed. -/
theorem speed_bounds {t : ℝ} (ht : 0 ≤ t) : 0 < (path t).1 ∧ (path t).1 < desiredSpeed := by
  obtain ⟨h₁, h₂⟩ := decay_bounds ht
  dsimp [path, vp, desiredSpeed]
  constructor <;> linarith

theorem box {t : ℝ} (ht : 0 ≤ t) :
    feedback (t, path t) ∈ Icc (-limit) limit ∧ feedback (t, path t) ≤ 0 := by
  rw [acceleration]
  obtain ⟨h₁, h₂⟩ := decay_bounds ht
  unfold limit
  exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

theorem gap_bounds {t : ℝ} (ht : 0 ≤ t) : gap δ (path t) ∈ Icc 77.78 90 := by
  obtain ⟨h₁, h₂⟩ := decay_bounds ht
  dsimp [gap, δ, path]
  exact ⟨by linarith, by linarith⟩

theorem rel_lower {t : ℝ} (ht : 0 ≤ t) : -6.11 ≤ rel vp (path t) := by
  rw [rel_path]
  linarith only [(decay_bounds ht).2]

theorem linear_control (t : ℝ) (ht : 0 ≤ t) :
    feedback (t, path t) ∈
      (sys vp (-limit) limit).hocbfInputs (output δ) (linear 1) 2 (t, path t) := by
  rw [linear_inputs]
  obtain ⟨⟨hlo, hhi⟩, hneg⟩ := box ht
  refine ⟨hlo, le_min hhi (hneg.trans ?_)⟩
  unfold linearBound
  linarith only [(gap_bounds ht).1, rel_lower ht]

theorem quadratic_control (t : ℝ) (ht : 0 ≤ t) :
    feedback (t, path t) ∈
      (sys vp (-limit) limit).hocbfInputs (output δ) (quadratic 0.02) 2 (t, path t) := by
  rw [quadratic_inputs]
  obtain ⟨⟨hlo, hhi⟩, hneg⟩ := box ht
  refine ⟨hlo, le_min hhi (hneg.trans ?_)⟩
  obtain ⟨h₁, h₂⟩ := gap_bounds ht
  have hg : 0 ≤ gap δ (path t) := by linarith only [h₁]
  have hs : 100 ≤ rel vp (path t) + 0.02 * gap δ (path t) ^ 2 := by
    linarith only [rel_lower ht, pow_le_pow_left₀ (by norm_num) h₁ 2]
  have hm := mul_le_mul_of_nonneg_left (rel_lower ht) hg
  unfold quadraticBound
  linarith only [h₂, hm, pow_le_pow_left₀ (by norm_num) hs 2]

/-- The same feedback and the same closed-loop solution satisfy the two
different HOCBF tests. Safety follows from the two ACC invariance theorems. -/
theorem safe (t : ℝ) (ht : 0 ≤ t) :
    path t ∈ (sys vp (-limit) limit).hocbfRegion (output δ) (linear 1) 2 t ∧
    path t ∈ (sys vp (-limit) limit).hocbfRegion (output δ) (quadratic 0.02) 2 t ∧
    δ ≤ (path t).2 := by
  have hl := linear_safe (δ := δ) zero_lt_one solution (by
    rw [start, linear_region]
    norm_num [gap, rel, δ, initial, vp]) linear_control t ht
  have hq := quadratic_safe (δ := δ) (p := 0.02) solution (by
    rw [start, quadratic_region]
    norm_num [gap, rel, δ, initial, vp]) quadratic_control t ht
  exact ⟨hl.1, hq⟩

end

end ACCTrajectory
