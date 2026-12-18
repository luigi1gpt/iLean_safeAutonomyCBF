module

import ILeanSafeAutonomyCBF.Foundations.Nonnegative
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 70: a finite-horizon obstruction for every admissible control

The original barrier forces x ≥ exp(−t). This activates the quadratic growth
of y, and the cumulative factor 1 − u is exactly the derivative of t + x.
The proof needs neither differentiability of the control nor a feedback law.
-/

open Set SafeAutonomyCBF

namespace Counterexamples.CandidateEscape

variable {x y u : ℝ → ℝ}

/-- The CBF row forces a uniform positive separation from the switching surface. -/
theorem lower_x (hx : x 0 = 1)
    (hdx : ∀ t ∈ Icc (0 : ℝ) (1 / 2), HasDerivWithinAt x (-u t) (Icc 0 (1 / 2)) t)
    (hr : ∀ t ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ x t - u t) :
    ∀ t ∈ Icc (0 : ℝ) (1 / 2), 9 / 16 ≤ x t := by
  have h := nonneg_of_deriv_nonneg_of_neg (T := 1 / 2)
    (y := fun t ↦ x t - Real.exp (-t)) (dy := fun t ↦ -u t - Real.exp (-t) * -1)
    (by simp [hx])
    (fun t ht ↦ (hdx t ht).sub ((hasDerivAt_id' t).neg.exp.hasDerivWithinAt))
    (fun t ht hneg ↦ by linarith [hr t ht])
  intro t ht
  have he : 3 / 4 ≤ Real.exp (-t / 2) := by
    linarith [ht.2, Real.add_one_le_exp (-t / 2)]
  calc
    9 / 16 = (3 / 4 : ℝ) ^ 2 := by norm_num
    _ ≤ Real.exp (-t / 2) ^ 2 := pow_le_pow_left₀ (by norm_num) he 2
    _ = Real.exp (-t) := by rw [sq, ← Real.exp_add, add_halves]
    _ ≤ x t := sub_nonneg.mp (h t ht)

/-- The upper input bound keeps the reciprocal of y well defined. -/
theorem lower_y (hy : y 0 = 1)
    (hdy : ∀ t ∈ Icc (0 : ℝ) (1 / 2), HasDerivWithinAt y
      (64 * max (x t - 1 / 4) 0 * (1 - u t) * (y t) ^ 2) (Icc 0 (1 / 2)) t)
    (hu : ∀ t ∈ Icc (0 : ℝ) (1 / 2), u t ≤ 1) :
    ∀ t ∈ Icc (0 : ℝ) (1 / 2), 1 ≤ y t := by
  have h := nonneg_of_deriv_nonneg_of_neg (T := 1 / 2) (y := fun t ↦ y t - 1)
    (dy := fun t ↦ 64 * max (x t - 1 / 4) 0 * (1 - u t) * (y t) ^ 2)
    (by simp [hy]) (fun t ht ↦ (hdy t ht).sub_const 1)
    (fun t ht _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_max_right _ _))
      (sub_nonneg.mpr (hu t ht))) (sq_nonneg _))
  exact fun t ht ↦ sub_nonneg.mp (h t ht)

/-- No classical solution on the full interval can enforce the original row. -/
theorem impossible (x y u : ℝ → ℝ) (hx : x 0 = 1) (hy : y 0 = 1)
    (hdx : ∀ t ∈ Icc (0 : ℝ) (1 / 2), HasDerivWithinAt x (-u t) (Icc 0 (1 / 2)) t)
    (hdy : ∀ t ∈ Icc (0 : ℝ) (1 / 2), HasDerivWithinAt y
      (64 * max (x t - 1 / 4) 0 * (1 - u t) * (y t) ^ 2) (Icc 0 (1 / 2)) t)
    (hu : ∀ t ∈ Icc (0 : ℝ) (1 / 2), u t ≤ 1)
    (hr : ∀ t ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ x t - u t) : False := by
  have hx' := lower_x hx hdx hr
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 2)) : 0 < y t :=
    zero_lt_one.trans_le (lower_y hy hdy hu t ht)
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
      HasDerivWithinAt (fun s ↦ (y s)⁻¹)
        (-(64 * max (x t - 1 / 4) 0 * (1 - u t))) (Icc 0 (1 / 2)) t := by
    have h := (hdy t ht).inv (hp t ht).ne'
    rw [← neg_mul, mul_div_cancel_right₀ _ (sq_pos_of_pos (hp t ht)).ne'] at h
    exact h
  -- A comparison on the entire interval also covers controls with u = 1 on subintervals.
  have h := nonneg_of_deriv_nonneg_of_neg (T := 1 / 2)
    (y := fun t ↦ 1 - 20 * (t + x t - 1) - (y t)⁻¹)
    (dy := fun t ↦ -(20 * (1 + -u t)) - -(64 * max (x t - 1 / 4) 0 * (1 - u t)))
    (by norm_num [hx, hy])
    (fun t ht ↦ by
      have dz := ((hasDerivWithinAt_id t _).add (hdx t ht)).sub_const 1
      exact ((dz.const_mul 20).const_sub 1).sub (hd t ht))
    (fun t ht _ ↦ by
      have ha : 20 ≤ 64 * max (x t - 1 / 4) 0 := by
        linarith [hx' t ht, le_max_left (x t - 1 / 4) 0]
      linarith [mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr (hu t ht))])
  have ht : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := right_mem_Icc.mpr (by norm_num)
  have hend : (y (1 / 2))⁻¹ ≤ -1 / 4 := by linarith [h _ ht, hx' _ ht]
  linarith [inv_pos.mpr (hp _ ht)]

open Filter Topology

/-- A zero control keeps x fixed while y diverges at time 1/48. -/
noncomputable def zeroPath (t : ℝ) : ℝ × ℝ := (1, (1 - 48 * t)⁻¹)

theorem zeroPath_start : zeroPath 0 = (1, 1) := by simp [zeroPath]

theorem zeroPath_deriv (t : ℝ) (ht : t ∈ Ico (0 : ℝ) (1 / 48)) :
    HasDerivWithinAt zeroPath (0, 48 * (zeroPath t).2 ^ 2) (Ico (0 : ℝ) (1 / 48)) t := by
  have hpos : 0 < 1 - 48 * t := by linarith [ht.2]
  have h := (((hasDerivAt_id' t).const_mul 48).const_sub 1).inv hpos.ne'
  rw [neg_neg, mul_one, div_eq_mul_inv, ← inv_pow] at h
  exact ((hasDerivAt_const t (1 : ℝ)).prodMk h).hasDerivWithinAt

theorem zeroPath_escape :
    Tendsto (fun t ↦ (zeroPath t).2) (𝓝[<] (1 / 48 : ℝ)) atTop := by
  have h : Tendsto (fun t ↦ 1 - 48 * t) (𝓝[<] (1 / 48 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hd := ((hasDerivAt_id' (1 / 48 : ℝ)).const_mul 48).const_sub 1
      have hc := hd.continuousAt.continuousWithinAt (s := Iio (1 / 48 : ℝ))
      simpa only [ContinuousWithinAt, show (1 - 48 * (1 / 48) : ℝ) = 0 by norm_num] using hc
    · exact (eventually_mem_nhdsWithin).mono fun t ht ↦ by
        change t < 1 / 48 at ht
        change 0 < 1 - 48 * t
        linarith
  exact h.inv_tendsto_nhdsGT_zero

end Counterexamples.CandidateEscape
