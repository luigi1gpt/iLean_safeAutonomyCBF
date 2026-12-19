module

public import ILeanSafeAutonomyCBF.Foundations.Nonnegative
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-! # Distance margins over a hold with bounded relative acceleration

Positive w means closing. The required initial gap accounts for both gap
loss and the full squared final relative speed. The converse quantifies
over scalar kinematics, without assuming a particular force model.
-/

public section

open Set

namespace SafeAutonomyCBF.SampledData

variable {a d t D C : ℝ} {w b acc : ℝ → ℝ}

private theorem speed_line (hw : ∀ s ∈ Icc a d, HasDerivWithinAt w (acc s) (Icc a d) s)
    (ha : ∀ s ∈ Icc a d, acc s ≤ C) (ht : t ∈ Icc a d) : w t ≤ w a + C * (t - a) := by
  apply sub_nonneg.mp
  exact nonneg_of_deriv_nonneg_of_neg_on
    (y := fun s ↦ w a + C * (s - a) - w s) (dy := fun s ↦ C * 1 - acc s)
    (by simp)
    (fun s hs ↦ ((((hasDerivWithinAt_id s _).sub_const a).const_mul C).const_add _).sub (hw s hs))
    (fun s hs _ ↦ by rw [mul_one]; exact sub_nonneg.mpr (ha s hs)) t ht

/-- The absolute speed estimate allows a sign change during the hold. -/
theorem closing_speed_bound
    (hw : ∀ s ∈ Icc a d, HasDerivWithinAt w (acc s) (Icc a d) s)
    (ha : ∀ s ∈ Icc a d, |acc s| ≤ C) (ht : t ∈ Icc a d) :
    |w t| ≤ |w a| + C * (t - a) := by
  rw [abs_le]
  constructor
  · have h := speed_line (w := fun s ↦ -w s) (acc := fun s ↦ -acc s)
      (fun s hs ↦ (hw s hs).neg) (fun s hs ↦ (neg_le_abs _).trans (ha s hs)) ht
    linarith only [h, neg_le_abs (w a)]
  · exact (speed_line hw (fun s hs ↦ (le_abs_self _).trans (ha s hs)) ht).trans
      (add_le_add_left (le_abs_self _) _)

/-- A one-sided acceleration bound already controls the loss of gap. -/
theorem gap_lower_of_accel_bound
    (hw : ∀ s ∈ Icc a d, HasDerivWithinAt w (acc s) (Icc a d) s)
    (hb : ∀ s ∈ Icc a d, HasDerivWithinAt b (-w s) (Icc a d) s)
    (ha : ∀ s ∈ Icc a d, acc s ≤ C) (ht : t ∈ Icc a d) :
    b a - w a * (t - a) - C * (t - a) ^ 2 / 2 ≤ b t := by
  apply sub_nonneg.mp
  refine nonneg_of_deriv_nonneg_of_neg_on
    (y := fun s ↦ b s - (b a - w a * (s - a) - C * (s - a) ^ 2 / 2))
    (dy := fun s ↦ -w s - (-(w a * 1) - C * (↑(2 : ℕ) * (s - a) ^ (2 - 1) * 1) / 2))
    (a := a) (b := d) (by simp) ?_ ?_ t ht
  · intro s hs
    have h := (hasDerivWithinAt_id s (Icc a d)).sub_const a
    exact (hb s hs).sub (((h.const_mul (w a)).const_sub (b a)).sub
      (((h.pow 2).const_mul C).div_const 2))
  · intro s hs _
    norm_num
    linarith only [speed_line hw ha hs]

/-- A sample-time budget sufficient to keep the stopping margin
nonnegative on the entire closed interval, including its right endpoint. -/
theorem stopping_safe_of_accel_bound (hD : 0 < D) (hC : 0 ≤ C)
    (hw : ∀ s ∈ Icc a d, HasDerivWithinAt w (acc s) (Icc a d) s)
    (hb : ∀ s ∈ Icc a d, HasDerivWithinAt b (-w s) (Icc a d) s)
    (ha : ∀ s ∈ Icc a d, |acc s| ≤ C)
    (hbudget : |w a| * (d - a) + C * (d - a) ^ 2 / 2 +
      (|w a| + C * (d - a)) ^ 2 / (2 * D) ≤ b a) (ht : t ∈ Icc a d) :
    0 ≤ b t - w t ^ 2 / (2 * D) := by
  have h₀ := sub_nonneg.mpr ht.1
  have h₁ := sub_le_sub_right ht.2 a
  have hw' := (closing_speed_bound hw ha ht).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left h₁ hC) |w a|)
  have hs := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hw')).mpr hw'
  rw [sq_abs] at hs
  have hs' := div_le_div_of_nonneg_right hs (mul_pos two_pos hD).le
  have hg := gap_lower_of_accel_bound hw hb (fun s h ↦ (le_abs_self _).trans (ha s h)) ht
  have hl := mul_le_mul (le_abs_self (w a)) h₁ h₀ (abs_nonneg _)
  have hq := mul_le_mul_of_nonneg_left ((sq_le_sq₀ h₀ (h₀.trans h₁)).mpr h₁) hC
  linarith only [hs', hg, hl, hq, hbudget]

/-- For an initially closing or stationary pair, the budget is exact
when all scalar trajectories with the acceleration bound are allowed.
A constant acceleration C witnesses necessity. -/
theorem stopping_robust_iff {v g : ℝ} (had : a ≤ d) (hD : 0 < D)
    (hC : 0 ≤ C) (hv : 0 ≤ v) :
    (∀ w b acc : ℝ → ℝ, w a = v → b a = g →
      (∀ s ∈ Icc a d, HasDerivWithinAt w (acc s) (Icc a d) s) →
      (∀ s ∈ Icc a d, HasDerivWithinAt b (-w s) (Icc a d) s) →
      (∀ s ∈ Icc a d, |acc s| ≤ C) →
      ∀ t ∈ Icc a d, 0 ≤ b t - w t ^ 2 / (2 * D)) ↔
    v * (d - a) + C * (d - a) ^ 2 / 2 + (v + C * (d - a)) ^ 2 / (2 * D) ≤ g := by
  constructor
  · intro h
    let W := fun s ↦ v + C * (s - a)
    let B := fun s ↦ g - v * (s - a) - C * (s - a) ^ 2 / 2
    have hw : ∀ s ∈ Icc a d, HasDerivWithinAt W C (Icc a d) s := by
      intro s _
      have he := (((hasDerivWithinAt_id s (Icc a d)).sub_const a).const_mul C).const_add v
      rw [mul_one] at he
      exact he
    have hb : ∀ s ∈ Icc a d, HasDerivWithinAt B (-W s) (Icc a d) s := by
      intro s _
      have hx := (hasDerivWithinAt_id s (Icc a d)).sub_const a
      have he := ((hx.const_mul v).const_sub g).sub (((hx.pow 2).const_mul C).div_const 2)
      rw [show -W s = -(v * 1) - C * (↑(2 : ℕ) * (s - a) ^ (2 - 1) * 1) / 2 by
        unfold W
        norm_num
        ring]
      exact he
    have he := h W B (fun _ ↦ C) (by simp [W]) (by simp [B]) hw hb
      (fun _ _ ↦ (abs_of_nonneg hC).le) d (right_mem_Icc.mpr had)
    unfold W B at he
    linarith only [he]
  · intro h w b acc hw₀ hb₀ hw hb ha t ht
    apply stopping_safe_of_accel_bound hD hC hw hb ha _ ht
    rwa [hw₀, hb₀, abs_of_nonneg hv]

end SafeAutonomyCBF.SampledData
