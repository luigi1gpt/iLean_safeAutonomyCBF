module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

/-! # Squared effort along a continuous scalar signal

The zero-cost test requires a positive duration. Continuity upgrades equality
almost everywhere to pointwise equality, including at both endpoints.
-/

public section

open Set MeasureTheory

namespace SafeAutonomyCBF.OptimalControl

variable {a b : ℝ} {f : ℝ → ℝ}

/-- A continuous signal has integrable squared effort on a compact interval. -/
theorem sq_intervalIntegrable (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    IntervalIntegrable (fun t ↦ f t ^ 2) volume a b :=
  ContinuousOn.intervalIntegrable_of_Icc hab (hf.pow 2)

/-- The integral is nonnegative. For cost comparisons, also check integrability. -/
theorem integral_sq_nonneg (hab : a ≤ b) (f : ℝ → ℝ) :
    0 ≤ ∫ t in a..b, f t ^ 2 :=
  intervalIntegral.integral_nonneg_of_forall hab (fun _ ↦ sq_nonneg _)

/-- Continuous squared effort vanishes exactly on a zero signal. -/
theorem integral_sq_eq_zero_iff (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    (∫ t in a..b, f t ^ 2) = 0 ↔ ∀ t ∈ Icc a b, f t = 0 := by
  constructor
  · intro h t ht
    by_contra hne
    exact (intervalIntegral.integral_pos hab (hf.pow 2) (fun _ _ ↦ sq_nonneg _)
      ⟨t, ht, sq_pos_of_ne_zero hne⟩).ne' h
  · intro h
    calc
      (∫ t in a..b, f t ^ 2) = ∫ _ in a..b, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hab.le]
        intro t ht
        simp [h t ht]
      _ = 0 := intervalIntegral.integral_zero

/-- A single nonzero initial value certifies a strictly positive integral. -/
theorem integral_sq_pos_of_left (hab : a < b) (hf : ContinuousOn f (Icc a b)) (ha : f a ≠ 0) :
    0 < ∫ t in a..b, f t ^ 2 :=
  (integral_sq_nonneg hab.le f).lt_of_ne fun h ↦
    ha ((integral_sq_eq_zero_iff hab hf).mp h.symm a (left_mem_Icc.mpr hab.le))

end SafeAutonomyCBF.OptimalControl
