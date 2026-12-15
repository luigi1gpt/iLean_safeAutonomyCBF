module

public import ILeanSafeAutonomyCBF.SampledData.Schedule
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

/-! # Integrating a running cost over a finite prefix of a sampling schedule

The same integrand is restricted to each interval. Values after the last
tick and the long-term behavior of the schedule are irrelevant. -/

public section

open MeasureTheory Set

namespace SafeAutonomyCBF.SampledData.Schedule

/-- Integrability on the finite horizon is equivalent to integrability on
each of the first `N + 1` sample intervals. -/
theorem integrable_prefix_iff (τ : Schedule) {g : ℝ → ℝ} {N : ℕ} :
    IntervalIntegrable g volume (τ.tick 0) (τ.tick (N + 1)) ↔
      ∀ i ≤ N, IntervalIntegrable g volume (τ.tick i) (τ.tick (i + 1)) := by
  constructor
  · intro h i hi
    apply h.mono_set
    rw [uIcc_of_le (τ.strict i.lt_succ_self).le,
      uIcc_of_le (τ.strict.monotone (Nat.zero_le (N + 1)))]
    exact Icc_subset_Icc (τ.strict.monotone (Nat.zero_le i))
      (τ.strict.monotone (Nat.succ_le_succ hi))
  · intro h
    exact IntervalIntegrable.trans_iterate (a := τ.tick) fun i hi ↦ h i (Nat.le_of_lt_succ hi)

/-- The integral of a running cost is the sum over the finite prefix.
An endpoint penalty, if present, is accounted for separately. -/
theorem integral_prefix_sum (τ : Schedule) {g : ℝ → ℝ} {N : ℕ}
    (h : ∀ i ≤ N, IntervalIntegrable g volume (τ.tick i) (τ.tick (i + 1))) :
    (∫ t in (τ.tick 0)..(τ.tick (N + 1)), g t) =
      ∑ i ∈ Finset.range (N + 1), ∫ t in (τ.tick i)..(τ.tick (i + 1)), g t :=
  (intervalIntegral.sum_integral_adjacent_intervals (a := τ.tick) (n := N + 1)
    fun i hi ↦ h i (Nat.le_of_lt_succ hi)).symm

end SafeAutonomyCBF.SampledData.Schedule
