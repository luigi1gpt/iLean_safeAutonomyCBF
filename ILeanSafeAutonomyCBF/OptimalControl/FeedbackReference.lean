module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option linter.style.header false

/-! # Feedback references for (8.16)–(8.22)

The input maps take arguments in the order of `FreeOCP.Tracking.h`: planned
input, planned state, actual state. The state maps exclude the tracked index.
Use `PositiveOn` for exponential widths and `RatioDomain` for denominators on
the selected indices. Lean's total division does not validate an undefined
book formula. The mean with an empty-set fallback is a separate correction.
-/

@[expose] public noncomputable section

namespace SafeAutonomyCBF.FeedbackReference

variable {ι U : Type*} [AddCommGroup U] [Module ℝ U]
  (J : Finset ι) (σ : ι → ℝ)

/-- Positive widths in (8.17), (8.21), or positive scalar gains in (8.19). -/
def PositiveOn : Prop := ∀ j ∈ J, 0 < σ j

/-- Domain of (8.18). Use `J.erase k` instead of `J` for (8.22). -/
def RatioDomain (x : ι → ℝ) : Prop := ∀ j ∈ J, x j ≠ 0

def logGain (p x : ι → ℝ) : ℝ := ∑ j ∈ J, (p j - x j) / σ j

/-- The same factor scales every control component in (8.17). -/
def expControl (u : U) (p x : ι → ℝ) : U := Real.exp (logGain J σ p x) • u

/-- Equation (8.18) on `RatioDomain J x`, with the sum left unnormalized. -/
def ratioControl (u : U) (p x : ι → ℝ) : U := (∑ j ∈ J, p j / x j) • u

/-- Equation (8.19) uses scalar gains for scalar input. For vector input
each gain is a column in the input space. -/
def affineControl (gain : ι → U) (u : U) (p x : ι → ℝ) : U :=
  u + ∑ j ∈ J, (p j - x j) • gain j

/-- A distinct variant on the same denominator domain, using the mean of
ratios and keeping the original signal when no ratio is selected. -/
def meanControl (u : U) (p x : ι → ℝ) : U :=
  (if J.Nonempty then (∑ j ∈ J, p j / x j) / J.card else 1 : ℝ) • u

theorem expControl_self (u : U) (x : ι → ℝ) : expControl J σ u x x = u := by
  simp [expControl, logGain]

theorem affineControl_self (gain : ι → U) (u : U) (x : ι → ℝ) :
    affineControl J gain u x x = u := by
  simp [affineControl]

variable {J σ} {u : ℝ} {p x : ι → ℝ}

/-- This scalar test also applies to a single component of a planned input.
It separates the sign of that input from the weighted sum of errors. -/
theorem expControl_lt_iff :
    expControl J σ u p x < u ↔
      (0 < logGain J σ p x ∧ u < 0) ∨ (logGain J σ p x < 0 ∧ 0 < u) := by
  rw [expControl, smul_eq_mul, ← sub_neg, ← sub_one_mul, mul_neg_iff,
    sub_pos, sub_neg, Real.one_lt_exp_iff, Real.exp_lt_one_iff]

theorem logGain_neg (hne : J.Nonempty) (hσ : PositiveOn J σ)
    (hlt : ∀ j ∈ J, p j < x j) : logGain J σ p x < 0 :=
  Finset.sum_neg (fun j hj ↦ div_neg_of_neg_of_pos (sub_neg.mpr (hlt j hj)) (hσ j hj)) hne

theorem affineControl_lt (hne : J.Nonempty) (hσ : PositiveOn J σ)
    (hlt : ∀ j ∈ J, p j < x j) (u : ℝ) : affineControl J σ u p x < u := by
  apply add_lt_of_neg_right
  exact Finset.sum_neg
    (fun j hj ↦ mul_neg_of_neg_of_pos (sub_neg.mpr (hlt j hj)) (hσ j hj)) hne

theorem ratioControl_self (hx : RatioDomain J x) (u : U) :
    ratioControl J u x x = (J.card : ℝ) • u := by
  unfold ratioControl
  rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ)) (fun j hj ↦ div_self (hx j hj))]
  simp

theorem ratioControl_consistent_iff (hx : RatioDomain J x) (u : U) :
    ratioControl J u x x = u ↔ J.card = 1 ∨ u = 0 := by
  rw [ratioControl_self hx, ← sub_eq_zero,
    show (J.card : ℝ) • u - u = ((J.card : ℝ) - 1) • u by rw [sub_smul, one_smul],
    smul_eq_zero, sub_eq_zero, Nat.cast_eq_one]

theorem meanControl_self (hx : RatioDomain J x) (u : U) : meanControl J u x x = u := by
  unfold meanControl
  by_cases h : J.Nonempty
  · rw [ite_eq_left h, Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ)) (fun j hj ↦ div_self (hx j hj))]
    have hc : (J.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr h).ne'
    simp [div_self hc]
  · rw [ite_eq_right h, one_smul]

/-- With a positive planned component and positive denominators, the mean
has the intended strict direction when every measured component is larger. -/
theorem meanControl_lt (hne : J.Nonempty) (hx : PositiveOn J x)
    (hlt : ∀ j ∈ J, p j < x j) (hu : 0 < u) : meanControl J u p x < u := by
  rw [meanControl, ite_eq_left hne, smul_eq_mul]
  apply mul_lt_of_lt_one_left hu
  apply (div_lt_one (Nat.cast_pos.mpr (Finset.card_pos.mpr hne))).mpr
  have h := Finset.sum_lt_sum_of_nonempty (f := fun j ↦ p j / x j)
    (g := fun _ ↦ (1 : ℝ)) hne (fun j hj ↦ (div_lt_one (hx j hj)).mpr (hlt j hj))
  simpa using h

variable [DecidableEq ι] (J) (k : ι)

/-- Equation (8.21) with widths positive on the other coordinates. -/
def expState (σ p x : ι → ℝ) : ℝ := expControl (J.erase k) σ (p k) p x

/-- Equation (8.22) on `RatioDomain (J.erase k) x`. -/
def ratioState (p x : ι → ℝ) : ℝ := ratioControl (J.erase k) (p k) p x

/-- The normalized state reference with the same exclusion. -/
def meanState (p x : ι → ℝ) : ℝ := meanControl (J.erase k) (p k) p x

theorem expState_self (σ x : ι → ℝ) : expState J k σ x x = x k :=
  expControl_self _ _ _ _

variable {J k}

theorem ratioState_self (hk : k ∈ J) (hx : RatioDomain (J.erase k) x) :
    ratioState J k x x = ((J.card - 1 : ℕ) : ℝ) * x k := by
  rw [ratioState, ratioControl_self hx, Finset.card_erase_of_mem hk, smul_eq_mul]

theorem ratioState_consistent_iff (hk : k ∈ J) (hx : RatioDomain (J.erase k) x) :
    ratioState J k x x = x k ↔ J.card = 2 ∨ x k = 0 := by
  rw [ratioState, ratioControl_consistent_iff hx, Finset.card_erase_of_mem hk]
  exact or_congr (by omega) Iff.rfl

theorem meanState_self (hx : RatioDomain (J.erase k) x) : meanState J k x x = x k :=
  meanControl_self hx _

end SafeAutonomyCBF.FeedbackReference
