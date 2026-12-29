module

public import ILeanSafeAutonomyCBF.EventDriven.GapRow
public import ILeanSafeAutonomyCBF.Foundations.RelaxedBound
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-!
# Two traces of the physical ACC rate at a reset (§7.3)

The gap and the vehicle speeds agree at the switch. The additive disturbance
in (7.33) need not agree. A derivative on a closed hold refers to that hold
only. No derivative across the reset is used.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.EventDriven.Gap

/-- Use the same physical speeds on both sides, even when the model is reset. -/
theorem physical_rate_jump {q₀ q₁ σ₀ σ₁ lead v : ℝ}
    (left : q₀ = σ₀ + lead - v) (right : q₁ = σ₁ + lead - v) :
    q₁ = q₀ + (σ₁ - σ₀) := by
  linarith only [left, right]

/-- A common endpoint rate is possible exactly for a zero rate jump. -/
theorem shared_rate_iff {q₀ q₁ δ : ℝ} (h : q₁ = q₀ + δ) :
    (∃ q, q₀ = q ∧ q₁ = q) ↔ δ = 0 := by
  constructor
  · rintro ⟨q, rfl, he⟩
    linarith
  · rintro rfl
    exact ⟨q₀, rfl, by simpa using h⟩

/-- Exact update of the first physical layer with identity gain. -/
theorem layer_jump {q₀ q₁ δ : ℝ} (h : q₁ = q₀ + δ) (b : ℝ) :
    q₁ + b = (q₀ + b) + δ := by
  rw [h, add_right_comm]

/-- A negative jump may use the entire incoming reserve, including equality. -/
theorem layer_jump_iff {b q₀ q₁ δ : ℝ} (h : q₁ = q₀ + δ) :
    0 ≤ q₁ + b ↔ -(q₀ + b) ≤ δ := by
  rw [layer_jump h b]
  constructor <;> intro hδ <;> linarith only [hδ]

/-- Worst-case test when only a two-sided jump bound is known. -/
theorem all_jumps_iff {R : ℝ} (hR : 0 ≤ R) (b q : ℝ) :
    (∀ δ : ℝ, |δ| ≤ R → 0 ≤ (q + δ) + b) ↔ R ≤ q + b := by
  constructor
  · intro h
    linarith only [h (-R) (by rw [abs_neg, abs_of_nonneg hR])]
  · intro h δ hd
    linarith only [h, (abs_le.mp hd).1]

/-- Pre-computable floor for the incoming layer at the end of a hold.
Use the actual row along the hold, including its error acceleration. -/
theorem Follows.layer_floor {A : Model} {x : ℝ → Reading} {a b u : ℝ}
    (run : Follows A u x (Icc a b)) (hab : a ≤ b)
    (row : ∀ t ∈ Icc a b, 0 ≤ A.row (x t) u) :
    Real.exp (-(b - a)) * (A.rate (x a) + (x a).gap) ≤ A.rate (x b) + (x b).gap := by
  have h := relaxed_bound_of_deriv (a := a) (t := b) (D := 0) (c := 1)
    (v := fun s ↦ -(A.rate (x s) + (x s).gap))
    (v' := fun s ↦ -(A.second (x s) u + A.rate (x s)))
    zero_lt_one (fun s hs ↦ ((run.rate_deriv hs).add (run.gap_deriv hs)).neg)
    (fun s hs ↦ by
      have hr := row s hs
      unfold Model.row at hr
      linarith only [hr]) hab
  simpa only [neg_mul, one_mul, mul_neg, zero_div, zero_mul, add_zero, neg_le_neg_iff] using h

end SafeAutonomyCBF.EventDriven.Gap
