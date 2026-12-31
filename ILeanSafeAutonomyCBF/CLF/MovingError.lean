module

public import ILeanSafeAutonomyCBF.Foundations.RelaxedBound
import ILeanSafeAutonomyCBF.Foundations.TrackingBound
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-! # Tracking a moving reference with a relaxed scalar CLF (8.23)

The error derivative splits into the nominal rate (including the reference
derivative) and a scalar perturbation. The robust margin quantifies over this
scalar interval. It can overestimate the support of a smaller physical set.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace SafeAutonomyCBF.MovingError

/-- Squared-error comparison at elapsed time h with rate c and forcing M. -/
def envelope (z c M h : ℝ) : ℝ :=
  Real.exp (-c * h) * z ^ 2 + M / c * (1 - Real.exp (-c * h))

/-- The margin is exact for the full interval of error-rate perturbations.
At zero error the condition reduces to nonnegative slack. -/
theorem robust_iff {z v ε δ W : ℝ} (hw : 0 ≤ W) :
    2 * z * v + ε * z ^ 2 + 2 * |z| * W ≤ δ ↔
      ∀ d : ℝ, |d| ≤ W → 2 * z * (v + d) + ε * z ^ 2 ≤ δ := by
  constructor
  · intro h d hd
    have hzd : z * d ≤ |z| * W := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hd (abs_nonneg z)
    linarith only [h, hzd]
  · intro h
    rcases le_total 0 z with hz | hz
    · rw [abs_of_nonneg hz]
      linarith only [h W (abs_of_nonneg hw).le]
    · rw [abs_of_nonpos hz]
      linarith only [h (-W) (by rw [abs_neg, abs_of_nonneg hw])]

private theorem young_row {z v d ε δ η : ℝ} (hη : 0 < η)
    (hrow : 2 * z * v + ε * z ^ 2 ≤ δ) :
    2 * z * (v + d) + (ε - η) * z ^ 2 ≤ δ + d ^ 2 / η := by
  have hcross : 2 * z * d - η * z ^ 2 ≤ d ^ 2 / η := by
    rw [le_div_iff₀ hη]
    nlinarith only [sq_nonneg (η * z - d)]
  linarith only [hrow, hcross]

variable {y v d δ : ℝ → ℝ} {a t ε D W η : ℝ}

private theorem energy_deriv {s r : ℝ} {I : Set ℝ} (h : HasDerivWithinAt y r I s) :
    HasDerivWithinAt (fun b ↦ y b ^ 2) (2 * y s * r) I s := by
  rw [show 2 * y s * r = r * y s + y s * r by ring]
  simpa only [pow_two] using h.fun_mul h

/-- For a nominal CLF row, trade some decay rate for disturbance tolerance.
The two penalties have separate contributions to the forcing. -/
theorem nominal_bound (hη : 0 < η) (hε : η < ε)
    (hd : ∀ s ∈ Icc a t, HasDerivWithinAt y (v s + d s) (Icc a t) s)
    (hrow : ∀ s ∈ Icc a t, 2 * y s * v s + ε * (y s) ^ 2 ≤ δ s)
    (hδ : ∀ s ∈ Icc a t, δ s ≤ D) (hw : ∀ s ∈ Icc a t, |d s| ≤ W) (ht : a ≤ t) :
    y t ^ 2 ≤ envelope (y a) (ε - η) (D + W ^ 2 / η) (t - a) := by
  refine relaxed_bound_of_deriv (v := fun s ↦ y s ^ 2)
    (v' := fun s ↦ 2 * y s * (v s + d s)) (sub_pos.mpr hε)
    (fun s hs ↦ energy_deriv (hd s hs)) ?_ ht
  intro s hs
  have hsquare : d s ^ 2 ≤ W ^ 2 := by
    rw [← sq_abs (d s)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hw s hs) 2
  exact (young_row hη (hrow s hs)).trans
    (add_le_add (hδ s hs) (div_le_div_of_nonneg_right hsquare hη.le))

/-- With the robust margin, no loss of decay rate or increase in forcing
is needed. This includes the undisturbed case W = 0. -/
theorem robust_bound (hε : 0 < ε)
    (hd : ∀ s ∈ Icc a t, HasDerivWithinAt y (v s + d s) (Icc a t) s)
    (hrow : ∀ s ∈ Icc a t, 2 * y s * v s + ε * (y s) ^ 2 + 2 * |y s| * W ≤ δ s)
    (hδ : ∀ s ∈ Icc a t, δ s ≤ D) (hw : ∀ s ∈ Icc a t, |d s| ≤ W) (ht : a ≤ t) :
    y t ^ 2 ≤ envelope (y a) ε D (t - a) := by
  refine relaxed_bound_of_deriv (v := fun s ↦ y s ^ 2)
    (v' := fun s ↦ 2 * y s * (v s + d s)) hε
    (fun s hs ↦ energy_deriv (hd s hs)) ?_ ht
  intro s hs
  have hW := (abs_nonneg _).trans (hw s hs)
  exact ((robust_iff hW).mp (hrow s hs) _ (hw s hs)).trans (hδ s hs)

private theorem error_zero (hε : 0 < ε)
    (hd : ∀ s ≥ a, HasDerivWithinAt y (v s + d s) (Ici a) s)
    (hrow : ∀ s ≥ a, 2 * y s * (v s + d s) + ε * y s ^ 2 ≤ δ s)
    (hδ : Tendsto δ atTop (𝓝 0)) : Tendsto y atTop (𝓝 0) := by
  have hv := tendsto_zero_of_relaxed_deriv (v := fun s ↦ y s ^ 2)
    (v' := fun s ↦ 2 * y s * (v s + d s)) hε
    (fun s hs ↦ energy_deriv (hd s hs)) hrow (fun s _ ↦ sq_nonneg _) hδ
  exact tracking_tendsto_of_value (a := a) one_pos
    (fun s _ ↦ by simp [Real.norm_eq_abs]) hv

/-- An infinite execution with decaying slack and perturbation tracks the
moving target. No common bound on the initial transient is needed. -/
theorem nominal_tendsto (hε : 0 < ε)
    (hd : ∀ s ≥ a, HasDerivWithinAt y (v s + d s) (Ici a) s)
    (hrow : ∀ s ≥ a, 2 * y s * v s + ε * y s ^ 2 ≤ δ s)
    (hδ : Tendsto δ atTop (𝓝 0)) (hw : Tendsto d atTop (𝓝 0)) :
    Tendsto y atTop (𝓝 0) := by
  have hlim : Tendsto (fun s ↦ δ s + d s ^ 2 / (ε / 2)) atTop (𝓝 0) := by
    simpa using hδ.add ((hw.pow 2).div_const (ε / 2))
  exact error_zero (sub_pos.mpr (half_lt_self hε)) hd
    (fun s hs ↦ young_row (half_pos hε) (hrow s hs)) hlim

/-- For robust tracking on an infinite horizon, only the slack has to
decay. The perturbation may persist inside the certified interval. -/
theorem robust_tendsto (hε : 0 < ε)
    (hd : ∀ s ≥ a, HasDerivWithinAt y (v s + d s) (Ici a) s)
    (hrow : ∀ s ≥ a, 2 * y s * v s + ε * y s ^ 2 + 2 * |y s| * W ≤ δ s)
    (hδ : Tendsto δ atTop (𝓝 0)) (hw : ∀ s ≥ a, |d s| ≤ W) :
    Tendsto y atTop (𝓝 0) := by
  refine error_zero hε hd (fun s hs ↦ ?_) hδ
  exact (robust_iff ((abs_nonneg _).trans (hw s hs))).mp (hrow s hs) _ (hw s hs)

end SafeAutonomyCBF.MovingError
