module

public import ILeanSafeAutonomyCBF.CLF.Relaxed
public import ILeanSafeAutonomyCBF.Foundations.TrackingBound

set_option linter.style.header false

/-! # Tracking a fixed target under a relaxed CLF inequality

Only a lower quadratic comparison along the solution is needed for the
ultimate bound and convergence. An upper comparison at the starting point
converts the zero-slack estimate into a bound in terms of the initial error.
-/

public section

open Set Filter Topology

namespace SafeAutonomyCBF.ControlAffineSystem.RelaxedAlong

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {S : ControlAffineSystem E U}
  {V : E → ℝ} {k : ℝ × E → U} {x : ℝ → E} {K : E} {δ : ℝ → ℝ} {I : Set ℝ}
  {c c₁ c₂ a t D R : ℝ}

/-- Error bound on a finite interval from an upper bound on the actual slack. -/
theorem error_le (h : S.RelaxedAlong V c k x δ I) (ht : a ≤ t) (hI : Icc a t ⊆ I)
    (hδ : ∀ s ∈ Icc a t, δ s ≤ D) (h₁ : 0 < c₁) (hl : c₁ * ‖x t - K‖ ^ 2 ≤ V (x t)) :
    ‖x t - K‖ ≤ Real.sqrt ((Real.exp (-c * (t - a)) * V (x a) +
      D / c * (1 - Real.exp (-c * (t - a)))) / c₁) :=
  Real.le_sqrt_of_sq_le ((le_div_iff₀' h₁).mpr (hl.trans (h.value_le ht hI hδ)))

/-- For zero slack the gain and rate agree with Theorem 2.2 at K = 0. -/
theorem error_le_exp (h : S.RelaxedAlong V c k x 0 I) (ht : a ≤ t) (hI : Icc a t ⊆ I)
    (h₁ : 0 < c₁) (h₂ : 0 < c₂)
    (hl : c₁ * ‖x t - K‖ ^ 2 ≤ V (x t)) (hu : V (x a) ≤ c₂ * ‖x a - K‖ ^ 2) :
    ‖x t - K‖ ≤ Real.sqrt (c₂ / c₁) * Real.exp (-(c / 2) * (t - a)) * ‖x a - K‖ :=
  exp_bound_of_sq_bound (norm_nonneg _) h₁ h₂
    (hl.trans ((h.value_le_exp ht hI).trans (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le)))

/-- Eventual membership in every closed ball with radius strictly above the bound. -/
theorem eventually_error_le (h : S.RelaxedAlong V c k x δ (Ici a))
    (h₁ : 0 < c₁) (hl : ∀ s ≥ a, c₁ * ‖x s - K‖ ^ 2 ≤ V (x s))
    (hD : 0 ≤ D) (hδ : ∀ s ≥ a, δ s ≤ D) (hR : Real.sqrt (D / (c * c₁)) < R) :
    ∀ᶠ s in atTop, ‖x s - K‖ ≤ R :=
  tracking_eventually_le (v := V ∘ x) h.rate_pos h₁ hD hl
    (fun _ ht ↦ h.value_le ht Icc_subset_Ici_self (fun s hs ↦ hδ s hs.1)) hR

/-- Limsup of the tracking error when the slack is bounded above. -/
theorem limsup_error_le (h : S.RelaxedAlong V c k x δ (Ici a))
    (h₁ : 0 < c₁) (hl : ∀ s ≥ a, c₁ * ‖x s - K‖ ^ 2 ≤ V (x s))
    (hD : 0 ≤ D) (hδ : ∀ s ≥ a, δ s ≤ D) :
    limsup (fun t ↦ ‖x t - K‖) atTop ≤ Real.sqrt (D / (c * c₁)) :=
  tracking_limsup_le (v := V ∘ x) h.rate_pos h₁ hD hl
    (fun _ ht ↦ h.value_le ht Icc_subset_Ici_self (fun s hs ↦ hδ s hs.1))

/-- Convergence to the target under vanishing slack, without a prescribed rate. -/
theorem tendsto_target (h : S.RelaxedAlong V c k x δ (Ici a))
    (h₁ : 0 < c₁) (hl : ∀ s ≥ a, c₁ * ‖x s - K‖ ^ 2 ≤ V (x s))
    (hδ : Tendsto δ atTop (𝓝 0)) : Tendsto x atTop (𝓝 K) :=
  tracking_tendsto_of_value (v := V ∘ x) h₁ hl
    (h.tendsto_value_zero (fun s hs ↦ (mul_nonneg h₁.le (sq_nonneg _)).trans (hl s hs)) hδ)

end SafeAutonomyCBF.ControlAffineSystem.RelaxedAlong
