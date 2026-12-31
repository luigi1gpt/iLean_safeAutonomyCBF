module

public import ILeanSafeAutonomyCBF.OptimalControl.PhysicalTracking
public import ILeanSafeAutonomyCBF.OptimalControl.TrackingDerivative
public import ILeanSafeAutonomyCBF.CLF.MovingError
import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false

/-! # Soft tracking of a moving reference, equations (8.20) and (8.23)

The disturbance acts through the derivative of the error, not just the
selected component of the plant. We use an actual solution and the soft
row on a closed interval. Neither state bounds nor optimality are assumed.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.FreeOCP.Tracking

open MovingTarget MovingError

variable {E U ι κ σ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {P : FreeOCP E U ι κ σ}
  (D : P.Tracking) (ℓ : E →L[ℝ] ℝ) (R : ℝ × E → ℝ)

/-- State reference in (8.20). The second argument is the measured state. -/
def stateTarget (F : E → E → ℝ) (q : ℝ × E) : ℝ :=
  F (D.plan.x q.1) q.2

/-- The corrected nominal row uses the nominal *total* derivative.
Set W = 0 for nominal tracking or include an effective disturbance budget. -/
def softInputs {P : FreeOCP E U ι κ σ} (ε W : ℝ) (δ : ℝ → ℝ) (t : ℝ) (x : E) : Set U :=
  {u | 2 * MovingTarget.error ℓ R (t, x) * nominal P.sys ℓ R (t, x) u +
    ε * MovingTarget.error ℓ R (t, x) ^ 2 +
    2 * |MovingTarget.error ℓ R (t, x)| * W ≤ δ t}

variable {D ℓ R} {p : Plan E U} {ε W η B t : ℝ} {δ : ℝ → ℝ}

/-- Exact for a symmetric interval of possible scalar error-rate perturbations. -/
theorem mem_softInputs_iff {x : E} {u : U} (hw : 0 ≤ W) :
    u ∈ softInputs (P := P) ℓ R ε W δ t x ↔
      ∀ d : ℝ, |d| ≤ W → 2 * MovingTarget.error ℓ R (t, x) *
        (nominal P.sys ℓ R (t, x) u + d) +
        ε * MovingTarget.error ℓ R (t, x) ^ 2 ≤ δ t :=
  robust_iff hw

/-- Transfer a pointwise physical disturbance budget through the error sensitivity. -/
theorem effective_bound {q : ℝ × E} {w : E} {M : ℝ}
    (hw : ‖w‖ ≤ M) (hm : ‖stateRow ℓ R q‖ * M ≤ W) :
    |perturbation ℓ R q w| ≤ W :=
  (perturbation_le ℓ R q w).trans ((mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans hm)

/-- A nominal soft row costs decay rate η and adds W²/η to the forcing. -/
theorem Execution.nominal_estimate (hp : D.Execution p) (ht : t ∈ Icc P.t₀ p.T)
    (hη : 0 < η) (hε : η < ε)
    (hr : ∀ s ∈ Icc P.t₀ t, DifferentiableAt ℝ R (s, p.x s))
    (hrow : ∀ s ∈ Icc P.t₀ t, p.u s ∈ softInputs (P := P) ℓ R ε 0 δ s (p.x s))
    (hδ : ∀ s ∈ Icc P.t₀ t, δ s ≤ B)
    (hw : ∀ s ∈ Icc P.t₀ t, |perturbation ℓ R (s, p.x s) (D.w s)| ≤ W) :
    MovingTarget.error ℓ R (t, p.x t) ^ 2 ≤
      envelope (MovingTarget.error ℓ R (P.t₀, P.initial)) (ε - η)
        (B + W ^ 2 / η) (t - P.t₀) := by
  have hs : Icc P.t₀ t ⊆ Icc P.t₀ p.T := Icc_subset_Icc_right ht.2
  rw [← hp.start]
  refine nominal_bound (y := fun s ↦ MovingTarget.error ℓ R (s, p.x s))
    (v := fun s ↦ nominal P.sys ℓ R (s, p.x s) (p.u s))
    (d := fun s ↦ perturbation ℓ R (s, p.x s) (D.w s)) hη hε ?_ ?_ hδ hw ht.1
  · exact fun s h ↦ (along (S := P.sys) (ℓ := ℓ) (u := p.u) (w := D.w)
      hp.solution (hs h) (hr s h)).mono hs
  · exact fun s h ↦ by simpa only [softInputs, mem_ofPred_eq, mul_zero, add_zero] using hrow s h

/-- A robust soft row preserves the nominal rate and only pays the slack. -/
theorem Execution.robust_estimate (hp : D.Execution p) (ht : t ∈ Icc P.t₀ p.T)
    (hε : 0 < ε)
    (hr : ∀ s ∈ Icc P.t₀ t, DifferentiableAt ℝ R (s, p.x s))
    (hrow : ∀ s ∈ Icc P.t₀ t, p.u s ∈ softInputs (P := P) ℓ R ε W δ s (p.x s))
    (hδ : ∀ s ∈ Icc P.t₀ t, δ s ≤ B)
    (hw : ∀ s ∈ Icc P.t₀ t, |perturbation ℓ R (s, p.x s) (D.w s)| ≤ W) :
    MovingTarget.error ℓ R (t, p.x t) ^ 2 ≤
      envelope (MovingTarget.error ℓ R (P.t₀, P.initial)) ε B (t - P.t₀) := by
  have hs : Icc P.t₀ t ⊆ Icc P.t₀ p.T := Icc_subset_Icc_right ht.2
  rw [← hp.start]
  refine robust_bound (y := fun s ↦ MovingTarget.error ℓ R (s, p.x s))
    (v := fun s ↦ nominal P.sys ℓ R (s, p.x s) (p.u s))
    (d := fun s ↦ perturbation ℓ R (s, p.x s) (D.w s)) hε ?_ hrow hδ hw ht.1
  exact fun s h ↦ (along (S := P.sys) (ℓ := ℓ) (u := p.u) (w := D.w)
    hp.solution (hs h) (hr s h)).mono hs

/-- A tracking bound transfers to the planned component only after accounting
for the gap between the feedback target and the planned state. -/
theorem plan_error_le {x : E} {F : E → E → ℝ} {b r : ℝ}
    (he : MovingTarget.error ℓ (D.stateTarget F) (t, x) ^ 2 ≤ b)
    (hr : |F (D.plan.x t) x - ℓ (D.plan.x t)| ≤ r) :
    |ℓ x - ℓ (D.plan.x t)| ≤ Real.sqrt b + r := by
  have h : |ℓ x - F (D.plan.x t) x| ≤ Real.sqrt b := by
    simpa only [Real.sqrt_sq_eq_abs, MovingTarget.error, stateTarget] using Real.sqrt_le_sqrt he
  exact (abs_sub_le _ (F (D.plan.x t) x) _).trans (add_le_add h hr)

end SafeAutonomyCBF.FreeOCP.Tracking
