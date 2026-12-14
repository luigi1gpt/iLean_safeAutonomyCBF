module

public import ILeanSafeAutonomyCBF.CLF.Basic
public import ILeanSafeAutonomyCBF.Stability.Exponential
public import ILeanSafeAutonomyCBF.Foundations.ExponentialBound
import Mathlib.Analysis.Calculus.Deriv.Comp

set_option linter.style.header false

/-!
# Theorem 2.2: exponential stabilization by a CLF

On each solution the actual input must satisfy the decrease inequality at every
time from t₀ onwards. The infimum alone gives no such information. We first
prove a trajectory estimate and then apply it uniformly to a feedback law.
-/

public section

namespace SafeAutonomyCBF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : ℝ → E} {t₀ : ℝ}

namespace ControlAffineSystem

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {S : ControlAffineSystem E U}
  {V : E → ℝ} {c₁ c₂ c₃ : ℝ} {k : ℝ × E → U}

/-- The CLF decreases exponentially if the chosen inputs satisfy (2.16)
along this particular solution for the entire time ray. -/
theorem IsCLFWith.value_le_exp (hV : S.IsCLFWith V c₁ c₂ c₃)
    (hx : IsSolutionFrom (S.closedLoop k) x t₀)
    (hsel : ∀ s ≥ t₀, k (s, x s) ∈ S.clfInputs V c₃ (x s)) {t : ℝ} (ht : t₀ ≤ t) :
    V (x t) ≤ Real.exp (-c₃ * (t - t₀)) * V (x t₀) := by
  let v' := fun s ↦ fderiv ℝ V (x s) (S.closedLoop k (s, x s))
  refine exp_bound_of_deriv (v := V ∘ x) (v' := v') ?_ ?_ ht
  · intro s hs
    exact ((hV.smooth.differentiable one_ne_zero (x s)).hasFDerivAt).comp_hasDerivWithinAt s
      (hx s hs)
  · intro s hs
    change fderiv ℝ V (x s) (S.f (x s) + S.g (x s) (k (s, x s))) + c₃ * V (x s) ≤ 0
    rw [map_add]
    exact (hsel s hs).2

/-- Explicit state estimate for one solution, for any initial time t₀. -/
theorem IsCLFWith.norm_le_exp (hV : S.IsCLFWith V c₁ c₂ c₃)
    (hx : IsSolutionFrom (S.closedLoop k) x t₀)
    (hsel : ∀ s ≥ t₀, k (s, x s) ∈ S.clfInputs V c₃ (x s)) {t : ℝ} (ht : t₀ ≤ t) :
    ‖x t‖ ≤ Real.sqrt (c₂ / c₁) * Real.exp (-(c₃ / 2) * (t - t₀)) * ‖x t₀‖ := by
  apply exp_bound_of_sq_bound (norm_nonneg _) hV.c₁_pos hV.c₂_pos
  exact (hV.lower _).trans ((hV.value_le_exp hx hsel ht).trans
    (mul_le_mul_of_nonneg_left (hV.upper _) (Real.exp_pos _).le))

/-- Theorem 2.2 for feedback. The same gain and rate work for every solution.
The estimate needs no extra regularity of k once solutions are given. -/
theorem IsCLFWith.exponentiallyStable (hV : S.IsCLFWith V c₁ c₂ c₃)
    (hsel : ∀ s ≥ t₀, ∀ z, k (s, z) ∈ S.clfInputs V c₃ z) :
    IsExponentiallyStableFrom (S.closedLoop k) t₀ (Real.sqrt (c₂ / c₁)) (c₃ / 2) := by
  refine ⟨Real.sqrt_pos.2 (div_pos hV.c₂_pos hV.c₁_pos), half_pos hV.c₃_pos, ?_⟩
  intro x hx t ht
  exact hV.norm_le_exp hx (fun s hs ↦ hsel s hs (x s)) ht

/-- Time-signal version of Theorem 2.2. The actual input must attain the
inequality along every solution to which the conclusion is applied. -/
theorem IsCLFWith.exponentiallyStable_input (hV : S.IsCLFWith V c₁ c₂ c₃) {u : ℝ → U}
    (hsel : ∀ x, IsSolutionFrom (S.closedLoop fun p ↦ u p.1) x t₀ →
      ∀ s ≥ t₀, u s ∈ S.clfInputs V c₃ (x s)) :
    IsExponentiallyStableFrom (S.closedLoop fun p ↦ u p.1) t₀ (Real.sqrt (c₂ / c₁)) (c₃ / 2) := by
  refine ⟨Real.sqrt_pos.2 (div_pos hV.c₂_pos hV.c₁_pos), half_pos hV.c₃_pos, ?_⟩
  intro x hx t ht
  exact hV.norm_le_exp hx (hsel x hx) ht

end ControlAffineSystem

end SafeAutonomyCBF
