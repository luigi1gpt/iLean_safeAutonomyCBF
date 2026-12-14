module

public import ILeanSafeAutonomyCBF.Dynamics.Trajectory
public import Mathlib.Analysis.SpecialFunctions.Exp

set_option linter.style.header false

/-! # Exponential stability of a vector field from an arbitrary initial time -/

@[expose] public noncomputable section

open Filter Topology

namespace SafeAutonomyCBF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : ℝ × E → E} {x : ℝ → E} {t₀ M r : ℝ}

/-- Global exponential estimate at the origin, with explicit gain and rate
independent of the solution. As in Definition 2.2, existence is separate. -/
structure IsExponentiallyStableFrom (F : ℝ × E → E) (t₀ M r : ℝ) : Prop where
  gain_pos : 0 < M
  rate_pos : 0 < r
  bound : ∀ x, IsSolutionFrom F x t₀ → ∀ t ≥ t₀,
    ‖x t‖ ≤ M * Real.exp (-r * (t - t₀)) * ‖x t₀‖

/-- In particular a solution starting at the origin stays there. -/
theorem IsExponentiallyStableFrom.eq_zero (h : IsExponentiallyStableFrom F t₀ M r)
    (hx : IsSolutionFrom F x t₀) (hz : x t₀ = 0) {t : ℝ} (ht : t₀ ≤ t) : x t = 0 := by
  simpa [hz] using h.bound x hx t ht

/-- Every such solution converges to the origin. -/
theorem IsExponentiallyStableFrom.tendsto_zero (h : IsExponentiallyStableFrom F t₀ M r)
    (hx : IsSolutionFrom F x t₀) : Tendsto x atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ ↦ t - t₀) atTop atTop :=
    tendsto_atTop.2 fun b ↦ (eventually_ge_atTop (b + t₀)).mono fun _ hbt ↦
      le_sub_iff_add_le.mpr hbt
  have he := Real.tendsto_exp_atBot.comp (ht.const_mul_atTop_of_neg (neg_lt_zero.mpr h.rate_pos))
  have hlim : Tendsto (fun t ↦ M * Real.exp (-r * (t - t₀)) * ‖x t₀‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, zero_mul] using (he.const_mul M).mul_const ‖x t₀‖
  exact squeeze_zero_norm' (eventually_atTop.2 ⟨t₀, h.bound x hx⟩) hlim

/-- With the book's forward completeness assumption, every initial state admits
a global solution with the claimed estimate and limit (at the project epoch 0). -/
theorem IsExponentiallyStableFrom.exists_convergent_solution
    (h : IsExponentiallyStableFrom F 0 M r) (hc : IsForwardComplete F) (z : E) :
    ∃ x, IsSolution F x ∧ x 0 = z ∧
      (∀ t ≥ 0, ‖x t‖ ≤ M * Real.exp (-r * t) * ‖z‖) ∧ Tendsto x atTop (𝓝 0) := by
  obtain ⟨x, hx, hz⟩ := hc z
  refine ⟨x, hx, hz, ?_, h.tendsto_zero hx⟩
  intro t ht
  simpa [hz] using h.bound x hx t ht

end SafeAutonomyCBF
