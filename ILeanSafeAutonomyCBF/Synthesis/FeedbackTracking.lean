module

public import ILeanSafeAutonomyCBF.Synthesis.FeedbackSafety
public import ILeanSafeAutonomyCBF.CLF.Tracking
public import ILeanSafeAutonomyCBF.OptimalControl.QuadraticBounds

set_option linter.style.header false

/-! # From feasible CBF–CLF decisions to tracking estimates

A finite-horizon solution of (2.20) gives estimates on its own interval.
A locally Lipschitz feasible feedback, a CBF certificate and a safe start
let us apply the same estimates along an existing global solution.
-/

public section

open Set Filter Topology

namespace SafeAutonomyCBF.OCP.CBFData

variable {E U ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {P : OCP E U ι} {D : P.CBFData}
  {k : ℝ × E → U} {δ : ℝ × E → ℝ} {x : ℝ → E}

/-- Use the relaxed row of (2.20) on the given closed interval. -/
theorem Feasible.relaxedAlong {u : ℝ → U} {d : ℝ → ℝ} (h : D.Feasible x u d) :
    P.sys.RelaxedAlong D.V D.ε (fun p ↦ u p.1) x d (Icc 0 P.T) :=
  ⟨D.contDiff_V, D.ε_pos, h.solution, h.inputs, h.relaxed⟩

namespace FeasibleFeedback

/-- Forward invariance first brings the selected CLF inequality to the solution. -/
theorem relaxedAlong (h : D.FeasibleFeedback k δ) (hb : P.sys.IsCBFWith P.b D.α)
    (hk : LocallyLipschitz k) (hx : IsSolution (P.sys.closedLoop k) x)
    (h₀ : x 0 ∈ safeSet P.b) :
    P.sys.RelaxedAlong D.V D.ε k x (fun t ↦ δ (t, x t)) (Ici 0) :=
  ⟨D.contDiff_V, D.ε_pos, hx, fun _ ht ↦ (h.along hb hk hx h₀ ht).1.1,
    fun _ ht ↦ (h.along hb hk hx h₀ ht).2⟩

/-- The explicit radius only requires a quadratic lower bound on the safe set. -/
theorem safe_and_limsup (h : D.FeasibleFeedback k δ) (hb : P.sys.IsCBFWith P.b D.α)
    (hk : LocallyLipschitz k) (hx : IsSolution (P.sys.closedLoop k) x)
    (h₀ : x 0 ∈ safeSet P.b) {c₁ M : ℝ} (h₁ : 0 < c₁)
    (hl : ∀ z ∈ safeSet P.b, c₁ * ‖z - P.target‖ ^ 2 ≤ D.V z)
    (hM : 0 ≤ M) (hδ : ∀ t ≥ 0, δ (t, x t) ≤ M) :
    (∀ t ≥ 0, x t ∈ safeSet P.b) ∧
      limsup (fun t ↦ ‖x t - P.target‖) atTop ≤ Real.sqrt (M / (D.ε * c₁)) := by
  have hs := h.forwardInvariant hb hk x hx h₀
  exact ⟨hs, (h.relaxedAlong hb hk hx h₀).limsup_error_le h₁
    (fun s hts ↦ hl _ (hs s hts)) hM hδ⟩

/-- In finite dimensions positive definiteness already supplies the lower bound. -/
theorem safe_and_tendsto [FiniteDimensional ℝ E] (h : D.FeasibleFeedback k δ)
    (hb : P.sys.IsCBFWith P.b D.α) (hk : LocallyLipschitz k)
    (hx : IsSolution (P.sys.closedLoop k) x) (h₀ : x 0 ∈ safeSet P.b)
    (hδ : Tendsto (fun t ↦ δ (t, x t)) atTop (𝓝 0)) :
    (∀ t ≥ 0, x t ∈ safeSet P.b) ∧ Tendsto x atTop (𝓝 P.target) := by
  obtain ⟨_, _, h₁, _, hl, _⟩ := D.exists_quadratic_bounds
  exact ⟨h.forwardInvariant hb hk x hx h₀,
    (h.relaxedAlong hb hk hx h₀).tendsto_target h₁ (fun _ _ ↦ hl _) hδ⟩

end FeasibleFeedback

end SafeAutonomyCBF.OCP.CBFData
