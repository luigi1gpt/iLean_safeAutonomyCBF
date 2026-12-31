module

public import ILeanSafeAutonomyCBF.OptimalControl.FreePlanning
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

set_option linter.style.header false

/-! # Variations over admissible free terminal times

The neighbourhood is in terminal time only. Every valid process at a nearby
time is a competitor, even when its path is far from the reference path.
-/

@[expose] public noncomputable section

open Filter Topology

namespace SafeAutonomyCBF.FreeOCP

variable {E U ι κ σ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {P : FreeOCP E U ι κ σ}
  {p q : Plan E U} {β : ℝ}

/-- Optimal among all valid processes with sufficiently close terminal time. -/
def TimeLocal (P : FreeOCP E U ι κ σ) (β : ℝ) (p : Plan E U) : Prop :=
  P.Valid p ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ q, P.Valid q → |q.T - p.T| < ε → P.cost β p ≤ P.cost β q

theorem IsOptimal.timeLocal (h : P.IsOptimal β p) : P.TimeLocal β p :=
  ⟨h.1, 1, one_pos, fun q hq _ ↦ h.2 q hq⟩

theorem TimeLocal.sameTime (h : P.TimeLocal β p) (hq : P.Valid q) (ht : q.T = p.T) :
    P.cost β p ≤ P.cost β q := by
  obtain ⟨ε, he, hm⟩ := h.2
  exact hm q hq (by simpa [ht] using he)

/-- Fermat's condition along a two-sided feasible family. Its centre may be
another representative with the same time and value. No path topology is used. -/
theorem TimeLocal.variation_zero (h : P.TimeLocal β p) (γ : ℝ → Plan E U)
    {s d : ℝ} (ht : (γ s).T = p.T) (hv : P.cost β (γ s) = P.cost β p)
    (hc : ContinuousAt (fun z ↦ (γ z).T) s) (hf : ∀ᶠ z in 𝓝 s, P.Valid (γ z))
    (hd : HasDerivAt (fun z ↦ P.cost β (γ z)) d s) : d = 0 := by
  obtain ⟨ε, he, hm⟩ := h.2
  have near : ∀ᶠ z in 𝓝 s, dist (γ z).T (γ s).T < ε :=
    hc.eventually (Metric.ball_mem_nhds _ he)
  have hmin : IsLocalMin (fun z ↦ P.cost β (γ z)) s := by
    filter_upwards [hf, near] with z hz hnear
    change P.cost β (γ s) ≤ P.cost β (γ z)
    rw [hv]
    exact hm (γ z) hz (by simpa only [Real.dist_eq, ht] using hnear)
  exact hmin.hasDerivAt_eq_zero hd

end SafeAutonomyCBF.FreeOCP
