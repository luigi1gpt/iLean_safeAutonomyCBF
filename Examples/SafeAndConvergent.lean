module

public import ILeanSafeAutonomyCBF

/-! # Safety and convergence along a single solution of the same closed loop -/

public section

open SafeAutonomyCBF

namespace UsageExample

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  {S : ControlAffineSystem E U} {k : ℝ × E → U}
  {b V : E → ℝ} {α : ℝ → ℝ} {c₁ c₂ c₃ : ℝ}

/-- Forward completeness supplies a solution. Both estimates apply to that solution. -/
theorem safe_and_convergent
    (hb : S.IsCBFWith b α) (hk : LocallyLipschitz k)
    (hs : ∀ t ≥ 0, ∀ y ∈ safeSet b, k (t, y) ∈ S.safeInputs b α y)
    (hV : S.IsCLFWith V c₁ c₂ c₃)
    (hd : ∀ t ≥ 0, ∀ y, k (t, y) ∈ S.clfInputs V c₃ y)
    (hc : IsForwardComplete (S.closedLoop k))
    {z : E} (hz : z ∈ safeSet b) :
    ∃ x, IsSolution (S.closedLoop k) x ∧ x 0 = z ∧
      (∀ t ≥ 0, x t ∈ safeSet b ∧
        ‖x t‖ ≤ Real.sqrt (c₂ / c₁) * Real.exp (-(c₃ / 2) * t) * ‖z‖) ∧
      Filter.Tendsto x Filter.atTop (nhds 0) := by
  have safe := hb.forwardInvariant hk hs
  have stable := hV.exponentiallyStable (k := k) (t₀ := 0) hd
  obtain ⟨x, hx, h0, bound, limit⟩ := stable.exists_convergent_solution hc z
  have hx0 : x 0 ∈ safeSet b := by rwa [h0]
  exact ⟨x, hx, h0, fun t ht ↦ ⟨safe x hx hx0 t ht, bound t ht⟩, limit⟩

end UsageExample
