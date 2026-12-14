module

import ILeanSafeAutonomyCBF

/-!
# Public API checks through the library root

These examples use the public API with arbitrary state and input spaces.
Chapter2 tests the certificates from Examples.SingleIntegrator on a concrete system.
-/

open Set SafeAutonomyCBF

namespace PublicAPITests

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  {F : ℝ × E → E} {x : ℝ → E} {t₀ : ℝ}
  {S : ControlAffineSystem E U} {k : ℝ × E → U}
  {b V : E → ℝ} {α : ℝ → ℝ} {c₁ c₂ c₃ : ℝ}

example : IsSolutionFrom F x 0 = IsSolution F x := rfl

example : IsSolutionFrom F x t₀ =
    (∀ t ≥ t₀, HasDerivWithinAt x (F (t, x t)) (Ici t₀) t) := rfl

example (hx : IsSolution F x) (ht₀ : 0 ≤ t₀) : IsSolutionFrom F x t₀ :=
  hx.fromTime ht₀

example {a : ℝ} (h : IsClassK α a) : MapsTo α (Ico 0 a) (Ici 0) :=
  h.mapsTo

example (hk : LocallyLipschitz k) : LocallyLipschitz (S.closedLoop k) :=
  locallyLipschitz_closedLoop S.drift_lip S.gain_lip hk

example (hb : S.IsCBF b) (hk : LocallyLipschitz k)
    (hin : ∀ t ≥ 0, ∀ z, b z = 0 → 0 ≤ S.lieF b z + S.lieG b z (k (t, z))) :
    IsForwardInvariant (S.closedLoop k) (safeSet b) :=
  hb.forwardInvariant_of_boundary hk hin

example (hV : S.IsCLFWith V c₁ c₂ c₃) (hx : IsSolution (S.closedLoop k) x)
    (ht₀ : 0 ≤ t₀) (hsel : ∀ s ≥ t₀, k (s, x s) ∈ S.clfInputs V c₃ (x s))
    {t : ℝ} (ht : t₀ ≤ t) :
    ‖x t‖ ≤ Real.sqrt (c₂ / c₁) * Real.exp (-(c₃ / 2) * (t - t₀)) * ‖x t₀‖ :=
  hV.norm_le_exp (hx.fromTime ht₀) hsel ht

-- CLF-002 requires a decrease along every solution, for any initial time.
example {u : ℝ → U} (hV : S.IsCLFWith V c₁ c₂ c₃)
    (hsel : ∀ x, IsSolutionFrom (S.closedLoop fun p ↦ u p.1) x t₀ →
      ∀ s ≥ t₀, u s ∈ S.clfInputs V c₃ (x s)) :
    IsExponentiallyStableFrom (S.closedLoop fun p ↦ u p.1) t₀
      (Real.sqrt (c₂ / c₁)) (c₃ / 2) :=
  hV.exponentiallyStable_input hsel

end PublicAPITests
