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

-- Combine (2.9) and a compact tail using only the library root.
open Filter Topology

example {E : Type*} [MetricSpace E] {b : E → ℝ} {x : ℝ → E} {d : ℝ → ℝ}
    {a c : ℝ} {K : Set E} (hc : 0 < c)
    (hd : ∀ s ≥ a, HasDerivWithinAt (b ∘ x) (d s) (Set.Ici a) s)
    (hr : ∀ s ≥ a, 0 ≤ d s + c * b (x s))
    (hK : IsCompact K) (hx : ∀ᶠ t in atTop, x t ∈ K) (hb : ContinuousOn b K) :
    (K ∩ safeSet b).Nonempty ∧ Tendsto (fun t ↦ Metric.infDist (x t) (safeSet b)) atTop (𝓝 0) :=
  tendsto_infDist_of_compact (tendsto_barrierViolation hc hd hr) hK hx hb

namespace HOBFPublicTests

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : ℝ × E → E} {b : ℝ × E → ℝ} {α : ℕ → ℝ → ℝ} {m : ℕ} {a : ℝ}

/-- Remark 3.1. At a zero of b a negative first derivative excludes the
state from the intersection, independently of the chosen class K gains. -/
theorem excluded_initial (h : IsHOBFWith F b α m a) (hm : 1 < m) {z : E}
    (hz : b (a, z) = 0) (hd : totalDerivative F b (a, z) < 0) :
    z ∉ hobfIntersection F b α m a := by
  intro hin
  have he := mem_hobfIntersection_iff.mp hin 1 hm
  change 0 ≤ totalDerivative F b (a, z) + α 0 (b (a, z)) at he
  rw [hz, h.gain_zero h.pos, add_zero] at he
  exact hd.not_ge he

/-- The neighborhood test implies safety of the original output, even if
the last two levels vanish simultaneously. -/
theorem local_safety (h : IsHOBFWith F b α m a)
    (hsign : ∀ i < m, ∀ r < (0 : ℝ), α i r ≤ 0)
    (hloc : ∀ t ≥ a, ∀ z ∈ hobfIntersection F b α m t,
      hobfPsi F b α (m - 1) (t, z) = 0 → hobfPsi F b α m (t, z) = 0 →
      ∀ᶠ p in 𝓝 (t, z), t ≤ p.1 → 0 ≤ hobfPsi F b α m p)
    {x : ℝ → E} (hx : IsSolutionFrom F x a) (ha : x a ∈ hobfIntersection F b α m a)
    (t : ℝ) (ht : a ≤ t) : 0 ≤ b (t, x t) :=
  hobf_nonneg_of_mem h.pos (h.forwardInvariant_of_local hsign hloc x hx ha t ht)

/-- In the first-order case the tangency test has no lower gain conditions. -/
theorem first_order (h : IsHOBFWith F b α 1 a)
    (hin : ∀ t ≥ a, ∀ z, b (t, z) = 0 → 0 < totalDerivative F b (t, z)) :
    IsTimeVaryingInvariantFrom F (hobfIntersection F b α 1) a := by
  refine h.forwardInvariant_of_strict (fun i hi ↦ by omega) ?_
  intro t ht z _ hz
  change b (t, z) = 0 at hz
  change 0 < totalDerivative F b (t, z) + α 0 (b (t, z))
  rw [hz, h.gain_zero h.pos, add_zero]
  exact hin t ht z hz

end HOBFPublicTests
