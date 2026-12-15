module

import ILeanSafeAutonomyCBF

/-! # Public API checks for selection, zero slack and ultimate bounds -/

open SafeAutonomyCBF Set Filter Topology

namespace FeedbackSafetyTests

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {S : ControlAffineSystem E U}
  {k : ℝ × E → U} {x : ℝ → E} {a t : ℝ}

section ZeroSlack

variable {V : E → ℝ} {c₁ c₂ c : ℝ} (hv : S.IsCLFWith V c₁ c₂ c)
  (hx : IsSolutionFrom (S.closedLoop k) x a)
  (hu : ∀ s ≥ a, k (s, x s) ∈ S.clfInputs V c (x s))

include hv hx hu

-- Recover both estimates of Theorem 2.2 via the new trajectory API alone.
example (ht : a ≤ t) : V (x t) ≤ Real.exp (-c * (t - a)) * V (x a) :=
  (hv.relaxedAlong_zero (I := Ici a) hx hu).value_le_exp ht Icc_subset_Ici_self

example (ht : a ≤ t) :
    ‖x t‖ ≤ Real.sqrt (c₂ / c₁) * Real.exp (-(c / 2) * (t - a)) * ‖x a‖ := by
  have h := hv.relaxedAlong_zero (I := Ici a) hx hu
  simpa only [sub_zero] using h.error_le_exp (K := 0) ht Icc_subset_Ici_self
    hv.c₁_pos hv.c₂_pos (by simpa using hv.lower (x t)) (by simpa using hv.upper (x a))

end ZeroSlack

variable {ι : Type*} {P : OCP E U ι} {D : P.CBFData} {δ : ℝ × E → ℝ}

example (h : D.OptimalFeedback k δ) (hb : P.sys.IsCBFWith P.b D.α)
    (hk : LocallyLipschitz k) (hc : IsForwardComplete (P.sys.closedLoop k))
    {z : E} (hz : z ∈ safeSet P.b) :
    ∃ y, IsSolution (P.sys.closedLoop k) y ∧ y 0 = z ∧ ∀ s ≥ 0, y s ∈ safeSet P.b :=
  (h.feasible.forwardInvariant hb hk).exists_safe_solution hc hz

example {J : Type*} (Ps : J → OCP E U ι) (Ds : ∀ i, (Ps i).CBFData)
    (d : J → ℝ × E → ℝ) (hs : ∀ i, (Ps i).sys = S)
    (hb : ∀ i, (Ps i).sys.IsCBFWith (Ps i).b (Ds i).α) (hk : LocallyLipschitz k)
    (hf : ∀ i, (Ds i).OptimalFeedback k (d i)) :
    IsForwardInvariant (S.closedLoop k) (⋂ i, safeSet (Ps i).b) :=
  OCP.CBFData.forwardInvariant_iInter_of_feasibleFeedback Ps Ds d hs hb hk
    (fun i ↦ (hf i).feasible)

-- From an explicit lower comparison on the safe set obtain both the limsup
-- and a genuine tail bound. The selected slack need only be bounded on x.
example (h : D.FeasibleFeedback k δ) (hb : P.sys.IsCBFWith P.b D.α) (hk : LocallyLipschitz k)
    (hx : IsSolution (P.sys.closedLoop k) x) (h₀ : x 0 ∈ safeSet P.b)
    {l M R : ℝ} (hl : 0 < l) (hlow : ∀ z ∈ safeSet P.b, l * ‖z - P.target‖ ^ 2 ≤ D.V z)
    (hM : 0 ≤ M) (hd : ∀ s ≥ 0, δ (s, x s) ≤ M) (hR : Real.sqrt (M / (D.ε * l)) < R) :
    limsup (fun s ↦ ‖x s - P.target‖) atTop ≤ Real.sqrt (M / (D.ε * l)) ∧
    ∀ᶠ s in atTop, ‖x s - P.target‖ ≤ R := by
  obtain ⟨hs, hlim⟩ := h.safe_and_limsup hb hk hx h₀ hl hlow hM hd
  exact ⟨hlim, (h.relaxedAlong hb hk hx h₀).eventually_error_le hl
    (fun s ht ↦ hlow _ (hs s ht)) hM hd hR⟩

-- The interval can start and end at the same point.
example {u : ℝ → U} {d : ℝ → ℝ} (h : D.Feasible x u d) (ht : t ∈ Icc 0 P.T) :
    D.V (x t) ≤ Real.exp (-D.ε * (t - t)) * D.V (x t) +
      d t / D.ε * (1 - Real.exp (-D.ε * (t - t))) := by
  have hsub : Icc t t ⊆ Icc 0 P.T := Icc_subset_Icc ht.1 ht.2
  have hd : ∀ s ∈ Icc t t, d s ≤ d t := by simp
  exact h.relaxedAlong.value_le le_rfl hsub hd

end FeedbackSafetyTests
