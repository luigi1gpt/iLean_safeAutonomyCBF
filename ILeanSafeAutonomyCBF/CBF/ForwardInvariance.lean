module

public import ILeanSafeAutonomyCBF.CBF.Basic
public import ILeanSafeAutonomyCBF.Dynamics.ClosedLoop
public import ILeanSafeAutonomyCBF.Invariance.RegularBoundary

set_option linter.style.header false

/-!
# Theorem 2.1: Forward invariance of CBFs

The supremum in (2.13) concerns the available inputs. The controller must itself
select an input satisfying the inequality at each safe state. We first prove a
boundary-only version, then the stated CBF result, including the case of u(t).
-/

public section

open Set
open scoped NNReal

namespace SafeAutonomyCBF.ControlAffineSystem

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {S : ControlAffineSystem E U}
  {b : E → ℝ} {α : ℝ → ℝ} {k : ℝ × E → U}

/-- Boundary regularity gives a direction in which the barrier increases. -/
theorem IsCBFWith.inwardDirection (hb : S.IsCBFWith b α) (z : E) (hz : b z = 0) :
    ∃ v, 0 < fderiv ℝ b z v := by
  have h : ∃ u, S.lieG b z u ≠ 0 := by
    by_contra! hall
    exact hb.regular z hz (ContinuousLinearMap.ext hall)
  obtain ⟨u, hu⟩ := h
  change fderiv ℝ b z (S.g z u) ≠ 0 at hu
  rcases hu.lt_or_gt with hn | hp
  · exact ⟨-(S.g z u), by rw [map_neg]; exact neg_pos.mpr hn⟩
  · exact ⟨S.g z u, hp⟩

/-- It suffices to check the selected vector field on the zero level of b. -/
theorem IsCBF.forwardInvariant_of_boundary (hb : S.IsCBF b) (hk : LocallyLipschitz k)
    (hin : ∀ t ≥ 0, ∀ z, b z = 0 → 0 ≤ S.lieF b z + S.lieG b z (k (t, z))) :
    IsForwardInvariant (S.closedLoop k) (safeSet b) := by
  obtain ⟨α, h⟩ := hb
  refine SafeAutonomyCBF.forwardInvariant_of_boundary
    (locallyLipschitz_closedLoop S.drift_lip S.gain_lip hk) h.smooth h.inwardDirection ?_
  intro t ht z hz
  rw [closedLoop, map_add]
  exact hin t ht z hz

/-- Theorem 2.1 for locally Lipschitz, possibly time-dependent state feedback.
The selected input belongs to the admissible set and satisfies (2.13) pointwise
on the safe set. No attainment of the supremum is assumed. -/
theorem IsCBFWith.forwardInvariant (hb : S.IsCBFWith b α) (hk : LocallyLipschitz k)
    (hsel : ∀ t ≥ 0, ∀ z ∈ safeSet b, k (t, z) ∈ S.safeInputs b α z) :
    IsForwardInvariant (S.closedLoop k) (safeSet b) := by
  apply IsCBF.forwardInvariant_of_boundary (S := S) ⟨α, hb⟩ hk
  intro t ht z hz
  have h := (hsel t ht z hz.ge).2
  rwa [cbfValue, hz, hb.classK.zero, add_zero] at h

/-- Theorem 2.1 written with an input signal u(t) Lipschitz only for t ≥ 0.
Extend time by max(t,0) when applying the feedback theorem. -/
theorem IsCBFWith.forwardInvariant_input (hb : S.IsCBFWith b α)
    {u : ℝ → U} {L : ℝ≥0} (hu : LipschitzOnWith L u (Ici 0))
    (hsel : ∀ t ≥ 0, ∀ z ∈ safeSet b, u t ∈ S.safeInputs b α z) :
    IsForwardInvariant (S.closedLoop fun p ↦ u p.1) (safeSet b) := by
  let k (p : ℝ × E) := u (max p.1 0)
  have hk : LipschitzWith (L * 1) k := by
    apply lipschitzOnWith_univ.mp
    exact hu.comp (LipschitzWith.prod_fst.max_const 0).lipschitzOnWith
      (fun _ _ ↦ le_max_right _ _)
  have heq (t : ℝ) (ht : 0 ≤ t) (z : E) : k (t, z) = u t := by
    simp [k, max_eq_left ht]
  have hsafe : ∀ t ≥ 0, ∀ z ∈ safeSet b, k (t, z) ∈ S.safeInputs b α z := by
    intro t ht z hz
    rw [heq t ht z]
    exact hsel t ht z hz
  intro x hx
  apply hb.forwardInvariant hk.locallyLipschitz hsafe x
  intro t ht
  rw [closedLoop, heq t ht]
  exact hx t ht

end SafeAutonomyCBF.ControlAffineSystem
