module

import Examples.SingleIntegrator
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.NormNum

/-! # A CBF can preserve its safe set while the state leaves a closed domain -/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem Examples.SingleIntegrator

namespace StateDomainCounterexample

noncomputable section

def system : ControlAffineSystem ℝ ℝ :=
  { integrator with inputs := {1}, closed_inputs := isClosed_singleton }

def k (_ : ℝ × ℝ) : ℝ := 1
def X : Set ℝ := Icc 0 1
def C : Set ℝ := safeSet id

theorem admissible (p : ℝ × ℝ) : k p ∈ system.inputs := by
  exact mem_singleton _

theorem selected (t : ℝ) (z : ℝ) (hz : z ∈ C) :
    k (t, z) ∈ system.safeInputs id id z := by
  refine ⟨admissible _, ?_⟩
  change 0 ≤ integrator.cbfValue id id z 1
  rw [value]
  exact add_nonneg zero_le_one hz

theorem certificate : system.IsCBFWith id id := by
  refine ⟨barrier.smooth, barrier.classK, ?_, barrier.regular⟩
  intro z hz
  have hs := selected 0 z hz
  exact le_iSup_of_le (⟨_, hs.1⟩ : system.inputs) (EReal.coe_nonneg.mpr hs.2)

theorem solution (z : ℝ) : IsSolution (system.closedLoop k) (fun t ↦ z + t) := by
  intro t _
  simpa [closedLoop, system, integrator, k] using
    ((hasDerivAt_id' t).const_add z).hasDerivWithinAt (s := Ici 0)

/-- Counterexample 22. The only input u = 1 satisfies the CBF row on C = [0,∞).
The complete closed loop preserves C, yet x(t) = t exits X = [0,1]. -/
theorem safe_but_leaves_domain :
    IsClosed X ∧ Bornology.IsBounded X ∧ C = Ici 0 ∧ ¬ C ⊆ X ∧
    system.IsCBFWith id id ∧ LocallyLipschitz k ∧ (∀ p, k p ∈ system.inputs) ∧
    (∀ t ≥ 0, ∀ z ∈ C, k (t, z) ∈ system.safeInputs id id z) ∧
    IsForwardComplete (system.closedLoop k) ∧ IsForwardInvariant (system.closedLoop k) C ∧
    IsSolution (system.closedLoop k) id ∧ id 0 ∈ C ∩ X ∧
    (∀ t > 1, id t ∈ C ∧ id t ∉ X) ∧ id 2 ∈ C ∧ id 2 ∉ X ∧
    ¬ IsForwardInvariant (system.closedLoop k) X ∧
    ¬ IsForwardInvariant (system.closedLoop k) (C ∩ X) := by
  have hk : LocallyLipschitz k := (LipschitzWith.const _).locallyLipschitz
  have hs := certificate.forwardInvariant hk (fun t _ ↦ selected t)
  have hx : IsSolution (system.closedLoop k) id := by
    simpa only [zero_add] using! solution 0
  have h₀ : id 0 ∈ C ∩ X := by simp [C, safeSet, X]
  have hexit (t : ℝ) (ht : 1 < t) : id t ∈ C ∧ id t ∉ X :=
    ⟨hs id hx h₀.1 t (zero_le_one.trans ht.le), fun h ↦ ht.not_ge h.2⟩
  obtain ⟨h₂, hout⟩ := hexit 2 (by norm_num)
  exact ⟨isClosed_Icc, isCompact_Icc.isBounded, rfl, fun h ↦ hout (h h₂),
    certificate, hk, admissible, fun t _ ↦ selected t, fun z ↦ ⟨_, solution z, add_zero z⟩, hs,
    hx, h₀, hexit, h₂, hout, fun h ↦ hout (h id hx h₀.2 2 zero_le_two),
    fun h ↦ hout (h id hx h₀ 2 zero_le_two).2⟩

end

end StateDomainCounterexample
