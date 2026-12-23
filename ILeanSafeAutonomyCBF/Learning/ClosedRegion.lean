module

public import ILeanSafeAutonomyCBF.Learning.CertifiedRegion
import Mathlib.Topology.Order.OrderClosed

set_option linter.style.header false

/-!
# Closedness required by regular state classifiers

The rows in (5.21) use derivatives of the state scores. The existing
regularity certificate already implies continuity of every such score.
Consequently no family of regular rows can accept a nonclosed target
exactly on the whole state space, whatever its orders or gains.
-/

@[expose] public section

open Set SafeAutonomyCBF.ControlAffineSystem

namespace SafeAutonomyCBF.Learning.StateClassifier

variable {E U J : Type*} {C : StateClassifier E J} {D : Set E}

/-- The weak inequalities in (5.20) give an intersection of closed sets.
The index type need not be finite or inhabited. -/
theorem isClosed_accepted [TopologicalSpace E] (hc : ∀ j, Continuous (C.H j)) :
    IsClosed C.accepted := by
  have he : C.accepted = ⋂ j, {z | 0 ≤ C.H j z} := by
    ext x
    simp only [accepted, mem_ofPred_eq, mem_iInter]
  rw [he]
  exact isClosed_iInter fun j ↦ isClosed_le continuous_const (hc j)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {S : ControlAffineSystem E U}

/-- Use the zeroth Lie derivative in each positive-order certificate. -/
theorem Regular.differentiable_score (h : C.Regular S) (j : J) : Differentiable ℝ (C.H j) := by
  have hd := hasTimeRelativeDegreeOn_autonomous_iff.mp (h.chain j).degree
  intro x
  exact hd.smooth 0 hd.pos x ⟨(0, x), ⟨le_rfl, mem_univ _⟩, rfl⟩

/-- A necessary condition for the exact classifier in Theorem 5.1.
Closedness alone supplies neither differentiability nor a relative degree. -/
theorem Regular.isClosed_of_exact (h : C.Regular S) (he : C.Exact D) : IsClosed D := by
  rw [← show C.accepted = D from he]
  exact isClosed_accepted fun j ↦ (h.differentiable_score j).continuous

end SafeAutonomyCBF.Learning.StateClassifier
