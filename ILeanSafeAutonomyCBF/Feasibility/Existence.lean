module

public import ILeanSafeAutonomyCBF.Dynamics.Continuation
public import ILeanSafeAutonomyCBF.Feasibility.Forward

set_option linter.style.header false

/-!
# Existence from feasible initial states (Definition 5.2)

Fix the closed loop throughout. Once feasibility is known along all global
solutions, existence of such a solution at each feasible start is exactly
the extra condition needed to realize a feasible run from every start.
-/

@[expose] public section

namespace SafeAutonomyCBF

variable {E U ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {F : ℝ × E → E} {D : Set E}

/-- Solvability outside D is unnecessary. No uniqueness is required, and
the reverse implication extracts just the existence part of a run. -/
theorem IsFeasibilityForwardInvariant.exists_feasible_iff
    (h : IsFeasibilityForwardInvariant F D) :
    (∀ z ∈ D, ∃ x, IsSolution F x ∧ x 0 = z ∧ ∀ t ≥ 0, x t ∈ D) ↔
      IsForwardCompleteOn F D := by
  constructor
  · intro runs z hz
    obtain ⟨x, hx, he, _⟩ := runs z hz
    exact ⟨x, hx, he⟩
  · intro hc z hz
    obtain ⟨x, hx, he⟩ := hc z hz
    exact ⟨x, hx, he, h x hx (he.symm ▸ hz)⟩

/-- One global closed-loop solution from each feasible state, with a
fresh plan of the original length at every time. The plan's input may
depend on the restart time and need not be the closed-loop control. -/
theorem OCP.exists_restarts_iff (P : OCP E U ι) (k : ℝ × E → U)
    (h : IsFeasibilityForwardInvariant (P.sys.closedLoop k) P.feasibleStarts) :
    (∀ z ∈ P.feasibleStarts, ∃ x, IsSolution (P.sys.closedLoop k) x ∧ x 0 = z ∧
      ∀ t ≥ 0, ∃ y u, ({ P with initial := x t } : OCP E U ι).Feasible y u) ↔
      IsForwardCompleteOn (P.sys.closedLoop k) P.feasibleStarts :=
  h.exists_feasible_iff

end SafeAutonomyCBF
