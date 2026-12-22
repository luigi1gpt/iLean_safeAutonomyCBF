module

public import ILeanSafeAutonomyCBF.Invariance.Basic
public import ILeanSafeAutonomyCBF.OptimalControl.Problem

set_option linter.style.header false

/-!
# Feasibility forward invariance (Definition 5.2)

Fix the meaning of "feasible" before choosing a controller. For a fixed-horizon
OCP we restart the same problem at the current state. The input witnessing
feasibility of a restart need not be the input of the closed loop.
-/

@[expose] public noncomputable section

namespace SafeAutonomyCBF

variable {E U ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {F : ℝ × E → E} {D : Set E}

/-- Definition 5.2 for a specified closed loop and a fixed set of feasible starts.
All its global solutions are tested. Existence is a separate requirement. -/
def IsFeasibilityForwardInvariant (F : ℝ × E → E) (D : Set E) : Prop :=
  IsForwardInvariant F D

/-- Invariance from all feasible starts can be certified by a family of inner
invariant regions covering those starts, under the *same* closed loop. -/
theorem IsFeasibilityForwardInvariant.of_cover {I : Type*} {C : I → Set E}
    (hcover : ∀ z ∈ D, ∃ i, z ∈ C i) (hsub : ∀ i, C i ⊆ D)
    (hinv : ∀ i, IsForwardInvariant F (C i)) :
    IsFeasibilityForwardInvariant F D := by
  intro x hx hz
  obtain ⟨i, hi⟩ := hcover _ hz
  exact (hinv i).mem_of_subset (hsub i) hx hi

/-- A nonvacuous version for every feasible initial state. -/
theorem IsFeasibilityForwardInvariant.exists_feasible
    (h : IsFeasibilityForwardInvariant F D) (hc : IsForwardComplete F)
    {z : E} (hz : z ∈ D) :
    ∃ x, IsSolution F x ∧ x 0 = z ∧ ∀ t ≥ 0, x t ∈ D :=
  IsForwardInvariant.exists_safe_solution h hc hz

/-- Feasible initial states of the classical OCP, with all data except the
initial state held fixed. In particular every new problem has horizon P.T. -/
def OCP.feasibleStarts (P : OCP E U ι) : Set E :=
  {z | ({ P with initial := z } : OCP E U ι).IsFeasible}

/-- Definition 5.2 specialized to restarts of (2.17)–(2.19). This expands
both existential quantifiers for the state and input of each restart. -/
theorem OCP.feasibilityForwardInvariant_iff (P : OCP E U ι) (k : ℝ × E → U) :
    IsFeasibilityForwardInvariant (P.sys.closedLoop k) P.feasibleStarts ↔
      ∀ x, IsSolution (P.sys.closedLoop k) x →
        ({ P with initial := x 0 } : OCP E U ι).IsFeasible →
        ∀ t ≥ 0, ∃ y u, ({ P with initial := x t } : OCP E U ι).Feasible y u :=
  Iff.rfl

end SafeAutonomyCBF
