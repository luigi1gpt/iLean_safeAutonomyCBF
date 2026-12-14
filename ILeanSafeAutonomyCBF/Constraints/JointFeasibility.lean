module

public import ILeanSafeAutonomyCBF.Constraints.Affine
public import Mathlib.Data.Set.Lattice.Indexed

set_option linter.style.header false

/-! # Pointwise joint feasibility (Section 2.5.2)

Each constraint is represented by its set of satisfying inputs at one time and
state. The common admissible set is kept separate, even for an empty family.
-/

@[expose] public section

open Set

namespace SafeAutonomyCBF

variable {U : Type*} {ι : Sort*}

/-- Admissible inputs satisfying every constraint simultaneously. -/
def jointInputs (D : Set U) (C : ι → Set U) : Set U := D ∩ ⋂ i, C i

/-- A single admissible input must work for the entire family. -/
def IsJointlyFeasible (D : Set U) (C : ι → Set U) : Prop :=
  (jointInputs D C).Nonempty

/-- Each constraint has an admissible witness, possibly different for each index. -/
def IsIndividuallyFeasible (D : Set U) (C : ι → Set U) : Prop :=
  ∀ i, ∃ u ∈ D, u ∈ C i

variable {D : Set U} {C : ι → Set U}

@[simp]
theorem mem_jointInputs {u : U} :
    u ∈ jointInputs D C ↔ u ∈ D ∧ ∀ i, u ∈ C i :=
  and_congr_right fun _ ↦ mem_iInter

/-- Expose the common witness before quantifying over the constraints. -/
theorem isJointlyFeasible_iff :
    IsJointlyFeasible D C ↔ ∃ u ∈ D, ∀ i, u ∈ C i :=
  exists_congr fun _ ↦ mem_jointInputs

/-- The same witness works for each individual constraint. -/
theorem IsJointlyFeasible.individually (h : IsJointlyFeasible D C) :
    IsIndividuallyFeasible D C := by
  obtain ⟨u, hu, hall⟩ := isJointlyFeasible_iff.mp h
  exact fun i ↦ ⟨u, hu, hall i⟩

/-- A common input for affine rows satisfies all the scalar inequalities. -/
theorem isJointlyFeasible_affine_iff [NormedAddCommGroup U] [NormedSpace ℝ U]
    {rows : ι → AffineConstraint U} :
    IsJointlyFeasible D (fun i ↦ (rows i).inputs) ↔
      ∃ u ∈ D, ∀ i, (rows i).linear u ≤ (rows i).bound :=
  isJointlyFeasible_iff

end SafeAutonomyCBF
