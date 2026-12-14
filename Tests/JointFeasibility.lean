module

import ILeanSafeAutonomyCBF

/-! # Public API checks for pointwise joint feasibility -/

open Set SafeAutonomyCBF

variable {U : Type*} {ι : Sort*} {D : Set U} {C : ι → Set U}

-- The same input must be admissible and satisfy every constraint.
example (h : IsJointlyFeasible D C) :
    ∃ u ∈ D, ∀ i, u ∈ C i :=
  isJointlyFeasible_iff.mp h

example (h : IsJointlyFeasible D C) : IsIndividuallyFeasible D C :=
  h.individually

example [NormedAddCommGroup U] [NormedSpace ℝ U] (rows : ι → AffineConstraint U)
    {u : U} (hu : u ∈ D) (h : ∀ i, (rows i).linear u ≤ (rows i).bound) :
    IsJointlyFeasible D (fun i ↦ (rows i).inputs) :=
  isJointlyFeasible_affine_iff.mpr ⟨u, hu, h⟩

-- No rows means no extra restriction. An admissible input is still required.
example (rows : Empty → Set U) : jointInputs D rows = D := by
  ext u
  simp

example (rows : Empty → Set U) : IsJointlyFeasible D rows ↔ D.Nonempty := by
  simp [isJointlyFeasible_iff, Set.Nonempty]

example (rows : Empty → Set U) :
    IsIndividuallyFeasible ∅ rows ∧ ¬ IsJointlyFeasible ∅ rows := by
  simp [IsIndividuallyFeasible, isJointlyFeasible_iff]

-- A common boundary point works, while removing that point from D destroys feasibility.
example : jointInputs (Icc (-1 : ℝ) 1) (fun i : Bool ↦ if i then Ici 1 else Iic 1) = {1} := by
  ext u
  simp only [mem_jointInputs, mem_Icc, Bool.forall_bool, Bool.false_eq_true, ↓reduceIte,
    mem_Ici, mem_Iic, mem_singleton_iff]
  exact ⟨fun h ↦ le_antisymm h.2.1 h.2.2, by rintro rfl; simp⟩

example : ¬ IsJointlyFeasible (Ico (-1 : ℝ) 1) (fun _ : Unit ↦ Ici 1) := by
  intro h
  obtain ⟨u, hu, hrow⟩ := isJointlyFeasible_iff.mp h
  exact (not_le.mpr hu.2) (hrow ())
