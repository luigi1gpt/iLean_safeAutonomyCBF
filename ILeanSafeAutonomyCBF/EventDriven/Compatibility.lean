module

public import ILeanSafeAutonomyCBF.Dynamics.Trajectory
public import Mathlib.Algebra.Group.Prod

set_option linter.style.header false

/-!
# Sharing an ego trajectory across relative descriptions in §7.2.3

The differences must use the same reference frame. Offsets such as a
required clearance are restored before applying these tests. A fixed
neighbor reconstructs the entire ego path, including its velocity if the
relative state is a position-velocity pair.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.EventDriven

variable {N : Type*} {I : Set ℝ}

section Relative

variable {E : Type*} [AddCommGroup E] {d y : N → ℝ → E} {z z' : ℝ → E}

/-- All supplied relative traces use one ego trace on the specified times. -/
def IsRelativeOn (d y : N → ℝ → E) (z : ℝ → E) (I : Set ℝ) : Prop :=
  ∀ i t, t ∈ I → d i t = z t - y i t

/-- Every pair reconstructs the same absolute state at each time. -/
def ConsistentOn (d y : N → ℝ → E) (I : Set ℝ) : Prop :=
  ∀ i j t, t ∈ I → d i t + y i t = d j t + y j t

/-- Recover the absolute ego state from any one pair. -/
theorem IsRelativeOn.reconstruct (h : IsRelativeOn d y z I) (i : N) {t : ℝ} (ht : t ∈ I) :
    d i t + y i t = z t :=
  eq_sub_iff_add_eq.mp (h i t ht)

/-- Pairwise agreement is necessary for a shared ego path. -/
theorem IsRelativeOn.consistent (h : IsRelativeOn d y z I) : ConsistentOn d y I :=
  fun i j _ ht ↦ (h.reconstruct i ht).trans (h.reconstruct j ht).symm

/-- A single fixed index gives a witness at every time in the domain. -/
theorem ConsistentOn.relative (h : ConsistentOn d y I) (j : N) :
    IsRelativeOn d y (fun t ↦ d j t + y j t) I :=
  fun i t ht ↦ eq_sub_iff_add_eq.mpr (h i j t ht)

/-- Pairwise agreement suffices even for an empty family, where any ego works. -/
theorem exists_relative_iff (d y : N → ℝ → E) (I : Set ℝ) :
    (∃ z, IsRelativeOn d y z I) ↔ ConsistentOn d y I := by
  refine ⟨fun ⟨_, h⟩ ↦ h.consistent, fun h ↦ ?_⟩
  rcases isEmpty_or_nonempty N with he | hn
  · exact ⟨0, fun i ↦ isEmptyElim i⟩
  · obtain ⟨j⟩ := hn
    exact ⟨_, h.relative j⟩

/-- One neighbor suffices for uniqueness on the observed time domain. -/
theorem IsRelativeOn.unique [Nonempty N] (h : IsRelativeOn d y z I)
    (h' : IsRelativeOn d y z' I) : EqOn z z' I := by
  obtain ⟨i⟩ := ‹Nonempty N›
  exact fun _ ht ↦ (h.reconstruct i ht).symm.trans (h'.reconstruct i ht)

/-- In product coordinates, test both components, e.g. position and velocity. -/
theorem exists_relative_prod_iff {V : Type*} [AddCommGroup V]
    (d y : N → ℝ → E × V) (I : Set ℝ) :
    (∃ z, IsRelativeOn d y z I) ↔
      ConsistentOn (fun i t ↦ (d i t).1) (fun i t ↦ (y i t).1) I ∧
      ConsistentOn (fun i t ↦ (d i t).2) (fun i t ↦ (y i t).2) I := by
  rw [exists_relative_iff]
  constructor
  · intro h
    exact ⟨fun i j t ht ↦ congrArg Prod.fst (h i j t ht),
      fun i j t ht ↦ congrArg Prod.snd (h i j t ht)⟩
  · exact fun ⟨hp, hv⟩ i j t ht ↦ Prod.ext (hp i j t ht) (hv i j t ht)

end Relative

/-- For a prescribed ego field it suffices to check the dynamics of one
reconstruction and pairwise consistency. Endpoint derivatives are taken
within the same domain as the projection equalities. -/
theorem exists_relative_solution_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d y : N → ℝ → E) (I : Set ℝ) (F : ℝ × E → E) (j : N) :
    (∃ z, IsRelativeOn d y z I ∧ IsSolutionOn F z I) ↔
      ConsistentOn d y I ∧ IsSolutionOn F (fun t ↦ d j t + y j t) I := by
  constructor
  · rintro ⟨z, h, hz⟩
    refine ⟨h.consistent, ?_⟩
    intro t ht
    change HasDerivWithinAt _ (F (t, d j t + y j t)) _ _
    rw [h.reconstruct j ht]
    exact (hz t ht).congr (fun _ hs ↦ h.reconstruct j hs) (h.reconstruct j ht)
  · exact fun ⟨h, hz⟩ ↦ ⟨_, h.relative j, hz⟩

end SafeAutonomyCBF.EventDriven
