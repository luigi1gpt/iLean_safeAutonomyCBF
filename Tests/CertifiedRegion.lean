module

import ILeanSafeAutonomyCBF
import all Tests.Counterexamples.FeasibilityOCP
import all Tests.Counterexamples.JointLabels

/-! # Certified starts and actual OCP restarts

Exercise the public theorems with the smooth classifier of counterexample 90.
The high-order subset is invariant, although the whole feasible set is not.
-/

open SafeAutonomyCBF SafeAutonomyCBF.Learning Set
namespace CertifiedRegionChecks
noncomputable section
open FeasibilityOCPCounterexample

theorem core_invariant : IsFeasibilityForwardInvariant (S.closedLoop k) (C.core S) :=
  regular.forwardInvariant (Subset.refl _) (Subset.refl _) (fun _ _ _ _ _ ↦ selected _ _)

example : IsFeasibilityForwardInvariant (S.closedLoop k) {z : State | Real.exp z.2 ≤ z.1} := by
  refine IsFeasibilityForwardInvariant.of_cover (C := fun _ : Unit ↦ C.core S)
    (fun z hz ↦ ⟨(), (core_iff z).mpr hz⟩) (fun _ z hz ↦ (core_iff z).mp hz)
    (fun _ ↦ core_invariant)

example (z : State) (hz : Real.exp z.2 ≤ z.1) :
    ∃ y, IsSolution (S.closedLoop k) y ∧ y 0 = z ∧
      ∀ t ≥ 0, (P (y t)).IsFeasible := by
  obtain ⟨y, hy, h0, h⟩ :=
    core_invariant.exists_feasible complete ((core_iff _).mpr hz)
  exact ⟨y, hy, h0, fun t ht ↦ ((C.exact_iff _).mp exact_region).1
    (C.core_subset S (h t ht))⟩

example : ¬ (∀ y, IsSolution (S.closedLoop k) y → (P (y 0)).IsFeasible →
    ∀ t ≥ 0, ∃ x u, (P (y t)).Feasible x u) :=
  fun h ↦ not_invariant (((P start).feasibilityForwardInvariant_iff k).mpr h)

/-- An exact joint target and exact individual targets are different claims. -/
example : ¬ (⋂ j, {z | ((JointLabels.O.isolated j).HasQPPath () 1 z)}) ⊆
    {z | (JointLabels.O.problem () (0, z)).IsFeasible} := by
  intro h
  apply JointLabels.counterexample91.2.2.2
  exact (JointLabels.C.sound_iff_of_individual
    (A := fun j ↦ {z | (JointLabels.O.isolated j).HasQPPath () 1 z})
    (fun j z ↦ JointLabels.exact_labels j z trivial)).mpr h

/-- Learning no rows cannot grant permission to use an inadmissible input. -/
example (z : State) (B : StateClassifier State Empty) :
    B.jointInputs S z = S.inputs := by
  ext u
  exact ⟨fun h ↦ h.1, fun hu ↦ ⟨hu, fun j ↦ nomatch j⟩⟩

example (z : State) : z ∉ ({ C with order := fun _ ↦ 0 }).core S :=
  fun hz ↦ Nat.lt_irrefl 0 (hz ()).1

end
end CertifiedRegionChecks
