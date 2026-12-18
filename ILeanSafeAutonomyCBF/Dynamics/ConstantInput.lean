module

public import ILeanSafeAutonomyCBF.Dynamics.ControlAffine
public import ILeanSafeAutonomyCBF.Dynamics.Trajectory
import ILeanSafeAutonomyCBF.Dynamics.ClosedLoop
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

set_option linter.style.header false

/-! # Constant inputs on closed time intervals

Time translation preserves the autonomous field. For uniqueness, a single
Lipschitz bound on the two compact trajectory images suffices.
-/

public section

open Set

namespace SafeAutonomyCBF.ControlAffineSystem

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  {S : ControlAffineSystem E U} {u : U} {y z : ℝ → E} {a d : ℝ}

/-- Start the local clock at zero without changing the applied input. -/
theorem constantInput_shift (hy : IsSolutionOn (S.closedLoop fun _ ↦ u) y (Icc a d)) :
    IsSolutionOn (S.closedLoop fun _ ↦ u) (fun t ↦ y (a + t)) (Icc 0 (d - a)) := by
  have hm : MapsTo (fun t ↦ a + t) (Icc 0 (d - a)) (Icc a d) := fun _ ht ↦
    ⟨le_add_of_nonneg_right ht.1, (add_comm _ _).le.trans (le_sub_iff_add_le.mp ht.2)⟩
  intro t ht
  have hs : HasDerivWithinAt (fun r ↦ a + r) 1 (Icc 0 (d - a)) t :=
    ((hasDerivAt_id' t).const_add a).hasDerivWithinAt
  simpa only [one_smul, Function.comp_def, closedLoop] using (hy _ (hm ht)).scomp t hs hm

/-- Same initial state and constant input determine the solution on the
common closed interval. No global Lipschitz or existence assumption is added. -/
theorem constantInput_unique (hy : IsSolutionOn (S.closedLoop fun _ ↦ u) y (Icc a d))
    (hz : IsSolutionOn (S.closedLoop fun _ ↦ u) z (Icc a d)) (hi : y a = z a) :
    EqOn y z (Icc a d) := by
  let F := fun x ↦ S.f x + S.g x u
  have hF : LocallyLipschitz F :=
    (locallyLipschitz_closedLoop S.drift_lip S.gain_lip
      (k := fun _ ↦ u) (LipschitzWith.const _).locallyLipschitz).comp
        (LipschitzWith.prodMk_left (0 : ℝ)).locallyLipschitz
  have cy : ContinuousOn y (Icc a d) := fun t ht ↦ (hy t ht).continuousWithinAt
  have cz : ContinuousOn z (Icc a d) := fun t ht ↦ (hz t ht).continuousWithinAt
  let D := y '' Icc a d ∪ z '' Icc a d
  have hD : IsCompact D :=
    (isCompact_Icc.image_of_continuousOn cy).union (isCompact_Icc.image_of_continuousOn cz)
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hD
    hF.locallyLipschitzOn
  have right (t : ℝ) (ht : t ∈ Ico a d) : Icc a d ∈ nhdsWithin t (Ici t) :=
    Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ ↦ F) (s := fun _ ↦ D)
    (fun _ _ ↦ hK) cy
    (fun t ht ↦ (hy t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (right t ht))
    (fun t ht ↦ Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩) cz
    (fun t ht ↦ (hz t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (right t ht))
    (fun t ht ↦ Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩) hi

end SafeAutonomyCBF.ControlAffineSystem
