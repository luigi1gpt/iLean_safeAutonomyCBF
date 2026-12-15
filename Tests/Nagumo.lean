module

import ILeanSafeAutonomyCBF
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum

/-! # Boundary criteria through the public entry point -/

open Filter Set Topology SafeAutonomyCBF

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {b : E → ℝ} (hf : LocallyLipschitz f) (hb : ContDiff ℝ 1 b)
    (hreg : ∀ z, b z = 0 → ∃ v, 0 < fderiv ℝ b z v)
    (hc : IsForwardComplete (fun p ↦ f p.2)) :
    IsForwardInvariant (fun p ↦ f p.2) (safeSet b) ↔
      ∀ z, b z = 0 → 0 ≤ fderiv ℝ b z (f z) :=
  forwardInvariant_iff_boundary_autonomous hf hb hreg (fun z _ ↦ hc z)

namespace NagumoTest

theorem regular : ∀ z : ℝ, id z = 0 → ∃ v, 0 < fderiv ℝ id z v :=
  fun _ _ ↦ ⟨1, by simp [fderiv_id]⟩

theorem line (a z c : ℝ) (I : Set ℝ) :
    IsSolutionOn (fun _ ↦ c) (fun t ↦ (t - a) * c + z) I := by
  intro t _
  simpa using ((((hasDerivAt_id' t).sub_const a).mul_const c).add_const z).hasDerivWithinAt
    (s := I)

example (a : ℝ) (c : ℝ) (hc : 0 ≤ c) :
    0 ≤ fderiv ℝ id ((a - a) * c + 0) c := by
  apply (line a 0 c (Icc a (a + 1))).boundary_nonneg
    (Icc_mem_nhdsGE (lt_add_one a)) (differentiableAt_id) (by simp)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr (le_of_lt ht)) hc) le_rfl

example {a d c : ℝ} (had : a < d)
    (h : IsForwardInvariantOn (fun _ ↦ c) (safeSet id) a d) : 0 ≤ c := by
  simpa [fderiv_id] using h.boundary_nonneg had differentiableAt_id (z := 0) rfl
    ⟨_, line a 0 c (Icc a d), by simp⟩

-- A singleton is invariant even for an outward field.
example (a : ℝ) :
    IsForwardInvariantOn (fun _ ↦ (-1 : ℝ)) (safeSet id) a a ∧
      fderiv ℝ id (0 : ℝ) (-1) < 0 :=
  ⟨isForwardInvariantOn_self _ _ _, by simp [fderiv_id]⟩

theorem ray (a c : ℝ) :
    IsForwardInvariantFrom (fun _ ↦ c) (safeSet id) a ↔ 0 ≤ c := by
  constructor
  · intro h
    simpa [fderiv_id] using h.boundary_nonneg differentiableAt_id (z := 0) rfl
      ⟨_, line a 0 c (Ici a), by simp⟩
  · intro hc
    exact forwardInvariantFrom_of_boundary (LipschitzWith.const c).locallyLipschitz
      contDiff_id regular (fun _ _ _ _ ↦ by simpa [fderiv_id] using hc)

example (a c : ℝ) :
    (∀ t ≥ a, IsForwardInvariantFrom (fun _ ↦ c) (safeSet id) t) ↔ 0 ≤ c := by
  rw [forall_forwardInvariantFrom_iff_boundary (LipschitzWith.const c).locallyLipschitz
    contDiff_id regular (fun t _ z _ ↦ ⟨_, line t z c (Ici t), by simp⟩)]
  simp only [ge_iff_le, id_eq, fderiv_id, ContinuousLinearMap.id_apply, forall_eq]
  exact ⟨fun h ↦ h a le_rfl, fun hc _ _ ↦ hc⟩

theorem autonomous (c : ℝ) :
    IsForwardInvariant (fun _ ↦ c) (safeSet id) ↔ 0 ≤ c := by
  rw [forwardInvariant_iff_boundary_autonomous (f := fun _ : ℝ ↦ c)
    (LipschitzWith.const c).locallyLipschitz contDiff_id regular
    (fun z _ ↦ ⟨_, line 0 z c (Ici 0), by simp⟩)]
  simp [fderiv_id]

example : IsForwardInvariant (fun _ ↦ (0 : ℝ)) (safeSet id) := (autonomous 0).mpr le_rfl
example : ¬ IsForwardInvariant (fun _ ↦ (-1 : ℝ)) (safeSet id) :=
  mt (autonomous (-1)).mp (by norm_num)

end NagumoTest
