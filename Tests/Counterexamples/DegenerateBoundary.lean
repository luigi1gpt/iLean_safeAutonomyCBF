module

import ILeanSafeAutonomyCBF
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum

/-! # A degenerate defining function hides outward motion in (2.6) -/

open Set SafeAutonomyCBF

namespace DegenerateBoundary

noncomputable section

def cube (z : ℝ) := z ^ 3
def field (_ : ℝ × ℝ) : ℝ := -1

theorem solution (z : ℝ) : IsSolution field (fun t ↦ z - t) := by
  intro t _
  exact ((hasDerivAt_id' t).const_sub z).hasDerivWithinAt

theorem flat (v : ℝ) : fderiv ℝ cube 0 v = 0 := by
  have hd : HasDerivAt cube 0 0 := by
    have hi := hasDerivAt_id' (0 : ℝ)
    unfold cube
    simpa [pow_succ, Pi.mul_def] using (hi.mul hi).mul hi
  rw [fderiv_eq_deriv_mul, hd.deriv, zero_mul]

/-- The identity defines the same half-line and detects the outward velocity. -/
theorem regular_representation :
    safeSet cube = safeSet (id : ℝ → ℝ) ∧
    (∀ z : ℝ, id z = 0 → ∃ v, 0 < fderiv ℝ id z v) ∧
    (∀ t : ℝ, fderiv ℝ id 0 (field (t, 0)) < 0) := by
  refine ⟨?_, ?_, ?_⟩
  · ext z
    change 0 ≤ z ^ 3 ↔ 0 ≤ z
    exact (show Odd (3 : ℕ) from ⟨1, rfl⟩).pow_nonneg_iff
  · intro z _
    exact ⟨1, by simp [fderiv_id]⟩
  · intro t
    simp [fderiv_id, field]

/-- Counterexample 20. The smooth cubic passes the boundary inequality at all
times, yet the solution from zero leaves the set. The ascent hypothesis of
`forwardInvariant_of_boundary` fails at zero. -/
theorem degenerate_boundary :
    LocallyLipschitz field ∧ IsForwardComplete field ∧ ContDiff ℝ 1 cube ∧
    (∀ t ≥ 0, ∀ z, cube z = 0 → 0 ≤ fderiv ℝ cube z (field (t, z))) ∧
    (¬ ∀ z, cube z = 0 → ∃ v, 0 < fderiv ℝ cube z v) ∧
    ¬ IsForwardInvariant field (safeSet cube) := by
  refine ⟨(LipschitzWith.const _).locallyLipschitz, ?_, contDiff_id.pow 3, ?_, ?_, ?_⟩
  · exact fun z ↦ ⟨_, solution z, sub_zero z⟩
  · intro t _ z hz
    have he : z = 0 := by simpa [cube] using hz
    subst z
    exact (flat _).ge
  · intro h
    obtain ⟨v, hv⟩ := h 0 (by simp [cube])
    exact (flat v).not_gt hv
  · intro h
    have bad := h _ (solution 0) (by simp [safeSet, cube]) 1 zero_le_one
    norm_num [safeSet, cube] at bad

end

end DegenerateBoundary
