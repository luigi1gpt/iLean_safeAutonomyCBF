module

import ILeanSafeAutonomyCBF.Invariance.Interval
import ILeanSafeAutonomyCBF.Foundations.Nonnegative
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Safety from time zero does not test every later boundary velocity

The displacement from zero is nonnegative. Restarting on the boundary at
time 3/4 instead gives a negative displacement by time 1.
-/

open Set SafeAutonomyCBF

namespace InitialTimeCounterexample

noncomputable section

def displacement (t : ℝ) := (t * (t - 1)) ^ 2

def field (p : ℝ × ℝ) := 2 * p.1 * (p.1 - 1) * (2 * p.1 - 1)

theorem field_regular : LocallyLipschitz field := by
  have h : ContDiff ℝ 1 field :=
    ((contDiff_const.mul contDiff_fst).mul (contDiff_fst.sub contDiff_const)).mul
      ((contDiff_const.mul contDiff_fst).sub contDiff_const)
  exact h.locallyLipschitz

theorem displacement_deriv (t z : ℝ) : HasDerivAt displacement (field (t, z)) t := by
  have h := (hasDerivAt_id' t).mul ((hasDerivAt_id' t).sub_const 1)
  convert h.mul h using 1
  · funext r
    simp [displacement, sq]
  · simp only [Pi.mul_apply, field]
    ring

theorem solution (a z : ℝ) :
    IsSolutionFrom field (fun t ↦ displacement t + (z - displacement a)) a := by
  intro t _
  exact ((displacement_deriv t (displacement t + (z - displacement a))).add_const
    (z - displacement a)).hasDerivWithinAt

theorem complete (a z : ℝ) : ∃ x, IsSolutionFrom field x a ∧ x a = z :=
  ⟨_, solution a z, by ring⟩

theorem safe_from_zero : IsForwardInvariant field (safeSet id) := by
  intro x hx h₀ t ht
  change 0 ≤ x 0 at h₀
  change 0 ≤ x t
  have hs := nonneg_of_deriv_nonneg_of_neg (T := t)
    (y := x - displacement) (dy := fun _ ↦ 0)
    (by simpa [displacement] using h₀)
    (fun s hs ↦ by
      simpa only [sub_self] using
        ((hx s hs.1).mono Icc_subset_Ici_self).sub
          (displacement_deriv s (x s)).hasDerivWithinAt)
    (fun _ _ _ ↦ le_rfl)
  exact (sq_nonneg (t * (t - 1))).trans (sub_nonneg.mp (hs t (right_mem_Icc.mpr ht)))

theorem unsafe_restart : ¬ IsForwardInvariantFrom field (safeSet id) (3 / 4) := by
  intro h
  have hbad := h _ (solution (3 / 4) 0) (by simp [safeSet]) 1 (by norm_num)
  norm_num [safeSet, displacement] at hbad

theorem zero_start_not_all_times :
    LocallyLipschitz field ∧
    (∀ a z, ∃ x, IsSolutionFrom field x a ∧ x a = z) ∧
    (∀ z : ℝ, id z = 0 → ∃ v, 0 < fderiv ℝ id z v) ∧
    IsForwardInvariant field (safeSet id) ∧
    ¬ (∀ t ≥ 0, ∀ z : ℝ, id z = 0 → 0 ≤ fderiv ℝ id z (field (t, z))) ∧
    ¬ IsForwardInvariantFrom field (safeSet id) (3 / 4) := by
  refine ⟨field_regular, complete, fun z _ ↦ ⟨1, by simp [fderiv_id]⟩,
    safe_from_zero, ?_, unsafe_restart⟩
  intro h
  have hbad := h (3 / 4) (by norm_num) 0 rfl
  norm_num [fderiv_id, field] at hbad

end

end InitialTimeCounterexample
