module

import all Tests.Counterexamples.BarrierDegree
import ILeanSafeAutonomyCBF.Synthesis.FeasibilityQP
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A classical direct candidate with nonzero applied input

For x' = −u, b(x) = x and α(s) = 2s, the reference input −1 gives
B(x) = 1 + 2x. The actual input +1 saturates the residual row. Both
derivative margins equal 1 − 2t, reaching zero at the right endpoint.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem Counterexamples.BarrierDegree

namespace ClassicalCandidateTests

noncomputable section

def y (t : ℝ) := 1 - t

abbrev B := (S 0).feasibilityBarrier id doubled (-1)

theorem cert : (S 0).IsClassicalCandidateOn id doubled (-1) id univ
    ((S 0).feasibilityResidual id doubled (-1) id) := by
  refine direct.1.classical_of_differentiable (fun _ _ ↦ differentiableAt_id) ?_ ?_ ?_
  · rw [drift_zero]
    exact fun _ _ ↦ differentiableAt_const _
  · rw [load]
    exact fun _ _ ↦ differentiableAt_const _
  · exact fun _ _ ↦ differentiableAt_id.const_mul 2

theorem solution : IsSolutionOn ((S 0).closedLoop fun _ ↦ 1) y (Icc 0 (1 / 2)) := by
  intro t _
  have he : (S 0).closedLoop (fun _ ↦ 1) (t, y t) = -1 := by simp [closedLoop, S]
  rw [he]
  exact ((hasDerivAt_id' t).const_sub 1).hasDerivWithinAt

theorem row (t : ℝ) : (S 0).cbfValue id doubled (y t) 1 = 1 - 2 * t := by
  rw [cbfValue, drift_zero, input, id_eq, doubled, y]
  ring

theorem level (t : ℝ) :
    (S 0).feasibilityBarrier id doubled (-1) (y t) = 1 + doubled (y t) := by
  rw [feasibilityBarrier, cbfValue, drift_zero, input, id_eq, zero_add, neg_neg]

theorem derivatives (t : ℝ) (ht : t ∈ Icc 0 (1 / 2)) :
    HasDerivWithinAt (id ∘ y) (-1) (Icc 0 (1 / 2)) t ∧
    HasDerivWithinAt (B ∘ y) (-2) (Icc 0 (1 / 2)) t := by
  have h := cert.along solution (mem_univ _) ht
  rw [row, residual_two, id_eq, id_eq, level] at h
  have he : 1 - 2 * t = doubled (y t) - 1 := by unfold doubled y; ring
  rw [he, sub_sub_cancel_left, sub_self, add_zero,
    show doubled (y t) - 1 - (1 + doubled (y t)) = -2 by ring] at h
  exact h

/-- The comparison of actual margins admits the applied input at every
point of the closed interval, including both endpoints. -/
theorem common (t : ℝ) (ht : t ∈ Icc 0 (1 / 2)) :
    (1 : ℝ) ∈ (S 0).safeInputs id doubled (y t) ∩
      ((S 0).residualRow id doubled (-1) id (y t)).inputs := by
  refine ⟨⟨⟨by norm_num, le_rfl⟩, by rw [row]; linarith [ht.2]⟩, ?_⟩
  have hT : (0 : ℝ) < 1 / 2 := by norm_num
  apply (cert.mem_residualRow_iff solution (mem_univ _) hT ht).mpr
  obtain ⟨hb, hf⟩ := derivatives t ht
  have hu := uniqueDiffOn_Icc hT _ ht
  rw [hb.derivWithin hu, hf.derivWithin hu, id_eq, id_eq, level]
  linarith

/-- Safety of both levels also yields a distinct feasible reference input. -/
example : ∀ t ∈ Icc 0 (1 / 2), 0 ≤ y t ∧ 0 ≤ B (y t) ∧
    (-1 : ℝ) ∈ (S 0).safeInputs id doubled (y t) := by
  apply cert.safe_on solution (fun _ _ ↦ mem_univ _) (corner 0).1
  · norm_num [y]
  · rw [level]
    norm_num [doubled, y]
  · exact fun _ hr ↦ mul_nonpos_of_nonneg_of_nonpos zero_le_two hr.le
  · exact fun _ hr ↦ hr.le
  · exact fun t ht ↦ (common t ht).1.2
  · exact fun t ht ↦ mem_residualRow_iff.mp (common t ht).2

end

end ClassicalCandidateTests
