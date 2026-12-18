module

import all Tests.Counterexamples.BarrierDegree
import ILeanSafeAutonomyCBF.Feasibility.Candidate
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Counterexample 72 to uniqueness of the candidate row on a singleton

Use the constant residual of the zero-drift model from counterexample 61.
The two extensions agree on the operating domain. Both have classical
certificates and meet the state-candidate conditions with positive factors.
The choice of extension changes (4.16) even after enforcing the input box.
In this model (4.7) happens to mask the difference in the joint problem.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem Counterexamples.BarrierDegree

namespace Counterexamples.CandidateExtension

noncomputable section

def ψ (k x : ℝ) := 1 + k * x

theorem smooth (k : ℝ) (n) : ContDiff ℝ n (ψ k) :=
  contDiff_const.add (contDiff_const.mul contDiff_id)

theorem same : EqOn (ψ 1) (ψ 2) {0} := by
  rintro x (rfl : x = 0)
  simp [ψ]

theorem drift (k x : ℝ) : (S 0).lieF (ψ k) x = 0 := by
  simp [lieF, S]

theorem control (k x u : ℝ) : (S 0).lieG (ψ k) x u = -(k * u) := by
  unfold lieG ψ
  rw [fderiv_const_add, fderiv_const_mul differentiableAt_id, fderiv_fun_id]
  simp [S]

theorem conditions {k : ℝ} (hk : 0 < k) :
    (S 0).CandidateConditions id id (-1) id {0} (ψ k) k := by
  refine ⟨?_, hasRelativeDegreeOn_one_iff.mpr ⟨singleton_nonempty _, ?_, ?_⟩,
    fun x _ ↦ (drift k x).ge, hk, ?_, ⟨neg_one_lt_zero.le, zero_le_one⟩⟩
  · rintro x (rfl : x = 0) u
    simp [ψ, residual_constant]
  · exact fun x _ ↦ ((smooth k 1).differentiable one_ne_zero) x
  · intro x _ he
    have h := DFunLike.congr_fun he 1
    simp [control, hk.ne'] at h
  · intro x _
    apply ContinuousLinearMap.ext
    intro u
    simp [control, input]

theorem classical {k : ℝ} (hk : 0 < k) :
    (S 0).IsClassicalCandidateOn id id (-1) id {0} (fun x _ ↦ ψ k x) := by
  refine ⟨(conditions hk).candidate, fun _ _ ↦ differentiableAt_id, ?_⟩
  rw [barrier_shift]
  exact fun _ _ ↦ differentiableAt_id.add_const 1

theorem row (k u : ℝ) : (S 0).cbfValue (ψ k) id 0 u = 1 - k * u := by
  rw [cbfValue, drift, control, id_eq]
  simp [ψ, sub_eq_add_neg, add_comm]

theorem thresholds (u : ℝ) :
    (u ∈ ((S 0).cbfRow (ψ 1) id 0).inputs ↔ u ≤ 1) ∧
    (u ∈ ((S 0).cbfRow (ψ 2) id 0).inputs ↔ u ≤ 1 / 2) := by
  rw [mem_cbfRow_iff, mem_cbfRow_iff, row, row]
  constructor <;> constructor <;> intro h <;> linarith

theorem boxes :
    (S 0).safeInputs (ψ 1) id 0 = Icc (-1) 1 ∧
    (S 0).safeInputs (ψ 2) id 0 = Icc (-1) (1 / 2) := by
  constructor <;> ext u <;>
    change (-1 ≤ u ∧ u ≤ 1) ∧ 0 ≤ (S 0).cbfValue _ id 0 u ↔ _ <;>
    rw [row, mem_Icc] <;> constructor
  · exact fun h ↦ h.1
  · exact fun h ↦ ⟨h, by linarith [h.2]⟩
  · exact fun h ↦ ⟨h.1.1, by linarith [h.2]⟩
  · exact fun h ↦ ⟨⟨h.1, by linarith [h.2]⟩, by linarith [h.2]⟩

theorem separating :
    (3 / 4 : ℝ) ∈ (S 0).inputs ∧
    (3 / 4 : ℝ) ∈ (S 0).safeInputs (ψ 1) id 0 ∧
    (3 / 4 : ℝ) ∉ (S 0).safeInputs (ψ 2) id 0 := by
  rw [boxes.1, boxes.2]
  norm_num [S]

theorem strict : (S 0).safeInputs (ψ 2) id 0 ⊂ (S 0).safeInputs (ψ 1) id 0 := by
  refine ⟨?_, fun h ↦ separating.2.2 (h separating.2.1)⟩
  rw [boxes.1, boxes.2]
  exact Icc_subset_Icc le_rfl (by norm_num)

/-- At zero the original row already requires u ≤ 0, so the stricter
candidate row here does not shrink the intersection with that row. -/
theorem joint :
    (S 0).safeInputs id id 0 ∩ (S 0).safeInputs (ψ 1) id 0 =
    (S 0).safeInputs id id 0 ∩ (S 0).safeInputs (ψ 2) id 0 := by
  rw [boxes.1, boxes.2]
  ext u
  have h : u ∈ (S 0).safeInputs id id 0 → u ≤ 0 := by
    intro hu
    have he := hu.2
    simpa [cbfValue, input, drift_zero] using he
  exact ⟨fun hu ↦ ⟨hu.1, hu.2.1, (h hu.1).trans (by norm_num)⟩,
    fun hu ↦ ⟨hu.1, hu.2.1, (h hu.1).trans zero_le_one⟩⟩

theorem counterexample72 :
    (S 0).IsCBFWith id id ∧ (S 0).IsFeasibilityCorner id univ (-1) ∧
    (S 0).feasibilityResidual id id (-1) id = (fun _ _ ↦ 1) ∧
    EqOn (ψ 1) (ψ 2) {0} ∧ (∀ n, ContDiff ℝ n (ψ 1) ∧ ContDiff ℝ n (ψ 2)) ∧
    (S 0).CandidateConditions id id (-1) id {0} (ψ 1) 1 ∧
    (S 0).CandidateConditions id id (-1) id {0} (ψ 2) 2 ∧
    (S 0).IsClassicalCandidateOn id id (-1) id {0} (fun x _ ↦ ψ 1 x) ∧
    (S 0).IsClassicalCandidateOn id id (-1) id {0} (fun x _ ↦ ψ 2 x) ∧
    (S 0).lieG (ψ 1) 0 ≠ (S 0).lieG (ψ 2) 0 ∧
    (S 0).safeInputs (ψ 2) id 0 ⊂ (S 0).safeInputs (ψ 1) id 0 ∧
    (3 / 4 : ℝ) ∈ (S 0).safeInputs (ψ 1) id 0 ∧ (3 / 4 : ℝ) ∉ (S 0).safeInputs (ψ 2) id 0 := by
  refine ⟨certified neg_one_lt_zero.le, corner 0, residual_constant, same,
    fun n ↦ ⟨smooth 1 n, smooth 2 n⟩, conditions one_pos, conditions zero_lt_two,
    classical one_pos, classical zero_lt_two, ?_, strict, separating.2⟩
  intro h
  have he := DFunLike.congr_fun h 1
  norm_num [control] at he

end

end Counterexamples.CandidateExtension
