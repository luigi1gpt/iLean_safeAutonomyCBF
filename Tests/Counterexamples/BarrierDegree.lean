module

import ILeanSafeAutonomyCBF.Feasibility.Barrier
import ILeanSafeAutonomyCBF.HOCBF.InitialGains
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 61: relative degree does not propagate automatically

For x' = a x − u, b = x, |u| ≤ 1, the original barrier has degree one
and is certified for a ≥ −1. With a = −1 the new margin is constant.
With a = 0 the margin has degree one, but the residual can be constant.
Changing the gain slope to two instead yields genuine input dependence.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

namespace Counterexamples.BarrierDegree

noncomputable section

def S (a : ℝ) : ControlAffineSystem ℝ ℝ where
  f x := a * x
  g _ := -ContinuousLinearMap.id ℝ ℝ
  inputs := Icc (-1) 1
  closed_inputs := isClosed_Icc
  drift_lip := (lipschitzWith_smul (β := ℝ) a).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

theorem input (a x u : ℝ) : (S a).lieG id x u = -u := by
  simp [lieG, S, fderiv_id]

theorem degree (a : ℝ) : (S a).HasRelativeDegreeOn id univ 1 := by
  refine hasRelativeDegreeOn_one_iff.mpr
    ⟨univ_nonempty, fun _ _ ↦ differentiableAt_id, fun x _ h ↦ ?_⟩
  have he := DFunLike.congr_fun h 1
  simp [input] at he

theorem corner (a : ℝ) : (S a).IsFeasibilityCorner id univ (-1) := by
  refine ⟨⟨le_rfl, neg_one_lt_zero.le.trans zero_le_one⟩, fun z _ u hu ↦ ?_⟩
  rw [input, input]
  exact neg_le_neg hu.1

theorem certified {a : ℝ} (ha : -1 ≤ a) : (S a).IsCBFWith id id := by
  have hk : ClassKOn id (Ici 0) :=
    ⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩, fun _ _ _ _ h ↦ h, rfl⟩
  refine ⟨contDiff_id, Or.inr hk, fun x hx ↦ ?_, fun x _ ↦ (degree a).leading x (mem_univ x)⟩
  refine le_iSup_of_le (⟨-1, (corner a).1⟩ : (S a).inputs) (EReal.coe_nonneg.mpr ?_)
  change 0 ≤ x at hx
  rw [cbfValue, input]
  simp only [lieF, fderiv_id, ContinuousLinearMap.id_apply, S, id_eq]
  nlinarith [mul_le_mul_of_nonneg_right ha hx]

theorem barrier_constant : (S (-1)).feasibilityBarrier id id (-1) = fun _ ↦ 1 := by
  funext x
  simp [feasibilityBarrier, cbfValue, lieF, lieG, S, fderiv_id]

theorem no_degree (a : ℝ) : ¬ (S a).HasRelativeDegreeOn (fun _ ↦ 1) univ 1 := by
  intro h
  have hn : (S a).lieG (fun _ ↦ 1) 0 ≠ 0 := h.leading 0 (mem_univ _)
  exact hn (by ext; simp [lieG])

/-- The feasibility row of (4.12) is strictly positive everywhere,
yet its input coefficient is zero even for a certified original CBF. -/
theorem counterexample61 :
    (S (-1)).IsCBFWith id id ∧ (S (-1)).HasRelativeDegreeOn id univ 1 ∧
    (S (-1)).IsFeasibilityCorner id univ (-1) ∧
    (S (-1)).feasibilityBarrier id id (-1) = (fun _ ↦ 1) ∧
    ¬ (S (-1)).HasRelativeDegreeOn ((S (-1)).feasibilityBarrier id id (-1)) univ 1 := by
  exact ⟨certified le_rfl, degree _, corner _, barrier_constant,
    by rw [barrier_constant]; exact no_degree _⟩

theorem barrier_shift : (S 0).feasibilityBarrier id id (-1) = fun x ↦ x + 1 := by
  funext x
  simp [feasibilityBarrier, cbfValue, lieF, lieG, S, fderiv_id, add_comm]

theorem residual_constant : (S 0).feasibilityResidual id id (-1) id = fun _ _ ↦ 1 := by
  funext x u
  rw [feasibilityResidual, barrier_shift]
  simp [cbfValue, lieF, lieG, S, fderiv_add_const, fderiv_id]

/-- Vanishing explicit input terms leave a constant, outside both
branches of Definition 4.3. The new margin itself still has degree one. -/
theorem cancelled :
    (S 0).IsCBFWith id id ∧ (S 0).HasRelativeDegreeOn id univ 1 ∧
    (S 0).HasRelativeDegreeOn ((S 0).feasibilityBarrier id id (-1)) univ 1 ∧
    (S 0).feasibilityResidual id id (-1) id = (fun _ _ ↦ 1) ∧
    ¬ (S 0).IsCandidateOn id id (-1) id univ ((S 0).feasibilityResidual id id (-1) id) := by
  refine ⟨certified neg_one_lt_zero.le, degree _, ?_, residual_constant, ?_⟩
  · rw [barrier_shift]
    refine hasRelativeDegreeOn_one_iff.mpr
      ⟨univ_nonempty, fun _ _ ↦ differentiableAt_id.add_const 1, fun x _ h ↦ ?_⟩
    have he := DFunLike.congr_fun h 1
    simp [lieG, fderiv_add_const, S] at he
  · rw [residual_constant]
    rintro ⟨_, hd | ⟨ψ, he, hdeg⟩⟩
    · obtain ⟨u, v, hne⟩ := hd 0 (mem_univ _)
      exact hne rfl
    · have hψ : (fun _ : ℝ ↦ (1 : ℝ)) = ψ := by
        funext x
        exact congrFun (congrFun he x) 0
      rw [← hψ] at hdeg
      exact no_degree 0 hdeg

def doubled (x : ℝ) := 2 * x

theorem drift_zero : (S 0).lieF id = fun _ ↦ 0 := by
  funext x
  simp [lieF, S, fderiv_id]

theorem load : (fun x ↦ (S 0).lieG id x (-1)) = fun _ ↦ 1 := by
  funext x
  simp [input]

/-- The genuine slope-two residual from (4.14) is 1 − u. -/
theorem residual_two (x u : ℝ) :
    (S 0).feasibilityResidual id doubled (-1) id x u = 1 - u := by
  have hf : DifferentiableAt ℝ ((S 0).lieF id) x := by
    rw [drift_zero]
    exact differentiableAt_const _
  have hg : DifferentiableAt ℝ (fun y ↦ (S 0).lieG id y (-1)) x := by
    rw [load]
    exact differentiableAt_const _
  unfold doubled
  rw [feasibilityResidual_linear 2 differentiableAt_id hf hg]
  simp only [drift_zero, input, feasibilityBarrier, cbfValue, id_eq]
  simp [lieF, lieG]
  ring

/-- Substitute the slope-two barrier into the simplified expression
printed after Definition 4.3. This simplification presupposes unit slope. -/
def unitExpansion (x u : ℝ) : ℝ :=
  let d := fun z ↦ (S 0).lieG id z (-1)
  (S 0).lieF ((S 0).lieF id) x + (S 0).lieG ((S 0).lieF id) x u +
    (S 0).lieF d x + (S 0).lieG d x u + (S 0).feasibilityBarrier id doubled (-1) x - x

theorem discrepancy :
    ClassKOn doubled (Ici 0) ∧ (1 : ℝ) ∈ (S 0).inputs ∧
    unitExpansion 1 1 = 2 ∧ (S 0).feasibilityResidual id doubled (-1) id 1 1 = 0 := by
  refine ⟨classKOn_linearGain zero_lt_two _, ⟨neg_one_lt_zero.le.trans zero_le_one, le_rfl⟩,
    ?_, by rw [residual_two]; norm_num⟩
  simp only [unitExpansion, drift_zero, feasibilityBarrier, cbfValue, input, id_eq, doubled]
  norm_num [lieF, lieG]

/-- The two allowed inputs 0 and 1 distinguish the degree-zero branch. -/
theorem direct :
    (S 0).IsCandidateOn id doubled (-1) id univ ((S 0).feasibilityResidual id doubled (-1) id) ∧
    ∀ x, (S 0).lieG ((S 0).feasibilityBarrier id doubled (-1)) x ≠ (S 0).lieG id x := by
  have h (x : ℝ) : (S 0).feasibilityResidual id doubled (-1) id x 0 ≠
      (S 0).feasibilityResidual id doubled (-1) id x 1 := by
    rw [residual_two, residual_two]
    norm_num
  have hn (x : ℝ) := (feasibilityResidual_direct_iff (αf := id)).mp ⟨0, 1, h x⟩
  exact ⟨⟨fun _ _ _ ↦ rfl, Or.inl fun x _ ↦ feasibilityResidual_direct_iff.mpr (hn x)⟩, hn⟩

/-- At every safe state zero is a common witness for (4.7), (4.15) and (4.13). -/
theorem direct_common (x : ℝ) (hx : 0 ≤ x) :
    (0 : ℝ) ∈ (S 0).safeInputs id doubled x ∧
    0 ≤ (S 0).feasibilityResidual id doubled (-1) id x 0 ∧
    (0 : ℝ) ∈ (S 0).safeInputs ((S 0).feasibilityBarrier id doubled (-1)) id x := by
  have hz : (0 : ℝ) ∈ (S 0).inputs := ⟨neg_one_lt_zero.le, zero_le_one⟩
  have hb : 0 ≤ (S 0).cbfValue id doubled x 0 := by
    rw [cbfValue, drift_zero, input, id_eq, doubled]
    linarith
  have hφ : 0 ≤ (S 0).feasibilityResidual id doubled (-1) id x 0 := by
    rw [residual_two]
    norm_num
  exact ⟨⟨hz, hb⟩, hφ, hz, cbfValue_feasibilityBarrier_nonneg hb hφ⟩

end

end Counterexamples.BarrierDegree
