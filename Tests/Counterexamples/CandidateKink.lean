module

import all Tests.Counterexamples.BarrierDegree
import ILeanSafeAutonomyCBF.Synthesis.FeasibilityQP
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexample 69: an algebraic candidate with a kink

For x' = −u, |u| ≤ 1 and b(x) = x the original CBF is certified.
The nonsmooth class K gain makes the auxiliary barrier B kink at x = 1.
Both algebraic rows accept u = 1 at that point, but the right derivative
of B along the actual solution gives a strictly negative auxiliary row.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open Counterexamples.BarrierDegree

namespace Counterexamples.CandidateKink

noncomputable section

def α (s : ℝ) := 2 * s + max 0 (s - 1)
def αf (s : ℝ) := s / 2
def B := (S 0).feasibilityBarrier id α (-1)
def φ := (S 0).feasibilityResidual id α (-1) αf
def path (t : ℝ) := 1 - t

theorem gain : ClassKOn α (Ici 0) := by
  refine ⟨⟨_, ((lipschitzWith_smul (β := ℝ) (2 : ℝ)).add
    ((LipschitzWith.id.sub (LipschitzWith.const (1 : ℝ))).const_max 0)).lipschitzOnWith⟩,
    fun _ _ _ _ h ↦ ?_, by norm_num [α]⟩
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h zero_lt_two)
    (max_le_max le_rfl (sub_le_sub h.le le_rfl))

theorem gain_aux : ClassKOn αf (Ici 0) := by
  have he : αf = fun s ↦ (1 / 2 : ℝ) * s := by
    funext s
    unfold αf
    ring
  rw [he]
  exact classKOn_linearGain (by norm_num) _

theorem row (x u : ℝ) : (S 0).cbfValue id α x u = -u + α x := by
  rw [cbfValue, drift_zero, input, zero_add, id_eq]

theorem original : (S 0).IsCBFWith id α := by
  refine ⟨contDiff_id, Or.inr gain, fun x hx ↦ ?_, fun x _ ↦ (degree 0).leading x (mem_univ x)⟩
  refine le_iSup_of_le (⟨-1, (corner 0).1⟩ : (S 0).inputs) (EReal.coe_nonneg.mpr ?_)
  change 0 ≤ x at hx
  rw [row, neg_neg]
  exact add_nonneg zero_le_one (add_nonneg (mul_nonneg zero_le_two hx) (le_max_left _ _))

theorem barrier (x : ℝ) : B x = 1 + α x := by
  rw [B, feasibilityBarrier, row, neg_neg]

theorem left {x : ℝ} (hx : x ≤ 1) : HasDerivWithinAt B 2 (Iic x) x := by
  have h := ((hasDerivAt_id' x).const_mul 2).const_add 1
  rw [mul_one] at h
  refine h.hasDerivWithinAt.congr_of_mem ?_ self_mem_Iic
  intro z hz
  rw [barrier, α, max_eq_left (sub_nonpos.mpr (le_trans hz hx)), add_zero]

theorem right {x : ℝ} (hx : 1 ≤ x) : HasDerivWithinAt B 3 (Ici x) x := by
  have h := (hasDerivAt_id' x).const_mul 3
  rw [mul_one] at h
  refine h.hasDerivWithinAt.congr_of_mem ?_ self_mem_Ici
  intro z hz
  rw [barrier, α, max_eq_right (sub_nonneg.mpr (le_trans hx hz))]
  ring

theorem kink : ¬ DifferentiableAt ℝ B 1 := by
  intro hd
  have hl := (uniqueDiffOn_Iic _ _ self_mem_Iic).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt
    (left le_rfl)
  have hr := (uniqueDiffOn_Ici _ _ self_mem_Ici).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt
    (right le_rfl)
  linarith

/-- At any differentiable point the derivative is either two or three.
The totalized derivative at the kink is zero. None of these equals one. -/
theorem direct (x : ℝ) : ∃ u v, φ x u ≠ φ x v := by
  apply feasibilityResidual_direct_iff.mpr
  change (S 0).lieG B x ≠ (S 0).lieG id x
  intro he
  have h := DFunLike.congr_fun he (-1)
  rw [input, lieG, ContinuousLinearMap.comp_apply] at h
  have he' : (S 0).g x (-1) = 1 := by simp [S]
  rw [he', neg_neg] at h
  by_cases hd : DifferentiableAt ℝ B x
  · change deriv B x = 1 at h
    rcases le_total x 1 with hx | hx
    · have hl := (uniqueDiffOn_Iic _ _ self_mem_Iic).eq_deriv _
        hd.hasDerivAt.hasDerivWithinAt (left hx)
      linarith
    · have hr := (uniqueDiffOn_Ici _ _ self_mem_Ici).eq_deriv _
        hd.hasDerivAt.hasDerivWithinAt (right hx)
      linarith
  · rw [fderiv_zero_of_not_differentiableAt hd] at h
    exact zero_ne_one h

theorem algebraic : (S 0).IsCandidateOn id α (-1) αf univ φ :=
  ⟨fun _ _ _ ↦ rfl, Or.inl fun x _ ↦ direct x⟩

theorem not_classical : ¬ (S 0).IsClassicalCandidateOn id α (-1) αf univ φ :=
  fun h ↦ kink (h.barrier 1 (mem_univ _))

theorem rows :
    (S 0).cbfValue id α 1 1 = 1 ∧ (S 0).cbfValue B αf 1 1 = 3 / 2 ∧ φ 1 1 = 1 / 2 := by
  have hb : (S 0).cbfValue id α 1 1 = 1 := by norm_num [row, α]
  have hf : (S 0).cbfValue B αf 1 1 = 3 / 2 := by
    rw [cbfValue, lieF, lieG, fderiv_zero_of_not_differentiableAt kink]
    norm_num [αf, barrier, α]
  refine ⟨hb, hf, ?_⟩
  change (S 0).cbfValue B αf 1 1 - (S 0).cbfValue id α 1 1 = 1 / 2
  rw [hf, hb]
  norm_num

theorem passes :
    (1 : ℝ) ∈ (S 0).safeInputs id α 1 ∩ ((S 0).residualRow id α (-1) αf 1).inputs := by
  refine ⟨⟨⟨by norm_num, le_rfl⟩, zero_le_one.trans rows.1.ge⟩, mem_residualRow_iff.mpr ?_⟩
  change 0 ≤ φ 1 1
  rw [rows.2.2]
  norm_num

theorem solution : IsSolutionOn ((S 0).closedLoop fun _ ↦ 1) path (Icc 0 1) := by
  intro t _
  have he : (S 0).closedLoop (fun _ ↦ 1) (t, path t) = -1 := by simp [closedLoop, S]
  rw [he]
  exact ((hasDerivAt_id' t).const_sub 1).hasDerivWithinAt

theorem along : HasDerivWithinAt (B ∘ path) (-2) (Icc 0 1) 0 := by
  have h := ((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_sub 3
  rw [mul_one] at h
  refine h.hasDerivWithinAt.congr_of_mem ?_ (left_mem_Icc.mpr zero_le_one)
  intro t ht
  rw [Function.comp_apply, barrier, α, path, max_eq_left (by linarith [ht.1])]
  ring

theorem actual : derivWithin (B ∘ path) (Icc 0 1) 0 + αf (B (path 0)) = -1 / 2 := by
  rw [along.derivWithin (uniqueDiffOn_Icc zero_lt_one _ (left_mem_Icc.mpr zero_le_one))]
  norm_num [αf, barrier, path, α]

/-- The original barrier is certified and the residual depends on the input
everywhere. At the initial state the algebraic tests accept the applied input,
while the auxiliary inequality computed along the solution fails. -/
theorem counterexample69 :
    ClassKOn α (Ici 0) ∧ ClassKOn αf (Ici 0) ∧
    (S 0).IsCBFWith id α ∧ (S 0).HasRelativeDegreeOn id univ 1 ∧
    (S 0).IsFeasibilityCorner id univ (-1) ∧
    (∀ x, ∃ u v, φ x u ≠ φ x v) ∧ (S 0).IsCandidateOn id α (-1) αf univ φ ∧
    (¬ DifferentiableAt ℝ B 1) ∧ (¬ (S 0).IsClassicalCandidateOn id α (-1) αf univ φ) ∧
    (1 : ℝ) ∈ (S 0).safeInputs id α 1 ∩ ((S 0).residualRow id α (-1) αf 1).inputs ∧
    (S 0).cbfValue id α 1 1 = 1 ∧ (S 0).cbfValue B αf 1 1 = 3 / 2 ∧ φ 1 1 = 1 / 2 ∧
    path 0 = 1 ∧ IsSolutionOn ((S 0).closedLoop fun _ ↦ 1) path (Icc 0 1) ∧
    HasDerivWithinAt (B ∘ path) (-2) (Icc 0 1) 0 ∧
    derivWithin (B ∘ path) (Icc 0 1) 0 + αf (B (path 0)) = -1 / 2 :=
  ⟨gain, gain_aux, original, degree _, corner _, direct, algebraic, kink, not_classical,
    passes, rows.1, rows.2.1, rows.2.2, sub_zero _, solution, along, actual⟩

end

end Counterexamples.CandidateKink
