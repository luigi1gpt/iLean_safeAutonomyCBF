module

import ILeanSafeAutonomyCBF.Feasibility.Candidate
import ILeanSafeAutonomyCBF.HOCBF.InitialGains
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 70: a regular output with an internal escape mode

Only the internal dynamics depend on the positive part of x − 1/4.
The original, auxiliary and candidate outputs are affine, and all three
input coefficients equal −1 throughout the state space.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

namespace Counterexamples.CandidateEscape

noncomputable section

abbrev State := ℝ × ℝ

def rate (z : State) : ℝ := 64 * max (z.1 - 1 / 4) 0 * z.2 ^ 2

theorem rate_lip : LocallyLipschitz rate := by
  have hp : LocallyLipschitz (fun z : State ↦ (max (z.1 - 1 / 4) 0, z.2)) :=
    (((LipschitzWith.prod_fst.sub (LipschitzWith.const (1 / 4 : ℝ))).max_const 0).prodMk
      LipschitzWith.prod_snd).locallyLipschitz
  have hm : ContDiff ℝ 1 (fun z : State ↦ 64 * z.1 * z.2 ^ 2) :=
    (contDiff_const.mul contDiff_fst).mul (contDiff_snd.pow 2)
  exact hm.locallyLipschitz.comp hp

def S : ControlAffineSystem State ℝ where
  f z := (0, rate z)
  g z := (ContinuousLinearMap.id ℝ ℝ).smulRight ((-1, -rate z) : State)
  inputs := Icc (-1) 1
  closed_inputs := isClosed_Icc
  drift_lip := (LipschitzWith.const _).locallyLipschitz.prodMk rate_lip
  gain_lip := by
    let L := ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ State (ContinuousLinearMap.id ℝ ℝ)
    exact L.lipschitzWith.locallyLipschitz.comp
      ((LipschitzWith.const _).locallyLipschitz.prodMk rate_lip.neg)

def b : State → ℝ := Prod.fst

def αf (r : ℝ) := 2 * r

def ψ (z : State) := z.1 + 2

def X : Set State := {z | 0 ≤ z.1}

theorem field_eq (z : State) (u : ℝ) :
    S.f z + S.g z u = (-u, 64 * max (z.1 - 1 / 4) 0 * (1 - u) * z.2 ^ 2) := by
  ext <;> simp [S, rate]
  ring

theorem input_b (z : State) : S.lieG b z = -ContinuousLinearMap.id ℝ ℝ := by
  ext
  simp [lieG, b, S, fderiv_fst]

theorem row (z : State) (u : ℝ) : S.cbfValue b id z u = z.1 - u := by
  rw [cbfValue, input_b]
  simp [b, lieF, fderiv_fst, S, sub_eq_add_neg, add_comm]

theorem corner : S.IsFeasibilityCorner b X (-1) := by
  refine ⟨⟨le_rfl, neg_one_lt_zero.le.trans zero_le_one⟩, fun z _ u hu ↦ ?_⟩
  rw [input_b]
  exact neg_le_neg hu.1

theorem barrier : S.feasibilityBarrier b id (-1) = fun z ↦ z.1 + 1 := by
  funext z
  rw [feasibilityBarrier, row, sub_neg_eq_add]

private theorem drift (c : ℝ) (z : State) : S.lieF (fun x ↦ x.1 + c) z = 0 := by
  rw [lieF, ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).add_const c).fderiv]
  rfl

private theorem input (c : ℝ) (z : State) :
    S.lieG (fun x ↦ x.1 + c) z = -ContinuousLinearMap.id ℝ ℝ := by
  rw [lieG, ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).add_const c).fderiv]
  ext
  simp [S]

theorem auxRow (z : State) (u : ℝ) :
    S.cbfValue (S.feasibilityBarrier b id (-1)) αf z u = 2 * z.1 + 2 - u := by
  rw [barrier, cbfValue, drift, input, αf]
  simp only [neg_apply, ContinuousLinearMap.id_apply]
  ring

theorem candidateRow (z : State) (u : ℝ) :
    S.cbfValue ψ id z u = z.1 + 2 - u := by
  unfold ψ
  rw [cbfValue, drift, input]
  simp only [id_eq, neg_apply, ContinuousLinearMap.id_apply]
  ring

theorem gain : ClassKOn id (Ici 0) :=
  ⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩, fun _ _ _ _ h ↦ h, rfl⟩

theorem gainF : ClassKOn αf (Ici 0) := classKOn_linearGain zero_lt_two _

private theorem nonzero : -ContinuousLinearMap.id ℝ ℝ ≠ 0 := by
  intro h
  have h' := DFunLike.congr_fun h 1
  simp at h'

private theorem legal : (0 : ℝ) ∈ S.inputs := ⟨neg_one_lt_zero.le, zero_le_one⟩

theorem certificate : S.IsCBFWith b id := by
  refine ⟨contDiff_fst, Or.inr gain, ?_, fun z _ ↦ by rw [input_b]; exact nonzero⟩
  intro z hz
  refine le_iSup_of_le (⟨0, legal⟩ : S.inputs) (EReal.coe_nonneg.mpr ?_)
  change 0 ≤ S.cbfValue b id z 0
  rw [row, sub_zero]
  exact hz

theorem auxCertificate : S.IsCBFWith (S.feasibilityBarrier b id (-1)) αf := by
  refine ⟨by rw [barrier]; exact contDiff_fst.add contDiff_const, Or.inr gainF, ?_, ?_⟩
  · intro z hz
    refine le_iSup_of_le (⟨0, legal⟩ : S.inputs) (EReal.coe_nonneg.mpr ?_)
    change 0 ≤ S.cbfValue (S.feasibilityBarrier b id (-1)) αf z 0
    rw [auxRow]
    rw [barrier] at hz
    change 0 ≤ z.1 + 1 at hz
    linarith
  · intro z _
    rw [barrier, input]
    exact nonzero

theorem conditions : S.CandidateConditions b id (-1) αf X ψ 1 where
  residual z _ u := by rw [feasibilityResidual, auxRow, row, ψ]; ring
  degree := by
    refine hasRelativeDegreeOn_one_iff.mpr
      ⟨⟨(0, 0), show (0 : ℝ) ≤ 0 from le_rfl⟩, ?_, ?_⟩
    · exact fun _ _ ↦ (hasFDerivAt_fst.add_const 2).differentiableAt
    · intro z _
      unfold ψ
      rw [input]
      exact nonzero
  drift z _ := (drift 2 z).ge
  pos := one_pos
  parallel z _ := by unfold ψ; rw [input, input_b, one_smul]
  zero := legal

theorem classicalCandidate :
    S.IsClassicalCandidateOn b id (-1) αf X (fun z _ ↦ ψ z) :=
  ⟨conditions.candidate, fun _ _ ↦ differentiableAt_fst,
    fun z _ ↦ (auxCertificate.smooth.differentiable one_ne_zero) z⟩

end

end Counterexamples.CandidateEscape
