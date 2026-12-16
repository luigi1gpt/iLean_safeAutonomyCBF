module

import Examples.DoubleIntegrator
import ILeanSafeAutonomyCBF.HOCBF.Expansion
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.NormNum

/-! # The order-two discrepancy and the autonomous reduction on the double integrator -/

open SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem Examples.DoubleIntegrator

namespace HOCBFExpansionTests

noncomputable section

abbrev Point := ℝ × ℝ × ℝ

def b (p : Point) : ℝ := (1 + p.1) * p.2.1
def spatial (p : Point) : ℝ := (1 + p.1) * p.2.2
def gains (_ : ℕ) : ℝ → ℝ := id

theorem diff_b : Differentiable ℝ b :=
  ((differentiable_const _).add differentiable_fst).mul differentiable_snd.fst

theorem diff_spatial : Differentiable ℝ spatial :=
  ((differentiable_const _).add differentiable_fst).mul differentiable_snd.snd

theorem at_order_one (p : Point) (u : ℝ) :
    integrator.hocbfValue b gains 1 p u = integrator.bookValue b gains 1 p u :=
  hocbfValue_one_eq_bookValue _ _ (diff_b p) u

theorem time_b : timePartial b = Prod.fst ∘ Prod.snd := by
  funext p
  unfold timePartial b
  erw [(((hasFDerivAt_id (𝕜 := ℝ) p.1).const_add 1).mul_const p.2.1).fderiv]
  simp

theorem time_spatial : timePartial spatial = Prod.snd ∘ Prod.snd := by
  funext p
  unfold timePartial spatial
  erw [(((hasFDerivAt_id (𝕜 := ℝ) p.1).const_add 1).mul_const p.2.2).fderiv]
  simp

theorem drift_b : integrator.timeLieF b = spatial := by
  funext p
  change fderiv ℝ (fun z : ℝ × ℝ ↦ (1 + p.1) * z.1) p.2 (p.2.2, 0) = _
  rw [(hasFDerivAt_fst.const_mul (1 + p.1)).fderiv]
  simp [spatial]

theorem drift_spatial : integrator.timeLieF spatial = 0 := by
  funext p
  change fderiv ℝ (fun z : ℝ × ℝ ↦ (1 + p.1) * z.2) p.2 (p.2.2, 0) = _
  rw [(hasFDerivAt_snd.const_mul (1 + p.1)).fderiv]
  simp

theorem row_spatial (p : Point) (u : ℝ) :
    integrator.timeLieG spatial p u = (1 + p.1) * u := by
  change fderiv ℝ (fun z : ℝ × ℝ ↦ (1 + p.1) * z.2) p.2 (0, u) = _
  rw [(hasFDerivAt_snd.const_mul (1 + p.1)).fderiv]
  simp

theorem first :
    integrator.hocbfPsi b gains 1 = fun p ↦ p.2.1 + spatial p + b p := by
  funext p
  change totalDerivative integrator.timeDrift b p + b p = _
  have h : totalDerivative integrator.timeDrift b p = timePartial b p +
      integrator.timeLieF b p := totalDerivative_eq _ (diff_b p)
  rw [h, drift_b, time_b]
  rfl

theorem row_agrees (p : Point) :
    integrator.timeLieG (integrator.hocbfPsi b gains 1) p =
      integrator.timeLieG (integrator.timeLieF b) p := by
  rw [first, drift_b]
  refine ContinuousLinearMap.ext fun u ↦ ?_
  rw [row_spatial]
  change fderiv ℝ (fun z : ℝ × ℝ ↦ z.1 + (1 + p.1) * z.2 + (1 + p.1) * z.1) p.2 (0, u) = _
  have hq := hasFDerivAt_fst (𝕜 := ℝ) (p := p.2)
  have hv := hasFDerivAt_snd (𝕜 := ℝ) (p := p.2)
  erw [((hq.add (hv.const_mul (1 + p.1))).add (hq.const_mul (1 + p.1))).fderiv]
  simp

/-- Each of the two missing mixed terms equals v. -/
theorem mixed_terms (p : Point) (u : ℝ) :
    integrator.hocbfValue b gains 2 p u = integrator.bookValue b gains 2 p u + p.2.2 + p.2.2 := by
  have ht : DifferentiableAt ℝ (timePartial b) p := by
    rw [time_b]
    exact differentiableAt_fst.comp p differentiableAt_snd
  have hf : DifferentiableAt ℝ (integrator.timeLieF b) p := by
    rw [drift_b]
    exact diff_spatial p
  rw [hocbfValue_two_eq_bookValue_add_mixed (α := gains) diff_b ht hf (diff_b p)
      (row_agrees p),
    drift_b, time_spatial, time_b]
  change _ + _ + integrator.lieF Prod.fst p.2 = _
  rw [lieF_position]
  rfl

/-- The point from Architecture.md distinguishes the two expressions on the
boundary of the second set. It makes no assertion about an entire trajectory. -/
theorem mixed_point :
    b (0, 1, -2) = 1 ∧ integrator.hocbfPsi b gains 1 (0, 1, -2) = 0 ∧
    integrator.bookValue b gains 2 (0, 1, -2) 1 = 0 ∧
    integrator.hocbfValue b gains 2 (0, 1, -2) 1 = -4 := by
  have zero : timePartial (Prod.fst ∘ Prod.snd : Point → ℝ) = 0 := by
    funext p
    simp [timePartial]
  rw [mixed_terms, bookValue_two, show gains 0 ∘ b = b from rfl, drift_b,
    drift_spatial, row_spatial, time_b, zero, first]
  norm_num [gains, b, spatial]

/-- The autonomous position output has exactly the expected linear-gain test
u + 2 v + q, with no time derivative terms at any time. -/
theorem autonomous_test (p : Point) (u : ℝ) :
    integrator.hocbfValue (Prod.fst ∘ Prod.snd) gains 2 p u = u + p.2.2 + (p.2.2 + p.2.1) := by
  have hc : ∀ j < 2, Differentiable ℝ (integrator.iteratedLieF Prod.fst j) :=
    fun j hj z ↦ position_degree.smooth j hj z (Set.mem_univ z)
  have ha : ∀ i j, i + j + 1 < 2 → Differentiable ℝ
      (integrator.iteratedLieF (gains i ∘ integrator.autonomousPsi Prod.fst gains i) j) := by
    intro i j hij
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    exact differentiable_fst
  have h₁ : integrator.autonomousPsi Prod.fst gains 1 = Prod.snd + Prod.fst := by
    change integrator.lieF Prod.fst + Prod.fst = _
    rw [lieF_position]
  have hg : integrator.timeLieG
      (integrator.hocbfPsi (Prod.fst ∘ Prod.snd) gains (2 - 1)) p =
      integrator.lieG (integrator.iteratedLieF Prod.fst (2 - 1)) p.2 := by
    rw [hocbfPsi_autonomous, show (2 : ℕ) - 1 = 1 by rfl, h₁]
    change integrator.lieG (Prod.snd + Prod.fst) p.2 =
      integrator.lieG (integrator.lieF Prod.fst) p.2
    rw [lieF_position, lieG, fderiv_add differentiableAt_snd differentiableAt_fst,
      fderiv_snd, fderiv_fst, lieG_velocity]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    exact add_zero _
  rw [hocbfValue_autonomous_eq_bookValue hc ha hg (by decide), bookValue_autonomous _ _ _
    (by decide), autonomousValue, show (2 : ℕ) - 1 = 1 by rfl, Finset.sum_range_one, h₁]
  change integrator.lieF (integrator.lieF Prod.fst) p.2 +
    integrator.lieG (integrator.lieF Prod.fst) p.2 u + integrator.lieF Prod.fst p.2 + _ = _
  rw [lieF_position, lieF_velocity, lieG_velocity, Pi.zero_apply, zero_add]
  rfl

end

end HOCBFExpansionTests
