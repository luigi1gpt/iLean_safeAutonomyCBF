module

public import Examples.IntegralBounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # A mixed-order plant admitting a global iHOCBF certificate

q' = p + z, p' = n. The original controls are n and z with 0 ≤ z ≤ 1.
For b = q their orders are 2 and 1. With z' = ν the applied pair (n,ν)
must satisfy both −z ≤ ν ≤ 1−z and n + ν + 2(p+z) + q ≥ 0.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

namespace Examples.IntegralBarrier

@[expose] public noncomputable section

abbrev Plane := ℝ × ℝ
abbrev State := Plane × ℝ
abbrev Point := ℝ × State

def plant : ControlAffineSystem Plane Plane where
  f x := (x.2, 0)
  g _ := (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  inputs := univ ×ˢ Icc 0 1
  closed_inputs := isClosed_univ.prod isClosed_Icc
  drift_lip := (LipschitzWith.prod_snd.prodMk (LipschitzWith.const _)).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def W : IntegralExtension plant ℝ ℝ ℝ Unit where
  aux := IntegralBounds.integrator
  direct := univ
  closed := isClosed_univ
  R := ContinuousLinearMap.inl ℝ ℝ ℝ
  J := ContinuousLinearMap.inr ℝ ℝ ℝ
  bounds := IntegralBounds.bounds 0 1
  admissible := by
    intro n _ z hz
    rw [IntegralBounds.box] at hz
    simp only [ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, Prod.mk_add_mk,
      add_zero, zero_add]
    exact ⟨mem_univ _, hz⟩

def gains (_ : ℕ) : ℝ → ℝ := id
def out : Point → ℝ := integralOutput Prod.fst

theorem drift :
    W.system.iteratedTotalF out 1 = fun w ↦ w.2.1.2 + w.2.2 := by
  funext w
  have hd := (hasFDerivAt_snd (𝕜 := ℝ) (p := w)).fst.fst
  rw [iteratedTotalF_succ, iteratedTotalF_zero, totalDerivative]
  erw [hd.fderiv]
  rfl

theorem first :
    W.system.hocbfPsi out gains 1 = fun w ↦ w.2.1.2 + w.2.2 + w.2.1.1 := by
  funext w
  change W.system.iteratedTotalF out 1 w + _ = _
  rw [drift]
  rfl

theorem row0 (w : Point) : W.system.timeLieG out w = 0 := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  rw [timeLieG, lieG]
  erw [(hasFDerivAt_fst (𝕜 := ℝ) (p := w.2)).fst.fderiv]
  rfl

theorem drift_row (w : Point) (u : Plane) :
    W.system.timeLieG (W.system.iteratedTotalF out 1) w u = u.1 + u.2 := by
  rw [drift, timeLieG, lieG]
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := w.2)).snd.add hasFDerivAt_snd
  erw [h.fderiv]
  rfl

theorem row1 (w : Point) (u : Plane) :
    W.system.timeLieG (W.system.hocbfPsi out gains 1) w u = u.1 + u.2 := by
  rw [first, timeLieG, lieG]
  have h := hasFDerivAt_fst (𝕜 := ℝ) (p := w.2)
  erw [((h.snd.add hasFDerivAt_snd).add h.fst).fderiv]
  change u.1 + u.2 + 0 = _
  rw [add_zero]

theorem value (w : Point) (u : Plane) :
    W.system.hocbfValue out gains 2 w u =
      u.1 + u.2 + 2 * (w.2.1.2 + w.2.2) + w.2.1.1 := by
  rw [hocbfValue, show 2 - 1 = (1 : ℕ) by decide, row1, hocbfPsi_succ, first]
  have h := hasFDerivAt_snd (𝕜 := ℝ) (p := w)
  dsimp only [totalDerivative]
  erw [((h.fst.snd.add h.snd).add h.fst.fst).fderiv]
  change ((0 + 0) + 0 + (w.2.1.2 + w.2.2)) + (w.2.1.2 + w.2.2 + w.2.1.1) + _ = _
  ring

theorem chain (a : ℝ) : W.system.HasHOCBFChain out gains 2 a := by
  refine ⟨⟨⟨(a, 0), le_rfl, mem_univ _⟩, by decide, ?_, ?_, ?_⟩,
    fun _ _ _ ↦ contDiff_snd.fst.fst.contDiffAt, ?_, ?_, ?_, ?_⟩
  · intro i hi w _
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact differentiableAt_snd.fst.fst
    · rw [drift]
      exact differentiableAt_snd.fst.snd.add differentiableAt_snd.snd
  · intro i hi w _
    obtain rfl : i = 0 := by omega
    exact row0 w
  · intro w _ he
    have hv := drift_row w (1, 0)
    rw [show W.system.timeLieG (W.system.iteratedTotalF out 1) w = 0 from he] at hv
    simp at hv
  · exact fun _ _ ↦ Or.inr
      ⟨SingleIntegrator.id_classKOn _, differentiable_id.differentiableOn⟩
  · intro i hi t _ z
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact differentiableAt_snd.fst.fst
    · rw [first]
      exact (differentiableAt_snd.fst.snd.add differentiableAt_snd.snd).add
        differentiableAt_snd.fst.fst
  · intro i hi t _ z
    obtain rfl : i = 0 := by omega
    exact row0 _
  · intro t _ z
    exact ContinuousLinearMap.ext fun u ↦ (row1 (t,z) u).trans (drift_row (t,z) u).symm

def feedback (w : Point) : Plane := (-2 * w.2.1.2 - w.2.2 - w.2.1.1, -w.2.2)

theorem selection (w : Point) : feedback w ∈ W.inputs Prod.fst gains 2 w := by
  refine ⟨⟨mem_univ _, ?_⟩, ?_⟩
  · change -w.2.2 ∈ (IntegralBounds.bounds 0 1).inputs IntegralBounds.integrator (w.1,w.2.2)
    rw [IntegralBounds.inputs, zero_sub]
    exact ⟨le_rfl, by linarith⟩
  · change 0 ≤ W.system.hocbfValue out gains 2 w (feedback w)
    rw [value, feedback]
    exact le_of_eq (by dsimp; ring)

theorem certificate (a : ℝ) : W.IsIHOCBFWith Prod.fst gains 2 a :=
  IntegralExtension.isIHOCBFWith_of_inputs (chain a) (IntegralBounds.bounds_chain 0 1 a)
    (fun _ ↦ Nat.lt_succ_self 1) (fun _ _ _ _ ↦ ⟨_, selection _⟩)

theorem invariant (a : ℝ) :
    IsTimeVaryingInvariantFrom (W.system.closedLoop feedback) (W.jointRegion Prod.fst gains 2) a :=
  (certificate a).jointInvariant (fun _ _ _ hr ↦ hr.le) (IntegralBounds.bounds_sign 0 1)
    (fun _ _ _ _ _ ↦ selection _)

end
end Examples.IntegralBarrier
