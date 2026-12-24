module

import all Tests.PACBFDouble
import ILeanSafeAutonomyCBF.Adaptive.Tracking
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.NormNum

/-! # Sign of the auxiliary channel and the role of the tracking target -/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.PACBF PACBFDouble

namespace PACBFTracking

noncomputable section

/-- With g = −1 a lower bound would accept ν = 1 and reject ν = −1.
For g = 0 only the drift matters. -/
example : -(0 : ℝ) / -1 ≤ 1 ∧ ¬ auxBound 0 (-1) 1 ∧
    ¬ (-(0 : ℝ) / -1 ≤ -1) ∧ auxBound 0 (-1) (-1) ∧
    (∀ ν, auxBound 0 0 ν) ∧ ¬ ∃ ν, auxBound (-1) 0 ν := by
  norm_num [auxBound_iff]

/-- In the order-two example z' = ν the hard row is the expected lower bound. -/
example (t : ℝ) (ht : 0 ≤ t) (z : ℝ) :
    (A.hocbfInputs (id ∘ Prod.snd) (fun _ ↦ id) 1 (t, z)).Nonempty ∧
      ∀ ν, ν ∈ A.hocbfInputs (id ∘ Prod.snd) (fun _ ↦ id) 1 (t, z) ↔ -z ≤ ν := by
  refine ⟨auxInputs_nonempty aux_certificate.chain rfl ht z, fun ν ↦ ?_⟩
  rw [mem_auxInputs_iff aux_certificate.chain ht]
  simp [auxBound, A, Examples.SingleIntegrator.integrator, lieG, fderiv_id,
    hocbfPsi_succ, totalDerivative, timeDrift, fderiv_snd]

/-- d = 2 and d = 3 use the position error and then the lower velocity. -/
example :
    trackingTarget (n := 1) (fun _ ↦ id) (fun _ ↦ 3) 1 5 = -12 ∧
    trackingTarget (n := 2) (fun j z ↦ z + j.val) (fun j ↦ j.val + 3) 1 5 = -36 := by
  norm_num [trackingTarget, Fin.sum_univ_two]

/-- At (p,v) = (1,1) with ν = 0 and k₁ = 1, the moving target 1 − p
contributes 2 to the residual. Freezing it would give 1 instead of 3. -/
example :
    let π := fun (j : Fin 2) (z : ℝ × ℝ) ↦ if j.val = 0 then z.1 else z.2
    S.clfValue (trackingCLF (trackingError π (fun _ ↦ 1) 1)) 1 (1, 1) 0 = 3 := by
  intro π
  have he : trackingError π (fun _ ↦ 1) 1 = fun z ↦ z.2 + (z.1 - 1) := by
    funext z
    norm_num [π, trackingError, trackingTarget]
    rw [sub_eq_add_neg z.2, neg_sub]
  have hd := (hasFDerivAt_snd (𝕜 := ℝ) (p := ((1, 1) : ℝ × ℝ))).fun_add
    (hasFDerivAt_fst.sub_const 1)
  rw [he, trackingCLF_value S hd.differentiableAt, lieF, hd.fderiv]
  norm_num [S, Examples.DoubleIntegrator.integrator]

def direct (pStar : ℝ) : ℝ → ℝ :=
  trackingError (n := 0) (fun _ ↦ id) (fun _ ↦ 0) pStar

theorem smooth (pStar z : ℝ) : DifferentiableAt ℝ (direct pStar) z :=
  differentiableAt_trackingError (π := fun _ ↦ id) (fun _ ↦ differentiableAt_id) _ _

theorem row (pStar z ν : ℝ) :
    A.clfValue (trackingCLF (direct pStar)) 1 z ν =
      2 * (z - pStar) * ν + (z - pStar) ^ 2 := by
  have hd : fderiv ℝ (direct pStar) z = ContinuousLinearMap.id ℝ ℝ :=
    ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const pStar).fderiv
  rw [trackingCLF_value A (smooth pStar z)]
  simp only [lieF, lieG, hd, A, Examples.SingleIntegrator.integrator,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, zero_add, one_mul]
  rfl

/-- Even with a nonzero input direction for z, the squared-error coefficient
vanishes at the target. -/
example : A.lieG id 1 ≠ 0 ∧ A.lieG (trackingCLF (direct 1)) 1 = 0 := by
  refine ⟨?_, (trackingCLF_lieG_eq_zero_iff A (smooth 1 1)).mpr (Or.inl ?_)⟩
  · intro h
    have he := DFunLike.congr_fun h 1
    simp [lieG, A, Examples.SingleIntegrator.integrator, fderiv_id] at he
  · exact sub_self _

/-- Along z(t) = t, the derivative at t = 2 is 2, whereas the CLF residual is 3. -/
example : HasDerivWithinAt (trackingCLF (direct 1) ∘ id) 2 (Ici 0) 2 := by
  have hx : IsSolutionOn (A.closedLoop (fun _ ↦ 1)) id (Ici 0) := by
    intro t _
    simpa [closedLoop, A, Examples.SingleIntegrator.integrator] using
      (hasDerivAt_id t).hasDerivWithinAt (s := Ici 0)
  have h := trackingCLF_hasDerivWithinAt A hx (show (2 : ℝ) ∈ Ici 0 by norm_num)
    (smooth 1 2) 1
  rw [row] at h
  norm_num [trackingCLF, direct, trackingError, trackingTarget] at h ⊢
  exact h

/-- At z = 1, ν = 0, reducing p* from 2 to 1 reduces the slack cost.
Reducing it again to 1/2 makes zero slack impossible, but a free slack works. -/
example :
    let r := fun pStar ↦ A.clfValue (trackingCLF (direct pStar)) 1 1 0
    r 2 = 1 ∧ r 1 = 0 ∧ r (1/2) = 1/4 ∧
    (¬ ∃ δ : ℝ, r (1/2) ≤ δ ∧ δ ^ 2 ≤ 0) ∧
    (∃ δ : ℝ, r (1/2) ≤ δ ∧ δ ^ 2 ≤ 1/16) ∧
    (∀ pStar, ∃ δ : ℝ, r pStar ≤ δ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun _ ↦ ⟨_, le_rfl⟩⟩ <;>
    norm_num [row, exists_trackingSlack_iff, max_def]

end

end PACBFTracking
