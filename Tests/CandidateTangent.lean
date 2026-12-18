module

import ILeanSafeAutonomyCBF.Feasibility.CandidateDomain
import all Tests.Counterexamples.HighOrderPlant
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Basic

/-! # Tangency determines the candidate row at one point on a thin domain

At the origin of the vertical axis, the drift vanishes and every input
direction is vertical. The two extensions have different horizontal
derivatives. The dynamics use only their common vertical derivative.
-/

open Filter Set SafeAutonomyCBF.ControlAffineSystem HighOrderPlant
open scoped Topology

namespace CandidateTangent

noncomputable section

def axis : Set State := {z | z.1 = 0}

def χ (z : State) := z.1 + z.2 + 2

theorem origin : (0 : State) ∈ axis := rfl

theorem agree : EqOn φ χ axis := by
  intro z hz
  simp [φ, χ, show z.1 = 0 from hz]

theorem deriv_χ (z : State) :
    HasFDerivAt χ (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
  (hasFDerivAt_fst.add hasFDerivAt_snd).add_const 2

theorem distinct : fderiv ℝ φ 0 ≠ fderiv ℝ χ 0 := by
  intro he
  rw [deriv_φ, (deriv_χ 0).fderiv] at he
  have h := DFunLike.congr_fun he ((1, 0) : State)
  simp at h

theorem not_unique : ¬ UniqueDiffWithinAt ℝ axis 0 := by
  intro hu
  have hφ : DifferentiableAt ℝ φ 0 := differentiableAt_snd.add_const 2
  have hχ := (deriv_χ 0).differentiableAt
  exact distinct (hu.eq hφ.hasFDerivAt.hasFDerivWithinAt
    (hχ.hasFDerivAt.hasFDerivWithinAt.congr' agree origin))

theorem certificates :
    S.IsStateCandidateOn Prod.snd id (-1) αf axis (fun z _ ↦ φ z) φ ∧
    S.IsStateCandidateOn Prod.snd id (-1) αf axis (fun z _ ↦ φ z) χ := by
  have hd := conditions.degree.mono (subset_univ axis) ⟨0, origin⟩
  refine ⟨⟨fun _ _ ↦ rfl, fun z _ ↦ residual z, hd⟩,
    ⟨fun _ hz ↦ funext fun _ ↦ agree hz, fun z hz u ↦ (agree hz).symm.trans (residual z u),
      hasRelativeDegreeOn_one_iff.mpr ⟨⟨0, origin⟩, fun z _ ↦ (deriv_χ z).differentiableAt, ?_⟩⟩⟩
  intro z _ he
  have h := DFunLike.congr_fun he (1 : ℝ)
  simp [lieG, (deriv_χ z).fderiv, S] at h

theorem tangent (v : State) (h : v.1 = 0) : v ∈ tangentConeAt ℝ axis 0 := by
  refine mem_tangentConeAt_of_add_smul_mem (l := 𝓝[≠] (0 : ℝ)) (c := id) tendsto_id ?_
  exact Eventually.of_forall fun t ↦ by simp [axis, h]

/-- Tangency gives equality for any common gain at the origin. -/
theorem same : S.SameCandidateRowAt φ χ 0 := by
  refine S.sameCandidateRowAt_of_tangent agree origin (differentiableAt_snd.add_const 2)
    (deriv_χ 0).differentiableAt (tangent _ ?_) (fun u ↦ tangent _ ?_)
  · simp [S]
  · simp [S]

theorem axis_example (γ : ℝ → ℝ) :
    EqOn φ χ axis ∧ S.HasRelativeDegreeOn φ axis 1 ∧ S.HasRelativeDegreeOn χ axis 1 ∧
    fderiv ℝ φ 0 ≠ fderiv ℝ χ 0 ∧ ¬ UniqueDiffWithinAt ℝ axis 0 ∧
    S.cbfRow φ γ 0 = S.cbfRow χ γ 0 ∧ S.safeInputs φ γ 0 = S.safeInputs χ γ 0 :=
  ⟨agree, certificates.1.degree, certificates.2.degree, distinct, not_unique,
    (sameCandidateRowAt_iff_cbfRow_eq (agree origin)).mp same, same.safeInputs γ⟩

end

end CandidateTangent
