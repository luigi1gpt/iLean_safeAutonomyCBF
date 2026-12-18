module

import ILeanSafeAutonomyCBF.Feasibility.CandidateDomain
import all Tests.Counterexamples.BarrierDegree
import all Tests.Counterexamples.CandidateExtension
import all Tests.Counterexamples.HighOrderPlant
import all Tests.Counterexamples.RestrictedCandidate
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Tactic.NormNum

/-! # Domain-sensitive regression tests for (4.14)–(4.16) -/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open scoped Topology

namespace CandidateDomainTests

noncomputable section

section Scalar

open Counterexamples.BarrierDegree

/-- Even the incorrect expression 0 passes the original algebraic and
classical tests on the empty set. A degree certificate cannot do so. -/
theorem empty :
    (S 0).IsClassicalCandidateOn id id (-1) id ∅ (fun _ _ ↦ 0) ∧
    ¬ (S 0).IsLocalCandidateOn id id (-1) id ∅ (fun _ _ ↦ 0) ∧
    (¬ ∃ ψ, (S 0).IsStateCandidateOn id id (-1) id ∅ (fun _ _ ↦ 0) ψ) ∧
    ¬ (S 0).IsCandidateOn id id (-1) id {0} (fun _ _ ↦ 0) := by
  have h := (S 0).candidate_empty id id (-1) id (fun _ _ ↦ 0)
  refine ⟨⟨h.1, fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim⟩, h.2, ?_, ?_⟩
  · rintro ⟨_, hw⟩
    exact h.2 hw.localCandidate
  · intro hc
    have hr := hc.1 0 rfl 0
    rw [residual_constant] at hr
    exact zero_ne_one hr

/-- The genuine direct residual stays direct even at a single state. -/
theorem direct_only :
    (S 0).IsLocalCandidateOn id doubled (-1) id {0} (fun _ u ↦ 1 - u) ∧
    ¬ ∃ ψ, (S 0).IsStateCandidateOn id doubled (-1) id {0} (fun _ u ↦ 1 - u) ψ := by
  have h : (S 0).IsLocalCandidateOn id doubled (-1) id univ
      ((S 0).feasibilityResidual id doubled (-1) id) :=
    ⟨univ_nonempty, _, direct.1, fun _ _ ↦ rfl⟩
  refine ⟨(h.mono (subset_univ _) (singleton_nonempty 0)).congr
    (fun x _ ↦ funext (residual_two x)), ?_⟩
  rintro ⟨ψ, he⟩
  have ha := (he.residual 0 rfl 0).symm.trans (he.residual 0 rfl 1)
  norm_num [residual_two] at ha

open Counterexamples.CandidateExtension

/-- The same constant data admit both extensions. Keeping the witness
is essential: membership alone cannot specify which row to apply. -/
theorem chosen {k : ℝ} (hk : 0 < k) :
    (S 0).IsStateCandidateOn id id (-1) id {0} (fun _ _ ↦ 1) (ψ k) := by
  apply (conditions hk).stateCandidateOn
  rintro x (rfl : x = 0)
  simp [ψ]

theorem singleton :
    (S 0).IsLocalCandidateOn id id (-1) id {0} (fun _ _ ↦ 1) ∧
    ¬ UniqueDiffWithinAt ℝ ({0} : Set ℝ) 0 ∧
    ¬ (ψ 1 =ᶠ[𝓝 0] ψ 2) ∧
    (S 0).cbfRow (ψ 1) id 0 ≠ (S 0).cbfRow (ψ 2) id 0 := by
  have hn : ¬ (S 0).SameCandidateRowAt (ψ 1) (ψ 2) 0 :=
    fun h ↦ separating.2.2 (h.safeInputs id ▸ separating.2.1)
  exact ⟨(chosen one_pos).localCandidate,
    fun hu ↦ hn ((chosen one_pos).sameRow (chosen zero_lt_two) rfl hu),
    fun he ↦ hn ((S 0).sameCandidateRowAt_of_eventuallyEq he),
    fun he ↦ hn ((sameCandidateRowAt_iff_cbfRow_eq (same (show (0 : ℝ) ∈ {0} from rfl))).mpr he)⟩

end Scalar

section Plane

open HighOrderPlant Counterexamples.RestrictedCandidate

/-- Both domains accept the local representation, with the state function
chosen explicitly. Erasing its off-domain input dependence recovers the old test. -/
theorem repaired65 :
    S.IsStateCandidateOn Prod.snd id (-1) αf D altered φ ∧
    S.IsLocalCandidateOn Prod.snd id (-1) αf D altered ∧
    S.IsLocalCandidateOn Prod.snd id (-1) αf Dpos altered ∧
    ¬ S.IsCandidateOn Prod.snd id (-1) αf Dpos altered ∧
    S.IsCandidateOn Prod.snd id (-1) αf D (fun z _ ↦ φ z) := by
  have h := (conditions_on Subset.rfl nonempty).stateCandidateOn (φ := altered)
    (fun z hz ↦ funext (agree z hz))
  exact ⟨h, h.localCandidate, h.localCandidate.mono pos_subset pos_nonempty,
    rejected pos_subset pos_nonempty, h.candidate⟩

/-- Every fixed-input slice gives the same Lie terms in the interior. -/
theorem interior (u : ℝ) (z : State) (hz : z ∈ Dpos) :
    S.SameCandidateRowAt φ (fun w ↦ altered w u) z := by
  apply S.sameCandidateRowAt_of_isOpen pos_open _ hz
  exact fun w hw ↦ (agree w (pos_subset hw) u).symm

/-- The closed half-space also supports unique differentiation. At the
boundary invoke the differentiability of the jointly C¹ expression. -/
theorem closed_half_space (u : ℝ) (z : State) (hz : z ∈ D) :
    S.SameCandidateRowAt φ (fun w ↦ altered w u) z ∧
    S.safeInputs φ id z = S.safeInputs (fun w ↦ altered w u) id z := by
  have hu : UniqueDiffOn ℝ D := by
    have he : D = (univ : Set ℝ) ×ˢ Ici (0 : ℝ) := by ext w; simp [D]
    rw [he]
    exact uniqueDiffOn_univ.prod (uniqueDiffOn_Ici _)
  have hd : ContDiff ℝ 1 (fun w ↦ altered w u) :=
    regular.comp (contDiff_id.prodMk contDiff_const)
  have h := S.sameCandidateRowAt_of_uniqueDiffWithinAt (ψ := φ) (χ := fun w ↦ altered w u)
    (fun w hw ↦ (agree w hw u).symm) hz (hu z hz)
    (candidate_certificate.smooth.differentiable one_ne_zero z)
    (hd.differentiable one_ne_zero z)
  exact ⟨h, h.safeInputs id⟩

end Plane

end
end CandidateDomainTests
