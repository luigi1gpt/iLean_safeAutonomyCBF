module

import ILeanSafeAutonomyCBF.Synthesis.HighOrderFeasibility
import ILeanSafeAutonomyCBF.HOCBF.InitialGains
import ILeanSafeAutonomyCBF.HOCBF.Book
import all Tests.Counterexamples.HighOrderDegree
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A nontrivial direct row for (4.27)

Keep the second-order plant and first gain of counterexample 64. Changing
the final gain from r to 3r leaves the initial intersection unchanged and
makes the feasibility barrier depend on the state.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open Counterexamples.HighOrderDegree (State S b)

namespace DirectPlant

noncomputable section

def α : ℕ → ℝ → ℝ
  | 0 => id
  | _ + 1 => fun r ↦ 3 * r

def W (z : State) : ℝ := z.1 + z.2

theorem first : S.autonomousPsi b α 1 = W := by
  funext z
  change S.lieF b z + z.1 = _
  rw [Counterexamples.HighOrderDegree.drift, W, add_comm]

theorem rate (z : State) (u : ℝ) : S.lieF W z + S.lieG W z u = -W z - u := by
  have hd := ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).add hasFDerivAt_snd).fderiv
  rw [lieF, lieG]
  erw [hd]
  simp [W, S]
  ring

theorem region (t : ℝ) (z : State) :
    z ∈ S.hocbfRegion (b ∘ Prod.snd) α 2 t ↔ 0 ≤ z.1 ∧ 0 ≤ W z := by
  rw [mem_hocbfRegion_iff]
  constructor
  · intro h
    have h₁ := h 1 (by decide)
    rw [hocbfPsi_autonomous, first] at h₁
    exact ⟨h 0 (by decide), h₁⟩
  · intro h i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact h.1
    · rw [hocbfPsi_autonomous, first]
      exact h.2

theorem sign : ∀ i < 2, ∀ r < (0 : ℝ), α i r ≤ 0 := by
  intro i _ r hr
  cases i with
  | zero => exact hr.le
  | succ => exact mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℝ) ≤ 3) hr.le

theorem chain (a : ℝ) : S.HasHOCBFChain (b ∘ Prod.snd) α 2 a := by
  have old := Counterexamples.HighOrderDegree.chain a
  refine ⟨old.degree, old.smooth, ?_, ?_, ?_, old.last⟩
  · intro i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact old.gain 0 hi
    · exact Or.inr ⟨classKOn_linearGain (by norm_num : (0 : ℝ) < 3) _,
        (differentiable_id.const_mul (3 : ℝ)).differentiableOn⟩
  · intro i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact old.regular 0 hi
    · exact old.regular 1 hi
  · intro i hi
    obtain rfl : i = 0 := by omega
    exact old.lower 0 hi

theorem corner : S.IsFeasibilityCorner (S.autonomousPsi b α 1) univ (-1) :=
  Counterexamples.HighOrderDegree.corner

theorem value (t : ℝ) (z : State) (u : ℝ) :
    S.hocbfValue (b ∘ Prod.snd) α 2 (t, z) u = 2 * W z - u := by
  rw [hocbfValue_eq_cbfValue_last, first, cbfValue, rate]
  change -W z - u + 3 * W z = _
  ring

theorem printed (t : ℝ) (z : State) (u : ℝ) :
    S.bookValue (b ∘ Prod.snd) α 2 (t, z) u = 2 * W z - u := by
  rw [← value t z u]
  symm
  have last := (chain t).last t le_rfl z
  rw [iteratedTotalF_autonomous] at last
  refine hocbfValue_autonomous_eq_bookValue ?_ ?_ last (by decide) u
  · exact fun j hj x ↦ Counterexamples.HighOrderDegree.degree.smooth j hj x (mem_univ _)
  · intro i j hij
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    exact differentiable_fst

theorem book_certificate (a : ℝ) : S.IsBookHOCBFWith (b ∘ Prod.snd) α 2 a := by
  have old := Counterexamples.HighOrderDegree.book_certificate a
  refine isBookHOCBFWith_of_inputs (chain a) ⟨old.regular.output, ?_⟩ old.boundary ?_
  · intro i hi
    obtain rfl : i = 0 := by omega
    exact old.regular.gains 0 hi
  · intro t _ z hz
    refine ⟨-1, corner.1, ?_⟩
    rw [printed]
    exact sub_nonneg.mpr (neg_one_lt_zero.le.trans
      (mul_nonneg zero_le_two ((region t z).mp hz).2))

theorem certificate (a : ℝ) : S.IsHOCBFWith (b ∘ Prod.snd) α 2 a := by
  apply (book_certificate a).toHOCBFWith_of_le
  intro t _ z _ u _
  rw [printed, value]

theorem level : S.highFeasibilityBarrier b α 1 (-1) = fun z ↦ 2 * W z + 1 := by
  funext z
  rw [highFeasibilityBarrier, feasibilityBarrier, ← hocbfValue_eq_cbfValue_last (t := 0),
    value, sub_neg_eq_add]

theorem smooth : ContDiff ℝ 1 (S.highFeasibilityBarrier b α 1 (-1)) := by
  rw [level]
  exact (contDiff_const.mul (contDiff_fst.add contDiff_snd)).add contDiff_const

theorem auxiliary (z : State) (u : ℝ) :
    S.cbfValue (S.highFeasibilityBarrier b α 1 (-1)) id z u = 1 - 2 * u := by
  have hd := ((((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).add hasFDerivAt_snd).const_mul
    (2 : ℝ)).add_const 1).fderiv
  rw [level, cbfValue, lieF, lieG]
  erw [hd]
  simp [W, S]
  ring

theorem residual (z : State) (u : ℝ) :
    S.highFeasibilityResidual b α 1 (-1) id z u = 1 - 2 * W z - u := by
  rw [eq_sub_of_add_eq' (hocbfValue_add_highResidual (t := 0)), value, auxiliary]
  ring

theorem candidate :
    S.IsCandidateOn (S.autonomousPsi b α 1) (α 1) (-1) id univ
      (fun z u ↦ 1 - 2 * W z - u) := by
  refine ⟨fun z _ u ↦ (residual z u).symm, Or.inl fun z _ ↦ ⟨0, 1, ?_⟩⟩
  linarith

theorem classicalCandidate :
    S.IsClassicalCandidateOn (S.autonomousPsi b α 1) (α 1) (-1) id univ
      (fun z u ↦ 1 - 2 * W z - u) := by
  refine ⟨candidate, ?_, fun z _ ↦ smooth.differentiable one_ne_zero z⟩
  rw [first]
  exact fun _ _ ↦ differentiableAt_fst.add differentiableAt_snd

theorem degree_B : S.HasRelativeDegreeOn (S.highFeasibilityBarrier b α 1 (-1)) univ 1 := by
  refine hasRelativeDegreeOn_one_iff.mpr
    ⟨univ_nonempty, fun z _ ↦ smooth.differentiable one_ne_zero z, ?_⟩
  intro z _ h
  have h₁ := auxiliary z 1
  have h₀ := auxiliary z 0
  rw [cbfValue, h] at h₁ h₀
  simp only [zero_apply] at h₁ h₀
  linarith

theorem barrier_certificate : S.IsCBFWith (S.highFeasibilityBarrier b α 1 (-1)) id := by
  refine ⟨smooth, Or.inr ⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩, strictMono_id.strictMonoOn _, rfl⟩,
    fun z _ ↦ ?_, fun z _ ↦ degree_B.leading z (mem_univ _)⟩
  refine le_iSup_of_le (⟨-1, corner.1⟩ : S.inputs) (EReal.coe_nonneg.mpr ?_)
  rw [auxiliary]
  norm_num

end

end DirectPlant
