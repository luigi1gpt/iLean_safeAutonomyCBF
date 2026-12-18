module

import ILeanSafeAutonomyCBF.Feasibility.Candidate
import ILeanSafeAutonomyCBF.HOCBF.Book
import ILeanSafeAutonomyCBF.HOCBF.InitialGains
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The order-two plant of counterexample 65

For x' = y − x/6 and y' = −u the gain r/6 makes the first level equal
to y. The original HOCBF is certified on its full intersection for the
actual bounded input set. Both the feasibility and candidate functions
also have independent CBF certificates.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

namespace HighOrderPlant

noncomputable section

abbrev State := ℝ × ℝ

def S : ControlAffineSystem State ℝ where
  f z := (z.2 - (1 / 6) * z.1, 0)
  g _ := -ContinuousLinearMap.inr ℝ ℝ ℝ
  inputs := Icc (-1) 1
  closed_inputs := isClosed_Icc
  drift_lip := by
    have h : ContDiff ℝ 1 (fun z : State ↦ ((z.2 - (1 / 6) * z.1, 0) : State)) :=
      (contDiff_snd.sub (contDiff_const.mul contDiff_fst)).prodMk contDiff_const
    exact h.locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def X : Set State := univ

def b : State → ℝ := Prod.fst

def α : ℕ → ℝ → ℝ
  | 0 => fun r ↦ (1 / 6) * r
  | _ + 1 => id

def αf (r : ℝ) := 2 * r

def B : State → ℝ := fun z ↦ z.2 + 1

def φ : State → ℝ := fun z ↦ z.2 + 2

theorem dynamics (p : ℝ × State) (k : ℝ × State → ℝ) :
    S.closedLoop k p = (p.2.2 - p.2.1 / 6, -k p) := by
  simp [closedLoop, S]
  ring

theorem drift : S.lieF b = fun z ↦ z.2 - (1 / 6) * z.1 := by
  funext z
  simp [b, lieF, fderiv_fst, S]

theorem leading (z : State) : S.lieG (S.lieF b) z = -ContinuousLinearMap.id ℝ ℝ := by
  have hd := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).sub
    (hasFDerivAt_fst.const_mul (1 / 6 : ℝ))
  rw [drift, lieG]
  erw [hd.fderiv]
  ext
  simp [S]

theorem degree : S.HasRelativeDegreeOn b X 2 := by
  refine ⟨univ_nonempty, by decide, ?_, ?_, ?_⟩
  · intro i hi z _
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact differentiableAt_fst
    · change DifferentiableAt ℝ (S.lieF b) z
      rw [drift]
      exact differentiableAt_snd.sub (differentiableAt_fst.const_mul _)
  · intro i hi z _
    obtain rfl : i = 0 := by omega
    ext
    simp [lieG, b, fderiv_fst, S]
  · intro z _ h
    have h₁ : S.lieG (S.lieF b) z 1 = 0 := DFunLike.congr_fun h 1
    simp [leading] at h₁

theorem first : S.autonomousPsi b α 1 = Prod.snd := by
  funext z
  change S.lieF b z + α 0 (b z) = z.2
  rw [drift]
  exact sub_add_cancel _ _

theorem first_time : S.hocbfPsi (b ∘ Prod.snd) α 1 = fun p ↦ p.2.2 := by
  rw [hocbfPsi_autonomous, first]
  rfl

theorem region {z : State} {t : ℝ} :
    z ∈ S.hocbfRegion (b ∘ Prod.snd) α 2 t ↔ 0 ≤ z.1 ∧ 0 ≤ z.2 := by
  rw [mem_hocbfRegion_iff]
  constructor
  · intro h
    have h₁ := h 1 (by decide)
    rw [first_time] at h₁
    exact ⟨h 0 (by decide), h₁⟩
  · intro h i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact h.1
    · rw [first_time]
      exact h.2

theorem input (z : State) : S.lieG Prod.snd z = -ContinuousLinearMap.id ℝ ℝ := by
  ext
  simp [lieG, fderiv_snd, S]

theorem last (p : ℝ × State) :
    S.timeLieG (S.hocbfPsi (b ∘ Prod.snd) α 1) p = S.lieG (S.lieF b) p.2 := by
  rw [first_time, leading]
  exact input p.2

theorem value (p : ℝ × State) (u : ℝ) :
    S.hocbfValue (b ∘ Prod.snd) α 2 p u = p.2.2 - u := by
  rw [hocbfValue, show 2 - 1 = (1 : ℕ) by decide, last, leading, hocbfPsi_autonomous]
  change S.lieF (S.autonomousPsi b α 1) p.2 + α 1 (S.autonomousPsi b α 1 p.2) + -u = _
  rw [first]
  simp [lieF, fderiv_snd, S, α, sub_eq_add_neg]

theorem book_value (p : ℝ × State) (u : ℝ) :
    S.bookValue (b ∘ Prod.snd) α 2 p u = p.2.2 - u := by
  rw [← value]
  symm
  refine hocbfValue_autonomous_eq_bookValue ?_ ?_ (last p) (by decide) u
  · exact fun j hj z ↦ degree.smooth j hj z (mem_univ _)
  · intro i j hij
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    exact differentiable_fst.const_mul (1 / 6 : ℝ)

theorem gain : ClassKOn id (Ici (0 : ℝ)) :=
  ⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩, strictMono_id.strictMonoOn _, rfl⟩

theorem chain (a : ℝ) : S.HasHOCBFChain (b ∘ Prod.snd) α 2 a := by
  refine ⟨?_, fun _ _ _ ↦ contDiff_snd.fst.contDiffAt, ?_, ?_, ?_, ?_⟩
  · exact hasTimeRelativeDegreeOn_autonomous_iff.mpr (degree.mono (subset_univ _)
      ((nonempty_Ici.prod univ_nonempty).image _))
  · intro i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact Or.inr ⟨classKOn_linearGain (by norm_num : (0 : ℝ) < 1 / 6) _,
        (differentiable_id.const_mul (1 / 6 : ℝ)).differentiableOn⟩
    · exact Or.inr ⟨gain, differentiable_id.differentiableOn⟩
  · intro i hi t _ z
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact differentiableAt_snd.fst
    · rw [first_time]
      exact differentiableAt_snd.snd
  · intro i hi t _ z
    obtain rfl : i = 0 := by omega
    exact degree.lower 0 (by decide) z (mem_univ _)
  · intro t _ z
    rw [show 2 - 1 = (1 : ℕ) by decide, last, iteratedTotalF_autonomous]
    rfl

theorem zero : (0 : ℝ) ∈ S.inputs := ⟨neg_one_lt_zero.le, zero_le_one⟩

theorem certificate (a : ℝ) : S.IsHOCBFWith (b ∘ Prod.snd) α 2 a := by
  apply isHOCBFWith_of_inputs (chain a)
  intro t _ z hz
  refine ⟨0, zero, ?_⟩
  rw [value, sub_zero]
  exact (region.mp hz).2

theorem book_derivatives (a : ℝ) : S.HasBookDerivatives (b ∘ Prod.snd) α 2 a := by
  constructor
  · intro j hj t _ z
    refine ⟨degree.smooth j hj z (mem_univ _), ?_⟩
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact differentiableAt_const z.1
    · have ht : timePartial (b ∘ Prod.snd) = 0 := by
        funext p
        simp [timePartial, b]
      change DifferentiableAt ℝ (fun s ↦ timePartial (b ∘ Prod.snd) (s, z)) t
      rw [ht]
      exact differentiableAt_const _
  · intro i hi j hj t _ z
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    exact ⟨differentiableAt_fst.const_mul (1 / 6 : ℝ), differentiableAt_const ((1 / 6) * z.1)⟩

theorem book_certificate (a : ℝ) : S.IsBookHOCBFWith (b ∘ Prod.snd) α 2 a := by
  apply isBookHOCBFWith_of_inputs (chain a) (book_derivatives a)
  · intro t _ z _
    exact degree.leading z (mem_univ _)
  · intro t _ z hz
    refine ⟨0, zero, ?_⟩
    rw [book_value, sub_zero]
    exact (region.mp hz).2

theorem corner : S.IsFeasibilityCorner Prod.snd X (-1) := by
  refine ⟨⟨le_rfl, neg_one_lt_zero.le.trans zero_le_one⟩, fun z _ u hu ↦ ?_⟩
  rw [input]
  exact neg_le_neg hu.1

theorem safety_row (z : State) (u : ℝ) : S.cbfValue Prod.snd id z u = z.2 - u := by
  rw [cbfValue, input]
  simp [lieF, S, fderiv_snd, sub_eq_add_neg, add_comm]

theorem barrier : S.feasibilityBarrier Prod.snd id (-1) = B := by
  funext z
  rw [feasibilityBarrier, safety_row, sub_neg_eq_add]
  rfl

theorem feasibility_row (z : State) (u : ℝ) :
    S.cbfValue B αf z u = 2 * (z.2 + 1) - u := by
  have hd : fderiv ℝ B z = ContinuousLinearMap.snd ℝ ℝ ℝ :=
    (hasFDerivAt_snd.add_const 1).fderiv
  simp [cbfValue, B, αf, lieF, lieG, S, hd, sub_eq_add_neg, add_comm]

theorem deriv_φ (z : State) : fderiv ℝ φ z = ContinuousLinearMap.snd ℝ ℝ ℝ :=
  (hasFDerivAt_snd.add_const 2).fderiv

theorem candidate_row (z : State) (u : ℝ) :
    S.cbfValue φ id z u = z.2 + 2 - u := by
  simp [cbfValue, φ, lieF, lieG, S, deriv_φ, sub_eq_add_neg, add_comm]

theorem residual (z : State) (u : ℝ) :
    φ z = S.feasibilityResidual Prod.snd id (-1) αf z u := by
  rw [feasibilityResidual, barrier, feasibility_row, safety_row, φ]
  ring

theorem degree_shift (r : ℝ) : S.HasRelativeDegreeOn (fun z ↦ z.2 + r) X 1 := by
  refine hasRelativeDegreeOn_one_iff.mpr
    ⟨univ_nonempty, fun _ _ ↦ differentiableAt_snd.add_const r, ?_⟩
  intro z _ h
  have h₁ := DFunLike.congr_fun h 1
  simp [lieG, S, fderiv_snd] at h₁

theorem degree_B : S.HasRelativeDegreeOn B X 1 := degree_shift 1

theorem alignment (z : State) :
    0 ≤ S.lieF φ z ∧ S.lieG φ z = (1 : ℝ) • S.lieG (S.lieF b) z := by
  rw [leading, one_smul]
  constructor
  · simp [lieF, S, deriv_φ]
  · ext
    simp [lieG, S, deriv_φ]

theorem conditions : S.CandidateConditions Prod.snd id (-1) αf X φ 1 := by
  refine ⟨fun z _ ↦ residual z, degree_shift 2, fun z _ ↦ (alignment z).1, one_pos, ?_, zero⟩
  intro z _
  rw [(alignment z).2, leading, input]

theorem barrier_certificate : S.IsCBFWith B αf := by
  refine ⟨contDiff_snd.add contDiff_const, Or.inr (classKOn_linearGain zero_lt_two _),
    fun z hz ↦ ?_, fun z _ ↦ degree_B.leading z (mem_univ _)⟩
  refine le_iSup_of_le (⟨0, zero⟩ : S.inputs) (EReal.coe_nonneg.mpr ?_)
  rw [feasibility_row, sub_zero]
  exact mul_nonneg zero_le_two hz

theorem candidate_certificate : S.IsCBFWith φ id := by
  refine ⟨contDiff_snd.add contDiff_const, Or.inr gain, fun z hz ↦ ?_,
    fun z _ ↦ conditions.degree.leading z (mem_univ _)⟩
  refine le_iSup_of_le (⟨0, zero⟩ : S.inputs) (EReal.coe_nonneg.mpr ?_)
  rw [candidate_row, sub_zero]
  exact hz

end

end HighOrderPlant
