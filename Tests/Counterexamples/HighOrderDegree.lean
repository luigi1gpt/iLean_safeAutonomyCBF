module

import ILeanSafeAutonomyCBF.Feasibility.Barrier
import ILeanSafeAutonomyCBF.HOCBF.Book
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.Ring

/-! # Counterexample 64: the high-order feasibility barrier can be constant

For x′ = v and v′ = −x − 2v − u with |u| ≤ 1, use b = x and two identity
gains. The row for ψ₁ = v + x reduces to −u, even though b has relative
degree two. Its maximum is the constant 1, so the claim preceding (4.25)
needs a separate check of the input coefficient of the new barrier.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

namespace Counterexamples.HighOrderDegree

noncomputable section

abbrev State := ℝ × ℝ

def S : ControlAffineSystem State ℝ where
  f z := (z.2, -z.1 - 2 * z.2)
  g _ := -ContinuousLinearMap.inr ℝ ℝ ℝ
  inputs := Icc (-1) 1
  closed_inputs := isClosed_Icc
  drift_lip := (LipschitzWith.prod_snd.prodMk (LipschitzWith.prod_fst.neg.sub
    ((lipschitzWith_smul (β := ℝ) (2 : ℝ)).comp LipschitzWith.prod_snd))).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def b : State → ℝ := Prod.fst

def gains (_ : ℕ) : ℝ → ℝ := id

def first := S.autonomousPsi b gains 1

def B := S.feasibilityBarrier first (gains 1) (-1)

theorem drift : S.lieF b = Prod.snd := by
  funext z
  rw [lieF, b, fderiv_fst]
  rfl

theorem lower (z : State) : S.lieG b z = 0 := by
  rw [lieG, b, fderiv_fst]
  ext
  simp [S]

theorem leading (z : State) :
    S.lieG (S.lieF b) z = -ContinuousLinearMap.id ℝ ℝ := by
  rw [drift, lieG, fderiv_snd]
  rfl

theorem degree : S.HasRelativeDegreeOn b univ 2 := by
  refine ⟨univ_nonempty, by decide, ?_, ?_, ?_⟩
  · intro i hi z _
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact differentiableAt_fst
    · change DifferentiableAt ℝ (S.lieF b) z
      rw [drift]
      exact differentiableAt_snd
  · intro i hi z _
    obtain rfl : i = 0 := by omega
    exact lower z
  · intro z _ h
    have he : S.lieG (S.lieF b) z 1 = 0 := DFunLike.congr_fun h 1
    simp [leading] at he

theorem first_eq : first = fun z ↦ z.2 + z.1 := by
  funext z
  change S.lieF b z + z.1 = _
  rw [drift]

theorem row (z : State) : S.lieG first z = S.lieG (S.lieF b) z := by
  rw [first_eq, leading, lieG]
  erw [((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).add hasFDerivAt_fst).fderiv]
  ext
  simp [S]

theorem reduced (z : State) (u : ℝ) : S.cbfValue first (gains 1) z u = -u := by
  rw [cbfValue, row, leading, first_eq, lieF]
  erw [((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).add hasFDerivAt_fst).fderiv]
  simp [S, gains]
  ring

theorem recursive (t : ℝ) (z : State) (u : ℝ) :
    S.hocbfValue (b ∘ Prod.snd) gains 2 (t, z) u = -u := by
  rw [hocbfValue, hocbfPsi_autonomous, hocbfPsi_autonomous]
  change S.lieF first z + gains 1 (first z) + S.lieG first z u = -u
  rw [add_right_comm]
  exact reduced z u

theorem printed (t : ℝ) (z : State) (u : ℝ) :
    S.bookValue (b ∘ Prod.snd) gains 2 (t, z) u = -u := by
  rw [← recursive t z u]
  symm
  refine hocbfValue_autonomous_eq_bookValue (fun j hj x ↦ degree.smooth j hj x (mem_univ _))
    ?_ ?_ (by decide) u
  · intro i j hij
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    exact differentiable_fst
  · rw [hocbfPsi_autonomous]
    exact row z

theorem chain (a : ℝ) : S.HasHOCBFChain (b ∘ Prod.snd) gains 2 a := by
  refine ⟨hasTimeRelativeDegreeOn_autonomous_iff.mpr (degree.mono (subset_univ _)
    ((nonempty_Ici.prod univ_nonempty).image _)), fun _ _ _ ↦ contDiff_snd.fst.contDiffAt,
    fun _ _ ↦ Or.inr ⟨⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩,
      strictMono_id.strictMonoOn _, rfl⟩, differentiable_id.differentiableOn⟩, ?_, ?_, ?_⟩
  · intro i hi t _ z
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact differentiableAt_snd.fst
    · rw [hocbfPsi_autonomous]
      exact (show DifferentiableAt ℝ first z by
        rw [first_eq]; exact differentiableAt_snd.add differentiableAt_fst).comp
          (t, z) differentiableAt_snd
  · intro i hi t _ z
    obtain rfl : i = 0 := by omega
    exact lower z
  · intro t _ z
    rw [hocbfPsi_autonomous, iteratedTotalF_autonomous]
    exact row z

theorem corner : S.IsFeasibilityCorner first univ (-1) := by
  refine ⟨⟨le_rfl, neg_one_lt_zero.le.trans zero_le_one⟩, fun z _ u hu ↦ ?_⟩
  rw [row, leading]
  exact neg_le_neg hu.1

theorem book_certificate (a : ℝ) : S.IsBookHOCBFWith (b ∘ Prod.snd) gains 2 a := by
  apply isBookHOCBFWith_of_inputs (chain a)
  · constructor
    · intro j hj t _ z
      refine ⟨degree.smooth j hj z (mem_univ _), ?_⟩
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · exact differentiableAt_const z.1
      · have he : timePartial (b ∘ Prod.snd) = 0 := by
          funext p
          simp [timePartial]
        change DifferentiableAt ℝ (fun s ↦ timePartial (b ∘ Prod.snd) (s, z)) t
        rw [he]
        exact differentiableAt_const _
    · intro i hi j hj t _ z
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
      exact ⟨differentiableAt_fst, differentiableAt_const z.1⟩
  · intro _ _ z _
    exact degree.leading z (mem_univ _)
  · intro t _ z _
    exact ⟨-1, corner.1, by rw [printed, neg_neg]; exact zero_le_one⟩

theorem certificate (a : ℝ) : S.IsHOCBFWith (b ∘ Prod.snd) gains 2 a := by
  apply (book_certificate a).toHOCBFWith_of_le
  intro t _ z _ u _
  rw [printed, recursive]

theorem constant : B = fun _ ↦ 1 := by
  funext z
  exact (reduced z (-1)).trans (neg_neg _)

/-- Nonzero leading coefficient −1 and a strictly positive margin are
compatible with total cancellation of the derivative of that margin. -/
theorem counterexample64 :
    S.HasRelativeDegreeOn b univ 2 ∧
    S.IsHOCBFWith (b ∘ Prod.snd) gains 2 0 ∧
    S.IsBookHOCBFWith (b ∘ Prod.snd) gains 2 0 ∧
    S.IsFeasibilityCorner first univ (-1) ∧
    B = (fun _ ↦ 1) ∧ ¬ S.HasRelativeDegreeOn B univ 1 := by
  refine ⟨degree, certificate 0, book_certificate 0, corner, constant, ?_⟩
  rw [constant]
  intro h
  have hn : S.lieG (fun _ ↦ 1) 0 ≠ 0 := h.leading 0 (mem_univ _)
  exact hn (by ext; simp [lieG])

end

end Counterexamples.HighOrderDegree
