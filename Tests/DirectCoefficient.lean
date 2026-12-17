module

import Examples.IntegralBarrier
import ILeanSafeAutonomyCBF.HOCBF.DirectCoefficient
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! # The constant short-channel gain in (3.16)

For q′ = p + s, p′ = n and s′ = ν, the short-channel gain of q is 1.
The original and augmented direct coefficients agree on the entire box.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem Examples.IntegralBarrier

namespace DirectCoefficientTests

noncomputable section

theorem drift_eq : plant.lieF Prod.fst = Prod.snd := by
  funext x
  rw [lieF, fderiv_fst]
  rfl

theorem short_eq : W.shortGain Prod.fst = fun _ ↦ 1 := by
  funext x
  rw [IntegralExtension.shortGain, lieG, fderiv_fst]
  rfl

theorem drift_diff (x : Plane) : DifferentiableAt ℝ (plant.lieF Prod.fst) x := by
  rw [drift_eq]
  exact differentiableAt_snd

theorem short_diff (x : Plane) : DifferentiableAt ℝ (W.shortGain Prod.fst) x := by
  rw [short_eq]
  exact differentiableAt_const _

theorem mixed_zero (x : Plane) (n : ℝ) : W.mixedDirect Prod.fst x n = 0 := by
  rw [IntegralExtension.mixedDirect, short_eq, lieG, fderiv_const_apply]
  rfl

theorem original_eq (x : Plane) (n : ℝ) : W.originalDirect Prod.fst x n = n := by
  rw [IntegralExtension.originalDirect, drift_eq, lieG, fderiv_snd]
  rfl

theorem agreement_on_box (x : Plane) (n : ℝ) :
    ∀ s ∈ Icc (0 : ℝ) 1, W.augmentedDirect Prod.fst x s n = W.originalDirect Prod.fst x n :=
  (W.augmentedDirect_eq_original_on_iff differentiable_fst (drift_diff x) (short_diff x)
    (D := Icc 0 1) ⟨1, right_mem_Icc.mpr zero_le_one, one_ne_zero⟩ n).mpr (mixed_zero x n)

example (x : Plane) (s n : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    W.augmentedDirect Prod.fst x s n = n :=
  (agreement_on_box x n s hs).trans (original_eq x n)

/-- At zero auxiliary state, even the mixed derivative need not vanish. -/
example {S : ControlAffineSystem Plane Plane} (A : IntegralExtension S ℝ ℝ ℝ Unit)
    (x : Plane) (n : ℝ) (hf : DifferentiableAt ℝ (S.lieF Prod.fst) x)
    (hs : DifferentiableAt ℝ (A.shortGain Prod.fst) x) :
    A.augmentedDirect Prod.fst x 0 n = A.originalDirect Prod.fst x n :=
  (A.augmentedDirect_eq_original_iff differentiable_fst hf hs 0 n).mpr (Or.inl rfl)

theorem value_agreement (w : Point) (n ν : ℝ) :
    W.system.hocbfValue out gains 2 w (n, ν) = W.originalDirectValue Prod.fst gains w n ν :=
  W.value_eq_of_shortGain_const differentiable_fst (drift_diff w.2.1)
    (chain w.1) le_rfl (k := 1) (fun x ↦ congrFun short_eq x) w.2.2 n ν

theorem same_decisions (w : Point) (n ν : ℝ) :
    (n, ν) ∈ W.inputs Prod.fst gains 2 w ↔
      (n, ν) ∈ W.domain w ∧ 0 ≤ W.originalDirectValue Prod.fst gains w n ν := by
  rw [← value_agreement]
  rfl

theorem independent_remainder (t : ℝ) (x : Plane) (s ν : ℝ) :
    ∃ r : ℝ, ∀ n : ℝ, W.system.hocbfValue out gains 2 (t, x, s) (n, ν) =
      r + W.originalDirect Prod.fst x n := by
  apply (W.exists_directIndependent_iff differentiable_fst (drift_diff x) (short_diff x)
    (chain t) le_rfl s ν).mpr
  intro n
  rw [mixed_zero, mul_zero]

end
end DirectCoefficientTests
