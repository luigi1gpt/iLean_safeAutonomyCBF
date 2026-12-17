module

import Examples.ShortChannel
import ILeanSafeAutonomyCBF.HOCBF.DirectCoefficient
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 48. A coefficient substitution changes a pointwise decision

The comparison keeps all terms at n = 0. It tests an n-independent
remainder. Both suprema over the original joint domain are still top.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem Examples.ShortChannel

namespace DirectCoefficientCounterexample

noncomputable section

def w : Point := (0, (0, 0), 1 / 2)

theorem drift_diff (x : Plane) : DifferentiableAt ℝ (plant.lieF Prod.fst) x := by
  rw [lieF_q]
  exact differentiableAt_snd

theorem short_diff (x : Plane) : DifferentiableAt ℝ (W.shortGain Prod.fst) x := by
  have he : W.shortGain Prod.fst = fun y ↦ h y.2 := funext short
  rw [he]
  unfold h
  fun_prop

theorem mixed (n : ℝ) : W.mixedDirect Prod.fst (0, 0) n = n := by
  have ha := W.augmentedDirect_eq differentiable_fst (drift_diff (0, 0))
    (short_diff _) 1 n
  rw [← W.recursiveDirect_eq (chain 0) le_rfl, IntegralExtension.originalDirect, printed] at ha
  change W.system.timeLieG (W.system.hocbfPsi out gains 1) (0, (0, 0), 1) (n, 0) =
    n + 1 * W.mixedDirect Prod.fst (0, 0) n at ha
  rw [row1] at ha
  norm_num [h] at ha
  linarith

theorem coefficients :
    W.originalDirect Prod.fst (0, 0) 1 = 1 ∧ W.augmentedDirect Prod.fst (0, 0) (1/2) 1 = 3/2 := by
  refine ⟨printed _ _, ?_⟩
  rw [W.augmentedDirect_eq differentiable_fst (drift_diff _) (short_diff _),
    mixed, IntegralExtension.originalDirect, printed]
  norm_num

theorem valid_state :
    w.2 ∈ W.system.hocbfRegion out gains 2 w.1 ∧ w.2.2 ∈ Icc (0 : ℝ) 1 := by
  refine ⟨mem_hocbfRegion_iff.mpr ?_, by norm_num [w]⟩
  intro i hi
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact le_rfl
  · rw [first]
    norm_num [w, h]

theorem allowed (n : ℝ) : (n, 0) ∈ W.domain w := by
  rw [domain]
  norm_num [w]

theorem actual (n : ℝ) : W.system.hocbfValue out gains 2 w (n, 0) = 1 + 3/2 * n := by
  rw [value]
  norm_num [w, h]
  ring

theorem comparison (n : ℝ) : W.originalDirectValue Prod.fst gains w n 0 = 1 + n := by
  change W.system.hocbfValue out gains 2 w (0, 0) +
    plant.lieG (plant.lieF Prod.fst) w.2.1 (W.R n) = _
  rw [actual, printed, mul_zero, add_zero]

/-- The same admissible decision passes with the original coefficient and
fails with the actual augmented one. -/
theorem reversed :
    ((-3/4, 0) : Plane) ∈ W.domain w ∧
    W.originalDirectValue Prod.fst gains w (-3/4) 0 = 1/4 ∧
    W.system.hocbfValue out gains 2 w (-3/4, 0) = -1/8 ∧
    0 ≤ W.originalDirectValue Prod.fst gains w (-3/4) 0 ∧
    ((-3/4, 0) : Plane) ∉ W.inputs Prod.fst gains 2 w := by
  refine ⟨allowed _, ?_, ?_, ?_, ?_⟩
  · rw [comparison]; norm_num
  · rw [actual]; norm_num
  · rw [comparison]; norm_num
  · intro hu
    have h0 : 0 ≤ W.system.hocbfValue out gains 2 w (-3/4, 0) := hu.2
    rw [actual] at h0
    norm_num at h0

/-- No choice of a constant offset works even on these two commands. -/
theorem no_fixed_remainder :
    ¬ ∃ r : ℝ, ∀ n ∈ ({0, -3/4} : Set ℝ),
      W.system.hocbfValue out gains 2 w (n, 0) = r + W.originalDirect Prod.fst (0, 0) n := by
  intro hr
  have he := (W.exists_directIndependentOn_iff differentiable_fst (drift_diff (0, 0))
    (short_diff _) (chain 0) le_rfl (1/2) 0
    (show (0 : ℝ) ∈ ({0, -3/4} : Set ℝ) by simp)).mp hr (-3/4) (by simp)
  norm_num [mixed] at he

/-- A nonzero correction may be constant on a singleton. -/
example : ∃ r : ℝ, ∀ n ∈ ({1} : Set ℝ),
    W.system.hocbfValue out gains 2 w (n, 0) = r + W.originalDirect Prod.fst (0, 0) n := by
  apply (W.exists_directIndependentOn_iff differentiable_fst (drift_diff (0, 0))
    (short_diff _) (chain 0) le_rfl (1/2) 0 (show (1 : ℝ) ∈ ({1} : Set ℝ) from rfl)).mpr
  rintro n (rfl : n = 1)
  rfl

/-- In (3.19) n is unbounded. Both objectives attain every real target
already at ν = 0, so their extended suprema coincide here. -/
theorem both_suprema :
    (⨆ u : W.domain w, (W.system.hocbfValue out gains 2 w u : EReal)) = ⊤ ∧
    (⨆ u : W.domain w, (W.originalDirectValue Prod.fst gains w u.val.1 u.val.2 : EReal)) = ⊤ := by
  constructor
  · apply iSup_eq_top.mpr
    intro z hz
    obtain ⟨y, hy, _⟩ := EReal.exists_between_coe_real hz
    refine ⟨⟨((y - 1) * (2/3), 0), allowed _⟩, ?_⟩
    change z < (W.system.hocbfValue out gains 2 w ((y - 1) * (2/3), 0) : EReal)
    rwa [actual, show 1 + 3/2 * ((y - 1) * (2/3)) = y by ring]
  · apply iSup_eq_top.mpr
    intro z hz
    obtain ⟨y, hy, _⟩ := EReal.exists_between_coe_real hz
    refine ⟨⟨(y - 1, 0), allowed _⟩, ?_⟩
    change z < (W.originalDirectValue Prod.fst gains w (y - 1) 0 : EReal)
    rwa [comparison, show 1 + (y - 1) = y by ring]

end
end DirectCoefficientCounterexample
