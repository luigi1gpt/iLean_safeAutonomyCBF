module

import all Tests.Counterexamples.PACBFMainInitial
import ILeanSafeAutonomyCBF.Adaptive.Recovery
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Recovery in the linear terminal row of Section 6.2.3

The negative first level of counterexample 121 increases at every finite
time. A smaller positive terminal weight even makes the residual strictly
positive, while the state trajectory and the failure to recover are unchanged.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.PACBF PACBFDouble
open Counterexamples.PACBFMainInitial

namespace PACBFRecovery

noncomputable section

def level (t : ℝ) := psi S A D 1 (path t)

theorem level_eq (t : ℝ) : level t = -Real.exp (-t) := by
  norm_num [level, path, first_level]

theorem derivative (t : ℝ) : HasDerivAt level (Real.exp (-t)) t := by
  rw [show level = fun u ↦ -Real.exp (-u) from funext level_eq]
  rw [show Real.exp (-t) = -(Real.exp (-t) * -1) by ring]
  exact (hasDerivAt_id' t).neg.exp.neg

/-- In the actual closed loop from counterexample 121, the first level
has positive derivative and never reaches the closed half-line. -/
theorem no_recovery :
    IsSolution ((joint S A).closedLoop k) path ∧ StrictMono level ∧
    (∀ t : ℝ, level t < 0 ∧ 0 < deriv level t ∧
      deriv level t + 1 * level t = 0 ∧ value S A D (path t) 1 (k (t, path t)) = 0) ∧
    ¬∃ t ≥ (0 : ℝ), 0 ≤ level t := by
  refine ⟨solution _, ?_, ?_, ?_⟩
  · intro s t hst
    rw [level_eq, level_eq]
    exact neg_lt_neg (Real.exp_lt_exp.mpr (neg_lt_neg hst))
  · intro t
    rw [level_eq, (derivative t).deriv]
    exact ⟨neg_lt_zero.mpr (Real.exp_pos _), Real.exp_pos _, by ring, (equality _ _).2⟩
  · rintro ⟨t, _, ht⟩
    rw [level_eq] at ht
    exact (neg_lt_zero.mpr (Real.exp_pos _)).not_ge ht

/-- Strict pointwise surplus is weaker than a uniform margin.
The same input and trajectory work at the smaller terminal weight. -/
theorem half_weight (t : ℝ) :
    k (t, path t) ∈ PACBF.inputs S A D (value S A D) t (path t) (1 / 2) ∧
    value S A D (path t) (1 / 2) (k (t, path t)) = Real.exp (-t) / 2 ∧
    0 < deriv level t + 1 / 2 * level t ∧ level t < 0 := by
  have he := (equality (1, -2) t).2
  have hl := level_eq t
  unfold level at hl
  rw [first] at hl
  change value S A D (path t) 1 (k (t, path t)) = 0 at he
  rw [exact_value] at he
  have hw : value S A D (path t) (1 / 2) (k (t, path t)) = Real.exp (-t) / 2 := by
    rw [exact_value]
    dsimp only at hl
    linarith
  refine ⟨⟨admissible _ _, le_trans ?_ hw.ge⟩, hw, ?_, (no_recovery.2.2.1 t).1⟩
  · exact (div_pos (Real.exp_pos _) (by norm_num : (0 : ℝ) < 2)).le
  · rw [level_eq, (derivative t).deriv]
    linarith [Real.exp_pos (-t)]

theorem deficit (d : ℝ) (hd : 0 ≤ d) :
    weightedResidual 0 level (fun u ↦ Real.exp (-u)) (fun _ ↦ 1 / 2) d < -level 0 := by
  have h : RecoveryOn level (fun u ↦ Real.exp (-u)) (fun _ ↦ 1 / 2) 0 d :=
    ⟨fun u _ ↦ (derivative u).hasDerivWithinAt, continuous_id.neg.rexp.continuousOn,
      continuousOn_const⟩
  have hr (u : ℝ) (_ : u ∈ Icc 0 d) : 0 ≤ Real.exp (-u) + 1 / 2 * level u := by
    rw [← (derivative u).deriv]
    exact (half_weight u).2.2.1.le
  apply lt_of_not_ge
  intro hw
  obtain ⟨s, hs, hys⟩ := (h.recovered_iff hr (right_mem_Icc.mpr hd)).mpr hw
  exact no_recovery.2.2.2 ⟨s, hs.1, hys⟩

/-! A nonconstant positive terminal weight and a uniform margin. -/

def rising (t : ℝ) := t - 1

def penalty (t : ℝ) := (1 + t) / 2

theorem regularity : RecoveryOn rising (fun _ ↦ 1) penalty 0 3 := by
  exact ⟨fun u _ ↦ ((hasDerivAt_id' u).sub_const 1).hasDerivWithinAt, continuousOn_const,
    ((continuous_const.add continuous_id).div_const 2).continuousOn⟩

theorem margin (u : ℝ) : 1 / 2 ≤ 1 + penalty u * rising u := by
  unfold penalty rising
  nlinarith [sq_nonneg u]

theorem bound :
    ∃ s ∈ Icc (0 : ℝ) 2, rising s = 0 ∧ (∀ u ∈ Ico 0 s, rising u < 0) ∧
      ∀ u ∈ Ioc s 3, 0 < rising u := by
  have h := regularity.crossing (ε := 1 / 2) (by norm_num) (by norm_num [rising])
    (fun u hu ↦ by unfold penalty; linarith [hu.1]) (fun u _ ↦ margin u) (by norm_num [rising])
  norm_num [rising] at h ⊢
  exact h

theorem equality_only :
    weightedResidual 0 rising (fun _ ↦ 1) penalty 1 = -rising 0 ∧
    (∃ t ∈ Icc (0 : ℝ) 1, 0 ≤ rising t) ∧ ¬∃ t ∈ Icc (0 : ℝ) 1, 0 < rising t := by
  have ht : (1 : ℝ) ∈ Icc 0 3 := by norm_num
  have hr (u : ℝ) (_ : u ∈ Icc 0 3) : 0 ≤ 1 + penalty u * rising u :=
    (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (margin u)
  have he := regularity.balance ht
  rw [show rising 1 = 0 by norm_num [rising], mul_zero] at he
  rw [regularity.recovered_iff hr ht, regularity.positive_iff hr ht]
  exact ⟨by linarith, by linarith, by linarith⟩

end

end PACBFRecovery
