module

import all Tests.Counterexamples.PACBFMainInitial
import ILeanSafeAutonomyCBF.Synthesis.AdaptiveQP
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 133. The missing main initial level on a finite horizon

Reuse the trajectory of counterexample 121. Here the decisions also satisfy the
time-dependent box, the actual tracking CLF with its slack and every hard row of
the order-two design. Both augmented costs and the physical effort are integrable.
-/

open Set MeasureTheory SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.PACBF
open PACBFDouble Counterexamples.PACBFMainInitial

namespace Counterexamples.PACBFProcess

noncomputable section

abbrev V := Fin 1 → ℝ

/-- The scalar integrator of counterexample 121 with the input indexed as in (6.22). -/
def aux : ControlAffineSystem ℝ V where
  f _ := 0
  g _ := ContinuousLinearMap.proj (0 : Fin 1)
  inputs := univ
  closed_inputs := isClosed_univ
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

theorem aux_cert : aux.IsHOCBFWith (id ∘ Prod.snd) (fun _ ↦ id) 1 0 := by
  apply isHOCBFWith_of_inputs
  · refine ⟨?_, fun _ _ _ ↦ contDiff_snd.contDiffAt, ?_, ?_, ?_, fun _ _ _ ↦ rfl⟩
    · apply hasTimeRelativeDegreeOn_autonomous_iff.mpr
      apply hasRelativeDegreeOn_one_iff.mpr
      refine ⟨(nonempty_Ici.prod univ_nonempty).image _, fun _ _ ↦ differentiableAt_id, ?_⟩
      intro z _ h
      have hz := DFunLike.congr_fun h (1 : V)
      simp [lieG, aux, fderiv_id] at hz
    · exact fun _ _ ↦ Or.inr ⟨Examples.SingleIntegrator.id_classKOn _,
        differentiable_id.differentiableOn⟩
    · intro j hj _ _ _
      obtain rfl : j = 0 := by omega
      exact differentiableAt_snd
    · intro j hj
      omega
  · intro t _ z _
    refine ⟨fun _ ↦ -z, ?_⟩
    rw [hocbfInputs_one_autonomous]
    exact ⟨mem_univ _, (Examples.SingleIntegrator.neg_safe_input z).2⟩

/-- The scalar row at the old command and the new one-coordinate row coincide. -/
theorem lift_input (t : ℝ) (y : State) (r : ℝ) (w : ℝ × ℝ)
    (h : w ∈ PACBF.inputs S A D (value S A D) t y r) :
    (w.1, fun _ : Fin 1 ↦ w.2) ∈ PACBF.inputs S aux D (value S aux D) t y r := by
  refine ⟨⟨h.1.1, mem_univ _, ?_⟩, h.2⟩
  intro j hj
  have hh := h.1.2.2 j hj
  change j + 1 < 2 at hj
  obtain rfl : j = 0 := by omega
  change w.2 ∈ A.hocbfInputs (id ∘ Prod.snd) (fun _ ↦ id) 1 (t, y.2) at hh
  change (fun _ : Fin 1 ↦ w.2) ∈ aux.hocbfInputs (id ∘ Prod.snd) (fun _ ↦ id) 1 (t, y.2)
  rw [hocbfInputs_one_autonomous] at hh ⊢
  exact ⟨mem_univ _, hh.2⟩

theorem cert : IsPACBFWith S aux D (value S aux D) 0 := by
  refine ⟨certificate.degree, ?_, certificate.gain, certificate.smooth, ?_⟩
  · intro j hj
    change j + 1 < 2 at hj
    obtain rfl : j = 0 := by omega
    exact aux_cert
  · intro t _ y _ r _
    exact sup_nonneg_of_mem (lift_input t y r (choose y r)
      ⟨(chosen t y r).1, (chosen t y r).2.ge⟩)

theorem reg : Regular S aux D := by
  constructor
  · intro j hj
    change j < 2 at hj
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact regular.diff 0 (by decide)
    · exact regular.diff 1 (by decide)
  · intro j hj y
    change j + 1 < 2 at hj
    obtain rfl : j = 0 := by omega
    apply ContinuousLinearMap.ext
    intro w
    exact DFunLike.congr_fun (regular.lower 0 (by decide) y) (w.1, w.2 0)

def bounds : TimedBox ℝ Unit where
  coord _ := ContinuousLinearMap.id ℝ ℝ
  lower _ _ := -3
  upper t _ := max 1 (3 - max t 0)
  lower_lip _ := ⟨_, LipschitzWith.const _⟩
  upper_lip _ := ⟨_, ((LipschitzWith.const (3 : ℝ)).sub
    (LipschitzWith.id.max_const 0)).const_max 1⟩

def obj : Objective 1 :=
  ⟨fun s ↦ s ^ 2, 1, 1 / 4, fun _ ↦ 1 / 4, fun _ ↦ 1 / 4, 1 / 4, 9, 1, 1, 1⟩

theorem valid : obj.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y _ h
    exact pow_lt_pow_left₀ h hx (by decide : 2 ≠ 0)
  all_goals norm_num [obj, Fin.sum_univ_one]

theorem scale : obj.CorrectScale (Icc (-3 : ℝ) 3) := by
  apply IsGreatest.isLUB
  refine ⟨⟨3, by norm_num, by norm_num [obj]⟩, ?_⟩
  rintro _ ⟨u, ⟨hl, hu⟩, rfl⟩
  simp only [obj, Real.norm_eq_abs, sq_abs]
  nlinarith

def B : Design (ℝ × ℝ) ℝ ℝ Unit D where
  order := by decide
  plant := S
  aux := aux
  bounds := bounds
  error _ p := p - 2
  rate _ := 1
  rate_pos _ := zero_lt_one
  objective := obj

abbrev P := B.horizon ((1, -2), 1) 2 (by norm_num)

def w (t : ℝ) : Choice (ℝ × V) 1 := (((k (t, path t)).1, 0), 1, 1)

theorem force (t : ℝ) : (w t).1.1 = (3 - t) * Real.exp (-t) := by
  simp only [w, k, coordinates]
  ring

theorem box {t : ℝ} (ht : t ∈ Icc 0 2) : (w t).1.1 ∈ (bounds.atTime t).inputs := by
  intro i
  change -3 ≤ (w t).1.1 ∧ (w t).1.1 ≤ max 1 (3 - max t 0)
  rw [force, max_eq_left ht.1]
  have hm : 0 ≤ 3 - t := by linarith [ht.2]
  exact ⟨le_trans (by norm_num : (-3 : ℝ) ≤ 0) (mul_nonneg hm (Real.exp_pos _).le),
    le_max_of_le_right (mul_le_of_le_one_right hm
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1)))⟩

theorem feasible : P.AugmentedFeasible path w := by
  refine ⟨⟨AuxiliaryInitial.initial _, ?_, fun _ ht ↦ ⟨mem_univ _, box ht⟩⟩,
    rfl, ?_, fun _ _ ↦ mem_univ _, fun _ _ ↦ zero_le_one, ?_⟩
  · intro t ht
    exact IsSolutionOn.mono (T := Ici 0) (AuxiliaryInitial.solution (1, -2))
      Icc_subset_Ici_self t ht
  · intro t _
    change HasDerivWithinAt (fun _ ↦ (1 : ℝ)) (0 + 0) _ _
    rw [zero_add]
    exact hasDerivWithinAt_const _ _ _
  · intro t ht
    apply (atPoint_feasible_iff B.plant B.aux D t (path t)
      (B.bounds.atTime t).inputs _ _ (w t)).mpr
    refine ⟨lift_input t (path t) 1 (k (t, path t)) (executes _ t).2,
      box ht, zero_le_one, ?_⟩
    intro i
    change aux.clfValue (trackingCLF (fun z ↦ z - 2)) 1 1 0 ≤ 1
    have hd : DifferentiableAt ℝ (fun x : ℝ ↦ x - 2) 1 :=
      ((hasFDerivAt_id (𝕜 := ℝ) (1 : ℝ)).sub_const 2).differentiableAt
    rw [trackingCLF_value _ hd]
    norm_num [lieF, aux]

theorem integrable :
    IntervalIntegrable (fun t ↦ obj.C ‖(w t).1.1‖) volume 0 P.T ∧
    IntervalIntegrable (TimedProblem.running obj.raw w) volume 0 P.T ∧
    IntervalIntegrable (TimedProblem.running obj.normalized w) volume 0 P.T := by
  have hc : Continuous (fun t ↦ (w t).1.1) := by
    simp_rw [force]
    exact (continuous_const.sub continuous_id).mul (Real.continuous_exp.comp continuous_id.neg)
  have he : Continuous (fun t ↦ obj.C ‖(w t).1.1‖) := hc.norm.pow 2
  refine ⟨he.intervalIntegrable _ _, ?_, ?_⟩
  · apply Continuous.intervalIntegrable
    unfold TimedProblem.running Objective.raw
    simp only [w]
    exact ((he.add continuous_const).add continuous_const).add continuous_const
  · apply Continuous.intervalIntegrable
    unfold TimedProblem.running Objective.normalized
    simp only [w]
    exact (((continuous_const.mul (he.div_const obj.effortScale)).add continuous_const).add
      continuous_const).add continuous_const

/-- All augmented constraints hold for the actual path on the entire interval.
The invalid main start prevents projection to the original feasible process. -/
theorem counterexample :
    IsPACBFWith S aux D (value S aux D) 0 ∧ Regular S aux D ∧ Signs D ∧
    obj.Valid ∧ obj.CorrectScale (Icc (-3 : ℝ) 3) ∧
    P.AugmentedFeasible path w ∧
    IntervalIntegrable (fun t ↦ obj.C ‖(w t).1.1‖) volume 0 P.T ∧
    IntervalIntegrable (TimedProblem.running obj.raw w) volume 0 P.T ∧
    IntervalIntegrable (TimedProblem.running obj.normalized w) volume 0 P.T ∧
    P.b (path 0).1 = 1 ∧ psi S aux D 1 (path 0) = -1 ∧
    path 0 ∉ region S aux D ∧
    (∀ t ∈ Icc 0 P.T, (path t).2 ∈ auxRegion aux D t ∧
      value S aux D (path t) (w t).2.1 (w t).1 = 0) ∧
    P.b (path 2).1 = -Real.exp (-2) ∧ P.b (path 2).1 < 0 ∧
    ¬ P.OriginalFeasible (fun t ↦ (path t).1) (fun t ↦ (w t).1.1) := by
  have hn : psi S aux D 1 (path 0) = -1 := by
    change psi S A D 1 (path 0) = -1
    norm_num [path, first_level]
  have he : P.b (path 2).1 = -Real.exp (-2) := by
    change (path 2).1.1 = _
    norm_num [coordinates]
  have hneg : P.b (path 2).1 < 0 := he.trans_lt (neg_neg_of_pos (Real.exp_pos _))
  refine ⟨cert, reg, signs, valid, scale, feasible, integrable.1, integrable.2.1,
    integrable.2.2, ?_, hn, fun h ↦ ?_, ?_, he, hneg, fun h ↦ ?_⟩
  · change (path 0).1.1 = _
    norm_num [coordinates]
  · linarith [h 1 (by decide)]
  · intro t _
    refine ⟨?_, (equality (1, -2) t).2⟩
    intro j hj i hi
    change j + 1 < 2 at hj
    change i < 2 - (j + 1) at hi
    obtain rfl : i = 0 := by omega
    exact zero_le_one
  · exact hneg.not_ge (h.safe 2 (right_mem_Icc.mpr P.T_pos.le))

end

end Counterexamples.PACBFProcess
