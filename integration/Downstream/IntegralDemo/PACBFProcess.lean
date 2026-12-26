module

import ILeanSafeAutonomyCBF
import all IntegralDemo.PACBFSafeDomain
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A complete second-order PACBF process on [0,2]

The physical input changes sign and the actual last row is identically
zero. The auxiliary state stays at one with a unit tracking slack. Recover
original feasibility from this process using the public projection theorem.
-/

open Set MeasureTheory SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.PACBF

namespace IntegralDemo.PACBFProcess

noncomputable section

abbrev V := Fin 1 → ℝ
abbrev State := PACBFSafeDomain.State
abbrev D := PACBFSafeDomain.D

/-- Enforce the acceleration bounds through the time-indexed box. -/
def S : ControlAffineSystem (ℝ × ℝ) ℝ :=
  { PACBFSafeDomain.S with inputs := univ, closed_inputs := isClosed_univ }

def A : ControlAffineSystem ℝ V where
  f _ := 0
  g _ := ContinuousLinearMap.proj 0
  inputs := univ
  closed_inputs := isClosed_univ
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

/-- The drift and input vector fields are unchanged by moving the box. -/
private theorem degree : S.HasRelativeDegreeOn Prod.fst univ 2 := by
  have hd := PACBFSafeDomain.certificate.degree
  refine ⟨univ_nonempty, by decide, ?_, ?_, hd.leading⟩
  · intro i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact hd.smooth 0 hi
    · exact hd.smooth 1 hi
  · intro i hi
    obtain rfl : i = 0 := by omega
    exact hd.lower 0 hi

private theorem aux_input (t p : ℝ) (ν : V) (h : 0 ≤ ν 0 + p) :
    ν ∈ A.hocbfInputs (id ∘ Prod.snd) (fun _ ↦ id) 1 (t, p) := by
  rw [hocbfInputs_one_autonomous]
  exact ⟨mem_univ _, by simpa [cbfValue, lieF, lieG, A, fderiv_id] using h⟩

private theorem auxiliary : A.IsHOCBFWith (id ∘ Prod.snd) (fun _ ↦ id) 1 0 := by
  have hd : A.HasRelativeDegreeOn id univ 1 := by
    apply hasRelativeDegreeOn_one_iff.mpr
    refine ⟨univ_nonempty, fun _ _ ↦ differentiableAt_id, ?_⟩
    intro z _ h
    have hz := DFunLike.congr_fun h (fun _ ↦ 1)
    simp [lieG, A, fderiv_id] at hz
  apply isHOCBFWith_of_inputs _
    (fun t _ z _ ↦ ⟨_, aux_input t z (fun _ ↦ -z) (by simp)⟩)
  refine ⟨?_, fun _ _ _ ↦ contDiff_snd.contDiffAt, ?_, ?_, ?_, fun _ _ _ ↦ rfl⟩
  · apply hasTimeRelativeDegreeOn_autonomous_iff.mpr
    exact hd.mono (subset_univ _) ((nonempty_Ici.prod univ_nonempty).image _)
  · exact fun _ _ ↦ Or.inr ⟨PACBFSafeDomain.certificate.gain 0 (by decide),
      differentiable_id.differentiableOn⟩
  · intro j hj _ _ _
    obtain rfl : j = 0 := by omega
    exact differentiableAt_snd
  · intro j hj
    omega

theorem first : psi S A D 1 = fun y ↦ y.1.2 + y.2 * y.1.1 :=
  PACBFSafeDomain.first

theorem row (y : State) (r : ℝ) (w : ℝ × V) :
    value S A D y r w =
      w.1 + y.2 * y.1.2 + w.2 0 * y.1.1 + r * (y.1.2 + y.2 * y.1.1) :=
  PACBFSafeDomain.row y r (w.1, w.2 0)

private theorem allowed (t p u : ℝ) (ν : V) (h : 0 ≤ ν 0 + p) :
    (u, ν) ∈ decisions S A D t p := by
  refine ⟨mem_univ _, mem_univ _, ?_⟩
  intro j hj
  change j + 1 < 2 at hj
  obtain rfl : j = 0 := by omega
  exact aux_input t p ν h

/-- A witness for the full main region before imposing the additional box. -/
theorem certificate : IsPACBFWith S A D (value S A D) 0 := by
  refine ⟨degree, ?_, PACBFSafeDomain.certificate.gain, PACBFSafeDomain.certificate.smooth, ?_⟩
  · intro j hj
    change j + 1 < 2 at hj
    obtain rfl : j = 0 := by omega
    exact auxiliary
  · intro t _ y hy r hr
    have hh := hy 1 (by decide)
    rw [first] at hh
    apply sup_nonneg_of_mem (w := (y.2 * y.1.1 - y.2 * y.1.2, fun _ ↦ -y.2))
    refine ⟨allowed _ _ _ _ (by simp), ?_⟩
    rw [row]
    convert mul_nonneg hr hh using 1
    ring

theorem regular : Regular S A D := by
  constructor
  · intro j hj
    change j < 2 at hj
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact differentiable_fst.fst
    · rw [first]
      exact differentiable_fst.snd.add (differentiable_snd.mul differentiable_fst.fst)
  · intro j hj y
    change j + 1 < 2 at hj
    obtain rfl : j = 0 := by omega
    change (joint S A).lieG (fun z ↦ z.1.1) y = 0
    rw [lieG]
    erw [(hasFDerivAt_fst (𝕜 := ℝ) (p := y)).fst.fderiv]
    exact ContinuousLinearMap.ext fun _ ↦ rfl

theorem signs : Signs D :=
  ⟨fun _ _ _ h ↦ h.le, fun _ _ _ _ _ h ↦ h.le⟩

def box : TimedBox ℝ Unit where
  coord _ := ContinuousLinearMap.id ℝ ℝ
  lower _ _ := -3
  upper t _ := max 1 (3 - max t 0)
  lower_lip _ := ⟨_, LipschitzWith.const _⟩
  upper_lip _ := ⟨_, ((LipschitzWith.const (3 : ℝ)).sub
    (LipschitzWith.id.max_const 0)).const_max 1⟩

def objective : Objective 1 :=
  ⟨fun s ↦ s ^ 2, 1, 1 / 4, fun _ ↦ 1 / 4, fun _ ↦ 1 / 4, 1 / 4, 9, 1, 1, 1⟩

theorem valid : objective.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y _ h
    exact pow_lt_pow_left₀ h hx (by decide : 2 ≠ 0)
  all_goals norm_num [objective, Fin.sum_univ_one]

theorem scale : objective.CorrectScale (Icc (-3 : ℝ) 3) := by
  apply IsGreatest.isLUB
  refine ⟨⟨3, by norm_num, by norm_num [objective]⟩, ?_⟩
  rintro _ ⟨u, ⟨hl, hu⟩, rfl⟩
  change ‖u‖ ^ 2 ≤ 9
  rw [Real.norm_eq_abs, sq_abs]
  nlinarith

def B : Design (ℝ × ℝ) ℝ ℝ Unit D where
  order := by decide
  plant := S
  aux := A
  bounds := box
  error _ p := p - 2
  rate _ := 1
  rate_pos _ := zero_lt_one
  objective := objective

abbrev P := B.horizon ((1, 0), 1) 2 (by norm_num)

def y (t : ℝ) : State := (((1 + t) * Real.exp (-t), -t * Real.exp (-t)), 1)

def w (t : ℝ) : Choice (ℝ × V) 1 := (((t - 1) * Real.exp (-t), 0), 1, 1)

theorem initial : ((1, 0), 1) ∈ safe S A D 0 := by
  constructor
  · intro j hj
    change j < 2 at hj
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact zero_le_one
    · rw [first]
      norm_num
  · intro j hj i hi
    change j + 1 < 2 at hj
    change i < 2 - (j + 1) at hi
    obtain rfl : i = 0 := by omega
    exact zero_le_one

theorem row_eq_zero (t : ℝ) : value S A D (y t) (w t).2.1 (w t).1 = 0 := by
  rw [row]
  simp only [y, w, Pi.zero_apply]
  ring

theorem bounded {t : ℝ} (ht : t ∈ Icc 0 2) : (w t).1.1 ∈ (box.atTime t).inputs := by
  have h : |(w t).1.1| ≤ 1 := by
    change |(t - 1) * Real.exp (-t)| ≤ 1
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    apply (mul_le_of_le_one_right (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1))).trans
    exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨hl, hu⟩ := abs_le.mp h
  exact fun _ ↦ ⟨le_trans (by norm_num : (-3 : ℝ) ≤ -1) hl, hu.trans (le_max_left _ _)⟩

theorem physical : IsSolutionOn (S.closedLoop fun p ↦ (w p.1).1.1)
    (fun t ↦ (y t).1) (Icc 0 2) := by
  intro t _
  have ht := hasDerivAt_id' t
  have he := ht.neg.exp
  have hx := (ht.const_add 1).mul he
  have hv := ht.neg.mul he
  convert (hx.prodMk hv).hasDerivWithinAt using 1
  · rfl
  · ext <;> simp [closedLoop, S, PACBFSafeDomain.S, y, w] <;> ring

theorem augmented : P.AugmentedFeasible y w := by
  refine ⟨⟨by change (y 0).1 = (1, 0); simp [y], physical,
    fun _ ht ↦ ⟨mem_univ _, bounded ht⟩⟩, rfl, ?_,
    fun _ _ ↦ mem_univ _, fun _ _ ↦ zero_le_one, ?_⟩
  · intro t _
    change HasDerivWithinAt (fun _ ↦ (1 : ℝ)) (0 + 0) _ _
    rw [zero_add]
    exact hasDerivWithinAt_const _ _ _
  · intro t ht
    apply (atPoint_feasible_iff B.plant B.aux D t (y t)
      (B.bounds.atTime t).inputs _ _ (w t)).mpr
    refine ⟨⟨allowed t 1 (w t).1.1 0 (by simp), (row_eq_zero t).ge⟩,
      bounded ht, zero_le_one, ?_⟩
    intro i
    change A.clfValue (trackingCLF (fun z ↦ z - 2)) 1 1 0 ≤ 1
    have hd : DifferentiableAt ℝ (fun z : ℝ ↦ z - 2) 1 := differentiableAt_id.sub_const 2
    rw [trackingCLF_value _ hd]
    norm_num [lieF, A]

/-- The physical and both augmented integrands are integrable separately. -/
theorem integrable :
    IntervalIntegrable (fun t ↦ objective.C ‖(w t).1.1‖) volume 0 2 ∧
    IntervalIntegrable (TimedProblem.running objective.raw w) volume 0 2 ∧
    IntervalIntegrable (TimedProblem.running objective.normalized w) volume 0 2 := by
  have hc : Continuous (fun t ↦ (w t).1.1) :=
    (continuous_id'.sub continuous_const).mul continuous_id'.neg.rexp
  have h : Continuous (fun t ↦ objective.C ‖(w t).1.1‖) := hc.norm.pow 2
  refine ⟨h.intervalIntegrable _ _, ?_, ?_⟩
  · apply Continuous.intervalIntegrable
    unfold TimedProblem.running Objective.raw
    simp only [w]
    exact ((h.add_const _).add_const _).add_const _
  · apply Continuous.intervalIntegrable
    unfold TimedProblem.running Objective.normalized
    simp only [w]
    have hh := (h.div_const objective.effortScale).const_mul objective.c₀
    exact ((hh.add_const _).add_const _).add_const _

theorem joint_path :
    IsSolutionOn ((joint S A).closedLoop (fun p ↦ (w p.1).1)) y (Icc 0 2) :=
  augmented.joint_solution

theorem executed : ∀ t ∈ Icc (0 : ℝ) 2,
    (w t).1 ∈ PACBF.inputs S A D (value S A D) t (y t) (w t).2.1 :=
  B.inputs_of_augmented augmented

theorem joint_safe : ∀ t ∈ Icc (0 : ℝ) 2, y t ∈ safe S A D t :=
  B.safe_of_augmented certificate.aux regular signs initial augmented

/-- The only safety argument for the projected process is the library theorem. -/
theorem original : P.OriginalFeasible (fun t ↦ (y t).1) (fun t ↦ (w t).1.1) :=
  B.original_of_augmented certificate.onSafe regular signs initial augmented

theorem physical_safety : ∀ t ∈ Icc (0 : ℝ) 2, 0 ≤ (1 + t) * Real.exp (-t) :=
  original.safe

end

end IntegralDemo.PACBFProcess
