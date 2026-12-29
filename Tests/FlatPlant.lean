module

import ILeanSafeAutonomyCBF.EventDriven.HighSafety
import ILeanSafeAutonomyCBF.HOCBF.Book
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A degree-two plant whose held trajectory has zero model error

The candidate first level of P ignores the velocity-error slot.
The physical output starts at zero and immediately becomes negative.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven

namespace FlatPlant

noncomputable section

abbrev State := ℝ × ℝ × ℝ

def p : State →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)

def v : State →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

def r : State →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

def coord : Fin 3 → State →L[ℝ] ℝ := ![p, v, r]

def model : ControlAffineSystem State ℝ where
  f z := (z.2.1 - z.2.2 ^ 2, 0, 1)
  g _ := (ContinuousLinearMap.id ℝ ℝ).smulRight (0, 1, 1)
  inputs := Icc (-1) 1
  closed_inputs := isClosed_Icc
  drift_lip := by
    apply ContDiff.locallyLipschitz (𝕂 := ℝ)
    fun_prop
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def x (t : ℝ) : State := (-(t ^ 3) / 3, 0, t)

def X := {z : State | z.1 ≤ 0 ∧ z.2.1 ≤ 0 ∧ |z.2.2| ≤ 1 / 4}

def P : HighData State ℝ (Fin 3) Unit 2 where
  A := model
  b := p
  α _ := id
  dir _ := 1
  c := coord
  X := X
  center := 0
  w _ := 1
  v _ _ := 1
  s _ := 1 / 4
  level
    | 0, z => z.1.1 + (z.2 0).1
    | _ + 1, z => z.1.1 + z.1.2.1 - z.1.2.2 ^ 2

def T : Set ℝ := Icc 0 (1 / 4)

def M : HighMonitor (Fin 3) 2 := highObserve P.c x x T 0 P.w P.v P.s

theorem gain (z : State) (u : ℝ) : model.g z u = (0, u, u) := by
  simp [model]

theorem field_eq (z : State) (u : ℝ) : field model z u = (z.2.1 - z.2.2 ^ 2, u, 1 + u) := by
  rw [field, gain]
  simp [model]

theorem x_initial : x 0 = 0 := by simp [x]

theorem speed_deriv (z : State) :
    HasFDerivAt (fun w : State ↦ w.2.1 - w.2.2 ^ 2) (v - (2 * z.2.2) • r) z := by
  have hr : HasFDerivAt (fun w : State ↦ w.2.2) r z := r.hasFDerivAt
  have hv : HasFDerivAt (fun w : State ↦ w.2.1) v z := v.hasFDerivAt
  simpa using! hv.sub (hr.pow 2)

theorem error_zero : stateError x x = fun _ ↦ 0 := by
  funext t
  simp [stateError]

theorem error_deriv (k : ℕ) (t : ℝ) : iteratedDerivWithin k (stateError x x) T t = 0 := by
  induction k generalizing t with
  | zero => rw [iteratedDerivWithin_zero, error_zero]
  | succ k ih =>
    rw [iteratedDerivWithin_succ, show iteratedDerivWithin k (stateError x x) T =
      fun _ ↦ 0 from funext ih]
    simp

theorem jet (t : ℝ) : jetAt 2 x x T t = (x t, 0) := by
  simp [jetAt, error_deriv]
  rfl

theorem drift_eq : model.iteratedLieF p 1 = fun z ↦ z.2.1 - z.2.2 ^ 2 := by
  funext z
  rw [iteratedLieF_succ, iteratedLieF_zero, lieF, p.hasFDerivAt.fderiv]
  rfl

theorem coefficient (z : State) : model.lieG (model.iteratedLieF p 1) z 1 = 1 - 2 * z.2.2 := by
  rw [drift_eq, lieG, (speed_deriv z).fderiv, ContinuousLinearMap.comp_apply, gain]
  change 1 - 2 * z.2.2 * 1 = 1 - 2 * z.2.2
  rw [mul_one]

theorem coefficient_lower {z : State} (hz : z ∈ X) : 1 / 2 ≤ 1 - 2 * z.2.2 := by
  linarith [(abs_le.mp hz.2.2).2]

theorem origin : (0 : State) ∈ X := by norm_num [X]

theorem degree : model.HasRelativeDegreeOn p X 2 := by
  refine ⟨⟨0, origin⟩, by decide, ?_, ?_, ?_⟩
  · intro i hi z _
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact p.differentiableAt
    · rw [drift_eq]
      exact (speed_deriv z).differentiableAt
  · intro i hi z _
    obtain rfl : i = 0 := by omega
    rw [iteratedLieF_zero, lieG, p.hasFDerivAt.fderiv]
    apply ContinuousLinearMap.ext
    intro u
    rw [ContinuousLinearMap.comp_apply, gain]
    rfl
  · intro z hz he
    have h : model.lieG (model.iteratedLieF p 1) z 1 = 0 := DFunLike.congr_fun he 1
    rw [coefficient] at h
    linarith [coefficient_lower hz]

theorem matched : MatchesOutput (field model) model p X X 2 :=
  ⟨hasInputDegreeOn_field_iff.mpr degree, degree⟩

theorem coordinate_degrees (i : Fin 3) : model.HasRelativeDegreeOn (coord i) X (![2, 1, 1] i) := by
  by_cases h : i = 0
  · subst i
    exact degree
  have hi : ![2, 1, 1] i = (1 : ℕ) := by fin_cases i <;> first | rfl | contradiction
  rw [hi]
  refine hasRelativeDegreeOn_one_iff.mpr
    ⟨⟨0, origin⟩, fun z _ ↦ (coord i).differentiableAt, ?_⟩
  intro z _ he
  rw [lieG, (coord i).hasFDerivAt.fderiv] at he
  have hu := DFunLike.congr_fun he 1
  rw [ContinuousLinearMap.comp_apply, gain] at hu
  fin_cases i <;> first | exact one_ne_zero hu | contradiction

theorem coordinates : CoordinatesMatch (field model) model coord X X ![2, 1, 1] := by
  refine ⟨⟨inferInstance, inferInstance, ?_,
    fun i ↦ hasInputDegreeOn_field_iff.mpr (coordinate_degrees i)⟩, coordinate_degrees⟩
  constructor
  · intro z w he
    exact Prod.ext (congrFun he 0) (Prod.ext (congrFun he 1) (congrFun he 2))
  · intro a
    exact ⟨(a 0, a 1, a 2), by funext i; fin_cases i <;> rfl⟩

theorem x_deriv (t : ℝ) : HasDerivAt x (field model (x t) 0) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ -(s ^ 3) / 3) (0 - t ^ 2) t := by
    convert ((hasDerivAt_id' t).pow 3).neg.div_const 3 using 1
    norm_num
    ring
  rw [field_eq, add_zero]
  exact hd.prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id' t))

theorem run : IsJointRunOn (field model) model (fun _ ↦ 0) x x T :=
  ⟨fun _ _ ↦ by change (0 : ℝ) ∈ Icc (-1) 1; norm_num,
    fun t _ ↦ (x_deriv t).hasDerivWithinAt, fun t _ ↦ (x_deriv t).hasDerivWithinAt⟩

theorem domain : MapsTo x T X := by
  intro t ht
  refine ⟨div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (pow_nonneg ht.1 3)) (by norm_num),
    le_rfl, ?_⟩
  exact (abs_of_nonneg ht.1).le.trans ht.2

theorem smooth : ContDiffOn ℝ 2 (stateError x x) T := by
  rw [error_zero]
  exact contDiffOn_const

theorem negative {t : ℝ} (ht : 0 < t) : P.b (x t) < 0 :=
  div_neg_of_neg_of_pos (neg_neg_of_pos (pow_pos ht 3)) (by norm_num)

theorem regular : M.Regular T :=
  regular_highObserve (fun t _ ↦ (x_deriv t).continuousAt.continuousWithinAt) smooth
    (uniqueDiffOn_Icc (by norm_num))

theorem inside : ∀ t ∈ Ico (0 : ℝ) (1 / 4), M.Inside t := by
  intro t ht
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simp [M, highObserve, error_zero, P]
  · intro k _ _ i
    simp [M, highObserve, error_deriv, P]
  · intro i
    change |coord i (x t - x 0)| < 1 / 4
    rw [x_initial, sub_zero]
    fin_cases i
    · change |-(t ^ 3) / 3| < 1 / 4
      have h : t ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ ht.1 ht.2.le 3
      rw [abs_div, abs_neg, abs_of_nonneg (pow_nonneg ht.1 3),
        abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      linarith
    · change |(0 : ℝ)| < 1 / 4
      norm_num
    · change |t| < 1 / 4
      rw [abs_of_nonneg ht.1]
      exact ht.2

theorem start : M.Inside 0 := inside 0 (by norm_num)

theorem first : FirstAfter M.Hit 0 (1 / 4) := by
  refine ⟨by norm_num, .inr (.inr ⟨2, ?_⟩), fun t ht ↦ (inside t ⟨ht.1.le, ht.2⟩).not_hit⟩
  change |coord 2 (x (1 / 4) - x 0)| = 1 / 4
  rw [x_initial, sub_zero]
  exact abs_of_pos (by norm_num : (0:ℝ) < 1 / 4)

theorem within : ∀ t ∈ T, M.Within t := (HighMonitor.bounds_until_first regular start first).2

end

end FlatPlant
