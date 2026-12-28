module

import ILeanSafeAutonomyCBF
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Transferring a frozen optimum to all classical OCP competitors

For the unit integrator choose decay rate 5/4. Each control has a frozen
comparison point determined by its terminal state. An integrated tangent
inequality bounds energy from below without assuming a continuous control.
-/

open Set MeasureTheory SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven

namespace IntegralDemo.ObjectiveTransfer

noncomputable section

def model : ControlAffineSystem ℝ ℝ where
  f _ := 0
  g _ := ContinuousLinearMap.id ℝ ℝ
  inputs := (InputBox.scalar (-1) 1).inputs
  closed_inputs := InputBox.isClosed_inputs _
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def P : OCP ℝ ℝ Unit where
  sys := model
  box := InputBox.scalar (-1) 1
  inputs_eq := rfl
  T := 1
  T_pos := one_pos
  initial := 0
  target := 1
  running r := r ^ 2
  increasing := fun _ ha _ hb hab ↦ (sq_lt_sq₀ ha hb).mpr hab
  weight := 1
  weight_nonneg := zero_le_one
  b x := x + 10
  smooth := contDiff_id.add contDiff_const

def Q : Program ℝ ℝ Unit where
  model := model
  y := 0
  target := 1
  ε := 5 / 4
  ε_pos := by norm_num
  box := InputBox.scalar (-1) 1
  inputs_eq := rfl
  dir _ := 1
  R := ⟨0, 8, -1, fun _ ↦ 1, fun _ ↦ 1⟩
  ordered _ := le_rfl
  p := 1
  p_pos := one_pos

def pair (m : ℝ) : (Unit → ℝ) × ℝ := (fun _ ↦ m, 5 / 4 - 2 * m)
def x (t : ℝ) := 1 / 2 * t
def u (_ : ℝ) : ℝ := 1 / 2
def best : (Unit → ℝ) × ℝ := (fun _ ↦ 1 / 2, 1 / 4)

theorem physical (v : Unit → ℝ) : command Q.dir v = v () := by
  simp [command, Q]

theorem clf (z v : ℝ) :
    Q.model.clfValue (fun a ↦ ‖a - Q.target‖ ^ 2) Q.ε z v =
      2 * (z - 1) * v + 5 / 4 * (z - 1) ^ 2 := by
  have h : HasDerivAt (fun a : ℝ ↦ ‖a - Q.target‖ ^ 2) (2 * (z - 1)) z := by
    simpa [Q, Real.norm_eq_abs, sq_abs] using! ((hasDerivAt_id' z).sub_const 1).pow 2
  rw [clfValue, lieF, lieG, h.hasFDerivAt.fderiv]
  simp [Q, model, Real.norm_eq_abs, sq_abs]
  exact mul_comm _ _

theorem cover_point {m : ℝ} (hm : m ∈ Icc (-1 : ℝ) 1) : Q.point.Feasible (pair m) := by
  unfold pair
  rw [Q.feasible_iff, physical, clf]
  refine ⟨InputBox.mem_scalar.mpr hm, ?_, ?_⟩
  · norm_num [Q, Envelope.row, Robust.robustRow, Robust.signedTerm]
    linarith [hm.1]
  · change 2 * (0 - 1) * m + 5 / 4 * (0 - 1) ^ 2 ≤ _
    linarith

theorem frozen_cost (v : Unit → ℝ) (d : ℝ) : Q.point.cost (v, d) = v () ^ 2 + d ^ 2 := by
  change ‖command Q.dir v‖ ^ 2 + 1 * d ^ 2 = _
  rw [physical, Real.norm_eq_abs, sq_abs, one_mul]

theorem frozen : Q.point.IsOptimal best := by
  have hb : best = pair (1 / 2) := by norm_num [best, pair]
  refine ⟨hb.symm ▸ cover_point (by norm_num : (1 / 2 : ℝ) ∈ Icc (-1 : ℝ) 1), ?_⟩
  rintro ⟨v, d⟩ hv
  have h := ((Q.feasible_iff v d).mp hv).2.2
  rw [physical, clf, show Q.y = 0 from rfl] at h
  rw [best, frozen_cost, frozen_cost]
  nlinarith [sq_nonneg (v () - 1 / 2), sq_nonneg (d - 1 / 4)]

theorem executed : P.Feasible x u := by
  refine ⟨⟨by norm_num [x, P], ?_, fun _ _ ↦ InputBox.mem_scalar.mpr (by norm_num [u])⟩, ?_⟩
  · intro t _
    unfold x
    simpa [P, closedLoop, model, u] using
      ((hasDerivAt_id' t).const_mul (1 / 2 : ℝ)).hasDerivWithinAt (s := Icc 0 1)
  · intro t ht
    change 0 ≤ 1 / 2 * t + 10
    linarith [ht.1]

theorem hold : Q.FeasibleOn 1 (field model) 0 x x best.1 (fun _ ↦ best.2) := by
  refine ⟨one_pos, executed.start, executed.start, ?_, ((Q.feasible_iff _ _).mp frozen.1).2.1, ?_⟩
  · rw [physical]
    exact ⟨executed.inputs, executed.solution, executed.solution⟩
  · intro t ht
    rw [physical, clf]
    change 2 * (1 / 2 * t - 1) * (1 / 2) + 5 / 4 * (1 / 2 * t - 1) ^ 2 ≤ 1 / 4
    nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]

theorem integrable : P.CostIntegrable u := by
  change IntervalIntegrable (fun _ ↦ ‖(1 / 2 : ℝ)‖ ^ 2) volume 0 1
  exact intervalIntegrable_const

theorem tight : P.cost x u = 2 / 5 * Q.point.cost best + 3 / 8 := by
  rw [best, frozen_cost]
  norm_num [OCP.cost, P, u, x, intervalIntegral.integral_const, Real.norm_eq_abs]

section Competitors

variable {z v : ℝ → ℝ}

theorem rate (h : P.Feasible z v) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt z (v t) (Icc 0 1) t := by
  simpa [P, model, closedLoop] using h.solution t ht

theorem endpoint (h : P.Feasible z v) : z 1 ∈ Icc (-1 : ℝ) 1 := by
  obtain ⟨t, ht, hs⟩ := exists_hasDerivAt_eq_slope z v zero_lt_one
    (fun t ht ↦ (rate h t ht).continuousWithinAt)
    (fun t ht ↦ (rate h t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  rw [h.start, show P.initial = 0 from rfl, sub_zero, sub_zero, div_one] at hs
  rw [← hs]
  exact InputBox.mem_scalar.mp (h.inputs t (Ioo_subset_Icc_self ht))

/-- Integrate (2mz - m²t)' ≤ v² on [0,1] with m = z(1). -/
theorem energy (h : P.Feasible z v) (hi : P.CostIntegrable v) :
    z 1 ^ 2 ≤ ∫ t in (0 : ℝ)..1, ‖v t‖ ^ 2 := by
  let m := z 1
  let g := fun t : ℝ ↦ 2 * m * z t - m ^ 2 * t
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt g (2 * m * v t - m ^ 2) (Icc 0 1) t := by
    simpa only [mul_one] using! ((rate h t ht).const_mul (2 * m)).sub
      (((hasDerivAt_id' t).const_mul (m ^ 2)).hasDerivWithinAt (s := Icc 0 1))
  have hi' : IntegrableOn (fun t ↦ ‖v t‖ ^ 2) (Icc (0 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hi
  have hbound := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
    (g' := fun t ↦ 2 * m * v t - m ^ 2) zero_le_one
    (fun t ht ↦ (hd t ht).continuousWithinAt)
    (fun t ht ↦ ((hd t (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt) hi' (fun t _ ↦ by
        rw [Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg (v t - m)])
  have he : g 1 - g 0 = z 1 ^ 2 := by
    rw [show g 0 = 0 by simp [g, h.start, P]]
    simp only [g, m]
    ring
  rwa [he] at hbound

/-- Every original competitor, including a time-varying one, admits a
feasible frozen decision whose rescaled cost is a lower bound. -/
theorem coverage (h : P.Feasible z v) (hi : P.CostIntegrable v) :
    ∃ w, Q.point.Feasible w ∧ 2 / 5 * Q.point.cost w + 3 / 8 ≤ P.cost z v := by
  refine ⟨pair (z 1), cover_point (endpoint h), ?_⟩
  rw [pair, frozen_cost]
  change 2 / 5 * (z 1 ^ 2 + (5 / 4 - 2 * z 1) ^ 2) + 3 / 8 ≤
    (∫ t in (0 : ℝ)..1, ‖v t‖ ^ 2) + 1 * ‖z 1 - 1‖ ^ 2
  rw [Real.norm_eq_abs (z 1 - 1), sq_abs]
  linarith [energy h hi]

end Competitors

/-- The optimum over the original feasible set includes comparison with
every classical trajectory whose control has integrable squared effort. -/
theorem original_optimum : P.IsOptimal x u :=
  Q.ocp_isOptimal_of_lower_bound (a := 2 / 5) (c := 3 / 8) (by norm_num)
    frozen executed integrable tight.le (fun _ _ ↦ coverage)

theorem optima :
    Q.point.IsOptimal best ∧ Q.point.cost best = 5 / 16 ∧
    Q.FeasibleOn 1 (field model) 0 x x best.1 (fun _ ↦ best.2) ∧
    P.IsOptimal x u ∧ P.cost x u = 1 / 2 := by
  have hc : Q.point.cost best = 5 / 16 := by
    rw [best, frozen_cost]
    norm_num
  exact ⟨frozen, hc, hold, original_optimum, by rw [tight, hc]; norm_num⟩

end

end IntegralDemo.ObjectiveTransfer
