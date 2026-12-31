module

import ILeanSafeAutonomyCBF
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Free terminal time, normalization and reference execution (§8.1)

The integrator must travel one unit. The shortest constant-speed trip
takes half a unit of time, whereas minimizing time plus squared effort
selects duration one. The reference feedback uses both the planned
position and the actual position.
-/

open Set MeasureTheory SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

namespace IntegralDemo.FreeReference

noncomputable section

def model : ControlAffineSystem ℝ ℝ where
  f _ := 0
  g _ := ContinuousLinearMap.id ℝ ℝ
  inputs := (InputBox.scalar (-2) 2).inputs
  closed_inputs := InputBox.isClosed_inputs _
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def P : FreeOCP ℝ ℝ Unit Unit Unit where
  sys := model
  box := InputBox.scalar (-2) 2
  inputs_eq := rfl
  states := InputBox.scalar (-1) 1
  X := Icc (-1) 1
  t₀ := 0
  initial := 0
  target := 1
  b _ := id
  smooth _ := contDiff_id
  C _ u _ := u ^ 2
  nonneg _ u _ := sq_nonneg u

def trip (T v : ℝ) : Plan ℝ ℝ := ⟨T, fun t ↦ v * t, fun _ ↦ v⟩

theorem valid_trip {T v : ℝ} (hT : 0 < T) (hv : v ∈ Icc (0 : ℝ) 2) (hend : v * T = 1) :
    P.Valid (trip T v) := by
  have hi : v ∈ model.inputs := InputBox.mem_scalar.mpr ⟨by linarith only [hv.1], hv.2⟩
  have hx (t : ℝ) (ht : t ∈ Icc 0 T) : v * t ∈ Icc (-1 : ℝ) 1 :=
    ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (mul_nonneg hv.1 ht.1),
      (mul_le_mul_of_nonneg_left ht.2 hv.1).trans_eq hend⟩
  refine ⟨⟨⟨hT, mul_zero _, ?_, fun _ _ ↦ hi, hx, fun t ht ↦ InputBox.mem_scalar.mpr (hx t ht),
    fun _ _ ht ↦ mul_nonneg hv.1 ht.1⟩, hend⟩, intervalIntegrable_const (c := v ^ 2)⟩
  intro t _
  simpa [P, model, trip, closedLoop] using
    ((hasDerivAt_id' t).const_mul v).hasDerivWithinAt (s := Icc 0 T)

theorem valid : P.Valid (trip 1 1) := valid_trip one_pos (by norm_num) (one_mul _)

theorem other_times :
    P.Valid (trip (1 / 2) 2) ∧ P.Valid (trip 2 (1 / 2)) ∧
    P.cost 1 (trip (1 / 2) 2) = 5 / 2 ∧ P.cost 1 (trip 2 (1 / 2)) = 5 / 2 := by
  refine ⟨valid_trip (by norm_num) (by norm_num) (by norm_num),
    valid_trip (by norm_num) (by norm_num) (by norm_num), ?_⟩
  norm_num [FreeOCP.cost, FreeOCP.effort, P, trip, intervalIntegral.integral_const]

/-- For any time-varying competitor, compare the derivative of 2 T x(t) - t
with T² u(t)². The difference is the square of T u(t) - 1. -/
theorem effort_bound {p : Plan ℝ ℝ} (h : P.Valid p) : 1 ≤ p.T * P.effort p := by
  have ht : 0 < p.T := h.1.time
  have hd (t : ℝ) (hₜ : t ∈ Icc 0 p.T) :
      HasDerivWithinAt (fun s ↦ 2 * p.T * p.x s - s) (2 * p.T * p.u t - 1)
        (Icc 0 p.T) t := by
    have dx : HasDerivWithinAt p.x (p.u t) (Icc 0 p.T) t := by
      simpa [P, model, closedLoop] using h.1.solution t hₜ
    exact (dx.const_mul (2 * p.T)).sub (hasDerivAt_id' t).hasDerivWithinAt
  have hi : IntervalIntegrable (fun t ↦ p.u t ^ 2) volume 0 p.T := h.2
  have hle := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le ht.le
    (fun t hₜ ↦ (hd t hₜ).continuousWithinAt)
    (g' := fun t ↦ 2 * p.T * p.u t - 1)
    (fun t hₜ ↦ ((hd t (Ioo_subset_Icc_self hₜ)).hasDerivAt
      (Icc_mem_nhds hₜ.1 hₜ.2)).hasDerivWithinAt)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.le).mp (hi.const_mul (p.T ^ 2)))
    (fun t _ ↦ by nlinarith only [sq_nonneg (p.T * p.u t - 1)])
  rw [intervalIntegral.integral_const_mul, h.1.terminal, show p.x 0 = 0 from h.1.start] at hle
  change 2 * p.T * 1 - p.T - (2 * p.T * 0 - 0) ≤ p.T ^ 2 * P.effort p at hle
  exact (mul_le_mul_iff_right₀ ht).mp (by linarith only [hle])

theorem cost_gap {p : Plan ℝ ℝ} (h : P.Valid p) :
    (p.T - 1) ^ 2 ≤ p.T * (P.cost 1 p - 2) := by
  rw [FreeOCP.cost, show P.t₀ = 0 from rfl]
  linarith only [effort_bound h]

theorem value : P.cost 1 (trip 1 1) = 2 := by
  norm_num [FreeOCP.cost, FreeOCP.effort, P, trip, intervalIntegral.integral_const]

theorem optimal : P.IsOptimal 1 (trip 1 1) := by
  refine ⟨valid, fun q hq ↦ ?_⟩
  rw [value]
  have ht : 0 < q.T := hq.1.time
  have h := (sq_nonneg _).trans (cost_gap hq)
  exact sub_nonneg.mp ((mul_le_mul_iff_right₀ ht).mp (by rwa [mul_zero]))

theorem optimal_time {p : Plan ℝ ℝ} (h : P.IsOptimal 1 p) : p.T = 1 := by
  have he := le_antisymm (h.2 _ valid) (optimal.2 p h.1)
  have hg := cost_gap h.1
  rw [he, value, sub_self, mul_zero] at hg
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hg (sq_nonneg _)))

/-- The scale is attained at input two on every admissible horizon. -/
theorem scale : P.IsScale (fun _ ↦ 4) := by
  intro p hp
  refine ⟨by norm_num, IsGreatest.isLUB ⟨?_, ?_⟩⟩
  · refine ⟨0, by norm_num [P], 2, by norm_num [P, model], P.t₀, left_mem_Icc.mpr hp.1.time.le,
      by norm_num [P]⟩
  rintro _ ⟨_, _, v, hv, _, _, rfl⟩
  have hu : -2 ≤ v ∧ v ≤ 2 := hv ()
  exact (sq_le_sq' hu.1 hu.2).trans_eq (by norm_num)

theorem equivalent (p : Plan ℝ ℝ) :
    P.Minimizes (P.normalized (1 / 5) (fun _ ↦ 4)) p ↔ P.IsOptimal 1 p := by
  have hw : FreeOCP.timeWeight (1 / 5) 4 = 1 := by norm_num [FreeOCP.timeWeight]
  simpa only [hw] using FreeOCP.normalized_optimal_iff (P := P) (p := p)
    (α := 1 / 5) (m := 4) (M := fun _ ↦ 4) (by norm_num) (by norm_num) (fun _ _ ↦ rfl)

theorem normalized :
    P.Minimizes (P.normalized (1 / 5) (fun _ ↦ 4)) (trip 1 1) ∧
    P.normalized (1 / 5) (fun _ ↦ 4) (trip 1 1) = 2 / 5 := by
  refine ⟨(equivalent _).mpr optimal, ?_⟩
  rw [FreeOCP.normalized_eq_integral valid.2]
  norm_num [P, trip, intervalIntegral.integral_const]

/-- The first-order safety row uses b = x. The CLF row uses V = (x - 1)². -/
def D : P.Tracking where
  plan := trip 1 1
  time := one_pos
  h u r x := u + (r - x)
  high j t x := P.sys.hocbfInputs (P.b j ∘ Prod.snd) (fun _ ↦ id) 1 (t, x)
  clf _ x := {u | 2 * (x - 1) * u + (x - 1) ^ 2 ≤ 0}

theorem row (t x u : ℝ) : u ∈ D.high () t x ↔ u ∈ Icc (-2 : ℝ) 2 ∧ 0 ≤ u + x := by
  change u ∈ model.hocbfInputs (id ∘ Prod.snd) (fun _ ↦ id) 1 (t, x) ↔ _
  rw [hocbfInputs_one_autonomous]
  simp [safeInputs, cbfValue, lieF, lieG, model, fderiv_id]

theorem reference (t x : ℝ) : D.reference t x = 1 + (t - x) := by
  simp [FreeOCP.Tracking.reference, D, trip]

theorem replay : D.cost D.plan = 0 ∧ D.IsOptimal D.plan := by
  refine D.optimal_replay optimal.1.1.toAdmissible (fun _ _ ↦ rfl) ?_ ?_ ?_
  · intro t _
    simp [D, trip, FreeOCP.Tracking.reference]
  · intro j t ht
    change (1 : ℝ) ∈ D.high () t (1 * t)
    rw [row, one_mul]
    exact ⟨by norm_num, add_nonneg zero_le_one ht.1⟩
  intro t ht
  change 2 * (1 * t - 1) * 1 + (1 * t - 1) ^ 2 ≤ 0
  have ht' : t ∈ Icc (0 : ℝ) 1 := ht
  nlinarith only [mul_nonneg (sub_nonneg.mpr ht'.2) (add_nonneg ht'.1 zero_le_one)]

/-- Safety applies to every feasible execution, even if its tracking error is nonzero. -/
theorem safe {p : Plan ℝ ℝ} (h : D.Feasible p) : ∀ t ∈ Icc 0 p.T, 0 ≤ p.x t := by
  refine h.safe_of_hocbf () (m := 1) (by decide) (fun _ ↦ id) (fun _ ↦ id)
    (fun _ _ ↦ (add_zero _).symm) (fun _ _ _ hu ↦ hu) ?_ ?_ ?_ (fun _ _ _ hr ↦ hr.le)
  · intro i hi
    obtain rfl : i = 0 := by omega
    exact le_refl (0 : ℝ)
  · intro i hi t _
    obtain rfl : i = 0 := by omega
    exact differentiableAt_snd
  · intro i hi
    omega

/-- Exact feedback tracking gives x' - 1 = -(x - t). The negative squared
position error therefore cannot decrease from its initial value of zero. -/
theorem follows {p : Plan ℝ ℝ} (h : D.IsOptimal p)
    (hc : ContinuousOn (D.error p) (Icc 0 1)) :
    ∀ t ∈ Icc 0 p.T, p.x t = t ∧ p.u t = 1 := by
  have he : ∀ t ∈ Icc 0 p.T, p.u t = 1 + (t - p.x t) := by
    rw [h.1.horizon]
    intro t ht
    rw [← reference]
    exact h.exact_of_continuous hc replay.2.1
      (fun s _ ↦ by simp [D, trip, FreeOCP.Tracking.reference]) t ht
  have hd (t : ℝ) (ht : t ∈ Icc 0 p.T) :
      HasDerivWithinAt (fun s ↦ -((p.x s - s) ^ 2)) (-(2 * (p.x t - t) * (p.u t - 1)))
        (Icc 0 p.T) t := by
    have dx : HasDerivWithinAt p.x (p.u t) (Icc 0 p.T) t := by
      simpa [FreeOCP.Tracking.field, D, P, model, closedLoop] using h.1.solution t ht
    simpa using! ((dx.sub (hasDerivAt_id' t).hasDerivWithinAt).pow 2).neg
  have h₀ : p.x 0 = 0 := h.1.start
  have hs := nonneg_of_deriv_nonneg_of_neg (by simp [h₀]) hd (by
    intro t ht _
    rw [he t ht]
    nlinarith only [sq_nonneg (p.x t - t)])
  intro t ht
  have hx := sub_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (neg_nonneg.mp (hs t ht)) (sq_nonneg _)))
  exact ⟨hx, by rw [he t ht, hx, sub_self, add_zero]⟩

/-- This transfer uses the actual feedback law and the nominal dynamics. -/
theorem planning_of_tracking {p : Plan ℝ ℝ} (h : D.IsOptimal p)
    (hc : ContinuousOn (D.error p) (Icc 0 1)) : P.IsOptimal 1 p := by
  have ht : p.T = 1 := h.1.horizon
  have hp : 0 ≤ p.T := ht.symm ▸ zero_le_one
  have same := follows h hc
  refine (h.1.planning_optimal_iff optimal).mpr ⟨h.1.valid_iff.mpr
    ⟨fun _ _ ↦ rfl, fun _ ↦ safe h.1, ?_, ?_⟩, ?_⟩
  · exact (same _ (right_mem_Icc.mpr hp)).1.trans ht
  · exact OptimalControl.sq_intervalIntegrable hp
      ((continuousOn_const (c := (1 : ℝ))).congr fun t hₜ ↦ (same t hₜ).2)
  · change (∫ t in (0 : ℝ)..p.T, p.u t ^ 2) = ∫ _ in (0 : ℝ)..D.plan.T, (1 : ℝ) ^ 2
    rw [← h.1.horizon]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hp]
    exact fun t hₜ ↦ congrArg (· ^ 2) (same t hₜ).2

end

end IntegralDemo.FreeReference
