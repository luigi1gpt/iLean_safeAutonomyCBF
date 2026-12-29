module

import all Tests.Counterexamples.VectorTrigger
import all Tests.Counterexamples.RobustVectorTrigger
import ILeanSafeAutonomyCBF.EventDriven.Program
import ILeanSafeAutonomyCBF.HOCBF.Book
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A family of held trajectories with an exact safety deadline

Vary the plant in counterexample 147 while keeping its model, reset, box,
robust row and command fixed. The rate error reaches the first face halfway
to the second zero of the barrier.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven
open Counterexamples.VectorTrigger (State coord y)
open Counterexamples.RobustVectorTrigger (model model_field model_deriv C certificate R row_value)

namespace DelayedPlant

noncomputable section

def plant (k : ℝ) : ControlAffineSystem State ℝ where
  f z := (-2 * k * z.2 - (k * z.2) ^ 2, 0)
  g z := (ContinuousLinearMap.id ℝ ℝ).smulRight (1 + (k * z.2) ^ 2, 1)
  inputs := Icc (-2) 2
  closed_inputs := isClosed_Icc
  drift_lip := by
    apply ContDiff.locallyLipschitz (𝕂 := ℝ)
    fun_prop
  gain_lip := by
    have h : ContDiff ℝ 1 (fun z : State ↦ (1 + (k * z.2) ^ 2, (1 : ℝ))) := by fun_prop
    let L := ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ State (ContinuousLinearMap.id ℝ ℝ)
    exact (L.contDiff.comp h).locallyLipschitz

theorem plant_field (k : ℝ) (z : State) (u : ℝ) :
    field (plant k) z u = (u - 2 * k * z.2 + (u - 1) * k ^ 2 * z.2 ^ 2, u) := by
  apply Prod.ext
  · change -2 * k * z.2 - (k * z.2) ^ 2 + u * (1 + (k * z.2) ^ 2) = _
    dsimp
    ring
  · change 0 + u * 1 = u
    ring

theorem plant_degree (k : ℝ) (i : Bool) :
    (plant k).HasRelativeDegreeOn (coord i) univ 1 := by
  refine hasRelativeDegreeOn_one_iff.mpr
    ⟨univ_nonempty, fun z _ ↦ (coord i).differentiableAt, ?_⟩
  intro z _ h
  rw [lieG, (coord i).hasFDerivAt.fderiv] at h
  have hu := DFunLike.congr_fun h 1
  cases i
  · change 1 * (1 + (k * z.2) ^ 2) = 0 at hu
    nlinarith [sq_nonneg (k * z.2)]
  · change (1 : ℝ) * 1 = 0 at hu
    norm_num at hu

theorem coordinates (k : ℝ) :
    CoordinatesMatch (field (plant k)) model coord univ univ (fun _ ↦ 1) :=
  ⟨⟨inferInstance, inferInstance, Counterexamples.VectorTrigger.coordinates.1.basis,
    fun i ↦ hasInputDegreeOn_field_iff.mpr (plant_degree k i)⟩,
    Counterexamples.RobustVectorTrigger.both_coordinates.2⟩

theorem matched (k : ℝ) : MatchesOutput (field (plant k)) model C.b univ univ 1 :=
  (coordinates k).output false

/-- The admissible command 2 gives first velocity 1 + (k z₂ − 1)² everywhere. -/
theorem plant_hocbf (k : ℝ) :
    (plant k).IsHOCBFWith (C.b ∘ Prod.snd) (fun _ ↦ id) 1 0 := by
  apply certificate (plant k) (plant_degree k false) (by change (2 : ℝ) ∈ Icc (-2) 2; norm_num)
  intro z
  rw [plant_field]
  dsimp
  nlinarith [sq_nonneg (k * z.2 - 1)]

def x (k t : ℝ) : State := (t - k * t ^ 2, t)

def mon (k : ℝ) : Monitor Bool :=
  observe C.c (field (plant k)) model (x k) y 1 0 C.w C.v C.s

theorem x_initial (k : ℝ) : x k 0 = 0 := by simp [x]

theorem x_one : x 1 = Counterexamples.VectorTrigger.x := by
  funext t
  simp [x, Counterexamples.VectorTrigger.x]

theorem field_one : field (plant 1) = field Counterexamples.RobustVectorTrigger.plant := by
  funext z u
  rw [plant_field, Counterexamples.RobustVectorTrigger.plant_field]
  simp

theorem mon_one : mon 1 = Counterexamples.VectorTrigger.M := by
  rw [mon, field_one, x_one]
  exact Counterexamples.RobustVectorTrigger.actual_monitor

theorem x_deriv (k t : ℝ) : HasDerivAt (x k) (field (plant k) (x k t) 1) t := by
  have h := hasDerivAt_id' t
  have hd : HasDerivAt (fun s : ℝ ↦ s - k * s ^ 2) (1 - 2 * k * t) t := by
    simpa only [sq, one_mul, mul_one, show k * (t + t) = 2 * k * t by ring]
      using h.fun_sub ((h.fun_mul h).const_mul k)
  rw [plant_field, sub_self, zero_mul, zero_mul, add_zero]
  exact hd.prodMk h

theorem run (k : ℝ) (T : Set ℝ) :
    IsJointRunOn (field (plant k)) model (fun _ ↦ 1) (x k) y T :=
  ⟨fun _ _ ↦ Counterexamples.RobustVectorTrigger.minimum_effort.1,
    fun t _ ↦ (x_deriv k t).hasDerivWithinAt, fun t _ ↦ (model_deriv t).hasDerivWithinAt⟩

theorem regular (k : ℝ) (T : Set ℝ) : (mon k).Regular T := by
  apply regular_observe (run k T)
  simp only [plant_field, x]
  fun_prop

theorem error_rate (k t : ℝ) :
    errorRate (field (plant k)) model (x k t) (y t) 1 = (-2 * k * t, 0) := by
  rw [errorRate, plant_field, model_field]
  apply Prod.ext <;> simp [x]

theorem error_deriv (k t : ℝ) : deriv (stateError (x k) y) t = (-2 * k * t, 0) :=
  ((x_deriv k t).fun_sub (model_deriv t)).deriv.trans (error_rate k t)

theorem e0 (k t : ℝ) : (mon k).e t false = -(k * t ^ 2) := by
  change t - k * t ^ 2 - t = _
  ring

theorem e1 (k t : ℝ) : (mon k).e t true = 0 := sub_self t

theorem de0 (k t : ℝ) : (mon k).de t false = -2 * k * t := by
  simp only [mon, observe, error_rate]
  rfl

theorem de1 (k t : ℝ) : (mon k).de t true = 0 := by
  simp only [mon, observe, error_rate]
  rfl

theorem shift (k t : ℝ) (i : Bool) : (mon k).shift t i = t := by
  cases i <;> exact sub_zero t

theorem start (k : ℝ) : (mon k).Inside 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro (_ | _) <;>
    simp only [e0, e1, de0, de1, shift] <;>
    norm_num [mon, observe, C, Counterexamples.VectorTrigger.M]

variable {k t δ : ℝ}

theorem contact (hk : 1 ≤ k) :
    |(mon k).de (1 / (2 * k)) false| = (mon k).v false := by
  have hp : 0 < 2 * k := mul_pos zero_lt_two (zero_lt_one.trans_le hk)
  rw [de0, neg_mul, neg_mul, abs_neg, mul_one_div_cancel hp.ne', abs_one]
  rfl

theorem inside (hk : 1 ≤ k) (ht : t ∈ Ico (0 : ℝ) (1 / (2 * k))) :
    (mon k).Inside t := by
  have hp : 0 < k := zero_lt_one.trans_le hk
  have hd := (lt_div_iff₀ (mul_pos zero_lt_two hp)).mp ht.2
  have hkt : t ≤ k * t := le_mul_of_one_le_left ht.1 hk
  have ht1 : t < 1 := by linarith [ht.1]
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | _)
    · rw [e0, abs_neg, abs_of_nonneg (mul_nonneg hp.le (sq_nonneg t))]
      change k * t ^ 2 < 1
      nlinarith [mul_le_mul_of_nonneg_left ht1.le (mul_nonneg hp.le ht.1)]
    · rw [e1, abs_zero]
      exact zero_lt_one
  · rintro (_ | _)
    · rw [de0, neg_mul, neg_mul, abs_neg,
        abs_of_nonneg (mul_nonneg (mul_pos zero_lt_two hp).le ht.1)]
      change 2 * k * t < 1
      linarith
    · rw [de1, abs_zero]
      exact zero_lt_one
  · intro i
    rw [shift, abs_of_nonneg ht.1]
    exact ht1.trans one_lt_two

/-- This is the first contact among all six components. -/
theorem first (hk : 1 ≤ k) : FirstAfter (mon k).Hit 0 (1 / (2 * k)) :=
  ⟨div_pos one_pos (mul_pos zero_lt_two (zero_lt_one.trans_le hk)),
    Or.inr (Or.inl ⟨false, contact hk⟩), fun _ ht ↦ (inside hk ⟨ht.1.le, ht.2⟩).not_hit⟩

theorem within_iff (hk : 1 ≤ k) (ht : 0 ≤ t) : (mon k).Within t ↔ t ≤ 1 / (2 * k) := by
  constructor
  · intro h
    have hd := h.2.1 false
    rw [de0, neg_mul, neg_mul, abs_neg] at hd
    rw [le_div_iff₀ (mul_pos zero_lt_two (zero_lt_one.trans_le hk)), mul_comm]
    exact (le_abs_self _).trans hd
  · exact fun h ↦ (Monitor.bounds_until_first (regular k _) (start k) (first hk)).2 t ⟨ht, h⟩

theorem safe_iff (hk : 1 ≤ k) (ht : 0 ≤ t) : 0 ≤ C.b (x k t) ↔ t ≤ 1 / k := by
  rw [le_div_iff₀ (zero_lt_one.trans_le hk)]
  change 0 ≤ t - k * t ^ 2 ↔ _
  rcases ht.eq_or_lt with rfl | hp
  · simp
  rw [show t - k * t ^ 2 = t * (1 - t * k) by ring, mul_nonneg_iff_of_pos_left hp, sub_nonneg]

theorem twice (k : ℝ) : 1 / (2 * k) + 1 / (2 * k) = 1 / k := by
  rw [div_mul_eq_div_div_swap, add_halves]

/-- Safe through processing of the first event, including both endpoints. -/
theorem safe_delay_iff (hk : 1 ≤ k) (hδ : 0 ≤ δ) :
    (∀ t ∈ Icc (0 : ℝ) (1 / (2 * k) + δ), 0 ≤ C.b (x k t)) ↔ δ ≤ 1 / (2 * k) := by
  constructor
  · intro h
    have hp := add_nonneg (first hk).1.le hδ
    have hd := (safe_iff hk hp).mp (h _ (right_mem_Icc.mpr hp))
    rw [← twice k] at hd
    exact le_of_add_le_add_left hd
  · intro hd t ht
    exact (safe_iff hk ht.1).mpr (ht.2.trans ((add_le_add_right hd _).trans_eq (twice k)))

/-- Frozen QP at the common initial state and target, with unit slack weight. -/
def Q : Program State ℝ Unit where
  model := model
  y := 0
  target := 0
  ε := 1
  ε_pos := one_pos
  box := InputBox.scalar (-2) 2
  inputs_eq := Set.ext fun _ ↦ InputBox.mem_scalar.symm
  dir _ := 1
  R := R
  ordered _ := le_rfl
  p := 1
  p_pos := one_pos

theorem physical (u : Unit → ℝ) : command Q.dir u = u () := by
  simp [Q, command]

theorem row (u : Unit → ℝ) : Q.R.row u = u () - 1 := by
  have he : u = fun _ ↦ u () := funext fun i ↦ by cases i; rfl
  exact (congrArg R.row he).trans (row_value _)

/-- The product norm need not be Euclidean. Its square has zero derivative at zero. -/
theorem clf_deriv : HasFDerivAt (fun z : State ↦ ‖z - 0‖ ^ 2) (0 : State →L[ℝ] ℝ) 0 := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : State) hε] with z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  simpa [sq, abs_of_nonneg (norm_nonneg _)] using mul_le_mul_of_nonneg_right hz.le (norm_nonneg z)

theorem feasible_iff (u : Unit → ℝ) (d : ℝ) :
    Q.point.Feasible (u, d) ↔ u () ∈ Icc (1 : ℝ) 2 ∧ 0 ≤ d := by
  have hc : model.clfValue (fun z ↦ ‖z - 0‖ ^ 2) 1 0 (u ()) = 0 := by
    rw [clfValue, lieF, lieG, clf_deriv.fderiv]
    simp
  rw [Program.feasible_iff, physical, row, sub_nonneg]
  change u () ∈ Icc (-2 : ℝ) 2 ∧ 1 ≤ u () ∧
    model.clfValue (fun z ↦ ‖z - 0‖ ^ 2) 1 0 (u ()) ≤ d ↔ _
  rw [hc]
  exact ⟨fun h ↦ ⟨⟨h.2.1, h.1.2⟩, h.2.2⟩,
    fun h ↦ ⟨⟨le_trans (by norm_num : (-2 : ℝ) ≤ 1) h.1.1, h.1.2⟩, h.1.1, h.2⟩⟩

theorem cost (u : Unit → ℝ) (d : ℝ) : Q.point.cost (u, d) = u () ^ 2 + d ^ 2 := by
  change ‖command Q.dir u‖ ^ 2 + 1 * d ^ 2 = _
  rw [physical, Real.norm_eq_abs, sq_abs, one_mul]

theorem optimal : Q.point.IsOptimal (fun _ ↦ 1, 0) := by
  refine ⟨(feasible_iff _ _).mpr ⟨⟨le_rfl, one_le_two⟩, le_rfl⟩, ?_⟩
  rintro ⟨u, d⟩ hz
  rw [cost, cost, zero_pow (by decide : 2 ≠ 0)]
  exact add_le_add (pow_le_pow_left₀ zero_le_one ((feasible_iff _ _).mp hz).1.1 2) (sq_nonneg d)

theorem unique (z : (Unit → ℝ) × ℝ) :
    Q.point.IsOptimal z ↔ z = (fun _ ↦ 1, 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.symm ▸ optimal⟩
  obtain ⟨u, d⟩ := z
  have hu := ((feasible_iff _ _).mp h.1).1.1
  have hc := h.2 _ optimal.1
  rw [cost, cost] at hc
  change u () ^ 2 + d ^ 2 ≤ 1 ^ 2 + 0 ^ 2 at hc
  have he : u () = 1 := by nlinarith [sq_nonneg d]
  rw [he] at hc
  exact Prod.ext (funext fun i ↦ by cases i; exact he) (by change d = 0; nlinarith)

theorem command_eq_one {z : (Unit → ℝ) × ℝ} (h : Q.point.IsOptimal z) :
    command Q.dir z.1 = 1 := by rw [physical, (unique z).mp h]

end

end DelayedPlant
