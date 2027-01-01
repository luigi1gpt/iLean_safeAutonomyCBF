module

import ILeanSafeAutonomyCBF
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # A disturbed recovery and a switch back to the safety controller

At the restart the physical state is −1. The supplied input reference is
1 and the state target is the boundary 0. We make no assumption of a safe
plan from this violated initial state. Both soft and hard budgets are 1/4.
The actual disturbance is −1/4, giving a sharp recovery deadline of 4/3.
After the first hit the input drops to 1/4 and the state stays at 0.
-/

open Set MeasureTheory SafeAutonomyCBF SafeAutonomyCBF.FreeOCP
open SafeAutonomyCBF.FreeOCP.Tracking SafeAutonomyCBF.Recovery

namespace IntegralDemo.FirstOrderRecovery

noncomputable section

def plant : FreeOCP ℝ ℝ Unit Unit Unit where
  sys := {
    f := fun _ ↦ 0
    g := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    inputs := (InputBox.scalar 0 1).inputs
    closed_inputs := InputBox.isClosed_inputs _
    drift_lip := (LipschitzWith.const _).locallyLipschitz
    gain_lip := (LipschitzWith.const _).locallyLipschitz }
  box := InputBox.scalar 0 1
  inputs_eq := rfl
  states := InputBox.scalar (-2) 2
  X := univ
  t₀ := 0
  initial := -1
  target := 0
  b _ := id
  smooth _ := contDiff_id
  C _ u _ := (u - 1) ^ 2
  nonneg _ _ _ := sq_nonneg _

def ref : plant.Tracking where
  plan := ⟨4 / 3, fun _ ↦ 0, fun _ ↦ 1⟩
  time := by norm_num [plant]
  w _ := -1 / 4
  high _ := plant.hardInputs HardSpec.unitLinear (1 / 4)

def spec : OCBFSpec ℝ Unit Unit where
  rows := HardSpec.unitLinear
  output := ContinuousLinearMap.id ℝ ℝ
  target _ := 0
  rate := 1
  rate_pos := one_pos
  weight := 1
  nonneg := zero_le_one
  softBudget _ := 1 / 4
  hardBudget _ := 1 / 4

def path : Plan ℝ ℝ := ⟨4 / 3, fun t ↦ 3 / 4 * t - 1, fun _ ↦ 1⟩

abbrev j : HardRow Unit Unit := .inl ()

abbrev Q (t x : ℝ) := ref.recoveryQP spec j 1 t x

theorem degree : plant.sys.HasRelativeDegreeOn (plant.hardBarrier j) univ 1 := by
  refine ControlAffineSystem.hasRelativeDegreeOn_one_iff.mpr
    ⟨univ_nonempty, fun _ _ ↦ differentiableAt_id, ?_⟩
  intro x _ h
  have hh := DFunLike.congr_fun h 1
  change fderiv ℝ id x (1 : ℝ) = 0 at hh
  simp at hh

theorem rate (t x u : ℝ) : (Q t x).rate u = u := by
  change fderiv ℝ id x (0 + u) = u
  simp

theorem bounds {t : ℝ} (ht : t ∈ Icc plant.t₀ path.T) : path.x t ∈ Icc (-1 : ℝ) 0 := by
  change t ∈ Icc (0 : ℝ) (4 / 3) at ht
  simp only [path]
  constructor <;> linarith [ht.1, ht.2]

theorem other_rows {x u : ℝ} (hx : x ∈ Icc (-1 : ℝ) 0) (hu : u ∈ Icc (1 / 4 : ℝ) 1)
    (t : ℝ) (i : HardRow Unit Unit) (hne : i ≠ j) : u ∈ (hardRow plant spec t x i).inputs := by
  rw [hardRow_iff]
  change ‖plant.hardGradient HardSpec.unitLinear i t x‖ * (1 / 4) ≤
    plant.hardValue HardSpec.unitLinear i t x u
  rw [plant.hardValue_unitLinear, plant.hardGradient_unitLinear]
  have hd := hasFDerivAt_id (𝕜 := ℝ) x
  rcases i with _ | _ | _
  · exact (hne rfl).elim
  · change ‖fderiv ℝ (fun y : ℝ ↦ 2 - y) x‖ * (1 / 4) ≤
      fderiv ℝ (fun y : ℝ ↦ 2 - y) x (0 + u) + (2 - x)
    erw [(hd.const_sub 2).fderiv]
    simp [ContinuousLinearMap.norm_id]
    linarith [hx.2, hu.2]
  · change ‖fderiv ℝ (fun y : ℝ ↦ y - -2) x‖ * (1 / 4) ≤
      fderiv ℝ (fun y : ℝ ↦ y - -2) x (0 + u) + (x - -2)
    erw [(hd.sub_const (-2)).fderiv]
    simp [ContinuousLinearMap.norm_id]
    linarith [hx.1, hu.1]

theorem soft {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 0) (t : ℝ) :
    (ref.ocbf spec t x).residual 1 ≤ 0 := by
  rw [ocbf_residual]
  simp [MovingTarget.nominal, MovingTarget.error, plant, spec, abs_of_nonpos hx.2]
  nlinarith [hx.2, mul_nonpos_of_nonpos_of_nonneg hx.2 (sub_nonneg.mpr hx.1)]

theorem feasible (t : ℝ) (ht : t ∈ Icc plant.t₀ path.T) :
    (Q t (path.x t)).Feasible ((1, 0), 1) := by
  rw [Q, recovery_feasible_iff]
  exact ⟨⟨InputBox.mem_scalar.mpr ⟨zero_le_one, le_rfl⟩,
    other_rows (bounds ht) (by norm_num) t⟩, soft (bounds ht) t, one_pos, (rate ..).ge⟩

theorem canonical (t : ℝ) (ht : t ∈ Icc plant.t₀ path.T) :
    (Q t (path.x t)).canonical 1 = ((1, 0), 1) := by
  have hs : (Q t (path.x t)).base.bestSlack 1 = 0 := max_eq_left (soft (bounds ht) t)
  rw [Program.canonical, hs, rate]

theorem point_optimal (t : ℝ) (ht : t ∈ Icc plant.t₀ path.T) :
    (Q t (path.x t)).IsOptimal ((1, 0), 1) := by
  let q := Q t (path.x t)
  have hcan : q.canonical 1 = ((1, 0), 1) := canonical t ht
  have hp : (1 : ℝ) ∈ q.positive := (q.canonical_iff 1).mp (hcan.symm ▸ feasible t ht)
  rw [← hcan, q.reward_gap_iff zero_le_one hp]
  intro v hv
  have hle : v ≤ 1 := (InputBox.mem_scalar.mp hv.1.1).2
  have hsl : q.base.bestSlack 1 = 0 := max_eq_left (soft (bounds ht) t)
  have hz : q.base.reducedCost 1 = 0 := by
    change ‖(1 : ℝ) - 1‖ ^ 2 + 1 * q.base.bestSlack 1 ^ 2 = 0
    simp [hsl]
  rw [hz, sub_zero, rate, rate]
  change 1 * (v - 1) ≤ ‖v - 1‖ ^ 2 + 1 * q.base.bestSlack v ^ 2
  rw [one_mul, one_mul]
  exact (sub_nonpos.mpr hle).trans (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem saturation (t : ℝ) (ht : t ∈ Icc plant.t₀ path.T) :
    (1 : ℝ) = (Q t (path.x t)).rate 1 :=
  (point_optimal t ht).saturates one_pos

theorem guarded (t : ℝ) (ht : t ∈ Icc plant.t₀ path.T) :
    ∃ z, (Q t (path.x t)).GuardedOptimal 1 z :=
  ref.recovery_guarded_optimum spec j 1 t _ (InputBox.isCompact_scalar 0 1)
    one_pos one_pos ⟨_, feasible t ht, le_rfl⟩

theorem execution : ref.Execution path := by
  refine ⟨rfl, by norm_num [plant, path], ?_⟩
  intro t _
  change HasDerivWithinAt (fun s : ℝ ↦ 3 / 4 * s - 1) (0 + 1 + -1 / 4)
    (Icc (0 : ℝ) (4 / 3)) t
  have h := (((hasDerivAt_id' t).const_mul (3 / 4)).sub_const 1)
  convert h.hasDerivWithinAt using 1
  norm_num

theorem valid : ref.ValidRecovery spec j 1 path 0 (fun _ ↦ 1) := by
  refine ⟨execution, fun _ _ ↦ mem_univ _, feasible, ?_, ?_, intervalIntegrable_const, ?_⟩
  · exact intervalIntegrable_const (c := ‖(1 : ℝ) - 1‖ ^ 2)
  · exact intervalIntegrable_const (c := (0 : ℝ) ^ 2)
  · simp_rw [show ∀ t, (ref.recoveryQP spec j 1 t (path.x t)).rate (path.u t) = 1 from
      fun t ↦ rate t (path.x t) 1]
    exact intervalIntegrable_const

theorem stage (t x : ℝ) : (Q t x).cost ((1, 0), 1) = -1 := by
  change (‖(1 : ℝ) - 1‖ ^ 2 + 1 * 0 ^ 2) - 1 * 1 = -1
  norm_num

theorem total : ref.recoveryCost spec 1 path 0 (fun _ ↦ 1) = -4 / 3 := by
  rw [valid.integral]
  change (∫ t in (0 : ℝ)..4 / 3, (Q t (path.x t)).cost ((1, 0), 1)) = -4 / 3
  simp_rw [stage]
  norm_num

theorem global : ref.RecoveryOptimal spec j 1 path 0 (fun _ ↦ 1) := by
  apply valid.optimal_of_max_growth one_pos
  · simp [jointCost, path, Tracking.reference, ref]
  intro q η r hq
  refine hq.nominal_upper.trans (intervalIntegral.integral_mono_on ref.time.le hq.nominal
    intervalIntegrable_const ?_)
  intro t ht
  have hu := (hq.rows t (hq.execution.horizon.symm ▸ ht)).1.1.1
  exact (rate t (q.x t) (q.u t)).le.trans (InputBox.mem_scalar.mp hu).2

theorem negative : plant.hardBarrier j (path.x plant.t₀) < 0 := by
  change 3 / 4 * (0 : ℝ) - 1 < 0
  norm_num

theorem deadline :
    plant.t₀ + (-plant.hardBarrier j (path.x plant.t₀)) / (3 / 4) = path.T := by
  change (0 : ℝ) + (-(3 / 4 * 0 - 1)) / (3 / 4) = 4 / 3
  norm_num

theorem speed (t : ℝ) : actual plant.sys (plant.hardBarrier j) (path.x t)
    (path.u t) (ref.w t) = 3 / 4 := by
  change fderiv ℝ id (path.x t) (0 + 1) + fderiv ℝ id (path.x t) (-1 / 4) = 3 / 4
  norm_num

theorem physical_trace : Evolves path.x (fun _ ↦ 3 / 4) 0 path.T := by
  intro t ht
  rw [← speed t]
  exact valid.evolves t ht

theorem growth_budget :
    ∃ s ∈ Icc plant.t₀ path.T, plant.hardBarrier j (path.x s) = 0 ∧
      ∀ t ∈ Ico plant.t₀ s, plant.hardBarrier j (path.x t) < 0 := by
  refine valid.hit_of_integral (r := fun _ ↦ 3 / 4) negative ?_ intervalIntegrable_const
    ?_ (right_mem_Icc.mpr ref.time.le) ?_
  · change IntervalIntegrable (fun s ↦ fderiv ℝ id (path.x s) (-1 / 4)) volume 0 (4 / 3)
    simp
  · intro t _ _
    change 3 / 4 ≤ 1 + fderiv ℝ id (path.x t) (-1 / 4)
    norm_num
  · change -(3 / 4 * (0 : ℝ) - 1) ≤ ∫ _ in (0 : ℝ)..4 / 3, (3 / 4 : ℝ)
    norm_num

theorem first_hit : path.x (4 / 3) = 0 ∧ ∀ t ∈ Ico (0 : ℝ) (4 / 3), path.x t < 0 := by
  have hc := valid.crossing_of_ball (W := fun _ ↦ 1 / 4)
    (by norm_num : (0 : ℝ) < 3 / 4) negative
    (fun _ _ ↦ by norm_num [ref]) (fun t _ ↦ by
      change 3 / 4 + ‖fderiv ℝ id (path.x t)‖ * (1 / 4) ≤ 1
      norm_num [ContinuousLinearMap.norm_id]) deadline.le
  obtain ⟨s, _, hzero, hbefore, _⟩ := hc
  change 3 / 4 * s - 1 = 0 at hzero
  obtain rfl : s = 4 / 3 := by linarith
  exact ⟨hzero, hbefore⟩

def hold (_ : ℝ) : ℝ := 0
def feedback (_ : ℝ × ℝ) : ℝ := 1 / 4
def noise := {w : ℝ | ‖w‖ ≤ 1 / 4}

theorem continuation (T : ℝ) : IsSolutionOn (fun q ↦ plant.sys.closedLoop feedback q +
    ref.w q.1) hold (Icc path.T T) := by
  intro t _
  change HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) (0 + 1 / 4 + -1 / 4) (Icc path.T T) t
  rw [show (0 : ℝ) + 1 / 4 + -1 / 4 = 0 by norm_num]
  exact (hasDerivAt_const _ _).hasDerivWithinAt

theorem barrier : RobustLower plant.sys (plant.hardBarrier j) 0 (1 / 4) noise 0 := by
  apply (robustLower_ball_iff _ _ _ _ _ (by norm_num : (0 : ℝ) ≤ 1 / 4)).mpr
  change 0 + ‖fderiv ℝ id (0 : ℝ)‖ * (1 / 4) ≤ fderiv ℝ id (0 : ℝ) (0 + 1 / 4)
  norm_num [ContinuousLinearMap.norm_id]

/-- The new input and zero slack satisfy the ordinary joint controller.
No optimality of the post-recovery decision is claimed. -/
theorem restored (t : ℝ) : (ref.ocbf spec t 0).Feasible (1 / 4, 0) := by
  rw [PointProblem.Feasible, ocbf_hard, ocbf_residual]
  refine ⟨⟨InputBox.mem_scalar.mpr (by norm_num), fun i ↦ ?_⟩, ?_⟩
  · by_cases he : i = j
    · subst i
      change ‖plant.hardGradient HardSpec.unitLinear j t 0‖ * (1 / 4) ≤
        plant.hardValue HardSpec.unitLinear j t 0 (1 / 4)
      rw [hardGradient_unitLinear, hardValue_unitLinear]
      change ‖fderiv ℝ id (0 : ℝ)‖ * (1 / 4) ≤ fderiv ℝ id (0 : ℝ) (0 + 1 / 4) + 0
      norm_num [ContinuousLinearMap.norm_id]
    · exact (hardRow_iff ..).mp (other_rows (by norm_num) (by norm_num) t i he)
  · simp [MovingTarget.error, spec]

theorem safe (T : ℝ) : ∀ t ∈ Icc path.T T, 0 ≤ plant.hardBarrier j (hold t) := by
  refine valid.safe_after (k := feedback) (v := ref.w) (W := fun _ ↦ noise) (α := id)
    (by norm_num : (0 : ℝ) < 3 / 4) negative ?_ deadline.le (continuation T) first_hit.1.symm
    (fun _ hy ↦ hy.le) (fun _ _ ↦ by norm_num [noise, ref]) ?_
  · intro t _
    change 3 / 4 ≤ 1 + fderiv ℝ id (path.x t) (-1 / 4)
    norm_num
  · intro t _
    change RobustLower plant.sys (plant.hardBarrier j) 0 (1 / 4) noise (-0)
    rw [neg_zero]
    exact barrier

end

end IntegralDemo.FirstOrderRecovery
