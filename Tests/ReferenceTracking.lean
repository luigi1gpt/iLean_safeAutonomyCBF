module

import ILeanSafeAutonomyCBF.OptimalControl.ReferenceTracking
import ILeanSafeAutonomyCBF.Feasibility.HighOrder
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum

/-! # Reference tracking of a unit displacement (§8.1)

The integrator has input box [0,2], state box [0,1] and barrier b(x) = x.
At unit speed the running cost (u − 1)² vanishes. A faster plan beats this
reference at time weight two, while exact replay still minimizes (8.8).
A second execution uses a unit disturbance and an error-dependent reference.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

namespace ReferenceTracking

noncomputable section

def model : ControlAffineSystem ℝ ℝ where
  f _ := 0
  g _ := ContinuousLinearMap.id ℝ ℝ
  inputs := (InputBox.scalar 0 2).inputs
  closed_inputs := InputBox.isClosed_inputs _
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def P : FreeOCP ℝ ℝ Unit Unit Unit where
  sys := model
  box := InputBox.scalar 0 2
  inputs_eq := rfl
  states := InputBox.scalar 0 1
  X := Icc 0 1
  t₀ := 0
  initial := 0
  target := 1
  b _ := id
  smooth _ := contDiff_id
  C _ u _ := (u - 1) ^ 2
  nonneg _ _ _ := sq_nonneg _

def plan : Plan ℝ ℝ := ⟨1, id, fun _ ↦ 1⟩

def row (j : Unit) (t x : ℝ) : Set ℝ :=
  P.sys.hocbfInputs (P.b j ∘ Prod.snd) (fun _ ↦ id) 1 (t, x)

theorem accepts_one (j : Unit) (t : ℝ) (ht : t ∈ Icc P.t₀ plan.T) :
    1 ∈ row j t t := by
  rw [row, hocbfInputs_eq_safeInputs_last]
  refine ⟨InputBox.mem_scalar.mpr (by norm_num), ?_⟩
  change 0 ≤ model.cbfValue id id t 1
  simpa [cbfValue, lieF, lieG, model] using add_nonneg zero_le_one (show 0 ≤ t from ht.1)

theorem valid : P.Valid plan := by
  refine ⟨⟨⟨one_pos, rfl, ?_, fun _ _ ↦ InputBox.mem_scalar.mpr (by norm_num [plan]),
    fun _ ht ↦ ht, fun _ ht ↦ InputBox.mem_scalar.mpr ht, fun _ _ ht ↦ ht.1⟩, rfl⟩,
    intervalIntegrable_const (c := ((1 : ℝ) - 1) ^ 2)⟩
  intro t _
  simpa [closedLoop, P, model, plan] using (hasDerivAt_id t).hasDerivWithinAt (s := Icc 0 1)

def replay : P.Tracking where
  plan := plan
  time := one_pos
  high := row

theorem exact_replay : replay.cost plan = 0 ∧ replay.IsOptimal plan :=
  replay.optimal_replay valid.1.toAdmissible (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    accepts_one (fun _ _ ↦ mem_univ _)

theorem optimal_zero_weight : P.IsOptimal 0 plan := by
  refine ⟨valid, fun q hq ↦ ?_⟩
  have hq' : 0 ≤ P.effort q := intervalIntegral.integral_nonneg_of_forall hq.1.time.le
    (fun _ ↦ P.nonneg _ _ _)
  have he : P.effort plan = 0 := by simp [FreeOCP.effort, P, plan]
  simpa [FreeOCP.cost, he] using hq'

theorem recovered_optimum : P.IsOptimal 0 plan := by
  have hf := exact_replay.2.1
  apply (hf.planning_optimal_iff optimal_zero_weight).mpr
  exact ⟨hf.valid_iff.mpr ⟨hf.nominal_iff.mp valid.1.solution, valid.1.safe,
    valid.1.terminal, valid.2⟩, rfl⟩

def fast : Plan ℝ ℝ := ⟨1 / 2, fun t ↦ 2 * t, fun _ ↦ 2⟩

theorem fast_valid : P.Valid fast := by
  have hx (t : ℝ) (ht : t ∈ Icc P.t₀ fast.T) : 2 * t ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (by norm_num) ht.1, (mul_le_mul_of_nonneg_left ht.2
      (show (0 : ℝ) ≤ 2 by norm_num)).trans_eq (by norm_num [fast])⟩
  refine ⟨⟨⟨by norm_num [P, fast], mul_zero _, ?_, fun _ _ ↦ InputBox.mem_scalar.mpr
    (by norm_num [fast]), hx, fun t ht ↦ InputBox.mem_scalar.mpr (hx t ht),
    fun _ t ht ↦ (hx t ht).1⟩, by norm_num [fast, P]⟩,
    intervalIntegrable_const (c := ((2 : ℝ) - 1) ^ 2)⟩
  intro t _
  simpa [closedLoop, P, model, fast] using
    ((hasDerivAt_id' t).const_mul 2).hasDerivWithinAt (s := Icc 0 fast.T)

/-- The same accepted reference has tracking cost zero but loses in (8.1). -/
theorem different_optima :
    replay.IsOptimal plan ∧ P.Valid plan ∧ P.cost 2 fast < P.cost 2 plan ∧
      ¬ P.IsOptimal 2 plan := by
  have h : P.cost 2 fast < P.cost 2 plan := by
    norm_num [FreeOCP.cost, FreeOCP.effort, P, plan, fast, intervalIntegral.integral_const]
  exact ⟨exact_replay.2, valid, h, fun ho ↦ h.not_ge (ho.2 fast fast_valid)⟩

theorem wrong_horizon : ¬ replay.Feasible fast := by
  intro h
  have he := h.horizon
  norm_num [replay, plan, fast] at he

/-- With w = 1 the effective input is u + 1. For V = (x − t)² the CLF row
uses the actual error derivative (u + 1) − 1. -/
def disturbed : P.Tracking where
  plan := plan
  time := one_pos
  w _ := 1
  h u x y := u - 1 + (x - y)
  high j t x := {u | u + 1 ∈ row j t x}
  clf t x := {u | 2 * (x - t) * u + (x - t) ^ 2 ≤ 0}

def run : Plan ℝ ℝ := ⟨1, id, fun _ ↦ 0⟩

theorem actual : disturbed.Feasible run := by
  refine ⟨rfl, rfl, ?_, fun _ _ ↦ InputBox.mem_scalar.mpr (by norm_num [run]), fun _ ht ↦ ht,
    fun _ ht ↦ InputBox.mem_scalar.mpr ht, ?_, ?_⟩
  · intro t _
    simpa [FreeOCP.Tracking.field, disturbed, run, P, closedLoop, model] using
      (hasDerivAt_id t).hasDerivWithinAt (s := Icc 0 1)
  · intro j t ht
    change (0 : ℝ) + 1 ∈ row j t t
    rw [zero_add]
    exact accepts_one j t ht
  · intro t _
    simp [disturbed, run]

theorem physical_safety (j : Unit) :
    ∀ t ∈ Icc P.t₀ run.T, 0 ≤ P.b j (run.x t) := by
  refine actual.safe_of_hocbf j (m := 1) (by decide) (fun _ ↦ id) (fun _ u ↦ u + 1)
    (fun _ _ ↦ rfl) (fun _ _ _ hu ↦ hu) ?_ ?_ ?_ (fun _ _ _ hr ↦ hr.le)
  · intro i hi
    obtain rfl : i = 0 := by omega
    exact le_refl (0 : ℝ)
  · intro i hi t _
    obtain rfl : i = 0 := by omega
    exact differentiableAt_snd
  · intro i hi
    omega

theorem actual_exact (t : ℝ) (_ : t ∈ Icc P.t₀ disturbed.plan.T) :
    run.u t = disturbed.reference t (run.x t) := by
  simp [FreeOCP.Tracking.reference, disturbed, plan, run]

theorem actual_optimal : disturbed.cost run = 0 ∧ disturbed.IsOptimal run :=
  actual.optimal_of_exact actual_exact

theorem actual_not_nominal : ¬ P.Valid run := by
  intro h
  exact one_ne_zero ((actual.valid_iff.mp h).1 0 (left_mem_Icc.mpr zero_le_one))

theorem exact_at_endpoint : run.u 1 = disturbed.reference 1 (run.x 1) := by
  have hc : ContinuousOn (disturbed.error run) (Icc P.t₀ disturbed.plan.T) := by
    exact (continuousOn_const (c := (0 : ℝ))).congr
      fun t ht ↦ sub_eq_zero.mpr (actual_exact t ht)
  have hz := le_antisymm actual_optimal.1.le (disturbed.cost_nonneg run)
  have he := (FreeOCP.Tracking.cost_eq_zero_iff hc).mp hz
  exact actual_optimal.2.exact_of_continuous hc actual he 1 (right_mem_Icc.mpr zero_le_one)

/-- The third argument of the feedback law is each candidate's actual state. -/
theorem feedback_changes : disturbed.reference 1 0 = 1 ∧ disturbed.reference 1 1 = 0 := by
  norm_num [FreeOCP.Tracking.reference, disturbed, plan]

end

end ReferenceTracking
