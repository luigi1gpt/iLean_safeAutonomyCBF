module

import all Tests.Counterexamples.OptimalZenoModel
import all Tests.Counterexamples.OptimalZenoHold
import all Tests.Counterexamples.OptimalZenoQP
import all Tests.Counterexamples.AccumulatingSchedule
import ILeanSafeAutonomyCBF.EventDriven.Program
import ILeanSafeAutonomyCBF.EventDriven.Reset
import ILeanSafeAutonomyCBF.EventDriven.Dwell
import ILeanSafeAutonomyCBF.EventDriven.LowSequence
import ILeanSafeAutonomyCBF.SampledData.IntervalSafety
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Counterexample 154. Optimal frozen decisions and cumulative resets allow Zeno

The true and model states are bounded. The plant and every model have the
required coordinate and barrier degrees. Every event solves the Euclidean
CLF-slack problem with its exact robust row, then executes that solution.
The gain is allowed to change between holds. Each first contact is with
one component of the velocity-error box. This is neither a fixed-gain
counterexample nor an assertion about a full-horizon optimal control problem.
-/

open Set Filter SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven SafeAutonomyCBF.SampledData
open scoped Topology

namespace Counterexamples.OptimalZeno

noncomputable section


/-- Both state traces remain in one ball, also at the last observation of a hold. -/
theorem bounded (n : ℕ) {t : ℝ} (ht : t ∈ seg n) : ‖x t‖ < 5 ∧ ‖y n t‖ < 5 := by
  have hl := (tick_bounds n).1.trans ht.1
  have hr := ht.2.trans_lt (tick_bounds _).2
  have he := abs_le.mp ((err_bound n ht).trans ((duration_le n ht).trans (gap_bounds n).2))
  have hb (z : E) (hz : z 1 = t) (h : -(9 / 2) ≤ z 0 ∧ z 0 ≤ 9 / 2) : ‖z‖ < 5 := by
    have hv := EuclideanSpace.real_norm_sq_eq z
    rw [Fin.sum_univ_two, hz] at hv
    nlinarith [h.1, h.2]
  constructor
  · apply hb _ rfl
    change -(9 / 2) ≤ 4 * t ∧ 4 * t ≤ 9 / 2
    constructor <;> linarith
  · apply hb _ rfl
    change -(9 / 2) ≤ 4 * t - err n t ∧ 4 * t - err n t ≤ 9 / 2
    constructor <;> linarith [he.1, he.2]

theorem row_tight : R.row (fun _ ↦ 1) = 0 := by rw [row, sub_self]

/-- The local data use the very same model, command and envelope as the QP. -/
def piece (n : ℕ) : LowPiece (Fin 2) Unit (field plant) (coord 1)
    x (a n) (seg n) where
  y := y n
  A := model n
  C := C n
  α := id
  dir := dir
  u := fun _ ↦ 1
  R := R
  j := R.f + R.k + R.d
  D := univ
  out := rfl
  bound := (exact_bounds n).separate
  row := row_tight.ge
  zero := rfl
  center := (start n).symm
  degree := ((coordinates n).output 1).1
  plant := fun _ _ ↦ mem_univ _
  model := fun _ ht ↦ ⟨(tick_bounds n).1.trans ht.1, ht.2.trans (tick_bounds _).2.le⟩
  run := by rw [applied]; exact joint_run n
  velocity := by
    rw [applied]
    change ContinuousOn (fun _ : ℝ ↦ field plant 0 1) (seg n)
    exact continuousOn_const
  inside := by rw [applied]; exact start_inside n

theorem piece_first (n : ℕ) : FirstAfter (piece n).monitor.Hit (a n) (a (n + 1)) := by
  simp only [LowPiece.monitor, piece, applied]
  exact first n

theorem safe_before_limit : ∀ t ∈ Ico (0 : ℝ) 1, 0 ≤ coord 1 (x t) :=
  theorem71_multi (τ := τ) piece piece_first (tick_bounds 0).1
    (AccumulatingSchedule.covers_iff.mpr Subset.rfl)

/-- The optimizer is computed at the post-reset state. The executed decision
is the unique minimizer, including its slack, for all positive weights. -/
theorem actual_optimum (n : ℕ) {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p) :
    (Q n hε hp).y = (piece n).y (a n) ∧
    command (piece n).dir (piece n).u = 1 ∧
    ∀ z, (Q n hε hp).point.IsOptimal z ↔ z = ((piece n).u, slack n ε) :=
  ⟨(start n).symm, applied _, unique n hε hp⟩

theorem counterexample154 :
    a 0 = 0 ∧ x 0 = 0 ∧ y 0 0 = 0 ∧ sample 0 = 0 ∧
    IsHeldExecution τ plant (fun _ ↦ 1) (fun _ ↦ x) ∧
    (∀ n, CoordinatesMatch (field plant) (model n) coord univ D (fun _ ↦ 1) ∧
      MatchesOutput (field plant) (model n) (coord 1) univ D 1 ∧
      IsJointRunOn (field plant) (model n) (fun _ ↦ 1) x (y n) (seg n) ∧
      sample (n + 1) = vec (σ n) 0 ∧
      driftSum sample (n + 1) = vec (c (n + 1) - c n) 0 ∧
      IsModelReset (model n) (model (n + 1)) (x (a (n + 1)))
        (y n (a (n + 1))) (y (n + 1) (a (n + 1))) (driftSum sample (n + 1)) ∧
      Exact (C n) (model n) id dir R ∧ R.row (piece n).u = 0 ∧
      (∀ {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p),
        (Q n hε hp).y = (piece n).y (a n) ∧ command (piece n).dir (piece n).u = 1 ∧
        ∀ z, (Q n hε hp).point.IsOptimal z ↔ z = ((piece n).u, slack n ε)) ∧
      (M n).Inside (a n) ∧ FirstAfter (M n).Hit (a n) (a (n + 1)) ∧
      (M n).Dwell (a n) (a (n + 1)) (gap n) 5 ∧
      0 < gap n ∧ a (n + 1) - a n = gap n ∧ 1 - |(M n).de (a n) 0| = gap n ∧
      ∀ t ∈ seg n, ‖x t‖ < 5 ∧ ‖y n t‖ < 5) ∧
    (∀ t ∈ Ico (0 : ℝ) 1, 0 ≤ coord 1 (x t)) ∧
    Tendsto gap atTop (𝓝 0) ∧
    (¬ ∃ η : ℝ, 0 < η ∧ ∀ n, ∃ L, (M n).Dwell (a n) (a (n + 1)) η L) ∧
    Tendsto a atTop (𝓝 1) ∧ τ.Covers (Ico 0 1) ∧ ¬ τ.Covers (Icc 0 1) ∧ ¬ τ.Covers (Ici 0) := by
  have hx : x 0 = 0 := by
    apply ext₂
    · exact mul_zero _
    · rfl
  refine ⟨first_zero, hx, ?_, rfl, held,
    fun n ↦ ⟨coordinates n, (coordinates n).output 1, joint_run n, sample_eq n, cumulative n,
      reset n, exact_bounds n, row_tight, @actual_optimum n, start_inside n, first n, dwell n,
      (gap_bounds n).1, duration n, margin n, fun _ ht ↦ bounded n ht⟩,
    safe_before_limit, gap_limit, no_uniform_margin, AccumulatingSchedule.limit,
    AccumulatingSchedule.covers_iff.mpr Subset.rfl, AccumulatingSchedule.misses_limit.1,
    AccumulatingSchedule.misses_limit.2.1⟩
  simpa only [first_zero, hx] using start 0


end

end Counterexamples.OptimalZeno
