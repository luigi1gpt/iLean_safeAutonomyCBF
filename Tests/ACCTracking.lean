module

import Examples.ACCGains
import Examples.ACCTable
import Examples.ACCQP
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Table 4.1: finite-time attainment versus safe tracking

The explicit path uses continuous resistance compensation. It is not the
sampled QP minimizer or a reconstruction of the trace in Fig. 4.8.
-/

open Set Filter Topology SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open SafeAutonomyCBF.SampledData
open Examples.ACC (rel gap output)
open Examples.ACCResistance

namespace ACCTrackingTests

noncomputable section

/-- Upper speeds, in the order of the legends of Figs. 4.6–4.7 and Fig. 4.8. -/
theorem figure_limits :
    table.speedLimit 1 1 = 21.738 ∧ table.speedLimit 1 2 = 19.776 ∧
    table.speedLimit 2 2 = 17.814 ∧ table.speedLimit 4 4 = 15.852 ∧
    table.speedLimit (1 / 2) 1 = 25.662 ∧ desired < table.speedLimit (1 / 2) 1 := by
  norm_num [Model.speedLimit, table, desired]

theorem gain_threshold {p : ℝ} (hp : 0 < p) :
    desired ≤ table.speedLimit p 1 ↔ p ≤ 654 / 1031 := by
  rw [table.first_gain_iff hp zero_lt_one]
  norm_num [desired, table]

/-- A gain at the boundary of (4.37) admits the target state but prevents
reaching it from the given initial speed under continuous row enforcement. -/
theorem threshold_no_hit {k : ℝ × ℝ × ℝ → ℝ} {x : ℝ → ℝ × ℝ} {T : ℝ} (ht : 0 ≤ T)
    (hx : IsSolutionOn (table.system.closedLoop k) x (Icc 0 T)) (hi : x 0 = initial)
    (hu : ∀ t ∈ Icc 0 T, table.Hard (654 / 1031) 1 (x t) (k (t, x t)))
    (hv : ∀ t ∈ Icc 0 T, 0 < (x t).1) :
    table.speedLimit (654 / 1031) 1 = desired ∧ (x T).1 < desired := by
  have h : table.speedLimit (654 / 1031) 1 = desired := by
    norm_num [Model.speedLimit, table, desired]
  refine ⟨h, ?_⟩
  rw [← h]
  exact table.speed_strict (by norm_num) zero_lt_one ht hx
    (by rw [h, hi]; norm_num [initial, desired]) fun t h' ↦
      (table.candidate_row _ _ (hv t h') _).mpr (hu t h').2.2

/-- Table 4.1 also admits the stronger sample-only argument. -/
theorem held_threshold_no_hit {u : ℕ → ℝ} {x : ℕ → ℝ → ℝ × ℝ}
    (hx : IsHeldExecution (Schedule.periodic 0 step positive.2.2.2) table.system u x)
    (hi : x 0 0 = initial) (hv : ∀ n, 0 < (x n (n * step)).1)
    (hu : ∀ n, table.Hard (654 / 1031) 1 (x n (n * step)) (u n)) :
    ∀ t ≥ 0, ((Schedule.periodic 0 step positive.2.2.2).stitch x t).1 < desired := by
  have h : table.speedLimit (654 / 1031) 1 = desired := by
    norm_num [Model.speedLimit, table, desired]
  intro t ht
  refine lt_of_lt_of_eq ?_ h
  refine table.held_speed_strict (by norm_num) zero_lt_one hx
    (Schedule.periodic_tendsto _ _ _) ?_ ?_ ?_ ?_ t ?_
  · intro n
    simp only [Schedule.periodic, step, Nat.cast_add, Nat.cast_one]
    linarith
  · rw [h]
    norm_num [Schedule.periodic, hi, initial, desired]
  · simpa [Schedule.periodic] using hv
  · simpa [Schedule.periodic] using hu
  · simpa [Schedule.periodic] using ht

def run (t : ℝ) : ℝ × ℝ := (6 + 1.5 * t, 100 + 7.89 * t - 0.75 * t ^ 2)

def push (z : ℝ × ℝ × ℝ) := table.movingResistance z.2.1 + 1.5 * table.mass

theorem solution : IsSolutionOn (table.system.closedLoop push) run (Icc 0 12) := by
  intro t _
  have ht := hasDerivAt_id' t
  have hv := (ht.const_mul 1.5).const_add 6
  have hz := ((ht.const_mul 7.89).const_add 100).sub ((ht.mul ht).const_mul 0.75)
  have h : table.system.closedLoop push (t, run t) =
      (1.5, (13.89 : ℝ) - (6 + 1.5 * t)) := by
    simp [closedLoop, Model.system, push, run, rel, table]
    constructor <;> ring
  rw [h]
  convert! (hv.prodMk hz).hasDerivWithinAt using 1
  · funext s
    simp [run, sq]
  · ext <;> dsimp <;> ring

theorem bounds {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 12) :
    (run t).1 ∈ Icc (6 : ℝ) 24 ∧ 86.68 ≤ (run t).2 := by
  simp only [run, mem_Icc]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> nlinarith [ht.1, ht.2]

private theorem hard {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 12) :
    table.Hard (1 / 2) 1 (run t) (push (t, run t)) := by
  obtain ⟨⟨hv, hv'⟩, hz⟩ := bounds ht
  have hpos : 0 < (run t).1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · change _ ∈ Icc table.lower table.upper
    rw [limits.1, limits.2]
    norm_num [push, Model.movingResistance, table]
    constructor <;> nlinarith
  · unfold Model.cap push
    rw [table.moving_eq hpos]
    norm_num [rel, gap, table]
    linarith
  · unfold push Model.candidate
    rw [table.moving_eq hpos]
    norm_num [ratio, rel, table]
    linarith

/-- Table 4.1 admits a continuous control reaching 24 m/s after 12 s, with
a feasible slack at every time, positive speed and the full high-order region. -/
theorem reach :
    run 0 = initial ∧ run 12 = (desired, 86.68) ∧
    IsSolutionOn (table.system.closedLoop push) run (Icc 0 12) ∧
    ∀ t ∈ Icc (0 : ℝ) 12, 0 < (run t).1 ∧ (run t).1 < table.speedLimit (1 / 2) 1 ∧
      run t ∈ table.system.hocbfRegion (output table.l₀) (gains (1 / 2) 1) 2 t ∧
      ∃ δ, (table.program (1 / 2) 1 desired rate penalty positive.2.2.1.le (run t)).Feasible
        (push (t, run t), δ) := by
  refine ⟨by norm_num [initial, run], by norm_num [desired, run], solution, ?_⟩
  intro t ht
  obtain ⟨⟨hv, hv'⟩, hz⟩ := bounds ht
  rw [table.region_iff]
  refine ⟨by linarith, lt_of_le_of_lt hv' figure_limits.2.2.2.2.2, ?_, ?_⟩
  · norm_num [gap, rel, table]
    constructor <;> linarith
  · rw [PointProblem.exists_slack_iff]
    exact hard ht

theorem no_safe_tracking {k : ℝ × ℝ × ℝ → ℝ} {x : ℝ → ℝ × ℝ}
    (hx : IsSolution (table.system.closedLoop k) x) (hs : ∀ t ≥ 0, table.l₀ ≤ (x t).2) :
    ¬ Tendsto (fun t ↦ (x t).1) atTop (𝓝 desired) :=
  fun hv ↦ (show table.vp < desired by norm_num [table, desired]).not_ge
    (table.limiting_speed hx hs hv)

theorem no_held_tracking {u : ℕ → ℝ} {x : ℕ → ℝ → ℝ × ℝ}
    (hx : IsHeldExecution (Schedule.periodic 0 step positive.2.2.2) table.system u x)
    (hs : ∀ n, table.l₀ ≤ (x n (n * step)).2) :
    ¬ Tendsto (fun t ↦ ((Schedule.periodic 0 step positive.2.2.2).stitch x t).1)
      atTop (𝓝 desired) := by
  intro hv
  apply (show table.vp < desired by norm_num [table, desired]).not_ge
  refine table.held_limiting_speed hx (Schedule.periodic_tendsto _ _ _) ?_ hv
  intro n
  rw [hx.execution.stitch_eq (n := n) ⟨le_rfl, (Schedule.periodic 0 step
    positive.2.2.2).strict.monotone n.le_succ⟩]
  simpa [Schedule.periodic] using hs n

end

end ACCTrackingTests
