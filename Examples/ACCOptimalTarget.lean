module

public import Examples.ACCOptimalRate
public import ILeanSafeAutonomyCBF.SampledData.TrackingError
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Target compatibility in (4.37) and optimal finite prefixes of (4.36)

Only the first N decisions and N closed solution segments are required.
There is no decision at the last endpoint in the hypotheses. The second
part applies the estimates to the optimal executions from Table 4.1.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.SampledData

namespace Examples.ACCResistance.Optimal

@[expose] public noncomputable section

variable {p q : ℝ} {dec : ℕ → ℝ × ℝ} {y : ℝ → ℝ × ℝ} {N : ℕ} {t : ℝ}

/-- A single state trace with one optimal decision per hold. Future data
are arbitrary. No condition on the upper speed after the initial time. -/
structure OptimalPrefix (p q : ℝ) (dec : ℕ → ℝ × ℝ) (y : ℝ → ℝ × ℝ) (N : ℕ) : Prop where
  pos : 0 < p
  qpos : 0 < q
  initial_speed : 0 < (y 0).1 ∧ (y 0).1 < 24
  moving : ∀ i < N, ∀ s ∈ Icc (clock.tick i) (clock.tick (i + 1)), 0 < (y s).1
  solution : ∀ i < N, IsSolutionOn (table.system.closedLoop fun _ ↦ (dec i).1) y
    (Icc (clock.tick i) (clock.tick (i + 1)))
  optimal : ∀ i < N, (qp p q (y (clock.tick i))).IsOptimal (dec i)

private theorem tick_zero : clock.tick 0 = 0 := by simp [clock, Schedule.periodic]

private theorem tick_rate (i : ℕ) :
    2 * (20 : ℝ) * (clock.tick (i + 1) - clock.tick i) ≤ 4 := by
  rw [tick_step]
  norm_num [step]

namespace OptimalPrefix

variable (h : OptimalPrefix p q dec y N)
include h

private theorem start_error : 0 < 24 - (y (clock.tick 0)).1 := by
  rw [tick_zero]
  exact sub_pos.mpr h.initial_speed.2

private theorem rate (i : ℕ) (hi : i < N) (he : 0 < 24 - (y (clock.tick i)).1)
    (s : ℝ) (hs : s ∈ Icc (clock.tick i) (clock.tick (i + 1))) :
    24 - (y (clock.tick i)).1 - 20 * (24 - (y (clock.tick i)).1) ^ 3 /
      (1 + 4 * (24 - (y (clock.tick i)).1) ^ 2) * (s - clock.tick i) ≤ 24 - (y s).1 :=
  hold_error h.pos h.qpos (h.solution i hi) (h.moving i hi) (sub_pos.mp he)
    (h.optimal i hi) s hs

/-- The estimate is independent of future feasibility and the gain rectangle. -/
theorem inverse_error (ht : t ∈ Icc 0 (clock.tick N)) :
    0 < 24 - (y t).1 ∧ 1 / (24 - (y t).1) ^ 2 ≤ 1 / (24 - (y 0).1) ^ 2 + 40 * t := by
  have hc := Schedule.inv_sq_prefix (τ := clock) (N := N) (e := fun s ↦ 24 - (y s).1)
    h.start_error (by norm_num : (0 : ℝ) ≤ 20) (fun i _ ↦ tick_rate i) h.rate
    (show t ∈ Icc (clock.tick 0) (clock.tick N) by rwa [tick_zero])
  simpa only [tick_zero, sub_zero, show (2 : ℝ) * 20 = 40 by norm_num] using hc

theorem error_time (ht : t ∈ Icc 0 (clock.tick N)) :
    1 / Real.sqrt (1 / (24 - (y 0).1) ^ 2 + 40 * t) ≤ 24 - (y t).1 :=
  error_of_inv_sq (h.inverse_error ht).1 (h.inverse_error ht).2

/-- For every completed hold, including the last one, the nonlinear
factor is strictly larger than one half for a positive initial error. -/
theorem next_error (i : ℕ) (hi : i < N) :
    let e := 24 - (y (clock.tick i)).1
    e / 2 < e * (1 + 2 * e ^ 2) / (1 + 4 * e ^ 2) ∧
    e * (1 + 2 * e ^ 2) / (1 + 4 * e ^ 2) ≤ 24 - (y (clock.tick (i + 1))).1 := by
  have hi₀ : 0 ≤ clock.tick i := tick_zero ▸ clock.strict.monotone (Nat.zero_le i)
  have hp := (h.inverse_error ⟨hi₀, clock.strict.monotone hi.le⟩).1
  have hb := h.rate i hi hp _ (right_mem_Icc.mpr (clock.strict i.lt_succ_self).le)
  rw [tick_step, step] at hb
  dsimp only
  constructor
  · field_simp
    linarith only [hp]
  · refine le_trans (le_of_eq ?_) hb
    field_simp
    ring

/-- Geometric estimate from the audit, now for a finite prefix alone. -/
theorem geometric (n : ℕ) (hn : n ≤ N) :
    (24 - (y 0).1) * (1 / 2 : ℝ) ^ n ≤ 24 - (y (clock.tick n)).1 := by
  induction n with
  | zero => simp [tick_zero]
  | succ n ih =>
    obtain ⟨ha, hb⟩ := h.next_error n hn
    rw [pow_succ]
    linarith only [ih (Nat.le_of_succ_le hn), ha, hb]

end OptimalPrefix

variable {r : ℕ → ℝ → ℝ × ℝ}

theorem Run.toPrefix (h : Run p q dec r) (hg : Gains p q) (N : ℕ) :
    OptimalPrefix p q dec (clock.stitch r) N := by
  refine ⟨hg.pos, hg.qpos, ?_, ?_, fun i _ ↦ h.held.execution.solution_stitch i, ?_⟩
  · rw [← tick_zero, h.held.execution.stitch_eq
      (left_mem_Icc.mpr (clock.strict (Nat.lt_succ_self 0)).le), h.start]
    norm_num [initial, tick_zero]
  · intro i _ s hs
    have h₀ : 0 ≤ s :=
      (tick_zero.ge.trans (clock.strict.monotone (Nat.zero_le i))).trans hs.1
    exact lt_of_lt_of_le (by norm_num) (h.safe hg s h₀).1.slow
  · intro i _
    exact (h.decision hg i _).mpr rfl

private theorem run_initial (h : Run p q dec r) : (clock.stitch r 0).1 = 6 := by
  rw [← tick_zero, h.held.execution.stitch_eq
    (left_mem_Icc.mpr (clock.strict (Nat.lt_succ_self 0)).le), h.start]
  rfl

/-- Strong bound over the entire closed time interval, including the terminal sample. -/
theorem Run.error_horizon (h : Run p q dec r) (hg : Gains p q) (N : ℕ) (t : ℝ)
    (ht : t ∈ Icc 0 (clock.tick N)) :
    1 / Real.sqrt (1 / 324 + 4 * (N : ℝ)) ≤ 24 - (clock.stitch r t).1 := by
  obtain ⟨hp, hb⟩ := (h.toPrefix hg N).inverse_error ht
  rw [run_initial h] at hb
  apply error_of_inv_sq hp
  have ht' : t ≤ (N : ℝ) * (1 / 10) := by simpa [clock, Schedule.periodic, step] using ht.2
  linarith only [ht', hb]

/-- The estimate uses the actual elapsed time, with no rounding to a tick. -/
theorem Run.error_time (h : Run p q dec r) (hg : Gains p q) (t : ℝ) (ht : 0 ≤ t) :
    1 / Real.sqrt (1 / 324 + 40 * t) ≤ 24 - (clock.stitch r t).1 := by
  obtain ⟨n, hn⟩ := clock.covers_of_tendsto (Schedule.periodic_tendsto 0 step positive.2.2.2)
    t (by rwa [tick_zero])
  have hb := (h.toPrefix hg (n + 1)).error_time (t := t) ⟨ht, hn.2⟩
  rw [run_initial h, show ((24 : ℝ) - 6) ^ 2 = 324 by norm_num] at hb
  exact hb

/-- A tolerance alone implies no arrival. If it is reached, the elapsed
time has a lower bound, even for points strictly between samples. -/
theorem Run.tolerance_time (h : Run p q dec r) (hg : Gains p q) {ε : ℝ} (ht : 0 ≤ t)
    (hε : 24 - (clock.stitch r t).1 ≤ ε) : 1 / ε ^ 2 - 1 / 324 ≤ 40 * t := by
  obtain ⟨n, hn⟩ := clock.covers_of_tendsto (Schedule.periodic_tendsto 0 step positive.2.2.2)
    t (by rwa [tick_zero])
  have hp := h.toPrefix hg (n + 1)
  have hc := Schedule.tolerance_time (τ := clock) (N := n + 1)
    (e := fun s ↦ 24 - (clock.stitch r s).1) hp.start_error
    (by norm_num : (0 : ℝ) ≤ 20) (fun i _ ↦ tick_rate i) hp.rate
    (show t ∈ Icc (clock.tick 0) (clock.tick (n + 1)) from ⟨by rwa [tick_zero], hn.2⟩) hε
  rw [tick_zero, run_initial h, sub_zero] at hc
  linarith only [hc]

end
end Examples.ACCResistance.Optimal
