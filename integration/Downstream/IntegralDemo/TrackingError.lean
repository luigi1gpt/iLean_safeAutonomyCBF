module

import ILeanSafeAutonomyCBF
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Error of a sampled scalar integrator

The state is the error itself, initially one. Each unit hold applies
u = −e³/(1 + 2e²) at the sampled error. The segment estimate is an
equality here, including the endpoint where a new command takes over.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.SampledData

namespace IntegralDemo.TrackingError

noncomputable section

def plant : ControlAffineSystem ℝ ℝ where
  f _ := 0
  g _ := ContinuousLinearMap.id ℝ ℝ
  inputs := Icc (-1) 0
  closed_inputs := isClosed_Icc
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def clock := Schedule.periodic 0 1 zero_lt_one

def rate (z : ℝ) := z ^ 3 / (1 + 2 * z ^ 2)

def sample : ℕ → ℝ
  | 0 => 1
  | i + 1 => sample i - rate (sample i)

def cmd (i : ℕ) := -rate (sample i)

def piece (i : ℕ) (t : ℝ) := sample i - rate (sample i) * (t - clock.tick i)

def error := clock.stitch piece

theorem tick (i : ℕ) : clock.tick i = i := by simp [clock, Schedule.periodic]

private theorem rate_bounds {z : ℝ} (hz : 0 ≤ z) : 0 ≤ rate z ∧ rate z ≤ z := by
  unfold rate
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  linarith only [hz, pow_nonneg hz 3]

theorem samples (i : ℕ) : sample i ∈ Icc (0 : ℝ) 1 := by
  induction i with
  | zero => simp [sample]
  | succ i ih =>
    obtain ⟨hl, hu⟩ := rate_bounds ih.1
    rw [sample]
    exact ⟨sub_nonneg.mpr hu, (sub_le_self _ hl).trans ih.2⟩

theorem feedback : IsSampledFeedback clock (fun z ↦ -rate z.2) piece cmd := by
  intro i
  simp [piece, cmd]

theorem run : IsHeldExecution clock plant cmd piece := by
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · obtain ⟨hl, hu⟩ := rate_bounds (samples i).1
    exact ⟨neg_le_neg (hu.trans (samples i).2), neg_nonpos.mpr hl⟩
  · intro i t _
    have hd := ((((hasDerivAt_id' t).sub_const (clock.tick i)).const_mul
      (rate (sample i))).const_sub (sample i)).hasDerivWithinAt
        (s := Icc (clock.tick i) (clock.tick (i + 1)))
    unfold piece
    simpa [plant, ControlAffineSystem.closedLoop, cmd] using hd
  · intro i
    simp [piece, sample, tick]

theorem error_sample (i : ℕ) : error (clock.tick i) = sample i := by
  rw [error, run.execution.stitch_eq (left_mem_Icc.mpr (clock.strict i.lt_succ_self).le)]
  simp [piece]

theorem error_on (i : ℕ) {t : ℝ} (ht : t ∈ Icc (clock.tick i) (clock.tick (i + 1))) :
    error t = error (clock.tick i) - rate (error (clock.tick i)) * (t - clock.tick i) := by
  rw [error_sample, error, run.execution.stitch_eq ht]
  rfl

theorem first_step : error 0 = 1 ∧ error 1 = 2 / 3 ∧ cmd 0 ≠ cmd 1 := by
  have h := error_sample 1
  norm_num [tick, sample, rate] at h
  exact ⟨by simpa [tick, sample] using error_sample 0, h, by norm_num [cmd, sample, rate]⟩

private theorem length_bound {N : ℕ} (i : ℕ) (_ : i < N) :
    2 * (1 : ℝ) * (clock.tick (i + 1) - clock.tick i) ≤ 2 := by simp [tick]

private theorem step_bound {N : ℕ} (i : ℕ) (_ : i < N) (_ : 0 < error (clock.tick i))
    (s : ℝ) (hs : s ∈ Icc (clock.tick i) (clock.tick (i + 1))) :
    error (clock.tick i) - 1 * error (clock.tick i) ^ 3 /
      (1 + 2 * error (clock.tick i) ^ 2) * (s - clock.tick i) ≤ error s := by
  simpa only [one_mul, rate] using (error_on i hs).symm.le

/-- Each finite prefix includes its terminal sample. -/
theorem lower {N : ℕ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) N) :
    1 / Real.sqrt (1 + 2 * t) ≤ error t := by
  have h₀ : error (clock.tick 0) = 1 := by rw [error_sample, sample]
  have hb := Schedule.error_prefix (τ := clock) (e := error) (L := 1) (K := 2) (N := N)
    (by rw [h₀]; norm_num) zero_le_one length_bound step_bound
    (t := t) (by simpa [tick] using ht)
  rw [h₀] at hb
  simpa [tick] using hb

theorem no_hit {t : ℝ} (ht : 0 ≤ t) : 0 < error t := by
  obtain ⟨N, hN⟩ := exists_nat_gt t
  exact lt_of_lt_of_le (by positivity) (lower (N := N) ⟨ht, hN.le⟩)

/-- Entering the 0.1 tolerance band requires at least 49.5 seconds. -/
theorem tolerance {t : ℝ} (ht : 0 ≤ t) (hε : error t ≤ 1 / 10) : 99 / 2 ≤ t := by
  obtain ⟨N, hN⟩ := exists_nat_gt t
  have h₀ : error (clock.tick 0) = 1 := by rw [error_sample, sample]
  have hb := Schedule.tolerance_time (τ := clock) (e := error) (L := 1) (K := 2) (N := N)
    (by rw [h₀]; norm_num) zero_le_one length_bound step_bound
    (by simpa [tick] using And.intro ht hN.le) hε
  rw [h₀] at hb
  norm_num [tick] at hb
  linarith only [hb]

end
end IntegralDemo.TrackingError
