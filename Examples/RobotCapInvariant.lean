module

public import Examples.RobotCapSteps
public import ILeanSafeAutonomyCBF.SampledData.BrakingLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Learned braking on the full range of feasible nonnegative slopes

The algebraic sequence can be continued beyond the experiment. Only the
first sixty holds will be used to make claims about the two-disk QP.
-/

open Set SafeAutonomyCBF

namespace Examples.RobotDisks.CapRun

@[expose] public noncomputable section

variable {k : ℝ}

theorem invariant (hk : k ∈ Icc (0 : ℝ) (1 / 3)) (i : ℕ) :
    0 ≤ H k i ∧ 0 ≤ B k i ∧ V k i ∈ Ioc (0 : ℝ) 1.5 := by
  induction i with
  | zero =>
    rw [H_zero, B_zero, V_zero]
    exact ⟨le_rfl, mul_nonneg hk.1 (by norm_num), by norm_num⟩
  | succ i ih =>
    obtain ⟨hh, hb, hp, hu⟩ := ih
    have hm : B k i ≤ k * V k i := sub_le_self _ hh
    have hv := mul_le_mul_of_nonneg_right hk.2 hp.le
    rw [H_succ, B_succ, V_succ]
    refine ⟨add_nonneg (mul_nonneg (by norm_num) hh)
      (mul_nonneg (mul_nonneg (by norm_num) hk.1) hb), ?_, ?_, ?_⟩
    · exact add_nonneg (mul_nonneg (by linarith [hk.2]) hb) (mul_nonneg (by norm_num) hh)
    · linarith
    · linarith

theorem brake_le (hk : k ∈ Icc (0 : ℝ) (1 / 3)) (i : ℕ) :
    B k i ≤ k * 1.5 := by
  have hi := invariant hk i
  exact (sub_le_self _ hi.1).trans (mul_le_mul_of_nonneg_left hi.2.2.2 hk.1)

theorem quarter_speed (i : ℕ) :
    0.975 * V (1/4) i ≤ V (1/4) (i+1) ∧ V (1/4) (i+1) ≤ V (1/4) i := by
  have hi := invariant (k := 1/4) (by norm_num) i
  have hm : B (1/4) i ≤ 1/4 * V (1/4) i := sub_le_self _ hi.1
  rw [V_succ]
  constructor <;> linarith only [hm, hi.2.1]

theorem run (hk : k ∈ Icc (0 : ℝ) (1 / 3)) :
    BrakingLoss.Run (1/10) (X k) (V k) (B k) := by
  refine ⟨by norm_num, fun i ↦ (invariant hk i).2.1, ?_, ?_⟩
  · intro i
    rw [X_succ]
    ring
  · intro i
    rw [V_succ]
    ring

theorem x_bound (hk : k ∈ Icc (0 : ℝ) (1 / 3)) (i : ℕ) :
    X k i ≤ 1 + (i : ℝ) * 0.15 := by
  have hx := (run hk).distance_le i
  rw [X_zero, V_zero] at hx
  linarith

theorem effort (k : ℝ) (n : ℕ) :
    E k n = BrakingLoss.energy (1/10) (B k) n := by
  induction n with
  | zero => simp [E_zero, BrakingLoss.energy]
  | succ i ih =>
    rw [E_succ, ih, BrakingLoss.energy, BrakingLoss.energy, Finset.sum_range_succ]
    ring

theorem no_braking_iff (hk : k ∈ Icc (0 : ℝ) (1 / 3)) {n : ℕ} (hn : 0 < n) :
    (∀ i < n, B k i = 0) ↔ k = 0 := by
  constructor
  · intro hh
    have h := hh 0 hn
    rw [B_zero] at h
    linarith
  · intro he i _
    have hb := brake_le hk i
    rw [show k * 1.5 = 0 by rw [he, zero_mul]] at hb
    exact le_antisymm hb (invariant hk i).2.1

theorem endpoint_iff (hk : k ∈ Icc (0 : ℝ) (1 / 3)) : X k 60 = 10 ↔ k = 0 := by
  have h := ((run hk).distance_iff 60).trans (no_braking_iff hk (by decide))
  rw [X_zero, V_zero, show (1 : ℝ) + (60 : ℕ) * (1/10 : ℝ) * 1.5 = 10 by norm_num] at h
  exact h

theorem effort_iff (hk : k ∈ Icc (0 : ℝ) (1 / 3)) : E k 60 = 0 ↔ k = 0 := by
  rw [effort, (run hk).energy_iff, no_braking_iff hk (by decide)]

/-- A sufficient design condition for losing at most ε metres in six seconds. -/
theorem loss_budget (hk : k ∈ Icc (0 : ℝ) (1 / 3)) {ε : ℝ} (h : k ≤ ε / 27) :
    10 - X k 60 ≤ ε := by
  have hl := (run hk).distance_lower (brake_le hk) 60
  rw [X_zero, V_zero] at hl
  norm_num at hl
  linarith only [hl, h]

end
end Examples.RobotDisks.CapRun
