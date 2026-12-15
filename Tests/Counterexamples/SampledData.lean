module

import Examples.SampledIntegrator
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Sampling threshold regressions and two bounded-input counterexamples

The uniform threshold applies to the unrestricted scalar integrator.
For the two-second bounded examples we check the input box separately.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.SampledData
open SafeAutonomyCBF.ControlAffineSystem Examples.SingleIntegrator Examples.SampledIntegrator

namespace SampledIntegratorTests

noncomputable section

variable {h : ℝ}

/-- Below the threshold, the guarantee holds for any sampled execution. -/
example (hp : 0 < h) (hs : h < 1) : SafePeriod h hp :=
  (safe_period_iff hp).mpr hs.le

/-- For a long period the zero trajectory stays safe, yet the uniform guarantee fails. -/
theorem zero_vs_uniform (hp : 0 < h) (hl : 1 < h) :
    (∀ t ≥ 0, (grid h hp).stitch (piece h 0) t = 0) ∧ ¬ SafePeriod h hp :=
  ⟨zero_stays_zero (held hp 0) (sampled hp 0) (initial h 0),
    mt (safe_period_iff hp).mp hl.not_ge⟩

/-- Every positive initial value witnesses failure at the very first long update. -/
theorem long_hold {z : ℝ} (hl : 1 < h) (hz : 0 < z) :
    (grid h (zero_lt_one.trans hl)).stitch (piece h z) h < 0 := by
  have hp := zero_lt_one.trans hl
  rw [first_update (held hp z) (sampled hp z), initial]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr hl) hz

/-- At the threshold the state reaches zero at the first update. -/
example (z : ℝ) : (grid 1 zero_lt_one).stitch (piece 1 z) 1 = 0 := by
  rw [first_update (held zero_lt_one z) (sampled zero_lt_one z), sub_self, zero_mul]

/-- At the threshold the trajectory is safe even though the actual CBF row
becomes strictly negative halfway through the first hold. -/
theorem safe_with_negative_row :
    (∀ t ≥ 0, 0 ≤ (grid 1 zero_lt_one).stitch (piece 1 1) t) ∧
    integrator.cbfValue id id ((grid 1 zero_lt_one).stitch (piece 1 1) (1 / 2))
      ((grid 1 zero_lt_one).hold (input 1 1) (1 / 2)) = -(1 / 2) := by
  have hx := held zero_lt_one 1
  have hs := (safe_period_iff zero_lt_one).mpr le_rfl
  refine ⟨hs _ _ hx (sampled zero_lt_one 1) (by rw [initial]; exact zero_le_one), ?_⟩
  have hm : (1 / 2 : ℝ) ∈ Ico ((grid 1 zero_lt_one).tick 0)
      ((grid 1 zero_lt_one).tick (0 + 1)) := by norm_num [tick]
  rw [value, hx.execution.stitch_eq (Ico_subset_Icc_self hm),
    (grid 1 zero_lt_one).hold_eq _ hm]
  norm_num [input, piece, affineSegment, sample]

example (hp : 0 < h) : ∀ t ≥ 0, 0 ≤ (grid h hp).stitch (piece h 0) t :=
  (safe_iff (held hp 0) (sampled hp 0) (initial h 0).ge).mpr (Or.inl (initial h 0))

/-! ## Two seconds between updates, with inputs restricted to [-1,1] -/

def two := grid 2 (by norm_num)

def bounded : ControlAffineSystem ℝ ℝ where
  f := integrator.f
  g := integrator.g
  inputs := Icc (-1) 1
  closed_inputs := isClosed_Icc
  drift_lip := integrator.drift_lip
  gain_lip := integrator.gain_lip

theorem bounded_barrier : bounded.IsCBFWith id id := by
  refine ⟨barrier.smooth, barrier.classK, ?_, barrier.regular⟩
  intro y hy
  have hv : (0 : ℝ) ∈ bounded.inputs := ⟨by norm_num, zero_le_one⟩
  refine le_iSup_of_le (⟨0, hv⟩ : bounded.inputs) (EReal.coe_nonneg.mpr ?_)
  change 0 ≤ integrator.cbfValue id id y 0
  rw [value, zero_add]
  exact hy

theorem input_bound (n : ℕ) : input 2 1 n ∈ bounded.inputs := by
  apply abs_le.mp
  simp only [input, sample, abs_neg, mul_one, abs_pow]
  norm_num

theorem held_two : IsHeldExecution two bounded (input 2 1) (piece 2 1) :=
  ⟨input_bound, (held (h := 2) (by norm_num) 1).execution⟩

/-- The CBF row vanishes at *every* update, including those outside the safe set. -/
theorem sample_row (n : ℕ) :
    bounded.cbfValue id id (piece 2 1 n (two.tick n)) (input 2 1 n) = 0 := by
  change integrator.cbfValue id id _ _ = 0
  rw [value]
  unfold two
  rw [piece_start]
  exact neg_add_cancel _

theorem first_hold {t : ℝ} (ht : t ∈ Ico 0 2) : two.hold (input 2 1) t = -1 := by
  have hm : t ∈ Ico (two.tick 0) (two.tick (0 + 1)) := by
    simpa [two, tick] using ht
  rw [two.hold_eq _ hm]
  simp [input, sample]

theorem first_state {t : ℝ} (ht : t ∈ Icc 0 2) : two.stitch (piece 2 1) t = 1 - t := by
  have hm : t ∈ Icc (two.tick 0) (two.tick (0 + 1)) := by
    simpa [two, tick] using ht
  rw [held_two.execution.stitch_eq hm]
  simp [piece, affineSegment, sample]

/-- At the switching instant the state agrees with the preceding interval's
endpoint, while the held input has already switched from -1 to +1. -/
theorem next_hold : two.hold (input 2 1) 2 = 1 := by
  have hm : (2 : ℝ) ∈ Ico (two.tick 1) (two.tick (1 + 1)) := by
    norm_num [two, tick]
  rw [two.hold_eq _ hm]
  norm_num [input, sample]

theorem sampled_not_safe :
    bounded.IsCBFWith id id ∧ IsHeldExecution two bounded (input 2 1) (piece 2 1) ∧
    IsSampledFeedback two feedback (piece 2 1) (input 2 1) ∧
    (∀ n, input 2 1 n ∈ bounded.safeInputs id id (piece 2 1 n (two.tick n))) ∧
    two.stitch (piece 2 1) 0 = 1 ∧ two.stitch (piece 2 1) (3 / 2) = -(1 / 2) ∧
    two.stitch (piece 2 1) 2 = -1 ∧ ¬ (∀ t ≥ 0, 0 ≤ two.stitch (piece 2 1) t) := by
  refine ⟨bounded_barrier, held_two, sampled (h := 2) (by norm_num) 1,
    fun n ↦ ⟨input_bound n, (sample_row n).ge⟩, ?_, ?_, ?_, ?_⟩
  · rw [first_state (by norm_num), sub_zero]
  · rw [first_state (by norm_num)]
    norm_num
  · rw [first_state (by norm_num)]
    norm_num
  · intro hs
    have he := hs (3 / 2) (by norm_num)
    rw [first_state (by norm_num)] at he
    norm_num at he

/-! ## Safe at every update but unsafe in the interior

Use a different barrier on the very same bounded execution. The two sampled
states ±1 are both safe, but each transition crosses the forbidden gap. -/

def gap (z : ℝ) := z ^ 2 - 1 / 4

def gain (r : ℝ) := 3 * r

theorem gap_deriv (z : ℝ) : HasDerivAt gap (z + z) z := by
  unfold gap
  simpa [sq, Pi.mul_def] using
    ((hasDerivAt_id' z).mul (hasDerivAt_id' z)).sub_const ((1 : ℝ) / 4)

theorem gap_row (z v : ℝ) :
    bounded.cbfValue gap gain z v = v * (z + z) + 3 * gap z := by
  change fderiv ℝ gap z 0 + fderiv ℝ gap z v + gain (gap z) = _
  rw [map_zero, zero_add, (gap_deriv z).hasFDerivAt.fderiv,
    ContinuousLinearMap.toSpanSingleton_apply]
  rfl

theorem gap_barrier : bounded.IsCBFWith gap gain := by
  refine ⟨(contDiff_id.pow 2).sub contDiff_const, Or.inr ?_, ?_, ?_⟩
  · refine ⟨⟨_, ((3 : ℝ) • ContinuousLinearMap.id ℝ ℝ).lipschitzWith.lipschitzOnWith⟩,
      fun _ _ _ _ hlt ↦ mul_lt_mul_of_pos_left hlt (by norm_num), by simp [gain]⟩
  · intro z hz
    have hv : (0 : ℝ) ∈ bounded.inputs := ⟨by norm_num, zero_le_one⟩
    refine le_iSup_of_le (⟨0, hv⟩ : bounded.inputs) (EReal.coe_nonneg.mpr ?_)
    rw [gap_row, zero_mul, zero_add]
    exact mul_nonneg (by norm_num) hz
  · intro z hz hg
    have he := DFunLike.congr_fun hg 1
    change fderiv ℝ gap z 1 = 0 at he
    rw [(gap_deriv z).hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply,
      one_smul] at he
    have hzero : z = 0 := by linarith
    norm_num [gap, hzero] at hz

theorem gap_sample (n : ℕ) :
    gap (two.stitch (piece 2 1) (two.tick n)) = 3 / 4 ∧
    bounded.cbfValue gap gain (two.stitch (piece 2 1) (two.tick n))
      (two.hold (input 2 1) (two.tick n)) = 1 / 4 := by
  have hm : two.tick n ∈ Ico (two.tick n) (two.tick (n + 1)) :=
    ⟨le_rfl, two.strict (Nat.lt_succ_self n)⟩
  rw [held_two.execution.stitch_eq (Ico_subset_Icc_self hm), two.hold_eq _ hm, gap_row]
  have hs : sample 2 1 n ^ 2 = 1 := by
    rw [← sq_abs]
    norm_num [sample, abs_pow]
  unfold two
  rw [piece_start]
  unfold gap input
  constructor <;> nlinarith

theorem safe_samples_unsafe_between :
    bounded.IsCBFWith gap gain ∧ IsHeldExecution two bounded (input 2 1) (piece 2 1) ∧
    IsSampledFeedback two feedback (piece 2 1) (input 2 1) ∧
    (∀ n, two.stitch (piece 2 1) (two.tick n) ∈ safeSet gap ∧
      two.hold (input 2 1) (two.tick n) ∈
        bounded.safeInputs gap gain (two.stitch (piece 2 1) (two.tick n))) ∧
    gap (two.stitch (piece 2 1) 1) = -(1 / 4) := by
  refine ⟨gap_barrier, held_two, sampled (h := 2) (by norm_num) 1, ?_, ?_⟩
  · intro n
    obtain ⟨hb, hc⟩ := gap_sample n
    exact ⟨le_trans (by norm_num) hb.ge, input_bound _, le_trans (by norm_num) hc.ge⟩
  · rw [first_state (by norm_num)]
    norm_num [gap]

end

end SampledIntegratorTests
