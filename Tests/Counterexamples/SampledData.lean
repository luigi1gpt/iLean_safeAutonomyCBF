module

import Examples.SingleIntegrator
import ILeanSafeAutonomyCBF.SampledData.IntervalSafety
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Exact sampling threshold for the scalar integrator

The same law that is safe in continuous time is evaluated once per interval.
We construct a global execution and prove that *every* such execution agrees
with the affine formula on each interval, including both endpoints.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.SampledData
open SafeAutonomyCBF.ControlAffineSystem Examples.SingleIntegrator

namespace SampledIntegrator

noncomputable section

def feedback (p : ℝ × ℝ) := -p.2

def sample (h z : ℝ) (n : ℕ) := (1 - h) ^ n * z

def input (h z : ℝ) (n : ℕ) := -sample h z n

def segment (a v t : ℝ) := (1 - (t - a)) * v

def piece (h z : ℝ) (n : ℕ) := segment (n * h) (sample h z n)

variable {h z : ℝ} {x : ℕ → ℝ → ℝ} {u : ℕ → ℝ}

abbrev grid (h : ℝ) (hp : 0 < h) := Schedule.periodic 0 h hp

theorem tick (hp : 0 < h) (n : ℕ) : (grid h hp).tick n = n * h :=
  zero_add _

theorem tick_succ (hp : 0 < h) (n : ℕ) :
    (grid h hp).tick (n + 1) = n * h + h := by
  rw [tick, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

theorem piece_start (hp : 0 < h) (z : ℝ) (n : ℕ) :
    piece h z n ((grid h hp).tick n) = sample h z n := by
  simp only [tick, piece, segment, sub_self, sub_zero, one_mul]

theorem piece_end (hp : 0 < h) (z : ℝ) (n : ℕ) :
    piece h z n ((grid h hp).tick (n + 1)) = sample h z (n + 1) := by
  rw [tick_succ]
  simp only [piece, segment, add_sub_cancel_left, sample, pow_succ]
  ring

theorem initial (h z : ℝ) : piece h z 0 0 = z := by
  simp [piece, segment, sample]

theorem segment_deriv (a v t : ℝ) : HasDerivAt (segment a v) (-v) t := by
  unfold segment
  simpa only [neg_one_mul] using
    (((hasDerivAt_id' t).sub_const a).const_sub 1).mul_const v

theorem held (hp : 0 < h) (z : ℝ) :
    IsHeldExecution (grid h hp) integrator (input h z) (piece h z) := by
  refine ⟨fun _ ↦ mem_univ _, ⟨?_, ?_⟩⟩
  · intro n t _
    simpa only [closedLoop, integrator, ContinuousLinearMap.id_apply, zero_add, input, piece]
      using (segment_deriv (n * h) (sample h z n) t).hasDerivWithinAt
        (s := Icc ((grid h hp).tick n) ((grid h hp).tick (n + 1)))
  · intro n
    rw [piece_end, piece_start]

theorem sampled (hp : 0 < h) (z : ℝ) :
    IsSampledFeedback (grid h hp) feedback (piece h z) (input h z) := by
  intro n
  change -sample h z n = -piece h z n ((grid h hp).tick n)
  rw [piece_start]

/-- Subtract the candidate affine trajectory. The difference has zero derivative,
so the mean value inequality forces it to vanish on the whole segment. -/
theorem segment_unique {a b v : ℝ} {y : ℝ → ℝ} (hi : y a = v)
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt y (-v) (Icc a b) t) {t : ℝ}
    (ht : t ∈ Icc a b) : y t = segment a v t := by
  have hz (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivWithinAt (y - segment a v) 0 (Icc a b) s := by
    simpa only [sub_self] using
      (hd s hs).sub (segment_deriv a v s).hasDerivWithinAt
  have ha : (y - segment a v) a = 0 := by simp [segment, hi]
  have he := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := 0) (f' := fun _ ↦ 0) hz (by simp) (left_mem_Icc.mpr (ht.1.trans ht.2)) ht
  rw [ha, sub_zero, zero_mul, norm_le_zero_iff, Pi.sub_apply, sub_eq_zero] at he
  exact he

/-- With a specified initial value, the held dynamics and the feedback equation
determine the entire execution, not only its values at the updates. -/
theorem formula {hp : 0 < h} (hx : IsHeldExecution (grid h hp) integrator u x)
    (hu : IsSampledFeedback (grid h hp) feedback x u) (hz : x 0 0 = z) (n : ℕ) :
    EqOn (x n) (piece h z n) (Icc ((grid h hp).tick n) ((grid h hp).tick (n + 1))) := by
  have step (m : ℕ) (hi : x m ((grid h hp).tick m) = sample h z m) :
      EqOn (x m) (piece h z m) (Icc ((grid h hp).tick m) ((grid h hp).tick (m + 1))) := by
    have hc : u m = -sample h z m := by
      rw [hu m]
      change -x m _ = _
      rw [hi]
    intro t ht
    change x m t = segment ((m : ℝ) * h) (sample h z m) t
    rw [← tick hp m]
    refine segment_unique hi (fun s hs ↦ ?_) ht
    simpa only [integrator, closedLoop, ContinuousLinearMap.id_apply, zero_add, hc] using
      hx.execution.solution m s hs
  induction n with
  | zero => exact step 0 (by simp [tick, hz, sample])
  | succ n ih =>
    apply step
    rw [← hx.execution.join n, ih (right_mem_Icc.mpr
      (le_of_lt ((grid h hp).strict (Nat.lt_succ_self n)))), piece_end]

/-- If the initial value is positive, crossing occurs within just one long hold.
Zero is the fixed point for every positive period. -/
theorem pieces_safe_iff {hp : 0 < h} (hx : IsHeldExecution (grid h hp) integrator u x)
    (hu : IsSampledFeedback (grid h hp) feedback x u) (hz : 0 ≤ x 0 0) :
    (∀ n, ∀ t ∈ Icc ((grid h hp).tick n) ((grid h hp).tick (n + 1)), 0 ≤ x n t) ↔
      x 0 0 = 0 ∨ h ≤ 1 := by
  constructor
  · intro hs
    have hm := right_mem_Icc.mpr ((grid h hp).strict (Nat.lt_succ_self 0)).le
    have he := hs 0 _ hm
    rw [formula hx hu rfl 0 hm, piece_end] at he
    simp only [sample, Nat.zero_add, pow_one] at he
    rcases hz.eq_or_lt with heq | hpos
    · exact Or.inl heq.symm
    · exact Or.inr (sub_nonneg.mp (nonneg_of_mul_nonneg_left he hpos))
  · intro hc n t ht
    rw [formula hx hu rfl n ht, piece, segment, sample]
    rcases hc with heq | hle
    · simp [heq]
    · have hub := ht.2
      rw [tick_succ] at hub
      exact mul_nonneg (sub_nonneg.mpr (by linarith))
        (mul_nonneg (pow_nonneg (sub_nonneg.mpr hle) n) hz)

/-- A positive period is safe for all nonnegative initial states precisely up to
one second. The constructor `held` supplies an execution from every initial state. -/
def SafePeriod (h : ℝ) (hp : 0 < h) : Prop :=
  ∀ (u : ℕ → ℝ) (x : ℕ → ℝ → ℝ), IsHeldExecution (grid h hp) integrator u x →
    IsSampledFeedback (grid h hp) feedback x u → 0 ≤ x 0 0 →
      ∀ t ≥ 0, 0 ≤ (grid h hp).stitch x t

theorem safe_iff {hp : 0 < h} (hx : IsHeldExecution (grid h hp) integrator u x)
    (hu : IsSampledFeedback (grid h hp) feedback x u) (hz : 0 ≤ x 0 0) :
    (∀ t ≥ 0, 0 ≤ (grid h hp).stitch x t) ↔ x 0 0 = 0 ∨ h ≤ 1 := by
  have hs := hx.execution.safe_iff_of_tendsto (Ici 0) (Schedule.periodic_tendsto 0 h hp)
  rw [show (grid h hp).tick 0 = 0 by simp [tick]] at hs
  exact hs.trans (pieces_safe_iff hx hu hz)

theorem safe_period_iff (hp : 0 < h) : SafePeriod h hp ↔ h ≤ 1 := by
  constructor
  · intro hs
    have hi : 0 ≤ piece h 1 0 0 := by rw [initial]; exact zero_le_one
    have hr := (safe_iff (held hp 1) (sampled hp 1) hi).mp
      (hs _ _ (held hp 1) (sampled hp 1) hi)
    exact hr.resolve_left (by rw [initial]; exact one_ne_zero)
  · exact fun hle _ _ hx hu hz ↦ (safe_iff hx hu hz).mpr (Or.inr hle)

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
  norm_num [input, piece, segment, sample]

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
  simp [piece, segment, sample]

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

end SampledIntegrator
