module

import all Tests.Counterexamples.OptimalZenoModel
import all Tests.Counterexamples.AccumulatingSchedule
import ILeanSafeAutonomyCBF.EventDriven.Program
import ILeanSafeAutonomyCBF.EventDriven.Dwell
import ILeanSafeAutonomyCBF.EventDriven.Reset
import ILeanSafeAutonomyCBF.SampledData.IntervalSafety
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The actual held executions, first contacts and cumulative updates of example 154 -/

open Set Filter SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven SafeAutonomyCBF.SampledData
open scoped Topology

namespace Counterexamples.OptimalZeno

noncomputable section


def err (n : ℕ) (t : ℝ) := σ n * ((1 - gap n) * (t - a n) + (t - a n) ^ 2 / 2)
def y (n : ℕ) (t : ℝ) := vec (4 * t - err n t) t

theorem start (n : ℕ) : y n (a n) = x (a n) := by
  simp [x, y, err]

theorem vec_deriv {f g : ℝ → ℝ} {f' g' t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ vec (f s) (g s)) (vec f' g') t := by
  have e (s r : ℝ) : vec s r = s • vec 1 0 + r • vec 0 1 := by
    apply ext₂
    · change s = s * 1 + r * 0
      ring
    · change r = s * 0 + r * 1
      ring
  rw [e]
  exact ((hf.smul_const (vec 1 0)).add (hg.smul_const (vec 0 1))).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ e _ _)

theorem dx (t : ℝ) : HasDerivAt x (field plant (x t) 1) t := by
  rw [plant_one]
  have h : HasDerivAt (fun s : ℝ ↦ 4 * s) 4 t := by
    simpa using (hasDerivAt_id' t).const_mul (4 : ℝ)
  exact vec_deriv h (hasDerivAt_id' t)

theorem dy (n : ℕ) (t : ℝ) : HasDerivAt (y n) (field (model n) (y n t) 1) t := by
  have hd : HasDerivAt (fun s ↦ s - a n) 1 t := (hasDerivAt_id' t).sub_const (a n)
  have he := ((hd.const_mul (1 - gap n)).add ((hd.pow 2).div_const 2)).const_mul (σ n)
  have h : HasDerivAt (fun s ↦ 4 * s - err n s) (4 - σ n * (1 + t - a (n+1))) t := by
    convert! ((hasDerivAt_id' t).const_mul (4 : ℝ)).sub he using 1
    rw [next]
    norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  rw [model_one]
  exact vec_deriv h (hasDerivAt_id' t)

theorem input : (1 : ℝ) ∈ box.inputs :=
  InputBox.mem_scalar.mpr ⟨le_rfl, by norm_num⟩

theorem joint_run (n : ℕ) :
    IsJointRunOn (field plant) (model n) (fun _ ↦ 1) x (y n) (seg n) :=
  ⟨fun _ _ ↦ input, fun t _ ↦ (dx t).hasDerivWithinAt,
    fun t _ ↦ (dy n t).hasDerivWithinAt⟩

theorem held : IsHeldExecution τ plant (fun _ ↦ 1) (fun _ ↦ x) :=
  ⟨fun _ ↦ input, ⟨fun n ↦ (joint_run n).plant, fun _ ↦ rfl⟩⟩

def M (n : ℕ) := observe coord (field plant) (model n) x (y n) 1
  (a n) (fun _ ↦ 4) (fun _ ↦ 1) (fun _ ↦ 4)

theorem error_rate (n : ℕ) (t : ℝ) :
    errorRate (field plant) (model n) (x t) (y n t) 1 =
      vec (σ n * (1 + t - a (n + 1))) 0 := by
  rw [errorRate, plant_one, model_one]
  apply ext₂
  · change 4 - (4 - σ n * (1 + t - a (n + 1))) = σ n * (1 + t - a (n + 1))
    ring
  · exact sub_self _

theorem rate_eq (n : ℕ) (t : ℝ) : (M n).de t 0 = σ n * (1 + t - a (n + 1)) := by
  change coord 0 (errorRate _ _ _ _ _) = _
  rw [error_rate]
  rfl

theorem rate_zero (n : ℕ) (t : ℝ) : (M n).de t 1 = 0 := by
  change coord 1 (errorRate _ _ _ _ _) = _
  rw [error_rate]
  rfl

/-- The event sample uses the old model through the right endpoint. The
initial index has zero padding, in the same convention as example 149. -/
def sample : ℕ → E
  | 0 => 0
  | n + 1 => errorRate (field plant) (model n) (x (a (n + 1))) (y n (a (n + 1))) 1

theorem sample_eq (n : ℕ) : sample (n + 1) = vec (σ n) 0 := by
  rw [sample, error_rate, add_sub_cancel_right, mul_one]

theorem cumulative (n : ℕ) : driftSum sample (n + 1) = vec (c (n + 1) - c n) 0 := by
  induction n with
  | zero =>
    rw [driftSum, Finset.sum_range_succ, Finset.sum_range_one, show sample 0 = 0 from rfl,
      zero_add, sample_eq]
    norm_num [σ, c]
  | succ n ih =>
    rw [driftSum, Finset.sum_range_succ, sample_eq]
    unfold driftSum at ih
    rw [ih, periodic_step]
    apply ext₂
    · rfl
    · exact zero_add _

theorem reset (n : ℕ) : IsModelReset (model n) (model (n + 1)) (x (a (n + 1)))
    (y n (a (n + 1))) (y (n + 1) (a (n + 1))) (driftSum sample (n + 1)) := by
  refine ⟨start _, ?_⟩
  rw [cumulative]
  apply ext₂
  · change c (n + 1) = c n + (c (n + 1) - c n)
    ring
  · exact (zero_add _).symm

theorem duration (n : ℕ) : a (n + 1) - a n = gap n := by rw [next, add_sub_cancel_left]

theorem duration_le (n : ℕ) {t : ℝ} (ht : t ∈ seg n) : t - a n ≤ gap n :=
  by linarith [ht.2, duration n]

theorem err_bound (n : ℕ) {t : ℝ} (ht : t ∈ seg n) : |err n t| ≤ t - a n := by
  have h := sub_nonneg.mpr ht.1
  have hu := duration_le n ht
  have hg := (gap_bounds n).2
  have hp := mul_nonneg (sub_nonneg.mpr (show gap n ≤ 1 by linarith)) h
  rw [err, abs_mul, sign_abs, one_mul, abs_of_nonneg
    (add_nonneg hp (div_nonneg (sq_nonneg _) (by norm_num)))]
  nlinarith [mul_le_mul_of_nonneg_right hu h, sq_nonneg (t - a n)]

theorem state_bound (n : ℕ) (i : Fin 2) {t : ℝ} (ht : t ∈ seg n) :
    |(M n).e t i| ≤ t - a n := by
  fin_cases i
  · change |4 * t - (4 * t - err n t)| ≤ _
    rw [sub_sub_cancel]
    exact err_bound n ht
  · change |t - t| ≤ _
    rw [sub_self, abs_zero]
    exact sub_nonneg.mpr ht.1

theorem shift_bound (n : ℕ) (i : Fin 2) {t : ℝ} (ht : t ∈ seg n) :
    |(M n).shift t i| ≤ 5 * (t - a n) := by
  change |coord i (y n t - y n (a n))| ≤ _
  rw [start]
  have h := sub_nonneg.mpr ht.1
  fin_cases i
  · change |4 * t - err n t - 4 * a n| ≤ _
    obtain ⟨he, he'⟩ := abs_le.mp (err_bound n ht)
    rw [abs_le]
    constructor <;> linarith
  · change |t - a n| ≤ _
    rw [abs_of_nonneg h]
    linarith

theorem abs_rate (n : ℕ) {t : ℝ} (ht : a n ≤ t) :
    |(M n).de t 0| = 1 + t - a (n + 1) := by
  rw [rate_eq, abs_mul, sign_abs, one_mul,
    abs_of_nonneg (by linarith [next n, (gap_bounds n).2])]

theorem margin (n : ℕ) : 1 - |(M n).de (a n) 0| = gap n := by
  rw [abs_rate n le_rfl, next]
  ring

theorem inside (n : ℕ) {t : ℝ} (ht : t ∈ Ico (a n) (a (n + 1))) : (M n).Inside t := by
  have h : t ∈ seg n := Ico_subset_Icc_self ht
  have hu := (duration_le n h).trans (gap_bounds n).2
  refine ⟨fun i ↦ (state_bound n i h).trans_lt ?_, ?_, fun i ↦ (shift_bound n i h).trans_lt ?_⟩
  · change t - a n < 4
    linarith
  · intro i
    fin_cases i
    · change |(M n).de t 0| < 1
      rw [abs_rate n ht.1]
      linarith [ht.2]
    · change |(M n).de t 1| < 1
      rw [rate_zero, abs_zero]
      exact zero_lt_one
  · change 5 * (t - a n) < 4
    linarith

theorem start_inside (n : ℕ) : (M n).Inside (a n) :=
  inside n ⟨le_rfl, τ.strict n.lt_succ_self⟩

theorem first (n : ℕ) : FirstAfter (M n).Hit (a n) (a (n + 1)) := by
  refine ⟨τ.strict n.lt_succ_self, Or.inr (Or.inl ⟨0, ?_⟩),
    fun t ht ↦ (inside n ⟨ht.1.le, ht.2⟩).not_hit⟩
  change |(M n).de (a (n + 1)) 0| = 1
  rw [rate_eq, add_sub_cancel_right, mul_one, sign_abs]

/-- One common growth bound works, but the available restart margin shrinks. -/
theorem dwell (n : ℕ) : (M n).Dwell (a n) (a (n + 1)) (gap n) 5 := by
  have he (i : Fin 2) : (M n).e (a n) i = 0 := by
    change coord i (x (a n) - y n (a n)) = 0
    rw [start, sub_self, map_zero]
  have hs (i : Fin 2) : (M n).shift (a n) i = 0 := by
    change coord i (y n (a n) - y n (a n)) = 0
    rw [sub_self, map_zero]
  have hm : |(0 : ℝ)| + gap n ≤ 4 := by rw [abs_zero]; linarith [(gap_bounds n).2]
  refine ⟨fun i ↦ ⟨by rw [he]; exact hm, ?_⟩, ?_, fun i ↦ ⟨by rw [hs]; exact hm, ?_⟩⟩
  · intro t ht
    rw [he, sub_zero]
    exact (state_bound n i ht).trans (by linarith [ht.1])
  · intro i
    fin_cases i
    · refine ⟨?_, fun t ht ↦ ?_⟩
      · change |(M n).de (a n) 0| + gap n ≤ 1
        linarith [margin n]
      · change |(M n).de t 0 - (M n).de (a n) 0| ≤ _
        rw [rate_eq, rate_eq, ← mul_sub, abs_mul, sign_abs, one_mul, sub_sub_sub_cancel_right,
          add_sub_add_left_eq_sub, abs_of_nonneg (sub_nonneg.mpr ht.1)]
        linarith [ht.1]
    · refine ⟨?_, fun t ht ↦ ?_⟩
      · change |(M n).de (a n) 1| + gap n ≤ 1
        rw [rate_zero, abs_zero]
        linarith [(gap_bounds n).2]
      · change |(M n).de t 1 - (M n).de (a n) 1| ≤ _
        rw [rate_zero, rate_zero, sub_zero, abs_zero]
        linarith [ht.1]
  · intro t ht
    rw [hs, sub_zero]
    exact shift_bound n i ht

theorem gap_limit : Tendsto gap atTop (𝓝 0) := by
  have h : Tendsto a atTop (𝓝 1) := AccumulatingSchedule.limit
  unfold gap
  simpa only [sub_self, zero_div] using ((tendsto_const_nhds (x := (1 : ℝ))).sub h).div_const 2

theorem no_uniform_margin :
    ¬ ∃ η : ℝ, 0 < η ∧ ∀ n, ∃ L, (M n).Dwell (a n) (a (n + 1)) η L := by
  rintro ⟨η, hη, h⟩
  obtain ⟨n, hsmall⟩ := (gap_limit.eventually (gt_mem_nhds hη)).exists
  obtain ⟨_, hw⟩ := h n
  have hm : |(M n).de (a n) 0| + η ≤ 1 := (hw.2.1 0).margin
  linarith [margin n]


end

end Counterexamples.OptimalZeno
