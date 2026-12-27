module

import all Tests.Counterexamples.AccumulatingSchedule
import ILeanSafeAutonomyCBF.EventDriven.Dwell
import ILeanSafeAutonomyCBF.EventDriven.LowSequence
import ILeanSafeAutonomyCBF.SampledData.IntervalSafety
import ILeanSafeAutonomyCBF.EventDriven.Safety
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 149. Actual first contacts at a finite accumulation clock

Use the clock of counterexample 53, but derive each successive tick as the
unique first contact on an actual hold. The plant has bounded inputs, the
model is synchronized with no drift correction and the error boxes are fixed.
No optimality or cumulative drift update is prescribed.
-/

open Set Filter SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven SafeAutonomyCBF.SampledData
open scoped Topology

namespace Counterexamples.EventZeno

noncomputable section

abbrev E := ℝ × ℝ

def plant : ControlAffineSystem E E where
  f z := (1, z.1)
  g _ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  inputs := Icc (-1, -1) (1, 1)
  closed_inputs := isClosed_Icc
  drift_lip := ((LipschitzWith.const _).prodMk LipschitzWith.prod_fst).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def model : ControlAffineSystem E E where
  f _ := (1, 0)
  g _ := ContinuousLinearMap.id ℝ E
  inputs := Icc (-1, -1) (1, 1)
  closed_inputs := isClosed_Icc
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def coord : Bool → E →L[ℝ] ℝ
  | false => ContinuousLinearMap.fst ℝ ℝ ℝ
  | true => ContinuousLinearMap.snd ℝ ℝ ℝ

theorem coordinates :
    CoordinatesMatch (field plant) model coord univ univ (fun _ ↦ 1) := by
  refine ⟨⟨inferInstance, inferInstance, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro z w h
    exact Prod.ext (congrFun h false) (congrFun h true)
  · intro w
    refine ⟨(w false, w true), ?_⟩
    funext i
    cases i <;> rfl
  · intro i
    refine hasInputDegreeOn_field_iff.mpr (hasRelativeDegreeOn_one_iff.mpr
      ⟨univ_nonempty, fun z _ ↦ (coord i).differentiableAt, ?_⟩)
    intro z _ h
    rw [lieG, (coord i).hasFDerivAt.fderiv] at h
    have hu := DFunLike.congr_fun h (1, 1)
    cases i <;> norm_num [coord, plant] at hu
  · intro i
    refine hasRelativeDegreeOn_one_iff.mpr
      ⟨univ_nonempty, fun z _ ↦ (coord i).differentiableAt, ?_⟩
    intro z _ h
    rw [lieG, (coord i).hasFDerivAt.fderiv] at h
    have hu := DFunLike.congr_fun h (1, 1)
    cases i <;> exact one_ne_zero hu

abbrev τ := AccumulatingSchedule.clock
abbrev a (n : ℕ) := τ.tick n
def gap (n : ℕ) := (1 - a n) / 2
def u (n : ℕ) : E := (0, gap n)

theorem first_zero : a 0 = 0 := AccumulatingSchedule.start

theorem tick_bounds (n : ℕ) : 0 ≤ a n ∧ a n < 1 :=
  ⟨first_zero ▸ τ.strict.monotone (Nat.zero_le n), AccumulatingSchedule.below n⟩

theorem gap_bounds (n : ℕ) : 0 < gap n ∧ gap n ≤ 1 / 2 := by
  obtain ⟨h₀, h₁⟩ := tick_bounds n
  unfold gap
  constructor <;> linarith

theorem next (n : ℕ) : a (n + 1) = a n + gap n := by
  simp only [gap, a, τ, AccumulatingSchedule.clock, pow_succ]
  ring

theorem input (n : ℕ) : u n ∈ model.inputs := by
  obtain ⟨h, h'⟩ := gap_bounds n
  change ((-1 : ℝ) ≤ 0 ∧ (-1 : ℝ) ≤ gap n) ∧ ((0 : ℝ) ≤ 1 ∧ gap n ≤ 1)
  exact ⟨⟨by norm_num, by linarith⟩, by norm_num, by linarith⟩

/-- Exact second state at each event, starting at 3. -/
def height (n : ℕ) := 3 + a n + (1 - (1 - a n) ^ 2) / 6

def x (n : ℕ) (t : ℝ) : E := (t, height n + (t - a n) + (t - a n) ^ 2 / 2)

def y (n : ℕ) (t : ℝ) : E := (t, height n + gap n * (t - a n))

theorem height_bounds (n : ℕ) : 3 ≤ height n ∧ height n < 5 := by
  obtain ⟨h₀, h₁⟩ := tick_bounds n
  unfold height
  constructor <;> nlinarith [sq_nonneg (1 - a n)]

theorem start (n : ℕ) : x n (a n) = (a n, height n) ∧ y n (a n) = (a n, height n) := by
  simp [x, y]

theorem join (n : ℕ) : x n (a (n + 1)) = x (n + 1) (a (n + 1)) := by
  rw [(start _).1]
  refine Prod.ext rfl ?_
  change height n + (a (n + 1) - a n) + (a (n + 1) - a n) ^ 2 / 2 = height (n + 1)
  rw [height, height, next, gap]
  ring

theorem reset (n : ℕ) : IsModelReset model model (x n (a (n + 1)))
    (y n (a (n + 1))) (y (n + 1) (a (n + 1))) 0 := by
  refine ⟨?_, (add_zero _).symm⟩
  rw [join, (start _).1, (start _).2]

theorem dx (n : ℕ) (t : ℝ) : HasDerivAt (x n) (field plant (x n t) (u n)) t := by
  have hd : HasDerivAt (fun s ↦ s - a n) 1 t := (hasDerivAt_id' t).sub_const (a n)
  have hh : HasDerivAt (fun s ↦ height n + (s - a n)) 1 t := hd.const_add (height n)
  have hp : HasDerivAt (fun s ↦ (s - a n) ^ 2 / 2) (2 * (t - a n) ^ (2 - 1 : ℕ) * 1 / 2) t := by
    simpa using (hd.pow 2).div_const 2
  have h := HasDerivAt.add hh hp
  have he : field plant (x n t) (u n) = (1, 1 + 2 * (t - a n) ^ (2 - 1 : ℕ) * 1 / 2) := by
    norm_num [field, plant, u, x, gap]
    ring
  rw [he]
  exact (hasDerivAt_id' t).prodMk h

theorem dy (n : ℕ) (t : ℝ) : HasDerivAt (y n) (field model (y n t) (u n)) t := by
  have hd : HasDerivAt (fun s ↦ s - a n) 1 t := (hasDerivAt_id' t).sub_const (a n)
  have he : field model (y n t) (u n) = (1, gap n * 1) := by simp [field, model, u]
  rw [he]
  exact (hasDerivAt_id' t).prodMk ((hd.const_mul (gap n)).const_add (height n))

theorem joint_run (n : ℕ) :
    IsJointRunOn (field plant) model (fun _ ↦ u n) (x n) (y n) (Icc (a n) (a (n + 1))) :=
  ⟨fun _ _ ↦ input n, fun t _ ↦ (dx n t).hasDerivWithinAt,
    fun t _ ↦ (dy n t).hasDerivWithinAt⟩

theorem held : IsHeldExecution τ plant u x :=
  ⟨input, ⟨fun n ↦ (joint_run n).plant, join⟩⟩

def M (n : ℕ) := observe coord (field plant) model (x n) (y n) (u n)
  (a n) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)

theorem rate_eq (n : ℕ) (t : ℝ) : (M n).de t true = t + gap n := by
  change t + 2 * gap n - (0 + gap n) = t + gap n
  ring

/-- Neither state error nor model displacement hits, even at the event. -/
theorem other_faces (n : ℕ) {t : ℝ} (ht : t ∈ Icc (a n) (a (n + 1))) :
    (∀ i, |(M n).e t i| < 1) ∧ |(M n).de t false| < 1 ∧
    ∀ i, |(M n).shift t i| < 1 := by
  obtain ⟨hg, hu⟩ := gap_bounds n
  have hd := sub_nonneg.mpr ht.1
  have he : t - a n ≤ gap n := by linarith [ht.2, next n]
  have hd' := he.trans hu
  have hmul : 0 ≤ gap n * (t - a n) := mul_nonneg hg.le hd
  have hmul' := mul_le_mul_of_nonneg_right hu hd
  have hs := mul_le_mul_of_nonneg_right hd' hd
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | _)
    · change |t - t| < 1
      simp
    · change |height n + (t - a n) + (t - a n)^2 / 2 - (height n + gap n * (t - a n))| < 1
      rw [abs_lt]
      constructor <;> nlinarith [sq_nonneg (t - a n)]
  · change |(1 + 0 : ℝ) - (1 + 0)| < 1
    norm_num
  · rintro (_ | _)
    · change |t - a n| < 1
      rw [abs_of_nonneg hd]
      linarith
    · change |(y n t).2 - (y n (a n)).2| < 1
      rw [(start n).2]
      change |height n + gap n * (t - a n) - height n| < 1
      rw [abs_lt]
      constructor <;> linarith

theorem inside (n : ℕ) {t : ℝ} (ht : t ∈ Ico (a n) (a (n + 1))) : (M n).Inside t := by
  obtain ⟨he, hd, hs⟩ := other_faces n (Ico_subset_Icc_self ht)
  refine ⟨he, ?_, hs⟩
  rintro (_ | _)
  · exact hd
  · change |(M n).de t true| < 1
    rw [rate_eq, abs_of_nonneg (add_nonneg ((tick_bounds n).1.trans ht.1) (gap_bounds n).1.le)]
    linarith [ht.2, next n, show gap n = (1 - a n) / 2 from rfl]

theorem start_inside (n : ℕ) : (M n).Inside (a n) :=
  inside n ⟨le_rfl, τ.strict n.lt_succ_self⟩

theorem first (n : ℕ) : FirstAfter (M n).Hit (a n) (a (n + 1)) := by
  refine ⟨τ.strict n.lt_succ_self, Or.inr (Or.inl ⟨true, ?_⟩),
    fun t ht ↦ (inside n ⟨ht.1.le, ht.2⟩).not_hit⟩
  change |(M n).de (a (n + 1)) true| = 1
  rw [rate_eq, next, gap, show a n + (1 - a n) / 2 + (1 - a n) / 2 = 1 by ring, abs_one]

theorem margin (n : ℕ) :
    1 - |(M n).de (a n) true| = gap n ∧ a (n + 1) - a n = gap n := by
  rw [rate_eq, abs_of_nonneg (add_nonneg (tick_bounds n).1 (gap_bounds n).1.le), next, gap]
  constructor <;> ring

theorem arbitrarily_small (η : ℝ) (hη : 0 < η) :
    ∃ n, 1 - |(M n).de (a n) true| < η ∧ a (n + 1) - a n < η := by
  obtain ⟨n, hn⟩ := (AccumulatingSchedule.limit.eventually
    (lt_mem_nhds (show 1 - η < 1 by linarith))).exists
  change 1 - η < a n at hn
  refine ⟨n, ?_⟩
  rw [(margin n).1, (margin n).2, gap]
  constructor <;> linarith

def dir : Bool → E
  | false => (1, 0)
  | true => (0, 1)

def coeff (n : ℕ) : Bool → ℝ
  | false => 0
  | true => gap n

theorem applied (n : ℕ) : command dir (coeff n) = u n := by
  simp [command, dir, coeff, u]

def C (n : ℕ) : Cell E Bool :=
  ⟨coord, univ, (a n, height n), fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, coord true⟩

def R (n : ℕ) : Envelope Bool :=
  ⟨0, height n - 2, -1, fun i ↦ (dir i).2, fun i ↦ (dir i).2⟩

theorem exact_bounds (n : ℕ) : Exact (C n) model id dir (R n) := by
  let p : E × E × E := ((a n, height n - 1), (0, -1), (0, -1))
  have hh := (height_bounds n).1
  have hp : p ∈ (C n).points := by
    refine ⟨⟨mem_univ _, ?_⟩, ?_, ?_, ?_⟩
    · rintro (_ | _) <;> norm_num [C, p, coord]
      linarith
    · rintro (_ | _) <;> norm_num [C, p, coord]
    · change 0 ≤ height n - 1 + -1
      linarith
    · rintro (_ | _) <;> norm_num [C, p, coord]
  have hf (q : E × E × E) : (C n).drift model q = 0 := by
    rw [Cell.drift, show (C n).b = coord true from rfl, (coord true).hasFDerivAt.fderiv]
    rfl
  have hn (q : E × E × E) : (C n).noise q = q.2.2.2 := by
    rw [Cell.noise, show (C n).b = coord true from rfl, (coord true).hasFDerivAt.fderiv]
    rfl
  have hg (q : E × E × E) (i : Bool) : (C n).col model (dir i) q = (dir i).2 := by
    rw [Cell.col, show (C n).b = coord true from rfl, (coord true).hasFDerivAt.fderiv]
    rfl
  refine ⟨⟨⟨p, hp, hf p⟩, ?_⟩, ⟨⟨p, hp, ?_⟩, ?_⟩, ⟨⟨p, hp, hn p⟩, ?_⟩,
    fun i ↦ ⟨⟨p, hp, hg p i⟩, ?_⟩, fun i ↦ ⟨⟨p, hp, hg p i⟩, ?_⟩⟩
  · rintro _ ⟨q, _, rfl⟩
    exact (hf q).ge
  · change height n - 1 + -1 = height n - 2
    ring
  · rintro _ ⟨q, hq, rfl⟩
    have hz : height n - 1 ≤ q.1.2 := (hq.1.2 true).1
    have he : -1 ≤ q.2.1.2 := (abs_le.mp (hq.2.1 true)).1
    change height n - 2 ≤ q.1.2 + q.2.1.2
    linarith
  · rintro _ ⟨q, hq, rfl⟩
    rw [hn]
    exact (abs_le.mp (hq.2.2.2 true)).1
  · rintro _ ⟨q, _, rfl⟩
    exact (hg q i).ge
  · rintro _ ⟨q, _, rfl⟩
    exact (hg q i).le

theorem row_value (n : ℕ) : (R n).row (coeff n) = height n - 3 + gap n := by
  simp [R, Envelope.row, Robust.robustRow, Robust.signedTerm, dir, coeff, (gap_bounds n).1.le]
  ring

theorem positive (n : ℕ) : 0 < (R n).row (coeff n) := by
  rw [row_value]
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr (height_bounds n).1) (gap_bounds n).1

theorem confirmed (n : ℕ) (t : ℝ) (ht : t ∈ Icc (a n) (a (n + 1))) :
    0 ≤ (x n t).2 ∧ 0 ≤ rate (field plant) (coord true) (x n t) (u n) + (x n t).2 := by
  have hh : 0 ≤ (C n).b (x n (a n)) := by
    rw [(start n).1]
    exact le_trans (by norm_num : (0 : ℝ) ≤ 3) (height_bounds n).1
  have h := theorem71_on_hold (x := x n) (y := y n) (a := a n) (b := a (n + 1))
    (exact_bounds n) (positive n).le rfl (start n).2.symm (coordinates.output true)
    (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) hh
    (by rw [applied]; exact joint_run n)
    (by
      rw [applied]
      change ContinuousOn (fun s ↦ ((1 : ℝ) + 0, s + 2 * gap n)) _
      exact continuousOn_const.prodMk (continuousOn_id.add continuousOn_const))
    (by rw [applied]; exact start_inside n)
    (by rw [applied]; exact first n) t ht
  rw [applied] at h
  exact h

/-- The chosen commands are robust-feasible. Zero is also robust-feasible
and has strictly smaller squared input norm. This comparison leaves out CLF
slack and makes no claim of QP optimality. -/
theorem cheaper_input (n : ℕ) :
    (0 : E) ∈ model.inputs ∧ 0 ≤ (R n).row 0 ∧ ‖(0 : E)‖ ^ 2 < ‖u n‖ ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · change ((-1 : ℝ) ≤ 0 ∧ (-1 : ℝ) ≤ 0) ∧ ((0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 1)
    norm_num
  · simp [R, Envelope.row, Robust.robustRow, Robust.signedTerm]
    linarith [(height_bounds n).1]
  · have hne : u n ≠ 0 := fun e ↦ (gap_bounds n).1.ne' (congrArg Prod.snd e)
    rw [norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact pow_pos (norm_pos_iff.mpr hne) _

/-- Pad the velocity-error samples by zero before the first hold.
Each positive index uses the preceding command up to contact. -/
def sample : ℕ → E
  | 0 => 0
  | n + 1 => errorRate (field plant) model (x n (a (n + 1))) (y n (a (n + 1))) (u n)

theorem sum_pos (n : ℕ) : (driftSum sample (n + 1)).2 = (n : ℝ) + 1 := by
  have hs (k : ℕ) : (sample (k + 1)).2 = 1 := by
    change (M k).de (a (k + 1)) true = 1
    rw [rate_eq, next, gap]
    ring
  induction n with
  | zero =>
    rw [driftSum, Finset.sum_range_succ, Finset.sum_range_one, show sample 0 = 0 from rfl,
      zero_add, hs]
    norm_num
  | succ n ih =>
    rw [driftSum, Finset.sum_range_succ, Prod.snd_add, hs]
    unfold driftSum at ih
    rw [ih, Nat.cast_succ]

theorem not_cumulative (n : ℕ) :
    ¬ IsModelReset model model (x n (a (n + 1))) (y n (a (n + 1)))
      (y (n + 1) (a (n + 1))) (driftSum sample (n + 1)) := by
  intro h
  have he := congrArg Prod.snd h.drift
  change 0 = 0 + (driftSum sample (n + 1)).2 at he
  rw [sum_pos] at he
  linarith [(Nat.cast_nonneg (α := ℝ) n)]

theorem bounded (n : ℕ) (t : ℝ) (ht : t ∈ Icc (a n) (a (n + 1))) :
    0 ≤ (x n t).1 ∧ (x n t).1 < 1 ∧ 3 ≤ (x n t).2 ∧ (x n t).2 < 5 := by
  refine ⟨(tick_bounds n).1.trans ht.1, ht.2.trans_lt (tick_bounds _).2, ?_, ?_⟩
  · change 3 ≤ height n + (t - a n) + (t - a n) ^ 2 / 2
    linarith [ht.1, (height_bounds n).1, sq_nonneg (t - a n)]
  · have hf : (x n (a (n + 1))).2 < 5 := by
      rw [join, (start _).1]
      exact (height_bounds _).2
    apply lt_of_le_of_lt _ hf
    change height n + (t - a n) + (t - a n) ^ 2 / 2 ≤
      height n + (a (n + 1) - a n) + (a (n + 1) - a n) ^ 2 / 2
    have hs := pow_le_pow_left₀ (sub_nonneg.mpr ht.1)
      (show t - a n ≤ a (n + 1) - a n by linarith [ht.2]) 2
    linarith [ht.2]

theorem counterexample149 :
    CoordinatesMatch (field plant) model coord univ univ (fun _ ↦ 1) ∧
    MatchesOutput (field plant) model (coord true) univ univ 1 ∧
    x 0 0 = (0, 3) ∧ y 0 0 = (0, 3) ∧ IsHeldExecution τ plant u x ∧
    (∀ n, IsJointRunOn (field plant) model (fun _ ↦ u n) (x n) (y n)
      (Icc (a n) (a (n + 1))) ∧
      IsModelReset model model (x n (a (n + 1))) (y n (a (n + 1)))
        (y (n + 1) (a (n + 1))) 0 ∧
      Exact (C n) model id dir (R n) ∧ 0 < (R n).row (coeff n) ∧
      (M n).Inside (a n) ∧ FirstAfter (M n).Hit (a n) (a (n + 1)) ∧
      ∀ t ∈ Icc (a n) (a (n + 1)), 0 ≤ (x n t).2 ∧
        0 ≤ rate (field plant) (coord true) (x n t) (u n) + (x n t).2) ∧
    (∀ η : ℝ, 0 < η → ∃ n, 1 - |(M n).de (a n) true| < η ∧ a (n + 1) - a n < η) ∧
    Tendsto a atTop (𝓝 1) ∧ τ.Covers (Ico 0 1) ∧ ¬ τ.Covers (Icc 0 1) ∧ ¬ τ.Covers (Ici 0) := by
  refine ⟨coordinates, coordinates.output true, ?_, ?_, held,
    fun n ↦ ⟨joint_run n, reset n, exact_bounds n, positive n, start_inside n,
      first n, confirmed n⟩, arbitrarily_small, AccumulatingSchedule.limit,
    AccumulatingSchedule.covers_iff.mpr Subset.rfl,
    AccumulatingSchedule.misses_limit.1, AccumulatingSchedule.misses_limit.2.1⟩
  · norm_num [x, height, first_zero]
  · norm_num [y, height, first_zero]

/-- A uniform unit growth constant works for all observations. The best
common margin on the n-th segment is exactly the n-th holding time. -/
theorem dwell (n : ℕ) : (M n).Dwell (a n) (a (n + 1)) (gap n) 1 := by
  obtain ⟨hg, hu⟩ := gap_bounds n
  have he (i : Bool) : (M n).e (a n) i = 0 := by
    change coord i (x n (a n) - y n (a n)) = 0
    rw [(start n).1, (start n).2, sub_self, map_zero]
  have hs (i : Bool) : (M n).shift (a n) i = 0 := by
    change coord i (y n (a n) - y n (a n)) = 0
    rw [sub_self, map_zero]
  have hm : |(0 : ℝ)| + gap n ≤ 1 := by rw [abs_zero]; linarith
  have hd (t : ℝ) : (M n).de t false = 0 := sub_self _
  refine ⟨fun i ↦ ⟨by rw [he]; exact hm, ?_⟩, ?_, fun i ↦ ⟨by rw [hs]; exact hm, ?_⟩⟩
  · intro t ht
    rw [he, sub_zero, one_mul]
    have hn := sub_nonneg.mpr ht.1
    cases i
    · change |t - t| ≤ _
      simpa using hn
    · have hl : t - a n ≤ gap n := by linarith [ht.2, next n]
      change |height n + (t - a n) + (t - a n)^2 / 2 - (height n + gap n * (t - a n))| ≤ _
      rw [abs_le]
      constructor <;> nlinarith [mul_le_mul_of_nonneg_right hl hn,
        mul_le_mul_of_nonneg_right hu hn, sq_nonneg (t - a n)]
  · rintro (_ | _)
    · refine ⟨by rw [hd]; exact hm, fun t ht ↦ ?_⟩
      rw [hd, hd, sub_zero, abs_zero, one_mul]
      exact sub_nonneg.mpr ht.1
    · refine ⟨?_, fun t ht ↦ ?_⟩
      · change |(M n).de (a n) true| + gap n ≤ 1
        linarith [(margin n).1]
      rw [rate_eq, rate_eq, add_sub_add_right_eq_sub, one_mul, abs_of_nonneg (sub_nonneg.mpr ht.1)]
  · intro t ht
    rw [hs, sub_zero, one_mul]
    have hn := sub_nonneg.mpr ht.1
    change |coord i (y n t - y n (a n))| ≤ _
    rw [(start n).2]
    cases i
    · exact (abs_of_nonneg hn).le
    · change |height n + gap n * (t - a n) - height n| ≤ _
      rw [add_sub_cancel_left, abs_of_nonneg (mul_nonneg hg.le hn)]
      exact mul_le_of_le_one_left hn (by linarith)

theorem no_uniform_margin :
    ¬ ∃ η : ℝ, 0 < η ∧ ∀ n, ∃ L, (M n).Dwell (a n) (a (n + 1)) η L := by
  rintro ⟨η, hη, h⟩
  obtain ⟨n, hsmall, _⟩ := arbitrarily_small η hη
  obtain ⟨_, hw⟩ := h n
  have hm : |(M n).de (a n) true| + η ≤ 1 := (hw.2.1 true).margin
  linarith

/-- Transfer the individual certificates to the physical stitched trajectory.
The old command is used at the right endpoint in each monitor. -/
def piece (n : ℕ) : LowPiece Bool Bool (field plant) (coord true)
    (τ.stitch x) (a n) (Icc (a n) (a (n + 1))) where
  y := y n
  A := model
  C := C n
  α := id
  dir := dir
  u := coeff n
  R := R n
  j := (R n).f + (R n).k + (R n).d
  D := univ
  out := rfl
  bound := (exact_bounds n).separate
  row := (positive n).le
  zero := rfl
  center := (start n).2.symm
  degree := (coordinates.output true).1
  plant := fun _ _ ↦ mem_univ _
  model := fun _ _ ↦ mem_univ _
  run := by
    rw [applied]
    exact ⟨(joint_run n).admissible, held.execution.solution_stitch n, (joint_run n).model⟩
  velocity := by
    rw [applied]
    have hc : ContinuousOn (fun s ↦ field plant (x n s) (u n)) (Icc (a n) (a (n + 1))) := by
      change ContinuousOn (fun s ↦ ((1 : ℝ) + 0, s + 2 * gap n)) _
      exact continuousOn_const.prodMk (continuousOn_id.add continuousOn_const)
    exact hc.congr fun _ ht ↦ congrArg (fun z ↦ field plant z (u n)) (held.execution.stitch_eq ht)
  inside := by
    have he : τ.stitch x (a n) = x n (a n) := held.execution.stitch_eq
      (n := n) ⟨le_rfl, (first n).1.le⟩
    rw [applied]
    simpa only [M, C, Monitor.Inside, observe, stateError, he] using start_inside n

theorem piece_first (n : ℕ) : FirstAfter (piece n).monitor.Hit (a n) (a (n + 1)) := by
  have eq (t : ℝ) (ht : t ∈ Icc (a n) (a (n + 1))) :
      (piece n).monitor.Hit t ↔ (M n).Hit t := by
    have hst : τ.stitch x t = x n t := held.execution.stitch_eq ht
    simp only [LowPiece.monitor, piece, M, Monitor.Hit, observe, stateError, hst, applied, C]
  exact ⟨(first n).1, (eq _ ⟨(first n).1.le, le_rfl⟩).mpr (first n).2.1,
    fun t ht h ↦ (first n).2.2 t ht ((eq t (Ioo_subset_Icc_self ht)).mp h)⟩

/-- The multi-hold theorem applies to the entire covered set [0,1). -/
theorem safe_before_limit : ∀ t ∈ Ico (0 : ℝ) 1, 0 ≤ (τ.stitch x t).2 := by
  refine theorem71_multi (τ := τ) piece piece_first ?_
    (AccumulatingSchedule.covers_iff.mpr Subset.rfl)
  have he := held.execution.stitch_eq (n := 0) (t := τ.tick 0) ⟨le_rfl, (first 0).1.le⟩
  rw [he, (start 0).1]
  exact le_trans (by norm_num : (0 : ℝ) ≤ 3) (height_bounds 0).1

end

end Counterexamples.EventZeno
