module

import all Examples.PACBFHoldDerivative
import all Tests.PACBFCommand
import ILeanSafeAutonomyCBF.Foundations.Nonnegative
import ILeanSafeAutonomyCBF.Synthesis.AdaptiveConsistency
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Counterexample 141. The same ACC force can hide a different auxiliary input

At the initial sample only ν is changed. The earlier fixed-policy test
continues to see the backup force. On the actual first-penalty trajectory
the hard row becomes negative for all sufficiently small positive times.
The backup policy itself still works. The altered command is feasible
and strictly different from the unique optimum.
-/

open Set Filter SafeAutonomyCBF SafeAutonomyCBF.PACBF
open Examples.ACC (gap rel)
open Examples.ACCResistance (table Model)
open Examples.PACBFForce (start)
open Examples.PACBFNoise Examples.PACBFACC
open Examples.PACBFHold (Q η worst backup_300 backupGood resistance_initial)
open Tests.PACBFCommand (along rebuild penalty penalty_derivative)

namespace Counterexamples.PACBFCommand

noncomputable section

def rate : ℝ := -13753 / 990000
def altered : Cmd := ((-2475, rate), (policy 0 start).2)
def p := penalty altered

def level (f : ℝ → ℝ × ℝ) (t : ℝ) :=
  RobustGap.level 2 (gap table.l₀ (f t)) (rel table.vp (f t)) (p t)

def margin (f : ℝ → ℝ × ℝ) (t : ℝ) :=
  RobustGap.row 2 (9 / 20) (gap table.l₀ (f t)) (rel table.vp (f t))
    (p t) (table.acceleration (f t).1 altered.1.1) altered.1.2 altered.2.1

def current (f : ℝ → ℝ × ℝ) (t : ℝ) :=
  point noisyRoad t 2 (9 / 20) η (f t) (p t)

theorem changed_only_rate :
    altered.1.1 = (policy 0 start).1.1 ∧ altered.2 = (policy 0 start).2 ∧
    altered.1.2 ≠ (policy 0 start).1.2 :=
  ⟨rfl, rfl, by norm_num [altered, policy, command, rate]⟩

theorem inconsistent (x : ℝ × ℝ) : ¬ SameHard altered (command x altered.1.1) :=
  Tests.PACBFCommand.rejects_auxiliary_change 0 altered 0 x (Or.inl changed_only_rate.2.2)

theorem initial_rows :
    Q.Feasible altered ∧ altered.1.2 + p 0 = 85247 / 990000 ∧
    Q.offset altered.1 + altered.2.1 * Q.slope = 0 := by
  have h := (noisyRoad.mem_iff 0 _).mp (legal covers_noisy 0 0 start.1)
  have hm : Q.offset altered.1 + altered.2.1 * Q.slope = 0 := by
    norm_num [Q, point, altered, policy, command, RobustGap.program, rate, RobustGap.row,
      RobustGap.level, gap, rel, Model.acceleration, Model.resistance, start, table,
      Real.sign_of_pos]
  refine ⟨⟨⟨h, ?_⟩, zero_le_one, hm.ge, fun i ↦ ?_⟩, ?_, hm⟩
  · change 0 ≤ rate + 1 / 10
    norm_num [rate]
  · change soft start (1 / 10) altered.1 i ≤ altered.2.2 i
    simp [soft, altered, policy, command, force]
  · norm_num [altered, p, penalty, rate]

theorem not_optimal : ¬ Q.IsOptimal altered := by
  intro h
  have hu := congrArg (fun z : Cmd ↦ z.1.1) (Examples.PACBFHold.initial_unique altered h)
  norm_num [altered, Examples.PACBFHold.best, Examples.PACBFHold.uStar] at hu

theorem penalty_deriv (t : ℝ) : HasDerivAt p altered.1.2 t :=
  penalty_derivative altered t

theorem terminal_mismatch : p (1 / 10) = 976247 / 9900000 ∧ p (1 / 10) ≠ 1 / 10 := by
  norm_num [p, penalty, altered, rate]

theorem aux_strict {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 10)) :
    49 / 500 ≤ p t ∧ 0 < altered.1.2 + p t := by
  norm_num [p, penalty, altered, rate]
  constructor <;> linarith [ht.2]

variable {ω : Noise} {f : ℝ → ℝ × ℝ}

/-- Extract the *physical* behavior and the reconstructed-row test from
the existing 300-step result. Both are blind to a change of ν. -/
theorem proxy (ω : Noise) :
    (∃ f, flow 0 start altered ω f) ∧
    ∀ f, flow 0 start altered ω f → ∀ t ∈ Icc (0 : ℝ) (1 / 10),
      backupGood (1 / 4) 0 altered t (f t) := by
  have h := (backup_300.2 ω)
  exact ⟨h.1, fun f hf ↦ ((h.2 f hf).2.1)⟩

/-- Change the initial command and use the original feedback thereafter.
The state used by the old test carries only speed and distance. -/
def modified : ℕ → ℝ × ℝ → Cmd
  | 0, _ => altered
  | k + 1, x => policy (k + 1) x

private theorem tail (N k : ℕ) (x : ℝ × ℝ)
    (h : Program.RobustRun (stages noisyRoad η) policy flow (good noisyRoad η)
      (1 / 10) N (k + 1) x) :
    Program.RobustRun (stages noisyRoad η) modified flow (good noisyRoad η)
      (1 / 10) N (k + 1) x := by
  induction N generalizing k x with
  | zero => exact h
  | succ N ih =>
    refine ⟨h.1, fun ω ↦ ⟨(h.2 ω).1, fun f hf ↦ ?_⟩⟩
    obtain ⟨h₀, hg, hn⟩ := (h.2 ω).2 f hf
    exact ⟨h₀, hg, ih (k + 1) _ hn⟩

/-- The unmodified guard accepts all 300 steps of the altered policy.
This says nothing about propagating the first penalty between samples. -/
theorem original_guard_300 :
    Program.RobustRun (stages noisyRoad η) modified flow (good noisyRoad η)
      (1 / 10) 300 0 start := by
  have h := Examples.PACBFHold.backup_all_steps 300
  refine ⟨?_, fun ω ↦ ⟨(h.2 ω).1, fun f hf ↦ ?_⟩⟩
  · simpa only [modified, stages, tick, Nat.cast_zero, zero_div, Q] using initial_rows.1
  · obtain ⟨h₀, hg, hn⟩ := (h.2 ω).2 f hf
    exact ⟨h₀, hg, tail 299 0 _ hn⟩

/-- A positive-length checked run would need agreement already at t = 0
of the first segment. No physical solution has been excluded. -/
theorem checked_rejects (N : ℕ) :
    ¬ Program.RobustRun (stages noisyRoad η) modified flow
      (Program.Checked (along noisyRoad η) rebuild (good noisyRoad η))
      (1 / 10) (N + 1) 0 start := by
  intro h
  obtain ⟨f, hf⟩ := (h.2 worst).1
  exact inconsistent (f 0) (((h.2 worst).2 f hf).2.1 0 (by norm_num)).2.1

theorem initial_value (hf : flow 0 start altered ω f) :
    level f 0 = 89 / 100 ∧ margin f 0 = 0 := by
  norm_num [level, margin, hf.1, p, penalty, altered, policy, command, rate, RobustGap.row,
    RobustGap.level, gap, rel, Model.acceleration, Model.resistance, start, table, Real.sign_of_pos]

/-- Under the worst constant disturbance the hard row gives the exact
derivative of the first level plus that level, since the last weight is 1. -/
theorem level_deriv (hf : flow 0 start altered worst f) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (1 / 10)) :
    HasDerivWithinAt (level f) (margin f t - level f t) (Icc (0 : ℝ) (1 / 10)) t := by
  have hv : HasDerivWithinAt (fun s ↦ (f s).1)
      (table.acceleration (f t).1 altered.1.1 + 9 / 20) (Icc (0 : ℝ) (1 / 10)) t :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := f t)).comp_hasDerivWithinAt t (hf.2 t ht)
  have hz : HasDerivWithinAt (fun s ↦ (f s).2) (table.vp - (f t).1 + -2)
      (Icc (0 : ℝ) (1 / 10)) t :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := f t)).comp_hasDerivWithinAt t (hf.2 t ht)
  convert! ((hv.const_sub table.vp).sub_const 2).add
    ((penalty_deriv t).hasDerivWithinAt.mul (hz.sub_const table.l₀)) using 1
  unfold margin RobustGap.row level RobustGap.level gap rel
  rw [show altered.2.1 = 1 from rfl]
  ring

theorem slope_exact (hf : flow 0 start altered worst f) :
    HasDerivWithinAt (margin f) (-(303936487 / 544500000)) (Ici 0) 0 := by
  have h := (hf.2 0 (by norm_num)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGE (by norm_num))
  have hv : HasDerivWithinAt (fun s ↦ (f s).1) (-8917 / 5500 + 9 / 20) (Ici 0) 0 := by
    convert! (hasFDerivAt_fst (𝕜 := ℝ) (p := f 0)).comp_hasDerivWithinAt 0 h using 1
    change -8917 / 5500 + 9 / 20 = table.acceleration (f 0).1 altered.1.1 + 9 / 20
    norm_num [hf.1, start, Model.acceleration, Model.resistance, table, Real.sign_of_pos, altered]
  have hz : HasDerivWithinAt (fun s ↦ (f s).2) (table.vp - (f 0).1 + -2) (Ici 0) 0 :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := f 0)).comp_hasDerivWithinAt 0 h
  have hr := resistance_initial.comp_hasDerivWithinAt_of_eq 0 hv (by rw [hf.1]; rfl)
  have ha := (hr.const_sub altered.1.1).div_const table.mass
  have hp := (penalty_deriv 0).hasDerivWithinAt (s := Ici 0)
  have hl := (level_deriv hf (t := 0) (by norm_num)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGE (by norm_num))
  rw [(initial_value hf).1, (initial_value hf).2] at hl
  convert! ((((ha.neg.sub_const (9 / 20)).add ((hz.sub_const table.l₀).const_mul altered.1.2)).add
    (hp.mul ((hv.const_sub table.vp).sub_const 2))).add (hl.const_mul altered.2.1)) using 1
  norm_num [p, penalty, altered, rate, policy, command, hf.1, start, table]

theorem held_iff (f : ℝ → ℝ × ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 10)) :
    (current f t).HeldFeasible altered ↔ 0 ≤ margin f t := by
  simp only [Program.HeldFeasible, current, point, RobustGap.feasible_iff]
  have hu := (noisyRoad.mem_iff t _).mp (legal covers_noisy t 0 start.1)
  exact ⟨fun ⟨_, _, _, _, h, _⟩ ↦ h,
    fun h ↦ ⟨soft (f t) (p t) altered.1, hu, (aux_strict ht).2.le,
      zero_le_one, h, fun _ ↦ le_rfl⟩⟩

/-- Even fresh algebraic slacks cannot repair the actual held row. -/
theorem immediate_failure (hf : flow 0 start altered worst f) :
    ∃ ε > (0 : ℝ), ε ≤ 1 / 10 ∧ ∀ t ∈ Ioo 0 ε,
      margin f t < 0 ∧ ¬ (current f t).HeldFeasible altered := by
  have hd := slope_exact hf
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left] at hd
  have hn : -(303936487 / 544500000 : ℝ) < 0 := by norm_num
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hd (Iio_mem_nhds hn))
  refine ⟨min u (1 / 10), lt_min hu (by norm_num), min_le_right _ _, fun t ht ↦ ?_⟩
  have hs : slope (margin f) 0 t < 0 := hsub ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
  rw [slope_neg_iff_of_le ht.1.le, (initial_value hf).2] at hs
  exact ⟨hs, fun h ↦ hs.not_ge ((held_iff f ⟨ht.1.le, ht.2.le.trans (min_le_right _ _)⟩).mp h)⟩

/-- Failure is specific to the held command. With the actual p(t), both
physical clearance and the first level stay positive and a new choice exists. -/
theorem safe_recovery (hf : flow 0 start altered ω f) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 10)) :
    891 / 10 ≤ gap table.l₀ (f t) ∧ 3 / 5 ≤ level f t ∧ (current f t).IsFeasible := by
  let b := fun s ↦ gap table.l₀ (f s) + 9 * s - 90
  have hvel (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (1 / 10)) : (f s).1 ≤ 20 :=
    ((proxy ω).2 f hf s hs).1.1.2
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (1 / 10)) :
      HasDerivWithinAt b (table.vp - (f s).1 + ω.w s + 9) (Icc (0 : ℝ) (1 / 10)) s := by
    have hz : HasDerivWithinAt (fun u ↦ (f u).2) (table.vp - (f s).1 + ω.w s)
        (Icc (0 : ℝ) (1 / 10)) s :=
      (hasFDerivAt_snd (𝕜 := ℝ) (p := f s)).comp_hasDerivWithinAt s (hf.2 s hs)
    have hn : HasDerivAt (fun u : ℝ ↦ 9 * u) 9 s := by
      simpa using (hasDerivAt_id' s).const_mul 9
    exact (((hz.sub_const table.l₀).add hn.hasDerivWithinAt).sub_const 90)
  have h := nonneg_of_deriv_nonneg_of_neg_on (y := b) (a := 0)
      (by norm_num [b, gap, hf.1, start, table]) hd (fun s hs _ ↦ by
        change 0 ≤ 1389 / 100 - (f s).1 + ω.w s + 9
        linarith [hvel s hs, (ω.hw s hs).1]) t ht
  have hb : 891 / 10 ≤ gap table.l₀ (f t) := by unfold b at h; linarith [ht.2]
  refine ⟨hb, ?_, (Examples.PACBFACC.feasible_iff _ _ _ _ _ _ _).mpr (Or.inl (by linarith))⟩
  have hp := mul_le_mul (aux_strict ht).1 hb (by norm_num) (by linarith [(aux_strict ht).1])
  change 3 / 5 ≤ 1389 / 100 - (f t).1 - 2 + p t * gap table.l₀ (f t)
  linarith [hvel t ht]

theorem counterexample141 :
    altered.1.1 = (policy 0 start).1.1 ∧ altered.2 = (policy 0 start).2 ∧
    (∀ x, ¬ SameHard altered (command x altered.1.1)) ∧ ¬ Q.IsOptimal altered ∧
    Program.RobustRun (stages noisyRoad η) modified flow (good noisyRoad η) (1 / 10) 300 0 start ∧
    (¬ Program.RobustRun (stages noisyRoad η) modified flow
      (Program.Checked (along noisyRoad η) rebuild (good noisyRoad η)) (1 / 10) 300 0 start) ∧
    Q.Feasible altered ∧ altered.1.2 + p 0 = 85247 / 990000 ∧
    Q.offset altered.1 + altered.2.1 * Q.slope = 0 ∧ p (1 / 10) ≠ 1 / 10 ∧
    (∀ ω : Noise, (∃ f, flow 0 start altered ω f) ∧
      ∀ f, flow 0 start altered ω f → ∀ t ∈ Icc (0 : ℝ) (1 / 10),
        backupGood (1 / 4) 0 altered t (f t) ∧
        49 / 500 ≤ p t ∧ 0 < altered.1.2 + p t ∧ 891 / 10 ≤ gap table.l₀ (f t) ∧
        3 / 5 ≤ level f t ∧ (current f t).IsFeasible) ∧
    ∀ f, flow 0 start altered worst f →
      level f 0 = 89 / 100 ∧ margin f 0 = 0 ∧
      HasDerivWithinAt (margin f) (-(303936487 / 544500000)) (Ici 0) 0 ∧
      ∃ ε > (0 : ℝ), ε ≤ 1 / 10 ∧ ∀ t ∈ Ioo 0 ε,
        margin f t < 0 ∧ ¬ (current f t).HeldFeasible altered :=
  ⟨changed_only_rate.1, changed_only_rate.2.1, inconsistent, not_optimal, original_guard_300,
    checked_rejects 299, initial_rows.1, initial_rows.2.1, initial_rows.2.2, terminal_mismatch.2,
    fun ω ↦ ⟨(proxy ω).1, fun f hf t ht ↦
      ⟨(proxy ω).2 f hf t ht, (aux_strict ht).1, (aux_strict ht).2, safe_recovery hf t ht⟩⟩,
    fun _ hf ↦ ⟨(initial_value hf).1, (initial_value hf).2, slope_exact hf, immediate_failure hf⟩⟩

end

end Counterexamples.PACBFCommand
