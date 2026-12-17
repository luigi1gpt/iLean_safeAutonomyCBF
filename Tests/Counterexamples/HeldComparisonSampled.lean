module

import all Tests.Counterexamples.HeldHOCBF
import ILeanSafeAutonomyCBF.SampledData.Coverage
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! # The sampled trajectory of counterexample 54

Halving the initial state and commands of counterexample 44 preserves the
piecewise solution equations. The clock, input box and barrier gains are
unchanged. The quadratic first piece determines the entire unsafe interval.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open SafeAutonomyCBF.SampledData Examples.DoubleIntegrator Counterexamples.HeldHOCBF

namespace Counterexamples.HeldComparison

noncomputable section

def commands : ℕ → ℝ
  | 0 => 1 / 2
  | _ + 1 => 0

def pieces : ℕ → ℝ → ℝ × ℝ
  | 0 => fun t ↦ (7 / 12800 - t / 40 + t ^ 2 / 4, t / 2 - 1 / 40)
  | _ + 1 => fun t ↦ (7 / 12800 + (t - 1 / 10) / 40, 1 / 40)

theorem half_state (n : ℕ) : pieces n = (1 / 2 : ℝ) • path n := by
  funext t
  cases n <;> ext <;> simp [pieces, path] <;> ring

theorem held : IsHeldExecution τ plant commands pieces := by
  refine ⟨fun n ↦ ?_, ⟨fun n t ht ↦ ?_, fun n ↦ ?_⟩⟩
  · cases n <;> norm_num [plant, commands]
  · have hu : commands n = (1 / 2 : ℝ) * cmd n := by cases n <;> simp [commands, cmd]
    rw [half_state, hu]
    simpa [closedLoop, plant, integrator] using
      (execution.execution.solution n t ht).const_smul (1 / 2 : ℝ)
  · rw [half_state, half_state, Pi.smul_apply, Pi.smul_apply, execution.execution.join]

theorem covers : τ.Covers (Ici 0) := by
  simpa [τ, Schedule.periodic] using
    τ.covers_of_tendsto (Schedule.periodic_tendsto 0 (1 / 10) (by norm_num))

theorem at_tick (n : ℕ) : τ.stitch pieces (τ.tick n) = pieces n (τ.tick n) :=
  held.execution.stitch_eq ⟨le_rfl, (τ.strict n.lt_succ_self).le⟩

theorem sampled_initial : τ.stitch pieces 0 = (7 / 12800, -1 / 40) := by
  simpa [τ, Schedule.periodic, pieces, neg_div] using at_tick 0

theorem tick_strict (n : ℕ) :
    ∀ i < 2, 0 < plant.hocbfPsi b gain i (τ.tick n, τ.stitch pieces (τ.tick n)) := by
  rw [at_tick]
  intro i hi
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · change 0 < (pieces n (τ.tick n)).1
    cases n with
    | zero => norm_num [pieces, τ, Schedule.periodic]
    | succ n => simp only [pieces]; linarith [tick_pos n]
  · rw [first]
    cases n with
    | zero => norm_num [pieces, τ, Schedule.periodic]
    | succ n => simp only [pieces]; linarith [tick_pos n]

theorem tick_levels (n : ℕ) :
    τ.stitch pieces (τ.tick n) ∈ plant.hocbfRegion b gain 2 (τ.tick n) :=
  fun i hi ↦ (tick_strict n i hi).le

theorem first_piece {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 10)) :
    τ.stitch pieces t = pieces 0 t :=
  held.execution.stitch_eq (by simpa [τ, Schedule.periodic] using ht)

theorem later_positive {t : ℝ} (ht : 1 / 10 ≤ t) : 0 < (τ.stitch pieces t).1 := by
  have ha := covers.mem_active (mem_Ici.mpr (le_trans (by norm_num) ht))
  unfold Schedule.stitch
  cases hn : τ.index t with
  | zero =>
    rw [hn] at ha
    exact (ht.not_gt (by simpa [τ, Schedule.periodic] using ha.2)).elim
  | succ n => simp only [pieces]; linarith

theorem midpoint : (τ.stitch pieces (1 / 20)).1 = -1 / 12800 := by
  rw [first_piece (by norm_num)]
  norm_num [pieces]

theorem minimum {t : ℝ} (ht : 0 ≤ t) : -1 / 12800 ≤ (τ.stitch pieces t).1 := by
  rcases le_total t (1 / 10) with he | hl
  · rw [first_piece ⟨ht, he⟩]
    simp only [pieces]
    linarith [sq_nonneg (t - 1 / 20)]
  · exact le_trans (by norm_num) (later_positive hl).le

theorem row_loss :
    plant.hocbfValue b gain 2 (1 / 40, τ.stitch pieces (1 / 40))
      (τ.hold commands (1 / 40)) = -1 := by
  rw [row, first_piece (by norm_num),
    τ.hold_eq commands (n := 0) (by norm_num [τ, Schedule.periodic])]
  norm_num [pieces, commands]

theorem roots_inside :
    0 < (4 - Real.sqrt 2) / 80 ∧
    (4 - Real.sqrt 2) / 80 < (4 + Real.sqrt 2) / 80 ∧
    (4 + Real.sqrt 2) / 80 < 1 / 10 := by
  have hp : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hu : Real.sqrt 2 < 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  exact ⟨by linarith, by linarith, by linarith⟩

theorem factor {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 10)) :
    (τ.stitch pieces t).1 =
      (t - (4 - Real.sqrt 2) / 80) * (t - (4 + Real.sqrt 2) / 80) / 4 := by
  rw [first_piece ht]
  simp only [pieces]
  linarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

theorem roots :
    (τ.stitch pieces ((4 - Real.sqrt 2) / 80)).1 = 0 ∧
    (τ.stitch pieces ((4 + Real.sqrt 2) / 80)).1 = 0 := by
  obtain ⟨hl, hm, hr⟩ := roots_inside
  rw [factor ⟨hl.le, (hm.trans hr).le⟩, factor ⟨(hl.trans hm).le, hr.le⟩]
  simp

/-- The open interval between the two roots is exactly the set of unsafe
times over the entire execution. -/
theorem crossing_iff {t : ℝ} (ht : 0 ≤ t) :
    (τ.stitch pieces t).1 < 0 ↔ t ∈ Ioo ((4 - Real.sqrt 2) / 80) ((4 + Real.sqrt 2) / 80) := by
  rcases le_total t (1 / 10) with he | hl
  · rw [factor ⟨ht, he⟩, div_lt_iff₀ (by norm_num), zero_mul, mul_neg_iff]
    simp only [sub_neg, sub_pos, mem_Ioo]
    exact ⟨fun h ↦ h.resolve_right (fun hh ↦ (roots_inside.2.1.trans hh.2).not_ge hh.1.le),
      Or.inl⟩
  · exact iff_of_false (later_positive hl).not_gt (fun h ↦ (h.2.trans roots_inside.2.2).not_ge hl)

end

end Counterexamples.HeldComparison
