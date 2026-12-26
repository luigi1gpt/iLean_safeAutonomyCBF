module

public import Examples.PACBFHoldOptimum
public import ILeanSafeAutonomyCBF.Synthesis.AdaptiveHoldMargin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A robust backup for the noisy road in §6.2.3

The feedback fixes ν = 0 and r = 1. Its force is chosen before the noise
on each hold. Only the two algebraic slacks are recomputed along a path.
A uniform positive lower bound on the hard row allows the same tightening
at every sample, including the terminal feasibility check.
-/

open Set SafeAutonomyCBF.PACBF
open Examples.ACC (gap rel)
open Examples.ACCResistance (table Model)
open Examples.PACBFACC
open Examples.PACBFForce (start)
open Examples.PACBFNoise

namespace Examples.PACBFHold

@[expose] public noncomputable section

/-- Exact value of the original hard row for the first backup decision. -/
theorem backup_row_initial :
    Q.offset (policy 0 start).1 + (policy 0 start).2.1 * Q.slope = 13753 / 11000 := by
  rw [← tightened_zero, main_row]
  norm_num [excess, accel, policy, command, force]

theorem backup_feasible_iff (m : ℝ) :
    (tightened m).Feasible (policy 0 start) ↔ m ≤ 13753 / 11000 := by
  have h : Q.Feasible (policy 0 start) :=
    (command_iff _ _ _ _ _).mpr
      ⟨legal covers_noisy _ _ _, selected_row (start_band initial.1) initial.2⟩
  have he := backup_row_initial
  simp only [tightened, Program.Feasible]
  exact ⟨fun hz ↦ by linarith [hz.2.2.1], fun hm ↦ ⟨h.1, h.2.1, by linarith, h.2.2.2⟩⟩

theorem backup_feasible : (tightened (1 / 4)).Feasible (policy 0 start) :=
  (backup_feasible_iff _).mpr (by norm_num)

theorem backup_not_optimal {m : ℝ} (hm : 0 ≤ m) :
    ¬ (tightened m).IsOptimal (policy 0 start) := by
  intro hz
  have he := congrArg (fun z : Cmd ↦ z.1.1) (unique hm _ hz)
  norm_num [policy, command, force, best, uStar] at he

/-- The worst bound occurs in the first braking band. There the
speed-dependent part of the row is minimized at 20 m/s. -/
theorem backup_margin {x : ℝ × ℝ} {u : ℝ} (hb : Band u x.1) (hg : gapOK x) :
    3963 / 11000 ≤ PACBFACC.residual x u 1 := by
  have hv := hb.1
  have hd : 0 ≤ table.movingResistance x.1 := by
    simp only [Model.movingResistance, table]
    linarith [hv.1, sq_nonneg x.1]
  rw [PACBFACC.residual, RobustGap.row, Model.acceleration, ← table.moving_eq (by linarith [hv.1] :
    0 < x.1)]
  simp only [rel, show table.mass = 1650 from rfl, show table.vp = 1389 / 100 from rfl,
    zero_mul, add_zero, one_mul]
  have hlevel := hg.2
  simp only [rel, show table.vp = 1389 / 100 from rfl] at hlevel
  rcases hb.2 with hu | ⟨hu, hv'⟩ | ⟨hu, hv'⟩
  · have hq : 0 ≤ (20 - x.1) * (160 - (x.1 + 20) / 4) :=
      mul_nonneg (sub_nonneg.mpr hv.2) (by linarith [hv.2])
    have hr : 2001 / 10 ≤ table.movingResistance x.1 + 165 * (20 - x.1) := by
      simp only [Model.movingResistance, table]
      linarith
    linarith
  · linarith
  · unfold RobustGap.level
    linarith [hg.1]

/-- The same scalar subtraction as in the initial program, at any time
and physical state with the backup's constant penalty. -/
def backupPoint (m t : ℝ) (x : ℝ × ℝ) :=
  (point noisyRoad t 2 (9 / 20) η x (1 / 10)).reserve m

theorem backupPoint_initial (m : ℝ) : backupPoint m 0 start = tightened m := rfl

private theorem backup_point_feasible {m t u : ℝ} {x : ℝ × ℝ} (hm : m ∈ Icc (0 : ℝ) (3963 / 11000))
    (hu : u ∈ (noisyRoad.box.atTime t).inputs) (hb : Band u x.1) (hg : gapOK x) :
    (backupPoint m t x).Feasible (command x u) := by
  have h := (command_iff noisyRoad t η x u).mpr ⟨hu, selected_row hb hg⟩
  refine (Program.feasible_reserve_iff _ hm.1 _).mpr ⟨h, ?_⟩
  change m ≤ PACBFACC.residual x u 0 +
    1 * RobustGap.level 2 (gap table.l₀ x) (rel table.vp x) (1 / 10)
  have hr := hm.2.trans (backup_margin hb hg)
  unfold PACBFACC.residual RobustGap.row at hr ⊢
  linarith

/-- Exact margin over the entire tube. The witness is on its lower
distance boundary and is distinct from the prescribed initial state. -/
theorem backup_tube_iff {m : ℝ} (hm : 0 ≤ m) :
    (∀ k x, x ∈ tube k → (backupPoint m (tick k) x).Feasible (policy k x)) ↔
      m ≤ 3963 / 11000 := by
  constructor
  · intro h
    have hx : ((20, 911 / 10) : ℝ × ℝ) ∈ tube 0 := by
      norm_num [tube, speeds, gapOK, gap, rel, table, RobustGap.level]
    have hr := ((Program.feasible_reserve_iff _ hm _).mp (h 0 _ hx)).2
    norm_num [point, RobustGap.program, policy, force, command, RobustGap.row, RobustGap.level,
      gap, rel, table, Model.acceleration, Model.resistance, Real.sign_of_pos] at hr
    exact hr
  · intro h k x hx
    exact backup_point_feasible ⟨hm, h⟩ (legal covers_noisy _ _ _) (start_band hx.1) hx.2

def backupGood (m : ℝ) (k : ℕ) (z : Cmd) (t : ℝ) (x : ℝ × ℝ) : Prop :=
  good noisyRoad η k z t x ∧ 3963 / 11000 ≤ PACBFACC.residual x z.1.1 z.2.1 ∧
    (backupPoint m (tick k + t) x).Feasible (command x z.1.1)

theorem backup_all_steps (N : ℕ) :
    Program.RobustRun (stages noisyRoad η) policy flow (good noisyRoad η) (1 / 10) N 0 start :=
  all_steps noisyRoad covers_noisy η N

/-- Every disturbance path admits a physical solution. Every such solution
preserves the tightened row and returns to the tube at the next sample. -/
theorem backup_tight_all_steps {m : ℝ} (hm : m ∈ Icc (0 : ℝ) (3963 / 11000)) (N : ℕ) :
    Program.RobustRun (fun k ↦ backupPoint m (tick k)) policy flow (backupGood m)
      (1 / 10) N 0 start := by
  refine Program.robustRun_of_tube _ _ _ _ _ tube ?_ ?_ ?_ N initial
  · intro k x hx
    exact (backup_tube_iff hm.1).mpr hm.2 k x hx
  · intro k x hx ω
    exact exists_sol ω x _ (speed_range hx.1) (force_range _ _)
  · intro k x hx ω f hf
    change Sol ω x (force k x.1) f at hf
    have hs := gap_on hx.1 hx.2 hf
    refine ⟨hf.1, ?_, speed_next hx.1 hf, hs _ (right_mem_Icc.mpr (by norm_num))⟩
    intro t ht
    have hb := band_on hx.1 hf t ht
    have hu := legal covers_noisy (tick k + t) k x.1
    have hg := hs t ht
    refine ⟨?_, backup_margin hb hg, backup_point_feasible hm hu hb hg⟩
    exact ⟨hb.1, hg, hu, (command_iff _ _ _ _ _).mpr ⟨hu, selected_row hb hg⟩,
      (RobustGap.level_iff (by norm_num) _ _ _).mp hg.2⟩

theorem backup_300 :
    Program.RobustRun (fun k ↦ backupPoint (1 / 4) (tick k)) policy flow (backupGood (1 / 4))
      (1 / 10) 300 0 start :=
  backup_tight_all_steps (by norm_num [mem_Icc]) 300

end

end Examples.PACBFHold
