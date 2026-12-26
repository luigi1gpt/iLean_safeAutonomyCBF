module

import ILeanSafeAutonomyCBF.Synthesis.AdaptiveConsistency
import Examples.PACBFHoldBackup
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum

/-! # Hard-command consistency of the ACC backup

Every physical solution remains in the quantifiers. On the prescribed
policy, agreement of both auxiliary commands is enough to identify the
held first penalty with 1/10 throughout each segment. The two slacks are
allowed to change with the state.
-/

open Set SafeAutonomyCBF.PACBF
open Examples.PACBFACC Examples.PACBFHold Examples.PACBFNoise
open Examples.ACCResistance (table)
open Examples.PACBFForce (start)

namespace Tests.PACBFCommand

noncomputable section

abbrev State := ℝ × ℝ

def rebuild (_ : ℕ) (z : Cmd) (_ : ℝ) (x : State) := command x z.1.1

theorem agrees_iff (k : ℕ) (z : Cmd) (t : ℝ) (x : State) :
    SameHard z (rebuild k z t x) ↔ z.1.2 = 0 ∧ z.2.1 = 1 := by
  simp [SameHard, rebuild, command, Prod.ext_iff]

theorem agrees (k : ℕ) (x : State) (t : ℝ) (y : State) :
    SameHard (policy k x) (rebuild k (policy k x) t y) :=
  ⟨rfl, rfl⟩

/-- A command with the same physical input can still fail either check. -/
theorem rejects_auxiliary_change (k : ℕ) (z : Cmd) (t : ℝ) (x : State)
    (h : z.1.2 ≠ 0 ∨ z.2.1 ≠ 1) :
    ¬ SameHard z (rebuild k z t x) := by
  intro ha
  obtain ⟨hν, hr⟩ := (agrees_iff k z t x).mp ha
  exact h.elim (fun he ↦ he hν) (fun he ↦ he hr)

def penalty (z : Cmd) (t : ℝ) := 1 / 10 + z.1.2 * t

theorem penalty_derivative (z : Cmd) (t : ℝ) : HasDerivAt (penalty z) z.1.2 t := by
  unfold penalty
  simpa only [mul_one] using ((hasDerivAt_id' t).const_mul z.1.2).const_add (1 / 10)

/-- Every physical solution lifts to a trajectory with the actual auxiliary
derivative. This holds before any safety or command-consistency test. -/
theorem lift {k : ℕ} {x : State} {z : Cmd} {ω : Noise} {f : ℝ → State}
    (hf : flow k x z ω f) :
    (f 0, penalty z 0) = (x, 1 / 10) ∧ ∀ t ∈ Icc (0 : ℝ) (1 / 10),
      HasDerivWithinAt (fun s ↦ (f s, penalty z s))
        ((table.acceleration (f t).1 z.1.1 + ω.e t, table.vp - (f t).1 + ω.w t), z.1.2)
        (Icc (0 : ℝ) (1 / 10)) t := by
  change Sol ω x z.1.1 f at hf
  exact ⟨by simp [hf.1, penalty], fun t ht ↦
    (hf.2 t ht).prodMk (penalty_derivative z t).hasDerivWithinAt⟩

/-- A checked reconstruction pins the penalty even at the end of the
hold, so the next segment can use the same initial penalty. -/
def actual (P : ℕ → ℝ → State → Program (ℝ × ℝ) 2)
    (guard : ℕ → Cmd → ℝ → State → Prop)
    (k : ℕ) (z : Cmd) (t : ℝ) (x : State) : Prop :=
  guard k z t x ∧ z.1.2 = 0 ∧ z.2.1 = 1 ∧ penalty z t = 1 / 10 ∧
    HasDerivAt (penalty z) z.1.2 t ∧ (P k t x).HeldFeasible z

theorem actual_of_checked {P : ℕ → ℝ → State → Program (ℝ × ℝ) 2}
    {guard : ℕ → Cmd → ℝ → State → Prop} {stages' : ℕ → State → Program (ℝ × ℝ) 2}
    {N : ℕ}
    (h : Program.RobustRun stages' policy flow (Program.Checked P rebuild guard)
      (1 / 10) N 0 start) :
    Program.RobustRun stages' policy flow (actual P guard) (1 / 10) N 0 start := by
  apply h.heldFeasible.strengthen
  intro j x ω f _ t _ hg
  exact ⟨hg.1, rfl, rfl, by simp [penalty, policy, command], penalty_derivative _ _, hg.2⟩

def along (B : ForceBounds) (c : ℝ) (k : ℕ) (t : ℝ) (x : State) :=
  point B (tick k + t) 2 (9 / 20) c x (1 / 10)

theorem checked_iff (B : ForceBounds) (c : ℝ) (N : ℕ) :
    Program.RobustRun (stages B c) policy flow
      (Program.Checked (along B c) rebuild (good B c)) (1 / 10) N 0 start ↔
    Program.RobustRun (stages B c) policy flow (good B c) (1 / 10) N 0 start :=
  Program.robustRun_checked_iff fun j x _ f _ t _ hg ↦
    ⟨agrees j x t (f t), hg.2.2.2.1⟩

theorem all_checked (B : ForceBounds) (hB : Covers B) (c : ℝ) (N : ℕ) :
    Program.RobustRun (stages B c) policy flow
      (actual (along B c) (good B c)) (1 / 10) N 0 start :=
  actual_of_checked ((checked_iff B c N).mpr (all_steps B hB c N))

def reserved (m : ℝ) (k : ℕ) (t : ℝ) := backupPoint m (tick k + t)

theorem reserved_iff (m : ℝ) (N : ℕ) :
    Program.RobustRun (fun k ↦ backupPoint m (tick k)) policy flow
      (Program.Checked (reserved m) rebuild (backupGood m)) (1 / 10) N 0 start ↔
    Program.RobustRun (fun k ↦ backupPoint m (tick k)) policy flow
      (backupGood m) (1 / 10) N 0 start :=
  Program.robustRun_checked_iff fun j x _ f _ t _ hg ↦
    ⟨agrees j x t (f t), hg.2.2⟩

theorem all_reserved {m : ℝ} (hm : m ∈ Icc (0 : ℝ) (3963 / 11000)) (N : ℕ) :
    Program.RobustRun (fun k ↦ backupPoint m (tick k)) policy flow
      (actual (reserved m) (backupGood m)) (1 / 10) N 0 start :=
  actual_of_checked ((reserved_iff m N).mpr (backup_tight_all_steps hm N))

/-- The original and tightened 300-step results include the same actual
inputs on the full closed segment for every disturbance and every solution. -/
theorem checked_300 :
    Program.RobustRun (stages noisyRoad η) policy flow
      (actual (along noisyRoad η) (good noisyRoad η)) (1 / 10) 300 0 start ∧
    Program.RobustRun (fun k ↦ backupPoint (1 / 4) (tick k)) policy flow
      (actual (reserved (1 / 4)) (backupGood (1 / 4))) (1 / 10) 300 0 start :=
  ⟨actual_of_checked ((checked_iff _ _ _).mpr (backup_all_steps 300)),
    actual_of_checked ((reserved_iff _ _).mpr backup_300)⟩

end

end Tests.PACBFCommand
