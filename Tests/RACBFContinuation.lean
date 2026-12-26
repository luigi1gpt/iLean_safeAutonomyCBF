module

import Examples.RACBFContinuation
import Mathlib.Tactic.NormNum

/-! # Restart on the invariant domain and a strict inclusion in Ready -/

open Set SafeAutonomyCBF SafeAutonomyCBF.PACBF
open Examples.ACC (gap rel)
open Examples.ACCResistance (table Model)
open Examples.PACBFACC (tick noisyRoad)
open Examples.RACBFACC (margin)
open Examples.RACBFFull (covers_noisy covers_ramp)
open Examples.RACBFHold (k backup BackupDomain BackupOK BackupRun init backup_initial)
open Examples.RACBFOptimalRun (Flow Ready State program)
open Examples.RACBFContinuation

namespace Tests.RACBFContinuation

noncomputable section

/-- The state in counterexample 144 is outside the sufficient domain,
even though it passes the complete initial test. -/
theorem outside (t : ℝ) :
    Ready k noisyRoad t ((25, 13965 / 100), 3, 0) ∧
    ¬ BackupDomain ((25, 13965 / 100), 3, 0) := by
  constructor
  · norm_num [Ready, k, gap, rel, table, RACBF.Gap.level, margin, RACBF.Gap.cap,
      ForceBounds.lower, noisyRoad, Examples.PACBFForce.limits, Model.acceleration,
      Model.resistance, Real.sign_of_pos]
  · intro h
    exact (by norm_num : ¬ (25 : ℝ) ≤ 20) h.1.2

theorem proper (t : ℝ) :
    {y | BackupDomain y}.Nonempty ∧
    {y | BackupDomain y} ⊂ {y | Ready k noisyRoad t y} := by
  refine ⟨⟨init, initial⟩, fun _ hy ↦ ready covers_noisy t hy, fun h ↦ ?_⟩
  exact (outside t).2 (h (outside t).1)

theorem original :
    (program k noisyRoad 0 init).Feasible (backup init) ∧
    ¬ (program k noisyRoad 0 init).IsOptimal (backup init) ∧
    CanRestart noisyRoad 0 init ∧
    BackupRun noisyRoad 300 ∧ BackupRun Examples.PACBFForce.limits 300 :=
  ⟨backup_initial.1, backup_initial.2, restart covers_noisy 0 initial,
    all_steps covers_noisy initial 300 0, all_steps covers_ramp initial 300 0⟩

/-- Another initial state at the minimal net gap takes the driving branch.
The guarantee can begin at any sampling index. -/
theorem drive (i : ℕ) :
    let y : State := ((6, 13), 3, 0)
    (backup y).1.1 = 1650 ∧ CanRestart noisyRoad (tick i) y ∧
    Program.RobustRun (fun j ↦ program k noisyRoad (tick j)) (fun _ ↦ backup)
      (fun _ ↦ Flow) (fun j z s ↦ BackupOK noisyRoad (tick j + s) z) (1 / 10) 300 i y := by
  intro y
  have hy : BackupDomain y := by
    norm_num [y, BackupDomain, Examples.RACBFFull.tight, gap, rel, table, RACBF.Gap.level]
  have hr := all_steps covers_noisy hy 300 i
  refine ⟨?_, restart_of_run (N := 299) hr, hr⟩
  norm_num [backup, y, Examples.RACBFACC.command, Examples.RACBFFull.force]

end

end Tests.RACBFContinuation
