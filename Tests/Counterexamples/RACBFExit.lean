module

import Examples.RACBFExit
import Examples.RACBFContinuation
import Mathlib.Tactic.NormNum

/-! # Counterexample 144. A ready state from which no command guarantees a restart

One constant disturbance defeats every feasible first decision, even if
a completely different command may be chosen at the next sampling instant.
Every feasible decision admits a real flow, and the statements cover all
such flows. The example starts from its own state, not the book trajectory.
-/

open Set SafeAutonomyCBF.PACBF
open Examples.PACBFACC (noisyRoad tick)
open Examples.RACBFHold (k)
open Examples.RACBFACC (Cmd)
open Examples.RACBFOptimalRun
open Examples.RACBFContinuation (CanRestart)
open Examples.RACBFExit

namespace Counterexamples.RACBFExit

noncomputable section

theorem no_restart : ¬ CanRestart noisyRoad 0 start := by
  apply Examples.RACBFContinuation.no_restart storm
  intro z hz f hf
  rw [zero_add]
  exact infeasible hz hf _ _ _ _

/-- In particular no tie-breaking convention among the minimizers helps. -/
theorem no_optimal_run (n : ℕ) : ¬ Run k noisyRoad (n + 1) 0 start := by
  intro h
  apply no_restart
  simpa [tick] using Examples.RACBFContinuation.restart_of_optimal_run h

theorem no_policy (policy : ℕ → State → Cmd) (good : ℕ → Cmd → ℝ → State → Prop) (n : ℕ) :
    ¬ Program.RobustRun (fun j ↦ program k noisyRoad (tick j)) policy (fun _ ↦ Flow)
      good (1 / 10) (n + 1) 0 start := by
  intro h
  apply no_restart
  simpa [tick] using Examples.RACBFContinuation.restart_of_run h

theorem counterexample144 :
    Ready k noisyRoad 0 start ∧ 0 < reserve 0 start ∧ (∃ z, Q.IsOptimal z) ∧
    (∀ z, Q.Feasible z → (∃ f, Flow start z storm f) ∧
      ∀ f, Flow start z storm f →
        (∀ t ∈ Icc (0 : ℝ) (1 / 10), Safe (f t)) ∧
        reserve (1 / 10) (f (1 / 10)) < -632 / 100000 ∧
        ¬ (program k noisyRoad (1 / 10) (f (1 / 10))).IsFeasible) ∧
    ¬ CanRestart noisyRoad 0 start := by
  refine ⟨ready, ?_, attained, ?_, no_restart⟩
  · rw [initial_values.2.2]
    norm_num
  · exact fun _ hz ↦ ⟨exists_flow hz, fun _ hf ↦
      ⟨safe_on hz hf, (endpoint hz hf).2, infeasible hz hf _ _ _ _⟩⟩

end
end Counterexamples.RACBFExit
