module

import ILeanSafeAutonomyCBF
import all IntegralDemo.ParameterSearch

/-! # A downstream use of the scored hold

Reuse the downstream integrator and its proof of a verified boundary trial.
The only project dependency is the public root of the library.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.Learning
open IntegralDemo.ParameterSearch

namespace IntegralDemo.ScoreEvidence

noncomputable section

/-- For a positive gain, the accepted score supplies the executed hold at
index zero. There is no decision at the terminal time. -/
theorem first_hold {p : ℝ} (hp : 0 < p) : O.ScoredHold () p (trial p) 0 0 := by
  have h : (O.offline () trial (fun _ ↦ 1) {0} false).Verified (p, 0) := verified hp
  obtain ⟨_, _, _, _, k, hk, he⟩ := Online.sampled_verified_iff.mp h
  change k < 1 at hk
  obtain rfl : k = 0 := by omega
  exact he

/-- Read back the exact optimizer, its held input and its actual ODE. -/
theorem extract {p : ℝ} (hp : 0 < p) :
    (O.problem p (O.τ.tick 0, 0)).IsOptimal (0, 0) ∧
    (∀ t ∈ Ico (O.τ.tick 0) (O.τ.tick 1), O.hold (trial p) t = 0) ∧
    IsSolutionOn (O.S.closedLoop (fun _ ↦ 0)) (trial p).x
      (Icc (O.τ.tick 0) (O.τ.tick 1)) := by
  have h := first_hold hp
  exact ⟨h.optimal, h.held, h.ode⟩

/-- Reconstruct acceptance from this very trial, including the terminal test. -/
theorem accept {p : ℝ} (hp : 0 < p) (h : O.ScoredHold () p (trial p) 0 0) :
    A.Verified (p, 0) :=
  Online.sampled_verified_iff.mpr
    ⟨fun _ _ _ ↦ ⟨hp, le_rfl⟩, rfl, solves p, rfl, 0, Nat.one_pos, h⟩

/-- A score survives changing a fixed weight on the same record. This proof
does not transport the original proof of optimality to the new problem. -/
theorem same_record {p w : ℝ} (hp : 0 < p) (hw : 0 ≤ w) :
    ((O.reweight w hw).sampled () p (trial p) 1).Score 0 := by
  rw [Online.reweight_sampled]
  exact ((solves p).sampled_score_iff (le_refl 1)).mpr ⟨0, Nat.one_pos, first_hold hp⟩

/-- Keep both endpoint states and the unique recorded decision. Only the
path inside the hold has changed. -/
def bump (p : ℝ) : Trial ℝ ℝ := { trial p with x := fun t ↦ t * (1 - t) }

/-- Even with the correct initial and final states, an optimal decision
and a first score do not certify the trajectory on the intervening hold. -/
theorem pointwise_without_execution {p : ℝ} (hp : 0 < p) :
    (bump p).x (O.τ.tick 0) = O.initial ∧ O.Reaches (bump p) {0} ∧
    (∀ k < O.steps, (O.problem p (O.τ.tick k, (bump p).x (O.τ.tick k))).IsOptimal
      ((bump p).z k)) ∧ (O.sampled () p (bump p) 1).Score 0 ∧
    ¬ O.LegalPrefix p (bump p) 1 := by
  have start : (bump p).x (O.τ.tick 0) = 0 := by
    simp [bump, O, SampledData.Schedule.periodic]
  refine ⟨start, ?_, ?_, ?_, ?_⟩
  · simp [Online.Reaches, O, bump, SampledData.Schedule.periodic]
  · intro k hk
    change k < 1 at hk
    obtain rfl : k = 0 := by omega
    rw [start]
    exact (first_hold hp).optimal
  · apply Online.sampled_score_iff_first_index.mpr
    refine ⟨0, Nat.one_pos, ?_, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim, ?_⟩
    · unfold Online.gridValue
      rw [start]
      exact row p _
    · exact start
  · intro h
    have same := ControlAffineSystem.constantInput_unique (h.ode 0 Nat.one_pos)
      ((solves p).ode 0 Nat.one_pos) (h.start.trans (solves p).start.symm)
    have half : (1 / 2 : ℝ) ∈ Icc (O.τ.tick 0) (O.τ.tick (0 + 1)) := by
      norm_num [O, SampledData.Schedule.periodic]
    have he := same half
    norm_num [bump, trial] at he

end
end IntegralDemo.ScoreEvidence
