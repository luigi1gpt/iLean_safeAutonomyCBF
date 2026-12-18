module

import ILeanSafeAutonomyCBF.Synthesis.HeldFeasibility
import all Tests.Counterexamples.RotationHold
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Transfer, duration and repeated execution in counterexample 74 -/

open Set Real SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.SampledData
open Counterexamples.RotationHold

namespace CertifiedHoldTests

noncomputable section

/-- With the actual rotating input fixed, no alternative solution can certify the loop. -/
theorem no_aligned_witness :
    (∃ T u w, S.IsCertifiedHoldOn b id univ 0 T u w ∧ w 0 = start ∧ w T = start) ∧
    ¬ ∃ w, S.IsCertifiedHoldOn b id univ 0 (2 * π) 1 w ∧ w 0 = start := by
  refine ⟨hasCertifiedHold_iff_exists.mp (stationary (mem_univ _)).forget, ?_⟩
  simpa only [sub_zero, endpoints.1] using
    (isCertifiedHoldOn_iff_aligned turn_solution).not.mp (turn_not_certified univ)

theorem rotation (a d : ℝ) : IsSolutionOn (S.closedLoop fun _ ↦ 1) turn (Icc a d) := by
  intro t _
  rw [closedLoop, field, one_mul, one_mul]
  exact ((Real.hasDerivAt_cos t).prodMk (Real.hasDerivAt_sin t)).hasDerivWithinAt

theorem period (t : ℝ) : turn (t + 2 * π) = turn t := by
  simp [turn, cos_add_two_pi, sin_add_two_pi]

/-- Identical input, initial and final states. Only the longer hold passes π. -/
theorem duration :
    turn (π / 4 + 2 * π) = turn (π / 4) ∧
    S.IsCertifiedHoldOn b id univ 0 (π / 4) 1 turn ∧
    IsSolutionOn (S.closedLoop fun _ ↦ 1) turn (Icc 0 (π / 4 + 2 * π)) ∧
    S.HasCertifiedHold b id univ (turn 0) (turn (π / 4 + 2 * π)) ∧
    ¬ S.IsCertifiedHoldOn b id univ 0 (π / 4 + 2 * π) 1 turn := by
  have short : S.IsCertifiedHoldOn b id univ 0 (π / 4) 1 turn := by
    refine ⟨by linarith [pi_pos], ⟨zero_le_one, le_rfl⟩, rotation _ _,
      fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
    rw [row, one_mul]
    change 0 ≤ cos t - sin t
    rw [sub_nonneg, ← sin_pi_div_two_sub]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos, ht.1])
      (by linarith [ht.1]) (by linarith [ht.2])
  refine ⟨period _, short, rotation _ _, by rw [period]; exact short.forget, fun h ↦ ?_⟩
  have hr := h.row π ⟨pi_pos.le, by linarith [pi_pos]⟩
  rw [halfway.2.2.2] at hr
  exact not_le.mpr neg_one_lt_zero hr

def clock := Schedule.periodic 0 (2 * π) (mul_pos zero_lt_two pi_pos)

theorem tick (n : ℕ) : turn (clock.tick n) = start := by
  induction n with
  | zero => simpa [clock, Schedule.periodic] using endpoints.1
  | succ n ih =>
    have he : clock.tick (n + 1) = clock.tick n + 2 * π := by
      simp [clock, Schedule.periodic, add_mul]
    rw [he, period, ih]

/-- Every sampled transition has an endpoint certificate, yet this actual
zero-order hold leaves the safe set in its first interval. -/
theorem sampled_rotation :
    IsHeldExecution clock S (fun _ ↦ 1) (fun _ ↦ turn) ∧
    (∀ n, S.HasCertifiedHold b id {start} (turn (clock.tick n))
      (turn (clock.tick (n + 1)))) ∧
    b (clock.stitch (fun _ ↦ turn) π) < 0 ∧
    clock.hold (fun _ ↦ (1 : ℝ)) π ∉ S.safeInputs b id (clock.stitch (fun _ ↦ turn) π) := by
  refine ⟨⟨fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ ↦ rotation _ _, fun _ ↦ rfl⟩, ?_, ?_, ?_⟩
  · intro n
    rw [tick, tick]
    exact (stationary (X := {start}) rfl).forget
  · exact halfway.2.2.1.trans_lt neg_one_lt_zero
  · intro h
    have hr : 0 ≤ S.cbfValue b id (turn π) 1 := h.2
    rw [halfway.2.2.2] at hr
    exact not_le.mpr neg_one_lt_zero hr

/-- The same clock with the zero command has aligned witnesses on every
piece and preserves the level on the entire ray. -/
theorem sampled_still :
    (∀ t ≥ (0 : ℝ), clock.stitch (fun _ ↦ still) t ∈ ({start} : Set State) ∧
      0 ≤ b (clock.stitch (fun _ ↦ still) t)) ∧
    ∀ n, ∀ t ∈ Ico (clock.tick n) (clock.tick (n + 1)),
      clock.hold (fun _ ↦ (0 : ℝ)) t ∈ S.safeInputs b id (clock.stitch (fun _ ↦ still) t) := by
  have hx : IsHeldExecution clock S (fun _ ↦ 0) (fun _ ↦ still) := by
    refine ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, ?_, fun _ ↦ rfl⟩
    intro n t _
    rw [closedLoop, field, zero_mul, zero_mul, neg_zero]
    exact hasDerivWithinAt_const _ _ start
  have hc (n) : S.IsCertifiedHoldOn b id {start} (clock.tick n) (clock.tick (n + 1))
      0 (clock.stitch (fun _ ↦ still)) :=
    hx.certifiedHoldOn n (fun _ _ ↦ rfl) (fun t _ ↦ zero_le_one.trans (still_margin t).2.ge)
  constructor
  · have cov : clock.Covers (Ici 0) := by
      have h := clock.covers_of_tendsto (Schedule.periodic_tendsto 0 (2 * π)
        (mul_pos zero_lt_two pi_pos))
      simpa [clock, Schedule.periodic] using h
    refine hx.along_of_aligned_holds (X := {start}) cov level_scope.1
      (αf := id) (fun _ h ↦ h.le) rfl zero_le_one ?_
    exact fun n _ _ ↦ ⟨_, (hc n).shift, rfl⟩
  · intro n t ht
    exact Schedule.hold_mem_of_certified (τ := clock) (u := fun _ ↦ 0) (hc n) ht

end

end CertifiedHoldTests
