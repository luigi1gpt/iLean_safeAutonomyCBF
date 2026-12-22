module

import IntegralDemo.Model
import all IntegralDemo.ParameterSearch
import all IntegralDemo.CertifiedRegion
import Mathlib.Tactic.NormNum

/-! # Solving (5.22) and recording a genuine retained batch

Use the physical integrator, its previous search problem and the exact
classifier of the downstream example. Only public library imports are used.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.Learning SafeAutonomyCBF.ControlAffineSystem
open IntegralDemo.ParameterSearch IntegralDemo.CertifiedRegion

namespace IntegralDemo.AugmentedQP

noncomputable section

theorem joint_zero : (0 : ℝ) ∈ C.jointInputs plant 0 := by
  refine ⟨⟨le_rfl, zero_le_one⟩, fun j ↦ ?_⟩
  rw [C.inputs_eq_bookInputs plant j Nat.one_pos 0]
  refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
  change 0 ≤ plant.bookValue (id ∘ Prod.snd) gains 1 (0, 0) 0
  rw [bookValue_one_autonomous]
  simp [cbfValue, lieF, lieG, plant, gains]

/-- The old optimizer is retained, hence both minima agree. -/
theorem kept (p : ℝ) :
    (O.augmented p C (O.τ.tick 0, 0)).IsOptimal (0, 0) ∧
      (O.augmented p C (O.τ.tick 0, 0)).cost (0, 0) = 0 := by
  have ho : (O.problem p (O.τ.tick 0, 0)).IsOptimal (0, 0) :=
    (solves p).optimal 0 Nat.zero_lt_one
  refine ⟨(Online.optimal_augmented_iff ho).mpr joint_zero, ?_⟩
  change ‖(0 : ℝ)‖ ^ 2 + 1 * 0 ^ 2 = (0 : ℝ)
  norm_num

/-- The constant hold meets the endpoint criterion on every interval. -/
theorem next (p d : ℝ) (hp : 0 ≤ p) (hd : 0 ≤ d) : (O.augmented p C (d, 0)).IsFeasible := by
  have hs : IsSolutionOn (plant.closedLoop fun _ ↦ 0) (fun _ ↦ 0) (Icc 0 d) := by
    intro t _
    change HasDerivWithinAt (fun _ ↦ (0 : ℝ)) (0 + 0) _ t
    rw [zero_add]
    exact (hasDerivAt_const t _).hasDerivWithinAt
  have h0 : (0 : ℝ) ∈ C.core plant := by
    rw [C.core_eq_of_order_one plant (fun _ ↦ rfl)]
    exact fun _ ↦ le_rfl
  refine (Online.augmented_next (O := O) (θ := p) regular le_rfl hd h0 hs
    (fun _ _ ↦ joint_zero) ?_).2
  intro x hx
  have hx' : 0 ≤ x := C.core_subset plant hx ()
  refine ⟨0, ⟨⟨le_rfl, zero_le_one⟩, fun j ↦ ?_⟩, ?_⟩
  · change (0 : ℝ) ∈ C.inputs plant j x
    rw [C.inputs_eq_bookInputs plant j Nat.one_pos 0]
    refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
    change 0 ≤ plant.bookValue (id ∘ Prod.snd) gains 1 (0, x) 0
    rw [bookValue_one_autonomous]
    simpa [cbfValue, lieF, lieG, plant, gains] using hx'
  · intro j
    change 0 ≤ totalDerivative plant.timeDrift Prod.snd (d, x) + powerGain p 1 x +
      plant.timeLieG Prod.snd (d, x) 0
    rw [totalDerivative, fderiv_snd, map_zero, powerGain_of_nonneg hx', Real.rpow_one]
    change 0 ≤ (0 : ℝ) + p * x + 0
    simpa using mul_nonneg hp hx'

def protocol : Feedback.Protocol Unit ℝ (StateClassifier ℝ Unit) :=
  O.feedbackProtocol 1 1 (fun x ↦ 0 ≤ x) (fun _ _ _ ↦ False)
    (fun _ _ ↦ False) 1 zero_lt_one

def data : Feedback.Batch Unit ℝ :=
  ⟨{()}, {()}, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 1⟩

/-- A batch after fitting. No further split or training is used upon stopping. -/
theorem stopped : protocol.Round (some C) data none ∧ data.Stops protocol.ε := by
  have h : data.Stops protocol.ε := by
    rw [Feedback.Batch.stops_iff]
    change 0 < data.calls ∧ (data.failures.card : ℝ) < 1 * data.calls
    norm_num [Feedback.Batch.calls, Feedback.Batch.failures, data]
  refine ⟨⟨⟨fun _ hi _ ↦ hi, ?_⟩, Finset.singleton_nonempty (), fun hn ↦ (hn h).elim⟩, h⟩
  intro i hi
  refine ⟨hi, Feedback.admitted_some.mpr ⟨le_rfl, le_rfl⟩, .inl rfl, Nat.zero_lt_one, ?_⟩
  exact Online.feedbackLabel_one_iff.mpr ⟨rfl, .inl ⟨rfl, (0, 0), (kept 1).1.1⟩⟩

/-- Coverage by a unit ball about 1 certifies the score on the whole interval. -/
example : ∀ x ∈ Icc (0 : ℝ) 2, 0 ≤ C.H () x := by
  apply score_nonneg_of_cover (samples := {1}) (ρ := 1) (L := 1)
  · intro x hx
    refine ⟨1, Finset.mem_singleton_self _, ?_⟩
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · exact fun _ _ ↦ LipschitzWith.id.lipschitzOnWith
  · intro s hs
    obtain rfl := Finset.mem_singleton.mp hs
    change (↑(1 : NNReal) : ℝ) * 1 ≤ 1
    simp

end

end IntegralDemo.AugmentedQP
