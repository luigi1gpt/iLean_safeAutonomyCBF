module

import Examples.RobotLearning
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Section 5.1.5. One optimal hold and counterexample 86

Use the symmetric goal with ε = 0 and choose a squared heading/speed error
on the straight reference. The sampled effort may be any radial objective
minimized at zero. The separate terminal cost is (5.14). No continuation
after the first hold or reconstruction of the training runs is asserted.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.Learning SafeAutonomyCBF.ControlAffineSystem
open Examples.RobotLearning

namespace RobotLearningTests

noncomputable section

def tracking (z : State) : ℝ := heading z ^ 2 + (speed z - 2) ^ 2

theorem tracking_initial : robot.clfValue tracking 10 initial 0 = 0 := by
  have h₀ : tracking initial = 0 := by norm_num [tracking, initial, heading, speed]
  have hm : IsLocalMin tracking initial :=
    Filter.Eventually.of_forall fun z ↦ h₀.le.trans (add_nonneg (sq_nonneg _) (sq_nonneg _))
  simp [clfValue, lieF, hm.fderiv_eq_zero, h₀]

def trial : Trial State Input := ⟨straight, fun _ ↦ (0, 0)⟩

variable {C : ℝ → ℝ}

theorem initial_optimal (hC : ∀ d : ℝ, 0 ≤ d → C 0 ≤ C d) :
    ((online initial tracking C).problem trained (0, initial)).IsOptimal (0, 0) := by
  refine ⟨Online.feasible_iff.mpr ⟨zero_input, fun _ ↦ (training_row 0).2.2.le,
    tracking_initial.le⟩, ?_⟩
  rintro ⟨u, δ⟩ _
  change C ‖(0 : Input)‖ + 1 * 0 ^ 2 ≤ C ‖u‖ + 1 * δ ^ 2
  rw [norm_zero]
  linarith [hC ‖u‖ (norm_nonneg u), sq_nonneg δ]

theorem one_hold (hC : ∀ d : ℝ, 0 ≤ d → C 0 ≤ C d) :
    (online initial tracking C).Solves trained trial ∧ (online initial tracking C).Safe trial ∧
    cost 0 0.1 trial.x (fun _ ↦ 0) = 39.8 ^ 2 := by
  let O := online initial tracking C
  have h₀ : O.τ.tick 0 = 0 := by norm_num [O, online, SampledData.Schedule.periodic]
  have h₁ : O.τ.tick 1 = 0.1 := by norm_num [O, online, SampledData.Schedule.periodic]
  have hsub : Icc (O.τ.tick 0) (O.τ.tick 1) ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc h₀.ge (by rw [h₁]; norm_num)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro j
    refine ⟨by change 0 < 2; decide, mem_hocbfRegion_iff.mpr ?_⟩
    intro i hi
    change i < 2 at hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · change 0 ≤ clearance initial
      norm_num [(training_row 0).1]
    · exact le_trans (by norm_num : (0 : ℝ) ≤ 145) (training_row (O.τ.tick 0)).2.1
  · change straight (O.τ.tick 0) = initial
    rw [h₀, straight_calibration.1]
  · intro n hn
    change n < 1 at hn
    obtain rfl : n = 0 := by omega
    change (O.problem trained (O.τ.tick 0, straight (O.τ.tick 0))).IsOptimal (0, 0)
    rw [h₀, straight_calibration.1]
    exact initial_optimal hC
  · intro n hn
    change n < 1 at hn
    obtain rfl : n = 0 := by omega
    exact straight_calibration.2.2.1.mono hsub
  · intro t ht j
    exact (straight_calibration.2.2.2.1 t (hsub ht)).1.1
  · norm_num [trial, cost, straight, goal]

/-- One parameter vector, the same obstacle, one step and the same objective.
The conclusion changes when only the initial state is changed. -/
theorem state_dependence (hC : ∀ d : ℝ, 0 ≤ d → C 0 ≤ C d) :
    (online initial tracking C).Feasible trained ∧
    (online (approach trained.1) tracking C).InitialOK trained ∧
    ¬ (online (approach trained.1) tracking C).Feasible trained :=
  ⟨⟨trial, (one_hold hC).1⟩, (learned_boundary tracking C 0).2.2.2.1, no_replay tracking C⟩

example : (online initial tracking (fun d ↦ d ^ 2)).Feasible trained ∧
    (online (approach 0.7426) tracking (fun d ↦ d ^ 2)).InitialOK trained ∧
    ¬ (online (approach 0.7426) tracking (fun d ↦ d ^ 2)).Feasible trained :=
  state_dependence (C := fun d ↦ d ^ 2) (fun d _ ↦ by simpa using sq_nonneg d)

end
end RobotLearningTests
