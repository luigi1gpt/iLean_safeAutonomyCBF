module

import all Tests.Hamiltonian
import ILeanSafeAutonomyCBF.OptimalControl.TripBoundary
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # One-sided variations and the scope of a necessary-condition test -/

open SafeAutonomyCBF SafeAutonomyCBF.FreeOCP SafeAutonomyCBF.QuadraticTrip
open Set HamiltonianTests

namespace TripBoundaryTests

noncomputable section

def flat (cap : ℝ) := P (fun _ ↦ 0) (fun _ ↦ le_rfl) cap

/-- The reduced equations can be solved even if the proposed speed exceeds
the physical input bound. The hard target is still met. -/
theorem excluded :
    (flat (1 / 2)).Extremal 0 B 1 (trip 1) (fun _ ↦ price (-2)) (price (-2)) ∧
    (trip 1).x 1 = 1 ∧ ¬ (flat (1 / 2)).Feasible (trip 1) := by
  have h := extremal_trip (r := fun _ ↦ 0) (fun _ ↦ le_rfl) (1 / 2) 1 1 (by norm_num)
  refine ⟨by simpa [trip, flat, B] using h, by norm_num [trip], ?_⟩
  intro hf
  have he := mean_le_cap hf
  norm_num [trip] at he

/-- At the left endpoint the right derivative is strictly positive.
No choice of costate can rescue the reduced equations here. -/
theorem constrained :
    D.IsOptimal 2 (trip 1) ∧ upperPrice (fun _ ↦ 0) 2 1 = 1 ∧
    ∀ l ν, ¬ D.Extremal 0 B 2 (trip 1) l ν := by
  refine ⟨optimum (by norm_num), by norm_num [upperPrice], ?_⟩
  intro l ν h
  have hs := h.stationary 1 (by norm_num [D, P, trip])
  have he := h.transversality
  norm_num [trip] at he hs
  have hin := hamiltonian_input 0 B 2 (l 1) (control_partial 1 1)
  have hn := DFunLike.congr_fun (hin.unique hs) 1
  norm_num [D, P, hamiltonian, price, B] at he hn
  linarith only [he, hn]

/-- The variation theorem constructs the multiplier on this same process. -/
theorem derived :
    0 ≤ (2 : ℝ) + 0 - (1 / (trip 1).T) ^ 2 ∧
    SlackPair (upperPrice (fun _ ↦ 0) 2 1) 0 ∧
    ∀ t ∈ Icc (0 : ℝ) 1, D.Complementary ((trip 1).x t) ((trip 1).u t) (prices 1) ∧
      HasDerivAt (fun u ↦ D.augmented 0 B 2 t ((trip 1).x t) u (price (-3)) (prices 1))
        0 ((trip 1).u t) := by
  have hp := constrained.1.timeLocal
  refine ⟨right_balance hp continuous_const, ?_, fun t h ↦ ?_⟩
  · simpa [trip] using upper_slack hp continuous_const
  have cert := (timeLocal_augmented hp continuous_const).2 t h
  constructor
  · have hc := cert.1
    norm_num [upperPrice, trip, D] at hc ⊢
    exact hc
  · have d := cert.2.2.2
    norm_num [trip, upperPrice, B, D] at d ⊢
    exact d

/-- The screening lemma of §8.1 now takes a proved necessary test and a
separate existence proof, and still requires global candidate comparisons. -/
theorem screen (p : Plan ℝ ℝ) :
    let test := fun q : Plan ℝ ℝ ↦ 1 / q.T = 2 ∨
      (flat 2).Extremal 0 B 1 q (fun _ ↦ price (-2 * (1 / q.T))) (price (-2 * (1 / q.T)))
    (flat 2).IsOptimal 1 p ↔ (flat 2).Valid p ∧ test p ∧
      ∀ q, (flat 2).Valid q → test q → (flat 2).cost 1 p ≤ (flat 2).cost 1 q :=
  Necessary.optimal_iff (necessary (r := fun _ ↦ 0) (fun _ ↦ le_rfl) continuous_const 2 1)
    ⟨trip 1, unit_optimal (by norm_num)⟩

theorem interior :
    (flat 2).LinearModel 0 B ∧ (flat 2).IsOptimal 1 (trip 1) ∧
    (flat 2).Extremal 0 B 1 (trip 1) (fun _ ↦ price (-2)) (price (-2)) := by
  have hp := unit_optimal (cap := 2) (by norm_num)
  refine ⟨linear _ _ 2, hp, ?_⟩
  simpa [trip, flat, B] using timeLocal_extremal hp.timeLocal continuous_const (by norm_num [trip])

end

end TripBoundaryTests
