module

import ILeanSafeAutonomyCBF.Learning.PowerChain
import all Tests.Counterexamples.PowerRegularity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Power regularity on the triple integrator of counterexample 108

Compare the same physical path and one-step optimal decision for two exponents.
The fractional gain passes the local test away from the singular hyperplane.
The linear gain passes everywhere and recovers a full held-input safety proof.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.Learning SafeAutonomyCBF.SampledData
open SafeAutonomyCBF.ControlAffineSystem PowerRegularityTests

namespace PowerChainTests

noncomputable section

theorem output_smooth (j : Unit) (p : ℝ × State) :
    ContDiffAt ℝ (O.order (O.kind j)) (O.b j) p := by
  change ContDiffAt ℝ 3 (fun y : ℝ × State ↦ y.2.1) p
  exact contDiffAt_snd.fst

theorem drift_smooth (j : Unit) (p : ℝ × State) :
    ContDiffAt ℝ (O.order (O.kind j) - 1 : ℕ) O.S.timeDrift p := by
  change ContDiffAt ℝ 2 (fun y : ℝ × State ↦ (y.2.2.1, y.2.2.2, (0 : ℝ))) p
  exact contDiffAt_snd.snd.fst.prodMk (contDiffAt_snd.snd.snd.prodMk contDiffAt_const)

/-- Every differentiated gain has an odd integer exponent, including at zero. -/
theorem linear_condition (j : Unit) (p : ℝ × State) : O.PowerCondition 1 j p := by
  intro i _
  refine .inr (.inr ⟨1, odd_one, ?_⟩)
  simp [O]

theorem fractional_condition (p : ℝ × State) (hne : X p.2 ≠ 0) :
    O.PowerCondition (3 / 2) () p := by
  intro i hi
  by_cases h : i = 0
  · subst i
    exact .inl hne
  · exact .inr (.inr ⟨1, odd_one, by simp [O, h]⟩)

/-- For this family the local sufficient test itself detects exactly x = 0.
This equivalence concerns the test, not necessity of the test in general. -/
theorem fractional_iff (p : ℝ × State) : O.PowerCondition (3 / 2) () p ↔ X p.2 ≠ 0 := by
  refine ⟨fun hg hx ↦ ?_, fractional_condition p⟩
  rcases hg 0 (by decide) with ne | h | ⟨n, _, hn⟩
  · exact ne hx
  · change ((3 - (0 + 1) : ℕ) : ℝ) < 3 / 2 at h
    norm_num at h
  · change (3 / 2 : ℝ) = n at hn
    rcases Nat.lt_or_ge n 2 with lo | hi
    · have h : (n : ℝ) ≤ 1 := by exact_mod_cast (show n ≤ 1 by omega)
      rw [← hn] at h
      norm_num at h
    · have h : (2 : ℝ) ≤ n := by exact_mod_cast hi
      rw [← hn] at h
      norm_num at h

theorem fractional_diff (p : ℝ × State) (hne : X p.2 ≠ 0) (i : ℕ) (hi : i < 3) :
    DifferentiableAt ℝ (S.hocbfPsi (X ∘ Prod.snd) α i) p :=
  (fractional_condition p hne).differentiableAt (output_smooth () p) (drift_smooth () p) hi

/-- Failure at the initial point follows already from the actual singularity. -/
theorem fractional_rejected (t : ℝ) : ¬ O.PowerCondition (3 / 2) () (t, z₀) :=
  fun h ↦ singular_time t
    (h.differentiableAt (output_smooth _ _) (drift_smooth _ _) (i := 2) (by decide))

theorem linear_diff (t : ℝ) :
    DifferentiableAt ℝ (S.hocbfPsi (X ∘ Prod.snd) (O.gain 1 ()) 2) (t, z₀) :=
  (linear_condition () _).differentiableAt (output_smooth _ _) (drift_smooth _ _) (by decide)

def A : State →L[ℝ] ℝ := Y + X
def B : State →L[ℝ] ℝ := W + Y + A

theorem identity_gain (i : ℕ) : O.gain 1 () i = id := by
  funext s
  change powerGain 1 (if i = 0 then (1 : ℝ) else 1) s = s
  simp [powerGain]

theorem level_one : S.autonomousPsi X (O.gain 1 ()) 1 = A := by
  change S.lieF X + O.gain 1 () 0 ∘ X = _
  rw [driftX, identity_gain]
  rfl

theorem level_two : S.autonomousPsi X (O.gain 1 ()) 2 = B := by
  funext z
  change S.lieF (S.autonomousPsi X (O.gain 1 ()) 1) z +
    O.gain 1 () 1 (S.autonomousPsi X (O.gain 1 ()) 1 z) = _
  rw [level_one, identity_gain, lieF, A.hasFDerivAt.fderiv]
  rfl

theorem lower (i : ℕ) (hi : i + 1 < 3) (p : ℝ × State) :
    S.timeLieG (S.hocbfPsi (X ∘ Prod.snd) (O.gain 1 ()) i) p = 0 := by
  rw [hocbfPsi_autonomous]
  change S.lieG (S.autonomousPsi X (O.gain 1 ()) i) p.2 = _
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · rw [autonomousPsi, lieG, X.hasFDerivAt.fderiv]
    rfl
  · rw [level_one, lieG, A.hasFDerivAt.fderiv]
    apply ContinuousLinearMap.ext
    intro u
    exact add_zero (0 : ℝ)

theorem regular : O.Regular 1 trial := by
  refine Online.regular_of_power (fun _ _ _ ↦ zero_le_one) (fun j _ _ ↦ output_smooth j _)
    (fun j _ _ ↦ drift_smooth j _) (fun j _ _ ↦ linear_condition j _) ?_
  rintro ⟨⟩ i hi t _
  exact lower i hi _

theorem linear_row (t u : ℝ) : O.value 1 () (t, trial.x t) u = t + 3 + u := by
  change S.hocbfValue (X ∘ Prod.snd) (O.gain 1 ()) 3 (t, trial.x t) u = _
  rw [hocbfValue, hocbfPsi_autonomous, hocbfPsi_autonomous]
  change S.lieF (S.autonomousPsi X (O.gain 1 ()) 2) (trial.x t) +
    O.gain 1 () 2 (S.autonomousPsi X (O.gain 1 ()) 2 (trial.x t)) +
    S.lieG (S.autonomousPsi X (O.gain 1 ()) 2) (trial.x t) u = _
  rw [level_two, identity_gain, lieF, lieG, B.hasFDerivAt.fderiv]
  change (0 + 0 + (0 + 1) + (0 + 1 + (1 + t))) + (u + 0 + (0 + 0)) = _
  ring

theorem linear_initial : O.InitialOK 1 := by
  rintro ⟨⟩
  refine ⟨by decide, ?_⟩
  intro i hi
  change i < 3 at hi
  change 0 ≤ S.hocbfPsi (X ∘ Prod.snd) (O.gain 1 ()) i (O.τ.tick 0, z₀)
  rw [hocbfPsi_autonomous, Function.comp_apply]
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  · exact le_rfl
  · rw [level_one]
    change (0 : ℝ) ≤ 1 + 0
    norm_num
  · rw [level_two]
    change (0 : ℝ) ≤ 0 + 1 + (1 + 0)
    norm_num

theorem linear_optimal : (O.problem 1 (0, z₀)).IsOptimal (0, 0) := by
  -- Prove minimality in this QP directly, without reducing a different exponent's rows.
  refine ⟨Online.feasible_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · change (0 : ℝ) ∈ Icc (-2 : ℝ) 2
    norm_num
  · rintro ⟨⟩
    change 0 ≤ O.value 1 () (0, trial.x 0) 0
    rw [linear_row]
    norm_num
  · exact (energy_sample 0).le
  · intro z _
    change ‖(0 : ℝ)‖ ^ 2 + 1 * 0 ^ 2 ≤ ‖z.1‖ ^ 2 + 1 * z.2 ^ 2
    simpa using add_nonneg (sq_nonneg ‖z.1‖) (sq_nonneg z.2)

theorem replay : O.Solves 1 trial where
  screened := linear_initial
  start := solves.start
  optimal := by
    intro i hi
    change i < 1 at hi
    obtain rfl : i = 0 := by omega
    simpa [O, Schedule.periodic, trial, z₀] using linear_optimal
  ode := solves.ode

/-- Same state, positive relative degree, admissible parameters, the same
optimal input, a regular chain and verification throughout the hold. -/
theorem safe_replay :
    S.HasRelativeDegreeOn X univ 3 ∧ O.Valid 1 ∧ O.Solves 1 trial ∧ O.Regular 1 trial ∧
    O.Safe trial := by
  refine ⟨degree, ?_, replay, regular, replay.safe_of_rows regular ?_⟩
  · intro _ i _
    simp [O]
  · rintro i hi ⟨⟩ t ht
    have h := ht.1
    norm_num [O, Schedule.periodic] at h
    change 0 ≤ O.value 1 () (t, trial.x t) 0
    rw [linear_row, add_zero]
    exact add_nonneg ((Nat.cast_nonneg i).trans h) (by norm_num)

end
end PowerChainTests
