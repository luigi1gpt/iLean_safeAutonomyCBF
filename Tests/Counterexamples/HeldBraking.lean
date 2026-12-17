module

import all Tests.Counterexamples.HeldHOCBF
import ILeanSafeAutonomyCBF.Foundations.Nonnegative
import Examples.DoubleIntegrator
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Limits of the sampling comparison

The original start of counterexample 44 does not allow enough braking
distance even with continuous updates. The comparison at half that start
concerns one trajectory. The full high-order region contains a state
where the input box rules out every decision.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open Examples.DoubleIntegrator Counterexamples.HeldHOCBF

namespace Counterexamples.HeldComparison

noncomputable section

variable {k : Point → ℝ} {x : ℝ → ℝ × ℝ}

/-- Integrate the acceleration bound twice by scalar comparison. No
regularity of the decision rule beyond the stated trajectory is needed. -/
theorem braking_bound {T : ℝ} (hx : IsSolutionOn (plant.closedLoop k) x (Icc 0 T))
    (hu : ∀ t ∈ Icc 0 T, k (t, x t) ∈ plant.inputs) :
    ∀ t ∈ Icc 0 T, (x t).1 ≤ (x 0).1 + (x 0).2 * t + t ^ 2 / 2 := by
  have hv : ∀ s ∈ Icc 0 T, 0 ≤ (x 0).2 + s - (x s).2 := by
    refine nonneg_of_deriv_nonneg_of_neg (dy := fun s ↦ 1 - k (s, x s))
      (by simp) ?_ (fun s hs _ ↦ sub_nonneg.mpr (hu s hs).2)
    intro s hs
    have hd : HasDerivWithinAt (fun r ↦ (x r).2) (k (s, x s)) (Icc 0 T) s := by
      simpa [closedLoop, plant, integrator] using!
        (hasFDerivAt_snd (𝕜 := ℝ) (p := x s)).comp_hasDerivWithinAt s (hx s hs)
    exact ((hasDerivAt_id' s).const_add (x 0).2).hasDerivWithinAt.sub hd
  intro t ht
  refine sub_nonneg.mp (nonneg_of_deriv_nonneg_of_neg
    (y := fun s ↦ (x 0).1 + (x 0).2 * s + s ^ 2 / 2 - (x s).1)
    (dy := fun s ↦ (x 0).2 + s - (x s).2) (by simp) ?_ (fun s hs _ ↦ hv s hs) t ht)
  intro s hs
  have hd : HasDerivWithinAt (fun r ↦ (x r).1) (x s).2 (Icc 0 T) s := by
    simpa [closedLoop, plant, integrator] using!
      (hasFDerivAt_fst (𝕜 := ℝ) (p := x s)).comp_hasDerivWithinAt s (hx s hs)
  have h := hasDerivAt_id' s
  have hp := ((h.const_mul (x 0).2).const_add (x 0).1).add ((h.pow 2).div_const 2)
  convert! hp.hasDerivWithinAt.sub hd using 1
  ring

/-- No admissible classical solution at the original start can stay safe
even for the first half of one sampling period. -/
theorem original_unavoidable
    (hx : IsSolutionOn (plant.closedLoop k) x (Icc 0 (1 / 20)))
    (h₀ : x 0 = (7 / 6400, -1 / 20))
    (hu : ∀ t ∈ Icc (0 : ℝ) (1 / 20), k (t, x t) ∈ plant.inputs) :
    (x (1 / 20)).1 ≤ -1 / 6400 := by
  have h := braking_bound hx hu (1 / 20) (by norm_num)
  norm_num [h₀] at h ⊢
  exact h

/-- The held trajectory in counterexample 44 attains the upper bound. -/
theorem original_sharp :
    τ.stitch path 0 = (7 / 6400, -1 / 20) ∧ (τ.stitch path (1 / 20)).1 = -1 / 6400 := by
  refine ⟨?_, missed_crossing.2.1⟩
  rw [execution.execution.stitch_eq (n := 0) (by norm_num [τ, SampledData.Schedule.periodic])]
  norm_num [path]

theorem original_no_safe_solution :
    ¬ ∃ (k : Point → ℝ) (x : ℝ → ℝ × ℝ),
      IsSolutionFrom (plant.closedLoop k) x 0 ∧ x 0 = (7 / 6400, -1 / 20) ∧
      ∀ t ≥ (0 : ℝ), k (t, x t) ∈ plant.inputs ∧ 0 ≤ (x t).1 := by
  rintro ⟨k, x, hx, h₀, hs⟩
  have h := original_unavoidable (IsSolutionOn.mono hx Icc_subset_Ici_self)
    h₀ (fun t ht ↦ (hs t ht.1).1)
  exact (hs (1 / 20) (by norm_num)).2.not_gt (lt_of_le_of_lt h (by norm_num))

/-- An independent test of the universal input condition on the whole region. -/
def badState : ℝ × ℝ := (2 / 6400, -1 / 40)

theorem bad_region (t : ℝ) : badState ∈ plant.hocbfRegion b gain 2 t := by
  rw [mem_hocbfRegion_iff]
  intro i hi
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · norm_num [b, badState]
  · rw [first]
    norm_num [badState]

theorem bad_max (t : ℝ) :
    IsGreatest ((plant.hocbfValue b gain 2 (t, badState)) '' plant.inputs) (-1) := by
  constructor
  · refine ⟨1, by norm_num [plant], ?_⟩
    rw [row]
    norm_num [badState]
  · rintro _ ⟨u, hu, rfl⟩
    rw [row]
    norm_num [badState]
    linarith [show u ≤ 1 from hu.2]

theorem bad_inputs (t : ℝ) : plant.hocbfInputs b gain 2 (t, badState) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro u ⟨hu, hr⟩
  exact (not_le.mpr neg_one_lt_zero) (hr.trans ((bad_max t).2 ⟨u, hu, rfl⟩))

theorem bad_qp (t : ℝ) : ¬ (qp (t, badState)).IsFeasible := by
  rintro ⟨⟨u, d⟩, h⟩
  have hu := (hocbfQP_feasible_iff.mp h).1
  rw [bad_inputs] at hu
  exact hu

/-- Along-solution safety for the comparison does not give a certificate
with these gains on the full intersection. -/
theorem no_global_certificate : ¬ plant.IsHOCBFWith b gain 2 0 := by
  intro h
  obtain ⟨u, hu, _⟩ := h.exists_isMaxOn isCompact_Icc le_rfl (bad_region 0)
  rw [bad_inputs] at hu
  exact hu

end
end Counterexamples.HeldComparison
