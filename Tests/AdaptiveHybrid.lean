module

import all Tests.RACBFSelection
import all Tests.Counterexamples.PACBFContact
import ILeanSafeAutonomyCBF.Adaptive.Hybrid
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # §6.3.2: tests for the project's first-order hybrid

The two limiting cases are checked against the actual library input sets.
The closed-interval tests use a common physical and auxiliary trajectory.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.AdaptiveComparison.Hybrid

namespace Tests.AdaptiveHybrid

noncomputable section

section Relaxation

open RACBFSelection

/-- Fixing p = 1 recovers both executed RACBF rows at the same ν. -/
theorem relaxation (t k x r u ν : ℝ) : Rows k x r u 1 ν ↔
    (u, ν) ∈ RACBF.inputs A A (data k) t (x, r) := by
  change _ ↔ (u ∈ A.inputs ∧ ν ∈ A.inputs ∧
      0 ≤ A.hocbfValue ((data k).r ∘ Prod.snd) (data k).β 1 (t, r) ν) ∧
      0 ≤ RACBF.value A A (data k) t (x, r) (u, ν)
  rw [aux_row, row, Examples.SingleIntegrator.value]
  change _ ↔ (_ ∧ _ ∧ 0 ≤ ν + k * r) ∧ 0 ≤ u + x - (ν + r)
  constructor
  · rintro ⟨_, hm, ha⟩
    exact ⟨⟨mem_univ _, mem_univ _, ha⟩, by linarith⟩
  · rintro ⟨⟨_, _, ha⟩, hm⟩
    exact ⟨zero_le_one, by linarith, ha⟩

example : ¬ ∃ ν, Rows 1 4 1 (-5) 1 ν := by
  rw [equal_gains_iff zero_le_one]
  norm_num

/-- The same action is accepted for the entire hold by a larger penalty. -/
theorem hold : Execution 1 0 (1 / 6) (fun t ↦ 4 - 5 * t) (fun t ↦ 1 - (1 / 2) * t)
    (fun _ ↦ -5) (fun _ ↦ 2) (fun _ ↦ -(1 / 2)) := by
  refine ⟨zero_le_one, by norm_num, ?_, ?_, ?_⟩
  · intro t _
    simpa only [mul_one] using
      (((hasDerivAt_id' t).const_mul (5 : ℝ)).const_sub 4).hasDerivWithinAt
  · intro t _
    simpa only [mul_one] using
      (((hasDerivAt_id' t).const_mul (1 / 2 : ℝ)).const_sub 1).hasDerivWithinAt
  · intro t ht
    refine ⟨by norm_num, ?_, ?_⟩ <;> linarith [ht.2]

example (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 6)) :
    0 ≤ 1 - (1 / 2) * t ∧ 1 - (1 / 2) * t ≤ 4 - 5 * t ∧ 0 < 4 - 5 * t := by
  obtain ⟨ha, hb, _⟩ := safe_on hold t ht
  exact ⟨ha, hb, positive_on hold (by norm_num) (by norm_num) t ht⟩

end Relaxation

section Penalty

open Counterexamples.PACBFContact

/-- Use the same physical input domain as the concrete PACBF. -/
theorem penalty (t k b p u : ℝ) (hu : u ∈ Icc (-2 : ℝ) 2) :
    Rows k b 0 u p 0 ↔ 0 ≤ p ∧ (u, 0) ∈
      PACBF.inputs S A D (PACBF.value S A D) t (b, 0) p := by
  rw [zero_reserve_iff, PACBF.inputs, mem_ofPred_eq, and_iff_right (admissible t _ hu), row]

/-- Reuse counterexample 119 at zero reserve. A finite penalty value at
every time is insufficient to exclude physical contact. -/
theorem contact_execution :
    Execution 1 0 1 x (fun _ ↦ 0) u r (fun _ ↦ 0) ∧ x 0 > 0 ∧ x 1 = 0 := by
  refine ⟨⟨zero_le_one, by norm_num [x], fun t _ ↦ (x_deriv t).hasDerivWithinAt,
    fun t _ ↦ (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt, ?_⟩,
    by norm_num [x], by norm_num [x]⟩
  intro t ht
  exact (penalty t 1 (x t) (r t) (u t) (u_box ht.1)).mpr ⟨weight_nonneg t, executes ht.1⟩

end Penalty

/-- At a positive zero-gap state, freedom in p helps only the pure row. -/
example : Rows 1 1 0 (-2) 2 0 ∧ ¬ ∃ p ν, Rows 1 1 1 (-2) p ν := by
  rw [zero_reserve_iff, free_iff le_rfl]
  norm_num

/-- At a positive reserve the sharp cap comparison uses k versus M. -/
example (M : ℝ) (hM : 0 ≤ M) :
    (∀ v : ℝ, 0 ≤ v + M * 2 → ∃ p ≤ M, ∃ ν, Rows 1 2 1 v p ν) ↔ M ≤ 1 := by
  rw [capped_dominates_iff zero_le_one (by norm_num) hM]
  simp

example : (∃ p ≤ 2, ∃ ν, Rows 1 2 1 (-3) p ν) ∧
    ¬ ∃ p ≤ 2, ∃ ν, Rows 1 2 1 (-4) p ν := by
  simp only [capped_iff (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

end

end Tests.AdaptiveHybrid
