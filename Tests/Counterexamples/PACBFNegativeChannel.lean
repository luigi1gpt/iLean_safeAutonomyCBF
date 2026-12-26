module

import Examples.PACBFOrientation
import ILeanSafeAutonomyCBF.Synthesis.AdaptiveAttainment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 138. A feasible PACBF program with no minimizer

The physical input is bounded. For p′ = −ν the auxiliary barrier gives
an upper bound on the signed command, leaving a ray on which both frozen
costs tend to −∞. No trajectory-integral claim is made here.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.PACBF Examples.PACBFOrientation

namespace Counterexamples.PACBFNegativeChannel

noncomputable section

abbrev P := point (-1)
abbrev R := raw (-1)

/-- The auxiliary half-line and main constraint include the same signed rate. -/
theorem rows (w : Cmd) :
    P.Feasible w ↔ w.1.1 ∈ Icc (-1) 1 ∧ w.1.2 0 ≤ 1 ∧ 0 ≤ w.2.1 ∧
      0 ≤ w.1.1 - w.1.2 0 + w.2.1 ∧ 0 ≤ w.2.2 0 := by
  rw [P, feasible]
  simp only [neg_one_mul, ← sub_eq_add_neg, sub_nonneg]

theorem ray (N : ℝ) (hN : 0 ≤ N) : P.Feasible (cmd (-N)) := by
  rw [rows]
  norm_num [cmd]
  constructor <;> linarith

/-- The two hard residuals equal 1+N, while the CLF row is tight with δ=0. -/
theorem margins (N : ℝ) :
    (A (-1)).hocbfValue (id ∘ Prod.snd) (fun _ ↦ id) 1 (0, 1) (cmd (-N)).1.2 = 1 + N ∧
    P.offset (cmd (-N)).1 + (cmd (-N)).2.1 * P.slope = 1 + N ∧
    (∀ i, P.soft (cmd (-N)).1 i = (cmd (-N)).2.2 i) := by
  rw [aux_row, P, main]
  refine ⟨?_, ?_, fun i ↦ soft _ _ i⟩
  all_goals simp [cmd, add_comm]

theorem costs (N : ℝ) :
    P.cost (cmd (-N)) = -N / 4 ∧ R.cost (cmd (-N)) = -N / 4 := by
  rw [P, R, cost, raw_cost]
  norm_num [cmd]

/-- Every proposed lower bound fails at a finite, nonnegative N. -/
private theorem unbounded (Q : Program (ℝ × Aux) 1)
    (hf : ∀ N : ℝ, 0 ≤ N → Q.Feasible (cmd (-N)))
    (hc : ∀ N : ℝ, Q.cost (cmd (-N)) = -N / 4) :
    ¬ BddBelow (Q.cost '' {z | Q.Feasible z}) := by
  rintro ⟨b, hb⟩
  let N := max 0 (1 - 4 * b)
  have hN : 1 - 4 * b ≤ N := le_max_right _ _
  have h : b ≤ Q.cost (cmd (-N)) := hb ⟨cmd (-N), hf N (le_max_left _ _), rfl⟩
  rw [hc] at h
  linarith

theorem normalized_unbounded : ¬ BddBelow (P.cost '' {z | P.Feasible z}) :=
  unbounded P ray (fun N ↦ (costs N).1)

theorem raw_unbounded : ¬ BddBelow (R.cost '' {z | R.Feasible z}) :=
  unbounded R ray (fun N ↦ (costs N).2)

/-- A full Definition 6.1 certificate, correct normalization and strictly
positive weights do not ensure attainment of either frozen objective. -/
theorem counterexample :
    IsPACBFWith S (A (-1)) D (value S (A (-1)) D) 0 ∧
    IsBookPACBFWith S (A (-1)) D O 0 ∧ Regular S (A (-1)) D ∧ Signs D ∧
    start ∈ safe S (A (-1)) D 0 ∧ obj.Valid ∧ obj.CorrectScale S.inputs ∧
    IsQuadraticObjective P.cost ∧ IsQuadraticObjective R.cost ∧
    P.IsFeasible ∧ R.IsFeasible ∧
    (∀ N : ℝ, 0 ≤ N → P.Feasible (cmd (-N)) ∧ R.Feasible (cmd (-N)) ∧
      P.cost (cmd (-N)) = -N / 4 ∧ R.cost (cmd (-N)) = -N / 4) ∧
    ¬ BddBelow (P.cost '' {z | P.Feasible z}) ∧ ¬ BddBelow (R.cost '' {z | R.Feasible z}) ∧
    (¬ ∃ z, P.IsOptimal z) ∧ ¬ ∃ z, R.IsOptimal z :=
  ⟨certificate (by norm_num), printed_certificate (by norm_num), regular _, signs, initial _,
    valid, scale, (quadratic _).1, (quadratic _).2, ⟨_, ray 0 le_rfl⟩, ⟨_, ray 0 le_rfl⟩,
    fun N hN ↦ ⟨ray N hN, ray N hN, costs N⟩, normalized_unbounded, raw_unbounded,
    P.no_optimal_of_not_bddBelow normalized_unbounded, R.no_optimal_of_not_bddBelow raw_unbounded⟩

end

end Counterexamples.PACBFNegativeChannel
