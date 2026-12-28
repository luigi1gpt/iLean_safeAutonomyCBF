module

import all Tests.Counterexamples.MixedEvaluation
import ILeanSafeAutonomyCBF.EventDriven.HighChain
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 153. Restoring the mixed term can move the search domain

Use the systems and independent error boxes of counterexample 148. For each
fixed command, the repaired levels obey the complete differential recursion.
The witness distinguishes the search domains, even though it cannot be the
jet of a joint run of this particular plant and model.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven
open Counterexamples.MixedEvaluation

namespace Counterexamples.MovingSearch

noncomputable section

def witness : J × State :=
  (((-(1 / 4), 1 / 4), fun k ↦ if k.val = 0 then (0, 1 / 4) else 0), 0)

/-- Only the lower recursion changes. All box and model data are fixed. -/
def corrected (u : ℝ) : HighData State ℝ Bool Unit 2 :=
  { P with level := fun i z ↦
      if i = 0 then lower z else upper z + 2 * (z.2 0).2 * u }

theorem mixed_term (z : J) (u : ℝ) :
    fderiv ℝ lower z (P.inputVec z u) = 2 * (z.2 0).2 * u := by
  rw [lower_grad, db]
  change u * (-2 * z.1.2) + 0 + 2 * (z.1.2 + (z.2 0).2) * (u * 1 + 0) = _
  ring

/-- For order two the highest error derivative has no effect on level one. -/
theorem consistent (u : ℝ) (z : J) (d : State) : (corrected u).Consistent z u d := by
  refine ⟨rfl, ?_, ?_⟩
  · have hb : DifferentiableAt ℝ lower z :=
      (smooth_b _).comp z total.differentiableAt
    intro i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact hb
    let Y := (coord true).comp modelPart
    let X := (coord false).comp (slot 1)
    let V := (coord true).comp total
    let W := (coord true).comp (slot 1)
    let E := (coord true).comp (slot 0)
    exact (((Y.differentiableAt.add X.differentiableAt).add
      ((V.differentiableAt.const_mul 2).mul W.differentiableAt)).add hb).add
        ((E.differentiableAt.const_mul 2).mul_const u)
  · intro i hi
    obtain rfl : i = 0 := by omega
    have hd := drift_level z
    change upper z = fderiv ℝ lower z (P.driftVec z) + lower z at hd
    change upper z + 2 * (z.2 0).2 * u =
      fderiv ℝ lower z (P.velocity z u d) + lower z
    have hz : fderiv ℝ lower z (injectLast State 2 d) = 0 := by
      rw [lower_grad, show total (injectLast State 2 d) = 0 from zero_add _, map_zero]
    rw [hd, HighData.velocity, map_add, map_add, hz, mixed_term]
    ring

theorem values :
    P.level 0 witness.1 = 0 ∧ P.level 1 witness.1 = 1 / 4 := by
  norm_num [P, witness, upper, lower, b, total, modelPart, slot]

theorem original : witness ∈ P.points := by
  refine ⟨⟨mem_univ _, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rintro (_ | _) <;> norm_num [P, witness, coord, y]
  · rintro (_ | _) <;> norm_num [P, witness, coord, errorZero]
  · intro i hi
    obtain rfl : i = 1 := by omega
    rintro (_ | _) <;> norm_num [P, witness, coord]
  · intro i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact values.1.ge
    · rw [values.2]
      norm_num
  · rintro (_ | _) <;> norm_num [P, witness, coord]

theorem level_one (u : ℝ) : (corrected u).level 1 witness.1 = 1 / 4 + u / 2 := by
  change P.level 1 witness.1 + 2 * (1 / 4) * u = _
  rw [values.2]
  ring

theorem mem_iff (u : ℝ) : witness ∈ (corrected u).points ↔ -(1 / 2) ≤ u := by
  constructor
  · intro h
    have h1 := h.2.2.2.1 1 (by decide)
    rw [level_one] at h1
    linarith
  · intro hu
    obtain ⟨hm, he, hv, _, hd⟩ := original
    refine ⟨hm, he, hv, ?_, hd⟩
    intro i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact values.1.ge
    · rw [level_one]
      linarith

/-- There can still be a single common outer bound on these domains. -/
theorem no_fixed_domain :
    ¬ ∃ B : Set (J × State), ∀ u ∈ model.inputs, (corrected u).points = B := by
  rintro ⟨B, h⟩
  have he := (h 1 (by norm_num [model, S])).trans (h (-1) (by norm_num [model, S])).symm
  have hm := (mem_iff 1).mpr (by norm_num)
  rw [he, mem_iff] at hm
  norm_num at hm

/-- The independent first derivative used in the witness is zero. Its second
component on the actual plant-model pair would be one half at every input. -/
theorem rate_mismatch (u : ℝ) :
    witness.1.2 1 ≠ errorRate (field plant) model (total witness.1) witness.1.1 u := by
  intro h
  rw [errorRate, field_eq, field_eq] at h
  have h2 := congrArg Prod.snd h
  change (0 : ℝ) = (u + 1 / 2) - (u + 0) at h2
  linarith

theorem counterexample153 :
    CoordinatesMatch (field plant) model coord D D (fun _ ↦ 1) ∧
    MatchesOutput (field plant) model b univ univ 2 ∧
    witness ∈ P.points ∧ P.level 0 witness.1 = 0 ∧ P.level 1 witness.1 = 1 / 4 ∧
    (∀ u z d, (corrected u).Consistent z u d) ∧
    (∀ u, (corrected u).level 1 witness.1 = 1 / 4 + u / 2) ∧
    (∀ u, witness ∈ (corrected u).points ↔ -(1 / 2) ≤ u) ∧
    (1 : ℝ) ∈ model.inputs ∧ (-1 : ℝ) ∈ model.inputs ∧
    (corrected 1).level 1 witness.1 = 3 / 4 ∧
    (corrected (-1)).level 1 witness.1 = -(1 / 4) ∧
    witness ∈ (corrected 1).points ∧ witness ∉ (corrected (-1)).points ∧
    (¬ ∃ B : Set (J × State), ∀ u ∈ model.inputs, (corrected u).points = B) ∧
    ∀ u, witness.1.2 1 ≠ errorRate (field plant) model (total witness.1) witness.1.1 u := by
  refine ⟨coordinates, matched, original, values.1, values.2, consistent,
    level_one, mem_iff, ?_, ?_, ?_, ?_, ?_, ?_, no_fixed_domain, rate_mismatch⟩
  all_goals norm_num [model, S, level_one, mem_iff]

end

end Counterexamples.MovingSearch
