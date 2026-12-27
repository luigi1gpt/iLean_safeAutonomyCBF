module

public import IntegralDemo.HighModel
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Exact high-order bounds for a double integrator

The extremizer is a search-domain point. It need not occur on the actual
synchronized trajectory, whose error and all error derivatives vanish.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open SafeAutonomyCBF.EventDriven

namespace IntegralDemo.HighHold

@[expose] public noncomputable section

/-- The frozen translation changes the output by a constant. -/
theorem frozen (p : J × E) : P.drift p = 0 := by
  have hf : S.lieF (fun z ↦ (z + errorZero p.1).1) = Prod.snd := by
    funext z
    unfold lieF
    erw [((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).add_const (errorZero p.1).1).fderiv]
    rfl
  change S.lieF (S.lieF (fun z ↦ (z + errorZero p.1).1)) p.1.1 = 0
  rw [hf, lieF, fderiv_snd]
  rfl

theorem highest_term (p : J × E) : P.noise p = p.2.1 := by
  rw [HighData.noise, highest]
  rfl

theorem remainder_value (p : J × E) :
    P.remainder p = p.1.1.2 + (p.1.2 1).1 := by
  rw [HighData.remainder, grad, frozen, sub_zero]
  change (0 : ℝ) + 0 + (p.1.1.2 + (p.1.2 1).1) = _
  simp

theorem column (i : Unit) (p : J × E) : P.col i p = 1 := by
  rw [HighData.col, grad]
  change (1 : ℝ) + 0 + (0 + 0) = 1
  norm_num

/-- The same admissible search point realizes every extremum, including
the minimum of the lower-order remainder. -/
def witness : J × E :=
  (((0, -(1 / 2)), fun i ↦ if i.val = 0 then (3 / 4, 0) else (-(1 / 4), 0)), (-(1 / 4), 0))

theorem witness_mem : witness ∈ P.points := by
  refine ⟨⟨mem_univ _, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rintro (_ | _) <;> norm_num [P, coord, witness]
  · rintro (_ | _) <;> norm_num [P, coord, witness, errorZero]
  · intro k hk
    obtain rfl : k = 1 := by omega
    rintro (_ | _) <;> norm_num [P, coord, witness]
  · intro i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals norm_num [P, base, upper, witness]
  · rintro (_ | _) <;> norm_num [P, coord, witness]

theorem exact_bounds : HighExact P R (-(3 / 4)) := by
  refine ⟨⟨⟨_, witness_mem, frozen _⟩, ?_⟩, ⟨⟨_, witness_mem, ?_⟩, ?_⟩,
    ⟨⟨_, witness_mem, highest_term _⟩, ?_⟩, ⟨⟨_, witness_mem, ?_⟩, ?_⟩,
    fun i ↦ ⟨⟨_, witness_mem, column i _⟩, ?_⟩,
    fun i ↦ ⟨⟨_, witness_mem, column i _⟩, ?_⟩⟩
  · rintro _ ⟨q, _, rfl⟩
    exact (frozen q).ge
  · norm_num [HighData.comparison, R, P, base, upper, witness]
  · rintro _ ⟨q, hq, rfl⟩
    exact hq.2.2.2.1 1 (by decide)
  · rintro _ ⟨q, hq, rfl⟩
    rw [highest_term]
    exact (abs_le.mp (hq.2.2.2.2 false)).1
  · rw [remainder_value]
    norm_num [witness]
  · rintro _ ⟨q, hq, rfl⟩
    rw [remainder_value]
    have hy : 0 - 1 / 2 ≤ q.1.1.2 := (hq.1.2 true).1
    have he : -(1 / 4) ≤ (q.1.2 1).1 :=
      (abs_le.mp (hq.2.2.1 1 (by decide) false)).1
    linarith
  · rintro _ ⟨q, _, rfl⟩
    exact (column i q).ge
  · rintro _ ⟨q, _, rfl⟩
    exact (column i q).le

theorem row_value (u : ℝ) :
    (R.withRemainder (-(3 / 4))).row (fun _ ↦ u) = u - 1 := by
  simp [Envelope.withRemainder, R, Envelope.row, Robust.robustRow, Robust.signedTerm]
  ring

theorem row : 0 ≤ (R.withRemainder (-(3 / 4))).row (fun _ ↦ 1) := by
  exact le_of_eq (by rw [row_value, sub_self])

end

end IntegralDemo.HighHold
