module

import ILeanSafeAutonomyCBF.Synthesis.AdaptiveFeasibility
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests of the pointwise and robust hypotheses in Theorem 6.3 -/

open Set SafeAutonomyCBF.PACBF

namespace AdaptiveFeasibility

noncomputable section

def sample (b : ℝ) : Program ℝ 1 :=
  ⟨Icc 0 1, fun u ↦ u - 2, b, fun u _ ↦ 2 * u, fun z ↦ z.1 ^ 2 + z.2.1 ^ 2⟩

/-- The zero-slope boundary and the positive branch have different behavior. -/
example (b : ℝ) : (sample b).IsFeasible ↔ 0 < b := by
  rw [Program.isFeasible_iff]
  constructor
  · rintro ⟨u, ⟨_, hu⟩, h | h⟩
    · change 0 ≤ u - 2 at h
      change u ≤ 1 at hu
      linarith
    · exact h
  · exact fun h ↦ ⟨1, right_mem_Icc.mpr zero_le_one, Or.inr h⟩

example (s : ℝ → Fin 1 → ℝ) (f : Choice ℝ 1 → ℝ) :
    { sample 1 with soft := s, cost := f }.IsFeasible ↔ (sample 1).IsFeasible :=
  Program.retarget_iff _ _ _

/-- The nominally tight control does not tolerate unit error. Increasing
the last gain by one suffices uniformly, without changing the input. -/
example :
    let Q := sample 1
    let z := fun r ↦ ((1, r, fun _ ↦ 2) : Choice ℝ 1)
    Q.Feasible (z 1) ∧
    (∀ e ∈ Icc (-1 : ℝ) 1, {Q with offset := fun w ↦ Q.offset w + e}.Feasible (z 2)) ∧
    ¬(∀ e ∈ Icc (-1 : ℝ) 1, {Q with offset := fun w ↦ Q.offset w + e}.Feasible (z 1)) := by
  dsimp only
  rw [Program.robust_iff _ 1 zero_le_one, Program.robust_iff _ 1 zero_le_one]
  norm_num [Program.Feasible, sample, mem_Icc]

/-- A positive linear penalty on an unrestricted channel is not coercive. -/
def escape : Program ℝ 1 :=
  ⟨univ, fun _ ↦ 0, 0, fun _ _ ↦ 0, fun z ↦ z.1 + (z.2.2 0) ^ 2⟩

example : escape.IsFeasible ∧ ¬∃ z, escape.IsOptimal z := by
  refine ⟨⟨(0, 0, 0), mem_univ _, le_rfl, by simp [escape], fun _ ↦ le_rfl⟩, ?_⟩
  rintro ⟨z, hz⟩
  have h := hz.2 (z.1 - 1, z.2) ⟨mem_univ _, hz.1.2⟩
  dsimp only [escape] at h
  linarith

end

end AdaptiveFeasibility
