module

import ILeanSafeAutonomyCBF.Feasibility.LowerBound
import all Tests.Counterexamples.SymmetricBox
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Smooth lower bounds through the sign change of counterexample 63

Use only the solution part of `crossing` to prove feasibility. The first
bound uses a constant, generally suboptimal input. The second bound
requires the witness to vary, even though the actual input stays fixed.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open Counterexamples.SymmetricBox

namespace LowerBoundCrossing

noncomputable section

theorem solution (T : ℝ) :
    IsSolutionOn (plant.closedLoop (fun _ ↦ drive)) (fun t ↦ t - 1) (Icc 0 T) :=
  IsSolutionOn.mono (T := Ici 0) crossing.1 Icc_subset_Ici_self

/-- The actual input gives x' = 1, independently of the witness. -/
theorem comparison {L : ℝ → ℝ} {x d : ℝ} (hd : HasDerivAt L d x) :
    plant.cbfValue L id x drive = d + L x := by
  change fderiv ℝ L x 0 + fderiv ℝ L x (x * 0 - (-1)) + L x = _
  rw [map_zero, zero_add, hd.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply]
  simp

abbrev linear := plant.feasibilityBarrier b id drive

theorem linear_eq : linear = fun x ↦ x + 2 := by
  funext x
  have h : best x - linear x = |x| := smooth_lower_bound.2 x
  rw [exact_margin] at h
  linarith

theorem suboptimal {x : ℝ} (hx : x ≠ 0) : plant.cbfValue b id x drive < best x :=
  sub_pos.mp ((smooth_lower_bound.2 x).symm ▸ abs_pos.mpr hx : 0 < best x - linear x)

theorem fixed : plant.HasFeasibilityLowerBound b id (safeSet b) linear 1 :=
  .of_input drive_mem zero_le_one (fun x _ ↦ (one_mul (linear x)).le)

/-- All future instants, including the switch, have a feasible row.
The first bound also directly certifies the actual input. -/
theorem linear_preserved (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ linear (t - 1) ∧ (plant.safeInputs b id (t - 1)).Nonempty ∧
      drive ∈ plant.safeInputs b id (t - 1) := by
  have h := fixed.along (solution t)
    (fun s hs ↦ by simpa [safeSet, b] using hs.1)
    (by norm_num [linear_eq]) smooth_lower_bound.1 (β := id) (fun _ hr ↦ hr.le)
    (fun s hs ↦ by
      rw [linear_eq, comparison ((hasDerivAt_id' (s - 1)).add_const 2)]
      linarith [hs.1]) t ⟨ht, le_rfl⟩
  exact ⟨h.1, h.2, drive_mem, h.1⟩

/-- The tighter bound agrees with the maximum at both endpoints. -/
def quadratic (x : ℝ) : ℝ := x + 2 + x * x

theorem original (x : ℝ) (u : Input) :
    plant.cbfValue b id x u = x * u 0 - u 1 + (x + 1) := by
  rw [cbfValue, row, lieF, show plant.f x = 0 by rfl, map_zero, zero_add]
  rfl

theorem varying : plant.HasFeasibilityLowerBound b id (Icc (-1) 1) quadratic 1 := by
  refine ⟨zero_le_one, fun x hx ↦ ⟨!₂[x, -1], ?_, ?_⟩⟩
  · intro i
    fin_cases i <;> norm_num [plant, box, InputBox.euclidean]
    exact hx
  · rw [original]
    norm_num [quadratic]
    linarith

/-- At t = 0 and t = 2 a fixed witness would need opposite first coordinates. -/
theorem no_fixed_witness :
    ¬ ∃ u ∈ plant.inputs, ∀ x ∈ Icc (-1) 1, quadratic x ≤ plant.cbfValue b id x u := by
  rintro ⟨u, hu, h⟩
  have hl := h (-1) (by norm_num)
  have hr := h 1 (by norm_num)
  have hb : -1 ≤ u 1 := (hu 1).1
  norm_num [original, quadratic] at hl hr
  linarith

theorem no_corner_on_path : ¬ ∃ u, plant.IsFeasibilityCorner b (Icc (-1) 1) u := by
  rintro ⟨u, hu, h⟩
  refine no_fixed_witness ⟨u, hu, fun x hx ↦ ?_⟩
  obtain ⟨v, hv, hl⟩ := varying.witness x hx
  rw [one_mul] at hl
  exact hl.trans (add_le_add_left (add_le_add_right (h x hx v hv) _) _)

/-- The derivative 1 + 2x may be negative, but the comparison row
1 + 2x + quadratic x = (x + 3/2)² + 3/4 remains positive. -/
theorem quadratic_preserved :
    ∀ t ∈ Icc (0 : ℝ) 2,
      0 ≤ quadratic (t - 1) ∧ (plant.safeInputs b id (t - 1)).Nonempty := by
  refine varying.along (solution 2) ?_ (by norm_num [quadratic])
    ((contDiff_id.add contDiff_const).add (contDiff_id.mul contDiff_id))
    (β := id) (fun _ hr ↦ hr.le) ?_
  · intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · intro t _
    have hi := hasDerivAt_id' (t - 1)
    have hd : HasDerivAt quadratic _ (t - 1) := (hi.add_const 2).add (hi.mul hi)
    rw [comparison hd, quadratic]
    nlinarith [sq_nonneg ((t - 1) + 3 / 2)]

/-- Explicit checks before, at and after the sign change. -/
theorem crossing63 :
    ¬ DifferentiableAt ℝ best 0 ∧
    (∀ t : ℝ, plant.lieG b (t - 1) !₂[1, 0] = t - 1) ∧
    (plant.safeInputs b id (-1)).Nonempty ∧ (plant.safeInputs b id 0).Nonempty ∧
    (plant.safeInputs b id 1).Nonempty := by
  refine ⟨counterexample63.2.2.2.2, crossing.2.2, ?_, ?_, ?_⟩
  · simpa using (quadratic_preserved 0 (by norm_num)).2
  · simpa using (quadratic_preserved 1 (by norm_num)).2
  · convert (quadratic_preserved 2 (by norm_num)).2 using 2
    norm_num

end

end LowerBoundCrossing
