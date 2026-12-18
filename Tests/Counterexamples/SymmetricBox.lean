module

import ILeanSafeAutonomyCBF.Constraints.SymmetricBox
import ILeanSafeAutonomyCBF.Feasibility.Barrier
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Counterexample 63: a nondifferentiable margin in (4.18)

Consider x' = x u₁ − u₂, b = x + 1 and U = [−1,1]². Along x(t) = t − 1
the first coefficient changes sign at t = 1. The second is always −1.
Although the barrier is certified and the input box is symmetric, the
best achievable CBF slack has different one-sided derivatives at x = 0.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

namespace Counterexamples.SymmetricBox

noncomputable section

abbrev Input := EuclideanSpace ℝ (Fin 2)

def box : InputBox Input (Fin 2) := InputBox.euclidean (-(1 : Fin 2 → ℝ)) 1

def gain (x : ℝ) : Input →L[ℝ] ℝ :=
  x • EuclideanSpace.proj 0 - EuclideanSpace.proj 1

def plant : ControlAffineSystem ℝ Input where
  f _ := 0
  g := gain
  inputs := box.inputs
  closed_inputs := box.isClosed_inputs
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := by
    have h : ContDiff ℝ 1 gain := (contDiff_id.smul contDiff_const).sub contDiff_const
    exact h.locallyLipschitz

def b (x : ℝ) : ℝ := x + 1

def drive : Input := !₂[0, -1]

theorem row (x : ℝ) (u : Input) : plant.lieG b x u = x * u 0 - u 1 := by
  have hd : HasFDerivAt b (ContinuousLinearMap.id ℝ ℝ) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).add_const 1
  rw [lieG, ContinuousLinearMap.comp_apply, hd.fderiv]
  rfl

theorem drive_mem : drive ∈ plant.inputs := by
  intro i
  fin_cases i <;> norm_num [plant, box, InputBox.euclidean, drive]

theorem nonzero (x : ℝ) : plant.lieG b x ≠ 0 := by
  intro h
  have he := DFunLike.congr_fun h drive
  rw [row] at he
  norm_num [drive] at he

theorem degree : plant.HasRelativeDegreeOn b univ 1 := by
  refine ⟨univ_nonempty, by decide, ?_, fun _ hi ↦ by omega, fun x _ ↦ nonzero x⟩
  intro i hi x _
  obtain rfl : i = 0 := by omega
  exact (differentiableAt_id.add_const (1 : ℝ))

theorem admissible {x : ℝ} (hx : 0 ≤ b x) : drive ∈ plant.safeInputs b id x := by
  refine ⟨drive_mem, ?_⟩
  rw [cbfValue, row, lieF, show plant.f x = 0 by rfl, map_zero]
  simpa [drive] using add_nonneg one_pos.le hx

theorem certificate : plant.IsCBFWith b id := by
  refine ⟨contDiff_id.add contDiff_const, Or.inr
    ⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩, strictMono_id.strictMonoOn _, rfl⟩,
    fun x hx ↦ ?_, fun x _ ↦ nonzero x⟩
  exact le_iSup_of_le (⟨drive, drive_mem⟩ : plant.inputs)
    (EReal.coe_nonneg.mpr (admissible hx).2)

/-- A constant admissible input drives a safe solution through the sign change. -/
theorem crossing :
    IsSolution (plant.closedLoop (fun _ ↦ drive)) (fun t ↦ t - 1) ∧
    (∀ t ≥ 0, drive ∈ plant.safeInputs b id (t - 1)) ∧
    (∀ t : ℝ, plant.lieG b (t - 1) !₂[1, 0] = t - 1) := by
  refine ⟨fun t _ ↦ ?_, fun t ht ↦ admissible (by simpa [b] using ht), ?_⟩
  · have he : plant.closedLoop (fun _ ↦ drive) (t, t - 1) = 1 := by
      change 0 + ((t - 1) * 0 - (-1)) = (1 : ℝ)
      simp
    rw [he]
    exact ((hasDerivAt_id' t).sub_const 1).hasDerivWithinAt
  · intro t
    rw [row]
    simp

def best (x : ℝ) : ℝ := (plant.cbfRow b id x).margin plant.inputs

theorem exact_margin (x : ℝ) : best x = x + 2 + |x| := by
  refine ((plant.cbfRow b id x).margin_symmetric (r := (1 : Fin 2 → ℝ)) zero_le_one).trans ?_
  rw [Fin.sum_univ_two]
  have hf : plant.lieF b x = 0 := by
    change fderiv ℝ b x 0 = 0
    exact map_zero _
  simp [cbfRow, row, hf, b]
  linarith

/-- Counterexample 63. The crossing is in the strict interior of the safe
region and the margin is strictly positive there. -/
theorem counterexample63 :
    plant.IsCBFWith b id ∧ plant.HasRelativeDegreeOn b univ 1 ∧
      0 < b 0 ∧ best 0 = 2 ∧ ¬ DifferentiableAt ℝ best 0 := by
  refine ⟨certificate, degree, by norm_num [b], by norm_num [exact_margin], ?_⟩
  intro hd
  have left : HasDerivWithinAt best 0 (Iic 0) 0 := by
    refine (hasDerivAt_const (0 : ℝ) (2 : ℝ)).hasDerivWithinAt.congr_of_mem ?_ self_mem_Iic
    intro x hx
    rw [exact_margin, abs_of_nonpos hx]
    linarith
  have right : HasDerivWithinAt best (1 + 1) (Ici 0) 0 := by
    have h := ((hasDerivAt_id' (0 : ℝ)).add_const 2).add (hasDerivAt_id' 0)
    apply h.hasDerivWithinAt.congr_of_mem _ self_mem_Ici
    intro x hx
    rw [exact_margin, abs_of_nonneg hx]
    rfl
  have hl := (uniqueDiffOn_Iic _ _ self_mem_Iic).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt left
  have hr := (uniqueDiffOn_Ici _ _ self_mem_Ici).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt right
  linarith

/-- The two safe states reached at t = 0 and t = 2 force incompatible
corners. A single extremizing input cannot be chosen even on this path. -/
theorem no_fixed_corner : ¬ ∃ u, plant.IsFeasibilityCorner b (safeSet b) u := by
  rintro ⟨u, hu, hall⟩
  have h₁ := hall 1 (by norm_num [safeSet, b]) !₂[1, -1] (by
    intro i
    fin_cases i <;> norm_num [plant, box, InputBox.euclidean])
  have h₂ := hall (-1) (by norm_num [safeSet, b]) !₂[-1, -1] (by
    intro i
    fin_cases i <;> norm_num [plant, box, InputBox.euclidean])
  have hb : -1 ≤ u 1 := (hu 1).1
  norm_num [row] at h₁ h₂
  linarith

/-- Evaluating at a fixed admissible input gives a smooth conservative
lower bound. Here the exact gap to the maximum is |x|. -/
theorem smooth_lower_bound :
    ContDiff ℝ 1 (plant.feasibilityBarrier b id drive) ∧
      ∀ x, best x - plant.feasibilityBarrier b id drive x = |x| := by
  have he : plant.feasibilityBarrier b id drive = fun x ↦ x + 2 := by
    funext x
    rw [feasibilityBarrier, cbfValue, row, lieF, show plant.f x = 0 by rfl, map_zero]
    norm_num [drive, b]
    linarith
  rw [he]
  exact ⟨contDiff_id.add contDiff_const, fun x ↦ by rw [exact_margin, add_sub_cancel_left]⟩

end

end Counterexamples.SymmetricBox
