module

import IntegralDemo.Model
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Section 4.2.1 on the plant x' = u, 0 ≤ u ≤ 1

For b = α = id the maximizing input is the upper endpoint 1. With αf(r) = 2r
the feasibility barrier is x + 1 and the residual is ψ(x) = x + 2.
All control-theory declarations come from the library entry imported by Model.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

namespace IntegralDemo.Feasibility

noncomputable def ψ (x : ℝ) : ℝ := x + 2

noncomputable def αf (r : ℝ) : ℝ := 2 * r

private theorem psiDeriv (x : ℝ) :
    fderiv ℝ ψ x = ContinuousLinearMap.id ℝ ℝ :=
  ((hasFDerivAt_id (𝕜 := ℝ) x).add_const 2).fderiv

private theorem corner : plant.IsFeasibilityCorner id univ 1 := by
  refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
  intro x _ u hu
  simpa [lieG, plant, fderiv_id] using hu.2

private theorem barrier : plant.feasibilityBarrier id id 1 = fun x ↦ x + 1 := by
  funext x
  simp [feasibilityBarrier, cbfValue, lieF, lieG, plant, fderiv_id, add_comm]

private theorem smooth : ContDiff ℝ 1 (plant.feasibilityBarrier id id 1) := by
  rw [barrier]
  exact contDiff_id.add contDiff_const

private theorem sign (r : ℝ) (hr : r < 0) : αf r ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos zero_le_two hr.le

private theorem gain : ClassKOn id (Ici (0 : ℝ)) :=
  ⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩, strictMono_id.strictMonoOn _, rfl⟩

private theorem solution (T : ℝ) :
    IsSolutionOn (plant.closedLoop fun _ ↦ 1) id (Icc 0 T) := by
  intro t _
  simpa [closedLoop, plant] using (hasDerivAt_id t).hasDerivWithinAt (s := Icc 0 T)

/-- Theorem 4.2, using the auxiliary row alone on the actual path x(t) = t. -/
theorem feasible (t : ℝ) (ht : 0 ≤ t) : (plant.safeInputs id id t).Nonempty := by
  have hi : (plant.safeInputs id id 0).Nonempty := by
    rw [corner.feasible_iff (mem_univ _), barrier]
    simp
  refine safeInputs_nonempty_on_of_feasibilityBarrier corner (solution t)
    (fun _ _ ↦ mem_univ _) hi smooth sign ?_ t ⟨ht, le_rfl⟩
  intro s hs
  rw [barrier]
  simp [cbfValue, lieF, lieG, plant, αf]
  linarith [hs.1]

/-- Verify the state-only residual, its own relative degree and parallelism. -/
theorem conditions : plant.CandidateConditions id id 1 αf univ ψ 1 := by
  refine ⟨?_, ?_, ?_, one_pos, ?_, le_rfl, zero_le_one⟩
  · intro x _ u
    rw [feasibilityResidual, barrier]
    simp [cbfValue, lieF, lieG, plant, fderiv_id, αf, ψ]
    ring
  · refine ⟨univ_nonempty, by decide, ?_, fun _ hi ↦ by omega, ?_⟩
    · intro i hi x _
      obtain rfl : i = 0 := by omega
      exact differentiableAt_id.add_const 2
    · intro x _ he
      have h := DFunLike.congr_fun he 1
      change plant.lieG ψ x 1 = 0 at h
      rw [lieG, psiDeriv] at h
      simp [plant] at h
  · intro x _
    simp [lieF, plant]
  · intro x _
    simp [lieG, psiDeriv, fderiv_id]

theorem candidate : plant.IsCandidateOn id id 1 αf univ (fun x _ ↦ ψ x) :=
  conditions.candidate

/-- Static part of Theorem 4.3, including the tight state x = −1. -/
theorem common (x : ℝ) (hx : -1 ≤ x) :
    ∃ u ∈ plant.safeInputs id id x ∩ plant.safeInputs ψ id x,
      u ∈ plant.safeInputs (plant.feasibilityBarrier id id 1) αf x := by
  refine conditions.common_input corner (mem_univ _) ?_ ?_ gain
  · rw [barrier]
    linarith
  · unfold ψ
    linarith

/-- Constructive part of Theorem 4.3. One fixed control works for every t ≥ 0. -/
theorem controller (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ ψ t ∧ 1 ∈ plant.safeInputs id id t ∩ plant.safeInputs ψ id t ∧
      1 ∈ plant.safeInputs (plant.feasibilityBarrier id id 1) αf t := by
  refine conditions.corner_solution corner (solution t) (fun _ _ ↦ mem_univ _) ?_ ?_
    (fun _ _ ↦ (smooth.differentiable one_ne_zero).differentiableAt) sign gain t ⟨ht, le_rfl⟩
  · rw [barrier]
    simp
  · simp [ψ]

end IntegralDemo.Feasibility
