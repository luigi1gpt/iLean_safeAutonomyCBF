module

import ILeanSafeAutonomyCBF.HOCBF.Disturbed
import Examples.DoubleIntegrator
import all Tests.HOCBFDoubleIntegrator
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Disturbances below and at the last derivative in (8.24)–(8.26), counterexample 173

For the position barrier on a double integrator the unit gains give
ψ₁ = v + q. Only the velocity channel is driven by the commanded input.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open Examples.DoubleIntegrator HOCBFDoubleIntegrator

namespace DisturbedHOCBF

noncomputable section

abbrev α := gain 1 1

theorem zero_radius (L : (ℝ × ℝ) →L[ℝ] ℝ) (r : ℝ) :
    (∀ z, ‖z‖ ≤ (0 : ℝ) → 0 ≤ r + L z) ↔ 0 ≤ r := by
  rw [← margin_iff_forall_add_nonneg le_rfl, mul_zero]

theorem gradient₀ (p : Point) (z : ℝ × ℝ) :
    integrator.hocbfGradient b α 0 p z = z.1 := by
  change fderiv ℝ Prod.fst p.2 z = _
  rw [fderiv_fst]
  rfl

theorem gradient₁ (p : Point) (z : ℝ × ℝ) :
    integrator.hocbfGradient b α 1 p z = z.2 + z.1 := by
  rw [hocbfGradient, α, first]
  have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := p.2)).add (hasFDerivAt_fst.const_mul 1)
  erw [h.fderiv]
  simp

theorem gradient_bound (p : Point) : ‖integrator.hocbfGradient b α 1 p‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by norm_num) ?_
  intro z hz
  rw [gradient₁]
  have he := max_le_iff.mp (show max ‖z.1‖ ‖z.2‖ ≤ 1 from hz.le)
  exact (norm_add_le _ _).trans (by linarith [he.1, he.2])

theorem gradient_sharp (p : Point) : ‖integrator.hocbfGradient b α 1 p‖ = 2 := by
  refine le_antisymm (gradient_bound p) ?_
  have h := (integrator.hocbfGradient b α 1 p).le_opNorm (1, 1)
  norm_num [gradient₁, Prod.norm_def] at h
  exact h

theorem split_first (p : Point) (k : Point → ℝ) (w : ℝ → ℝ × ℝ) :
    totalDerivative (fun q ↦ integrator.closedLoop k q + w q.1) b p + p.2.1 =
      p.2.2 + p.2.1 + (w p.1).1 := by
  have h := hocbf_totalDerivative_disturbed (S := integrator) (b := b) (α := α) (i := 0)
    (p := p) k w differentiableAt_snd.fst
  rw [gradient₀, hocbfPsi_zero, α, first] at h
  have h0 : integrator.timeLieG b p = 0 := lieG_position p.2
  rw [h0] at h
  simpa [gain, b] using h

theorem regular (i : ℕ) (hi : i < 2) (p : Point) :
    DifferentiableAt ℝ (integrator.hocbfPsi b α i) p := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact differentiableAt_snd.fst
  · rw [α, first]
    exact differentiableAt_snd.snd.add (differentiableAt_snd.fst.const_mul 1)

theorem sign (i : ℕ) (_ : i < 2) (r : ℝ) (hr : r < 0) : α i r ≤ 0 := by
  simpa [α, gain] using hr.le

theorem fixed (q : ℝ) : IsSolutionOn
    (fun p ↦ integrator.closedLoop (fun _ ↦ 1) p + (0, -1))
    (fun _ ↦ (q, 0)) (Icc 0 1) := by
  intro t _
  simpa [closedLoop, integrator] using!
    (hasDerivAt_const t (q, (0 : ℝ))).hasDerivWithinAt (s := Icc 0 1)

/-- The exact disturbance projection cancels the nominal surplus on the boundary. -/
theorem projected_boundary : ∀ t ∈ Icc (0 : ℝ) 1, (0, 0) ∈ integrator.hocbfRegion b α 2 t := by
  refine hocbf_mem_on_disturbed (k := fun _ ↦ 1) (w := fun _ ↦ (0, -1)) (fixed 0)
    ((region 1 1).mpr (by norm_num)) (fun i hi _ _ ↦ regular i hi _)
    ?_ sign ?_ ?_
  · intro i hi t _
    obtain rfl : i = 0 := by omega
    exact lieG_position _
  · intro i hi t _
    obtain rfl : i = 0 := by omega
    rw [gradient₀]
  · intro t _
    rw [show 2 - 1 = (1 : ℕ) by decide, gradient₁, α, value]
    norm_num

/-- The nominal surplus is exactly the norm budget at q=1. -/
theorem norm_boundary : ∀ t ∈ Icc (0 : ℝ) 1, (1, 0) ∈ integrator.hocbfRegion b α 2 t := by
  refine hocbf_mem_on_disturbed_of_norm (k := fun _ ↦ 1) (w := fun _ ↦ (0, -1)) (M := fun _ ↦ 1)
    (fixed 1) ((region 1 1).mpr (by norm_num)) (fun i hi _ _ ↦ regular i hi _)
    ?_ sign ?_ ?_ ?_
  · intro i hi t _
    obtain rfl : i = 0 := by omega
    exact lieG_position _
  · intro i hi t _
    obtain rfl : i = 0 := by omega
    rw [gradient₀]
  · intro t _
    norm_num [Prod.norm_def]
  · intro t _
    rw [show 2 - 1 = (1 : ℕ) by decide, gradient_sharp, α, value]
    norm_num

def path (t : ℝ) : ℝ × ℝ := (-t, 4 * t)

def adverse (t : ℝ) : ℝ × ℝ := (-1 - 4 * t, 0)

/-- Counterexample 173. Even a full ball budget at ψ₁ does not correct the
adverse projection at ψ₀. The nominal order and initial levels are valid. -/
theorem counterexample173 :
    integrator.HasRelativeDegreeOn Prod.fst univ 2 ∧
    integrator.HasHOCBFChain b α 2 0 ∧ (4 : ℝ) ∈ integrator.inputs ∧
    IsSolutionOn (fun p ↦ integrator.closedLoop (fun _ ↦ 4) p + adverse p.1)
        path (Icc 0 (1 / 4)) ∧
    path 0 ∈ integrator.hocbfRegion b α 2 0 ∧
    (∀ t ∈ Icc 0 (1 / 4), ‖adverse t‖ ≤ 2 ∧
      ‖integrator.hocbfGradient b α 1 (t, path t)‖ * 2 ≤
        integrator.hocbfValue b α 2 (t, path t) 4 ∧
      (∀ z : ℝ × ℝ, ‖z‖ ≤ 2 → 0 ≤ integrator.hocbfValue b α 2 (t, path t) 4 +
        integrator.hocbfGradient b α 1 (t, path t) z) ∧
      integrator.hocbfGradient b α 0 (t, path t) (adverse t) < 0) ∧
    (path (1 / 4)).1 < 0 := by
  refine ⟨position_degree, chain zero_lt_one zero_lt_one 0, mem_univ _,
    ?_, (region 1 1).mpr (by norm_num [path]), ?_, by norm_num [path]⟩
  · intro t _
    have hd := ((hasDerivAt_id' t).neg.prodMk ((hasDerivAt_id' t).const_mul (4 : ℝ)))
    have he : integrator.closedLoop (fun _ ↦ 4) (t, path t) + adverse t = (-1, 4 * 1) := by
      ext <;> simp [integrator, closedLoop, path, adverse]
    change HasDerivWithinAt path (integrator.closedLoop (fun _ ↦ 4) (t, path t) + adverse t) _ t
    rw [he]
    exact hd.hasDerivWithinAt
  · intro t ht
    rw [← margin_iff_forall_add_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      gradient_sharp, gradient₀, α, value]
    norm_num [path, adverse, Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_le]
    repeat' constructor
    all_goals linarith [ht.1, ht.2]

end

end DisturbedHOCBF
