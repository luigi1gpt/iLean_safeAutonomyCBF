module

import ILeanSafeAutonomyCBF.Learning.GuidedStep
import ILeanSafeAutonomyCBF.Dynamics.RelativeDegree
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Continuous and sampled parameter search, §5.1.4 -/

open Set SafeAutonomyCBF SafeAutonomyCBF.Learning
open scoped Topology

namespace GuidedStepTests

noncomputable section

abbrev Param := ℝ × ℝ
def H (x : Param) : ℝ := 2 - x.1
def D (x : Param) : ℝ := (x.1 - 2) ^ 2
def box : Set Param := Icc (-1, -1) (1, 1)
def ν : Param := (1, 0)

theorem β_class : IsExtendedClassK id 3 3 :=
  ⟨by norm_num, by norm_num, strictMono_id.strictMonoOn _, rfl⟩

theorem H_diff (x : Param) : DifferentiableAt ℝ H x :=
  differentiableAt_fst.const_sub _

theorem D_diff (x : Param) : DifferentiableAt ℝ D x :=
  (differentiableAt_fst.sub_const _).pow _

theorem dH (x w : Param) : fderiv ℝ H x w = -w.1 := by
  unfold H
  erw [((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).const_sub 2).fderiv]
  rfl

theorem dD (x w : Param) : fderiv ℝ D x w = 2 * (x.1 - 2) * w.1 := by
  unfold D
  erw [(((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).sub_const 2).pow 2).fderiv]
  norm_num

theorem exact_min {x : Param} (hx : x.1 ≤ 1) : IsExactGuidedMin H D id box x ν := by
  refine ⟨D_diff x, ⟨?_, H_diff x, ?_⟩, isMinOn_iff.mpr ?_⟩
  · norm_num [box, ν, Prod.le_def]
  · rw [dH]
    change 0 ≤ -1 + (2 - x.1)
    linarith
  · intro w hw
    rw [dD, dD]
    exact mul_le_mul_of_nonpos_left hw.1.2.1 (by linarith)

def start : Param := (1, 2)

/-- Counterexample 84. The exact LP attains a strictly negative slope at a
strictly accepted point. The hold of duration three loses both conclusions. -/
theorem optimal_step_overshoots :
    0 < H start ∧ IsExactGuidedMin H D id box start ν ∧ fderiv ℝ D start ν < 0 ∧
    H (start + (3 : ℝ) • ν) < 0 ∧ D start < D (start + (3 : ℝ) • ν) := by
  refine ⟨?_, exact_min le_rfl, ?_, ?_, ?_⟩ <;> norm_num [dD, H, D, start, ν]

/-- The same exact optimum admits a whole interval of acceptable, improving steps. -/
theorem short_steps :
    ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < H (start + h • ν) ∧ D (start + h • ν) < D start :=
  accepted_descent_smallStep (H_diff _) (D_diff _) optimal_step_overshoots.2.2.1
    (Or.inl optimal_step_overshoots.1)

def auxiliary : ControlAffineSystem Param Param where
  f := fun _ ↦ 0
  g := fun _ ↦ ContinuousLinearMap.id ℝ Param
  inputs := box
  closed_inputs := isClosed_Icc
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

/-- Counterexample 85. The same score has global relative degree one.
At (4,2) a score slope of at least two is required, but at most one is available. -/
theorem relative_degree_one_lp_empty :
    auxiliary.HasRelativeDegreeOn H univ 1 ∧ H (4, 2) < 0 ∧
    ¬ (guidedDirections H id box (4, 2)).Nonempty := by
  refine ⟨ControlAffineSystem.hasRelativeDegreeOn_one_iff.mpr
    ⟨univ_nonempty, fun x _ ↦ H_diff x, ?_⟩, by norm_num [H], ?_⟩
  · intro x _ he
    have e : fderiv ℝ H x ν = 0 := DFunLike.congr_fun he ν
    norm_num [dH, ν] at e
  · have hm : IsMaxOn (fderiv ℝ H (4, 2)) box (-1, 0) := by
      refine isMaxOn_iff.mpr fun w hw ↦ ?_
      rw [dH, dH]
      exact neg_le_neg hw.1.1
    rw [guidedDirections_nonempty_iff (H_diff _) (by norm_num [box, Prod.le_def]) hm]
    norm_num [dH, H]

/-- The exact LP is continuously enforced on a different, shorter interval. -/
def path (r : ℝ) : Param := (1 / 2 + r, 2)

theorem continuous_hold :
    (∀ r ∈ Icc 0 (1 / 2 : ℝ), 0 ≤ H (path r)) ∧ AntitoneOn (D ∘ path) (Icc 0 (1 / 2)) := by
  have hf : IsParameterFlow path (fun _ ↦ ν) (1 / 2, 2) 0 (1 / 2) := by
    refine ⟨by simp [path], fun r _ ↦ ?_⟩
    exact (HasDerivAt.prodMk ((hasDerivAt_id' r).const_add (1 / 2))
      (hasDerivAt_const r (2 : ℝ))).hasDerivWithinAt
  refine hf.accepted_antitone (box := box) (by norm_num [H]) β_class ?_ ?_ ?_
  · intro r hr
    simp only [H, path, mem_Ico]
    constructor <;> linarith [hr.1, hr.2]
  · norm_num [box, Prod.le_def]
  · intro r hr
    exact exact_min (by simp only [path]; linarith [hr.2])

/-- The gradient may vanish on a score plateau. Zero still witnesses feasibility. -/
example : ∃ w, IsExactGuidedMin (fun _ : EuclideanSpace ℝ (Fin 2) ↦ 0) (fun _ ↦ 0) id
    (InputBox.euclidean (fun _ ↦ -1) (fun _ ↦ 1)).inputs 0 w :=
  exists_exactGuidedMin_euclidean (differentiableAt_const _) (differentiableAt_const _)
    β_class (by norm_num) (by intro; norm_num)

/-- Estimate the first cost coordinate by −3 rather than its exact value −2.
The strict improvement exceeds the directional error of one. -/
theorem approximate_step :
    ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < H (start + h • ν) ∧ D (start + h • ν) < D start := by
  let g : Param →L[ℝ] ℝ := (-3 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ
  have hv := optimal_step_overshoots.2.1.2.1
  have hm : MinimizesSlope (guidedDirections H id box start) g ν := by
    refine ⟨hv, isMinOn_iff.mpr fun w hw ↦ ?_⟩
    change -3 * (1 : ℝ) ≤ -3 * w.1
    exact mul_le_mul_of_nonpos_left hw.1.2.1 (by norm_num)
  exact hm.descent_of_error (ε := 1) (D_diff _)
    (by norm_num [dD, start, ν, g]) ⟨ν, hv, by norm_num [g, ν]⟩
    (Or.inl optimal_step_overshoots.1)

end

end GuidedStepTests
