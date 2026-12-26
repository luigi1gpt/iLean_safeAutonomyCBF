module

import Examples.PACBFTrackingFourth
import ILeanSafeAutonomyCBF.Adaptive.TrackingConvergence
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Positive PACBF tracking test on the fourth-order auxiliary integrator

The gains (1,3,3) give the internal polynomial (s+1)³. The positive
slack tends to zero and saturates the tracking row on the entire solution.
-/

open Set Filter Topology SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open Examples.PACBFTrackingFourth

namespace Tests.PACBFTrackingStable

noncomputable section

def E (t : ℝ) := Real.exp (-t / 2)

def path (t : ℝ) : State := ((5 + E t, -E t / 2), (E t / 4, -E t / 8))

def feedback (w : ℝ × State) := E w.1 / 16

def k : Fin 3 → ℝ := ![1, 3, 3]

def surface := PACBF.trackingError (n := 3) (fun j ↦ coord j) k 5

def slack (t : ℝ) := E t ^ 2 / 64

theorem solution : IsSolution (block.closedLoop feedback) path := by
  intro t _
  have he : HasDerivAt E (E t * (-1 / 2)) t := ((hasDerivAt_id' t).neg.div_const 2).exp
  have hd := ((he.const_add 5).prodMk (he.neg.div_const 2)).prodMk
    ((he.div_const 4).prodMk (he.neg.div_const 8))
  convert! hd.hasDerivWithinAt (s := Ici 0) using 1
  change ((-E t / 2, E t / 4), (-E t / 8, 0)) + (((0, 0), (0, E t / 16)) : State) = _
  ext <;> simp <;> ring

theorem lower (t : ℝ) (i : ℕ) (hi : i < 4) :
    block.hocbfPsi (position ∘ Prod.snd) gains i (t, path t) = 5 + E t / 2 ^ i := by
  rw [levels, Function.comp_apply]
  change level i (path t) = _
  obtain ⟨h₀, h₁, h₂, h₃, _⟩ := level_values (path t)
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  all_goals
    simp only [h₀, h₁, h₂, h₃]
    simp only [path]
    ring

theorem last (t : ℝ) :
    block.hocbfValue (position ∘ Prod.snd) gains 4 (t, path t) (feedback (t, path t)) =
      5 + E t / 16 := by
  rw [value]
  simp only [path, feedback]
  ring

theorem hard (t : ℝ) : path t ∈ block.hocbfRegion (position ∘ Prod.snd) gains 4 t ∧
    feedback (t, path t) ∈ block.hocbfInputs (position ∘ Prod.snd) gains 4 (t, path t) := by
  have he : 0 < E t := Real.exp_pos _
  refine ⟨mem_hocbfRegion_iff.mpr fun i hi ↦ ?_, mem_univ _, ?_⟩
  · rw [lower t i hi]
    exact add_nonneg (by norm_num) (div_nonneg he.le (pow_nonneg zero_le_two i))
  · rw [last]
    exact add_nonneg (by norm_num) (div_nonneg he.le (by norm_num))

theorem error_eq (t : ℝ) : surface (path t) = E t / 8 := by
  simp only [surface, PACBF.trackingError, PACBF.trackingTarget,
    ite_eq_right (by decide : (3 : ℕ) ≠ 0), sub_neg_eq_add, Fin.sum_univ_three]
  change -E t / 8 + (1 * (5 + E t - 5) + 3 * (-E t / 2 - 0) + 3 * (E t / 4 - 0)) = _
  ring

theorem clf_eq (t : ℝ) : PACBF.trackingCLF surface (path t) = slack t := by
  rw [PACBF.trackingCLF, error_eq, slack]
  ring

theorem row (t : ℝ) :
    block.clfValue (PACBF.trackingCLF surface) 2 (path t) (feedback (t, path t)) = slack t := by
  have hd : DifferentiableAt ℝ surface (path t) :=
    PACBF.differentiableAt_trackingError (normal_block _).smooth _ _
  rw [PACBF.trackingCLF_value block hd, error_eq]
  have hv := (normal_block (path t)).derivative k 5 (feedback (t, path t))
  rw [Fin.sum_univ_three] at hv
  change block.lieF surface (path t) + block.lieG surface (path t) (feedback (t, path t)) =
    E t / 16 + (1 * (-E t / 2) + 3 * (E t / 4) + 3 * (-E t / 8)) at hv
  rw [hv, slack]
  ring

theorem positive (t : ℝ) : 0 < slack t :=
  div_pos (sq_pos_of_pos (Real.exp_pos _)) (by norm_num)

theorem vanishing : Tendsto slack atTop (𝓝 0) := by
  have he : Tendsto E atTop (𝓝 0) := by
    unfold E
    simpa only [Function.comp_def, id_eq, neg_div] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  unfold slack
  simpa using (he.pow 2).div_const 64

/-- The factorized internal gains with rates a = b = c = 1. -/
theorem gains_eq : PACBF.fourthGains 1 1 1 = k := by
  norm_num [PACBF.fourthGains, k]

/-- Invoke the row theorem rather than taking limits of the explicit path. -/
theorem convergence :
    Tendsto (fun t ↦ (path t).1.1) atTop (𝓝 5) ∧
    Tendsto (fun t ↦ (path t).1.2) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ (path t).2.1) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ (path t).2.2) atTop (𝓝 0) := by
  refine PACBF.fourth_tendsto_of_row (A := block) (π := fun j ↦ coord j)
    (x := path) (k := feedback) (pStar := 5) zero_lt_one zero_lt_one zero_lt_one
    zero_lt_two solution (fun _ _ ↦ normal_block _) (fun t _ ↦ ?_) vanishing
  rw [gains_eq]
  exact (row t).le

end

end Tests.PACBFTrackingStable
