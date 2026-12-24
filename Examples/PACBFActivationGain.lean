module

public import ILeanSafeAutonomyCBF.Foundations.ClassK
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A smooth Class K gain with zero slope at the boundary -/

open Set SafeAutonomyCBF

namespace Examples.PACBFActivation

@[expose] public noncomputable section

def gain (x : ℝ) := 2 * x ^ 3 / (1 + x ^ 2)

def slope (x : ℝ) := 2 * x ^ 2 * (3 + x ^ 2) / (1 + x ^ 2) ^ 2

theorem gain_deriv (x : ℝ) : HasDerivAt gain (slope x) x := by
  have h := (((hasDerivAt_id' x).pow 3).const_mul 2).div
    (((hasDerivAt_id' x).pow 2).const_add 1) (by dsimp; positivity)
  convert! h using 1
  simp only [slope, Pi.pow_apply]
  ring

theorem gain_smooth : ContDiff ℝ 1 gain :=
  (contDiff_const.mul (contDiff_id.pow 3)).div
    (contDiff_const.add (contDiff_id.pow 2)) (fun _ ↦ by dsimp; positivity)

theorem gain_pos {x : ℝ} (hx : 0 < x) : 0 < gain x := by
  unfold gain
  positivity

theorem gain_nonpos {x : ℝ} (hx : x < 0) : gain x ≤ 0 := by
  unfold gain
  rw [pow_succ x 2]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hx.le)) (by positivity)

theorem gain_classK : ClassKOn gain (Ici 0) := by
  refine ⟨⟨3, ?_⟩, ?_, by norm_num [gain]⟩
  · apply LipschitzWith.lipschitzOnWith
    apply lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (gain_deriv t).differentiableAt)
    intro t
    rw [(gain_deriv t).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
    norm_num only [NNReal.coe_ofNat]
    rw [slope, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (t ^ 2)]
  · apply strictMonoOn_of_deriv_pos (convex_Ici _) gain_smooth.continuous.continuousOn
    intro x hx
    rw [interior_Ici, mem_Ioi] at hx
    rw [(gain_deriv x).deriv, slope]
    positivity

theorem half_classK : ClassKOn (fun x : ℝ ↦ x / 2) (Ici 0) := by
  refine ⟨⟨1, ?_⟩, fun x _ y _ h ↦ by linarith, by simp⟩
  refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div]
  norm_num

end

end Examples.PACBFActivation
