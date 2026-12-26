module

public import Examples.PACBFHoldRow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Immediate loss of the active robust row in §6.2.3

A constant admissible disturbance realizes equality in the derivative bound.
The slope of the row is computed along the physical solution with a varying
first penalty and a held terminal weight. Only right derivatives are needed.
-/

open Set Filter SafeAutonomyCBF.PACBF
open Examples.ACC (gap rel)
open Examples.ACCResistance (table Model)
open Examples.PACBFForce (start)
open Examples.PACBFNoise

namespace Examples.PACBFHold

@[expose] public noncomputable section

def worst : Noise where
  w := fun _ ↦ -2
  e := fun _ ↦ 9 / 20
  cw := continuous_const
  ce := continuous_const
  hw := by intro t ht; norm_num
  he := by intro t ht; norm_num

variable {f : ℝ → ℝ × ℝ}

/-- The row is exactly H′ + rH along this physical trajectory. -/
theorem worst_level_deriv (hf : Sol worst start uStar f) (m : ℝ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 10)) :
    HasDerivWithinAt (level m f) (margin m f t - rStar * level m f t)
      (Icc (0 : ℝ) (1 / 10)) t := by
  have hv : HasDerivWithinAt (fun s ↦ (f s).1) (table.acceleration (f t).1 uStar + 9 / 20)
      (Icc (0 : ℝ) (1 / 10)) t :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := f t)).comp_hasDerivWithinAt t (hf.2 t ht)
  have hz : HasDerivWithinAt (fun s ↦ (f s).2) (table.vp - (f t).1 + -2)
      (Icc (0 : ℝ) (1 / 10)) t :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := f t)).comp_hasDerivWithinAt t (hf.2 t ht)
  convert! ((hv.const_sub table.vp).sub_const 2).add
    ((penalty_deriv m t).hasDerivWithinAt.mul (hz.sub_const table.l₀)) using 1
  unfold margin RobustGap.row level gap rel
  ring

theorem worst_level_initial (hf : Sol worst start uStar f) :
    HasDerivWithinAt (level 0 f) (-(89 / 100) * rStar) (Ici 0) 0 := by
  have h := worst_level_deriv hf 0 (t := 0) (by norm_num)
  rw [margin_start 0 hf.1, level_start 0 hf.1, zero_sub, mul_comm, ← neg_mul] at h
  exact h.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (by norm_num))

theorem initial_level_slope_neg : -(89 / 100) * rStar < 0 := by
  linarith [rStar_bounds.1]

private theorem resistance_initial : HasDerivAt table.resistance 15 20 := by
  have h : HasDerivAt table.movingResistance 15 20 := by
    have hv := hasDerivAt_id' (20 : ℝ)
    convert! ((hv.const_mul table.f₁).const_add table.f₀).add
      ((hv.pow 2).const_mul table.f₂) using 1
    norm_num [table]
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 20)] with v hv
  exact (table.moving_eq hv).symm

/-- Both ν b and p (s − 2) contribute −8.11ν to the initial derivative. -/
def initialSlope : ℝ :=
  (15 / 1650 - 1 / 10) * (aStar + 9 / 20) - 1622 / 100 * nu 0 - 89 / 100 * rStar ^ 2

theorem worst_margin_initial (hf : Sol worst start uStar f) :
    HasDerivWithinAt (margin 0 f) initialSlope (Ici 0) 0 := by
  have h := (hf.2 0 (by norm_num)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGE (by norm_num))
  have hv : HasDerivWithinAt (fun s ↦ (f s).1) (aStar + 9 / 20) (Ici 0) 0 := by
    convert! (hasFDerivAt_fst (𝕜 := ℝ) (p := f 0)).comp_hasDerivWithinAt 0 h using 1
    change aStar + 9 / 20 = table.acceleration (f 0).1 uStar + 9 / 20
    norm_num [hf.1, start, Model.acceleration, Model.resistance, table, Real.sign_of_pos, aStar]
  have hz : HasDerivWithinAt (fun s ↦ (f s).2) (table.vp - (f 0).1 + -2) (Ici 0) 0 :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := f 0)).comp_hasDerivWithinAt 0 h
  have hr := resistance_initial.comp_hasDerivWithinAt_of_eq 0 hv
    (by rw [hf.1]; rfl)
  have ha := (hr.const_sub uStar).div_const table.mass
  have hp := (penalty_deriv 0 0).hasDerivWithinAt (s := Ici 0)
  convert! ((((ha.neg.sub_const (9 / 20)).add ((hz.sub_const table.l₀).const_mul (nu 0))).add
    (hp.mul ((hv.const_sub table.vp).sub_const 2))).add
      ((worst_level_initial hf).const_mul rStar)) using 1
  norm_num [initialSlope, penalty, hf.1, start, table]
  ring

theorem initialSlope_bounds :
    initialSlope ∈ Ioo (-(203 / 100)) (-(202 / 100)) := by
  have hη : η ≤ 1 / 49 := by
    rw [η, Real.exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    rw [show (12 : ℝ) = 6 + 6 by norm_num, Real.exp_add]
    nlinarith [Real.add_one_le_exp (6 : ℝ)]
  have hu : rStar ≤ 2001 / 2000 := by unfold rStar; linarith
  have hl := rStar_bounds.1
  have hsq := pow_le_pow_left₀ (show 0 ≤ rStar by linarith) hu 2
  have hsq' := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hl 2
  norm_num [initialSlope, nu, aStar, uStar]
  constructor <;> linarith

/-- Exact sample feasibility at zero does not survive even a short hold. -/
theorem worst_margin_failure (hf : Sol worst start uStar f) :
    ∃ ε > (0 : ℝ), ε ≤ 1 / 10 ∧ ∀ t ∈ Ioo 0 ε, margin 0 f t < 0 := by
  have hd := worst_margin_initial hf
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left] at hd
  have hn : initialSlope < 0 := by linarith [initialSlope_bounds.2]
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hd (Iio_mem_nhds hn))
  refine ⟨min u (1 / 10), lt_min hu (by norm_num), min_le_right _ _, fun t ht ↦ ?_⟩
  have hs : slope (margin 0 f) 0 t < 0 := hsub ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
  rw [slope_neg_iff_of_le ht.1.le, margin_start 0 hf.1] at hs
  exact hs

end

end Examples.PACBFHold
