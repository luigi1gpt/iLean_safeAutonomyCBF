module

public import Examples.RACBFHoldOptimum
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.NormNum

/-! # A reserve in the auxiliary RACBF row alone

The modified optimum keeps the main row active at the initial sample.
Its right derivative on the physical trajectory is strictly negative for
a constant admissible disturbance.
-/

open Set Filter SafeAutonomyCBF
open Examples.ACC (gap rel)
open Examples.ACCResistance (table Model)
open Examples.PACBFForce (start)
open Examples.RACBFFull (Noise)
open Examples.RACBFOptimalRun

namespace Examples.RACBFHold

@[expose] public noncomputable section

def auxOnly := best (1 / 50) 0

def worst : Noise where
  w := fun _ ↦ -4
  e := fun _ ↦ 9 / 10
  cw := continuous_const
  ce := continuous_const
  hw := by intro t ht; norm_num
  he := by intro t ht; norm_num

def auxOnlyMain (f : ℝ → State) (t : ℝ) :=
  RACBF.Gap.main k 1 4 (9 / 10) (gap table.l₀ (f t).1) (rel table.vp (f t).1)
    (f t).2.1 (f t).2.2 (table.acceleration (f t).1.1 auxOnly.1.1) auxOnly.1.2

private theorem drag_deriv : HasDerivAt table.resistance 15 20 := by
  have h : HasDerivAt table.movingResistance 15 20 := by
    have hv := hasDerivAt_id' (20 : ℝ)
    convert! ((hv.const_mul table.f₁).const_add table.f₀).add
      ((hv.pow 2).const_mul table.f₂) using 1
    norm_num [table]
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 20)] with v hv
  exact (table.moving_eq hv).symm

variable {f : ℝ → State}

theorem auxOnly_start (hf : Flow init auxOnly worst f) : auxOnlyMain f 0 = 0 := by
  rw [auxOnlyMain, hf.1]
  change RACBF.Gap.main k 1 4 (9 / 10) (gap table.l₀ start) (rel table.vp start) 3 0
    (table.acceleration start.1 auxOnly.1.1) auxOnly.1.2 = 0
  rw [main_initial]
  norm_num [auxOnly, best, uStar, nuStar]

theorem auxOnly_deriv (hf : Flow init auxOnly worst f) :
    HasDerivWithinAt (auxOnlyMain f) (-(79203 / 343750)) (Ici 0) 0 := by
  have hi : Icc (0 : ℝ) (1 / 10) ∈ nhdsWithin 0 (Ici 0) :=
    Icc_mem_nhdsGE (by norm_num)
  have h := (hf.2.1.2 0 (by norm_num)).mono_of_mem_nhdsWithin hi
  have hv : HasDerivWithinAt (fun s ↦ (f s).1.1) (-(7032 / 10000)) (Ici 0) 0 := by
    convert! (hasFDerivAt_fst (𝕜 := ℝ) (p := (f 0).1)).comp_hasDerivWithinAt 0 h using 1
    change -(7032 / 10000 : ℝ) = table.acceleration (f 0).1.1 auxOnly.1.1 + worst.e 0
    norm_num [hf.1, init, start, table, Model.acceleration, Model.resistance, Real.sign_of_pos,
      auxOnly, best, uStar, worst]
  have hz : HasDerivWithinAt (fun s ↦ (f s).1.2) (-(1011 / 100)) (Ici 0) 0 := by
    convert! (hasFDerivAt_snd (𝕜 := ℝ) (p := (f 0).1)).comp_hasDerivWithinAt 0 h using 1
    change -(1011 / 100 : ℝ) = table.vp - (f 0).1.1 + worst.w 0
    norm_num [hf.1, init, start, table, worst]
  have hr := (hf.2.2 0 (by norm_num)).1.mono_of_mem_nhdsWithin hi
  have hq := (hf.2.2 0 (by norm_num)).2.mono_of_mem_nhdsWithin hi
  have hdrag := drag_deriv.comp_hasDerivWithinAt_of_eq 0 hv (by rw [hf.1]; rfl)
  have ha := (hdrag.const_sub auxOnly.1.1).div_const table.mass
  have hs := (((hv.const_sub table.vp).sub_const 4).sub hq).const_mul (k + 1)
  have hb := ((hz.sub_const table.l₀).sub hr).const_mul (k * 1)
  convert! ((((ha.neg.sub_const (9 / 10)).sub_const auxOnly.1.2).add hs).add hb) using 1
  norm_num [hf.1, init, auxOnly, best, nuStar, k, table]

theorem auxOnly_failure (hf : Flow init auxOnly worst f) :
    ∃ ε > (0 : ℝ), ε ≤ 1 / 10 ∧ ∀ t ∈ Ioo 0 ε, auxOnlyMain f t < 0 := by
  have hd := auxOnly_deriv hf
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left] at hd
  have hn : -(79203 / 343750 : ℝ) < 0 := by norm_num
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hd (Iio_mem_nhds hn))
  refine ⟨min u (1 / 10), lt_min hu (by norm_num), min_le_right _ _, fun t ht ↦ ?_⟩
  have hs : slope (auxOnlyMain f) 0 t < 0 := hsub ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
  rw [slope_neg_iff_of_le ht.1.le, auxOnly_start hf] at hs
  exact hs

end

end Examples.RACBFHold
