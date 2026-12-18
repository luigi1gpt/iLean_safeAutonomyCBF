module

public import Examples.ACCMargin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-! # A priori enclosure of a constant-force ACC segment (§4.3)

The acceleration changes during a hold. At contact with either linear
speed envelope, monotonicity of the drag on the moving branch gives the
strict derivative comparison from the acceleration at the sample alone.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open Examples.ACC (rel)

namespace Examples.ACCResistance.Model

@[expose] public noncomputable section

variable (A : Model)

theorem resistance_mono {v w : ℝ} (hv : 0 < v) (hle : v ≤ w) :
    A.resistance v ≤ A.resistance w := by
  rw [← A.moving_eq hv, ← A.moving_eq (hv.trans_le hle)]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hle A.viscous_pos.le))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le hle 2) A.drag_pos.le)

/-- Lower bound on distance, using only information at the update. -/
def distanceFloor (x : ℝ × ℝ) (d Δ : ℝ) :=
  x.2 - max 0 (x.1 + d * Δ - A.vp) * Δ

variable {y : ℝ → ℝ × ℝ} {u d a b : ℝ}

private theorem line (c m a t : ℝ) :
    HasDerivAt (fun s ↦ c + m * (s - a)) m t := by
  simpa only [mul_one] using (((hasDerivAt_id' t).sub_const a).const_mul m).const_add c

/-- It suffices that the field agrees with the ACC field inside the
speed interval. This also applies to a globally Lipschitz extension. -/
theorem speed_bounds_of_agree {F : ℝ × ℝ × ℝ → ℝ × ℝ} (hy : IsSolutionOn F y (Icc a b))
    (hag : ∀ s z, z.1 ∈ Icc ((y a).1 - d * (b - a)) ((y a).1 + d * (b - a)) →
      F (s, z) = A.system.closedLoop (fun _ ↦ u) (s, z))
    (hd : |A.acceleration (y a).1 u| < d) (hlo : 0 < (y a).1 - d * (b - a)) :
    ∀ t ∈ Icc a b, (y a).1 - d * (b - a) ≤ (y t).1 ∧ (y t).1 ≤ (y a).1 + d * (b - a) := by
  let v (s : ℝ) := (y s).1
  let f (s : ℝ) := (F (s, y s)).1
  have hv (s : ℝ) (hs : s ∈ Icc a b) : HasDerivWithinAt v (f s) (Icc a b) s :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := y s)).comp_hasDerivWithinAt s (hy s hs)
  have hvc : ContinuousOn v (Icc a b) := fun s hs ↦ (hv s hs).continuousWithinAt
  have hvr (s : ℝ) (hs : s ∈ Ico a b) : HasDerivWithinAt v (f s) (Ici s) s :=
    (hv s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc hs.1 le_rfl))
  have hf (s : ℝ) (hs : v s ∈ Icc (v a - d * (b - a)) (v a + d * (b - a))) :
      f s = A.acceleration (v s) u := by
    unfold f
    rw [hag s _ hs, closedLoop, A.dynamics (x := y s) (hlo.trans_le hs.1)]
  intro t ht
  have hd₀ := (abs_nonneg _).trans hd.le
  have hb := mul_nonneg hd₀ (sub_nonneg.mpr (ht.1.trans ht.2))
  have h₀ : 0 < v a :=
    lt_of_lt_of_le hlo (sub_le_self _ (mul_nonneg hd₀ (sub_nonneg.mpr (ht.1.trans ht.2))))
  have hT (s : ℝ) (hs : s ≤ b) := mul_le_mul_of_nonneg_left (sub_le_sub hs (le_refl a)) hd₀
  constructor
  · have h : -v t ≤ -v a + d * (t - a) := by
      refine image_le_of_deriv_right_lt_deriv_boundary (f := fun s ↦ -v s) (f' := fun s ↦ -f s)
        hvc.neg (fun s hs ↦ (hvr s hs).neg) (by simp) (line (-v a) d a) ?_ ht
      intro s hs he
      have hpos : 0 < v s := by
        change 0 < v a - d * (b - a) at hlo
        linarith only [he, hlo, hT s hs.2.le]
      have hle : v s ≤ v a := by
        linarith only [he, mul_nonneg hd₀ (sub_nonneg.mpr hs.1)]
      change -f s < d
      rw [hf s ⟨by linarith only [he, hT s hs.2.le], hle.trans (le_add_of_nonneg_right hb)⟩,
        neg_lt]
      exact (abs_lt.mp hd).1.trans_le (div_le_div_of_nonneg_right
        (sub_le_sub_left (A.resistance_mono hpos hle) u) A.mass_pos.le)
    change v a - d * (b - a) ≤ v t
    linarith only [h, hT t ht.2]
  · apply le_trans _ (add_le_add le_rfl (hT t ht.2))
    refine image_le_of_deriv_right_lt_deriv_boundary hvc hvr (by simp) (line (v a) d a) ?_ ht
    intro s hs he
    have hle : v a ≤ v s := he.symm ▸ le_add_of_nonneg_right (mul_nonneg hd₀ (sub_nonneg.mpr hs.1))
    rw [hf s ⟨(sub_le_self _ hb).trans hle, by linarith only [he, hT s hs.2.le]⟩]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right
      (sub_le_sub_left (A.resistance_mono h₀ hle) u) A.mass_pos.le) (abs_lt.mp hd).2

/-- Bounds over an entire supplied solution, including the right endpoint.
The strictly positive lower speed fence justifies using the physical drag law. -/
theorem hold_bounds (hy : IsSolutionOn (A.system.closedLoop fun _ ↦ u) y (Icc a b))
    (hd : |A.acceleration (y a).1 u| < d) (hlo : 0 < (y a).1 - d * (b - a)) :
    ∀ t ∈ Icc a b, (y a).1 - d * (b - a) ≤ (y t).1 ∧
      (y t).1 ≤ (y a).1 + d * (b - a) ∧ A.distanceFloor (y a) d (b - a) ≤ (y t).2 := by
  have hs := A.speed_bounds_of_agree hy (fun _ _ _ ↦ rfl) hd hlo
  let m := max 0 ((y a).1 + d * (b - a) - A.vp)
  have hz (s : ℝ) (ht : s ∈ Icc a b) :
      HasDerivWithinAt (fun r ↦ (y r).2) (rel A.vp (y s)) (Icc a b) s := by
    have h := hy s ht
    rw [closedLoop, A.dynamics (x := y s) (hlo.trans_le (hs s ht).1)] at h
    exact (hasFDerivAt_snd (𝕜 := ℝ) (p := y s)).comp_hasDerivWithinAt s h
  have hdist := nonneg_of_deriv_nonneg_of_neg_on
    (y := fun s ↦ (y s).2 - ((y a).2 + -m * (s - a))) (dy := fun s ↦ rel A.vp (y s) - -m)
    (a := a) (b := b) (by simp)
    (fun s ht ↦ (hz s ht).sub (line (y a).2 (-m) a s).hasDerivWithinAt)
    (fun s ht _ ↦ by
      have hm : (y a).1 + d * (b - a) - A.vp ≤ m := le_max_right _ _
      unfold rel
      linarith only [(hs s ht).2, hm])
  intro t ht
  refine ⟨(hs t ht).1, (hs t ht).2, ?_⟩
  have h := mul_le_mul_of_nonneg_left (sub_le_sub ht.2 (le_refl a))
    (show 0 ≤ m from le_max_left _ _)
  change (y a).2 - m * (b - a) ≤ (y t).2
  linarith only [h, hdist t ht]

end
end Examples.ACCResistance.Model
