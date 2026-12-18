module

public import Examples.ACCOptimalFlow
public import Examples.ACCQP
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The two distance levels along a physical constant-force solution

The high-order inequality is imposed only at the update. A lower quadratic
envelope follows from two scalar comparisons on the actual time interval.
-/

open Set SafeAutonomyCBF
open Examples.ACC (gap rel)

namespace Examples.ACCResistance.Optimal

@[expose] public noncomputable section

variable {a b p q u : ℝ} {x : ℝ → ℝ × ℝ}

def level (p : ℝ) (z : ℝ × ℝ) := rel table.vp z + p * gap table.l₀ z

private theorem envelope {f g h : ℝ → ℝ}
    (hΔ : b - a = step) (hf : 0 ≤ f a) (hg : -4 * f a ≤ g a)
    (df : ∀ t ∈ Icc a b, HasDerivWithinAt f (g t) (Icc a b) t)
    (dg : ∀ t ∈ Icc a b, HasDerivWithinAt g (h t) (Icc a b) t)
    (hh : ∀ t ∈ Icc a b, -32 * f a ≤ h t) :
    ∀ t ∈ Icc a b, 11 / 25 * f a ≤ f t := by
  have first := nonneg_of_deriv_nonneg_of_neg_on (a := a) (b := b)
    (y := fun t ↦ g t + 4 * f a + 32 * f a * (t - a))
    (dy := fun t ↦ h t + 32 * f a * 1)
    (by simp only [sub_self, mul_zero, add_zero]; linarith)
    (fun t ht ↦ ((dg t ht).add_const _).add
      (((hasDerivWithinAt_id t _).sub_const a).const_mul _))
    (fun t ht _ ↦ by linarith only [hh t ht])
  let lower := fun t ↦ f a - 4 * f a * (t - a) - 16 * f a * (t - a)^2
  have dl (t : ℝ) : HasDerivAt lower (-4 * f a - 32 * f a * (t - a)) t := by
    have dt := (hasDerivAt_id' t).sub_const a
    convert! (((dt.const_mul (4 * f a)).const_sub (f a)).sub
      ((dt.pow 2).const_mul (16 * f a))) using 1
    norm_num
    ring
  have second := nonneg_of_deriv_nonneg_of_neg_on (a := a) (b := b)
    (y := fun t ↦ f t - lower t) (dy := fun t ↦ g t - (-4 * f a - 32 * f a * (t - a)))
    (by simp [lower]) (fun t ht ↦ (df t ht).sub (dl t).hasDerivWithinAt)
    (fun t ht _ ↦ by linarith only [first t ht])
  intro t ht
  have dt : t - a ≤ 1 / 10 := by linarith only [ht.2, show b - a = 1/10 from hΔ]
  have ds := pow_le_pow_left₀ (sub_nonneg.mpr ht.1) dt 2
  apply le_trans _ (sub_nonneg.mp (second t ht))
  unfold lower
  linarith only [mul_le_mul_of_nonneg_left ds hf, mul_le_mul_of_nonneg_left dt hf]

/-- The first recursive level retains at least 44% of its initial value;
the distance level stays nonnegative even when a derivative row goes slack. -/
theorem levels_on (hp : 1 / 2 ≤ p) (hp' : p ≤ 4) (hq' : q ≤ 4)
    (hy : IsSolutionOn (table.system.closedLoop fun _ ↦ u) x (Icc a b))
    (hΔ : b - a = step) (hv : 6 ≤ (x a).1) (h24 : (x a).1 < 24)
    (hz : table.l₀ ≤ (x a).2) (hl : 0 ≤ level p (x a))
    (hh : table.Hard p q (x a) u) (hd : |table.acceleration (x a).1 u| < 5) :
    ∀ t ∈ Icc a b, table.l₀ ≤ (x t).2 ∧ 11 / 25 * level p (x a) ≤ level p (x t) := by
  let f := fun t ↦ level p (x t)
  let g := fun t ↦ p * (table.vp - (x t).1) - table.acceleration (x t).1 u
  let h := fun t ↦ -p * table.acceleration (x t).1 u -
    (-((5 + (x t).1 / 2) / 1650) * table.acceleration (x t).1 u)
  have lo : 0 < (x a).1 - 5 * (b - a) := by linarith only [hv, show b - a = 1/10 from hΔ]
  have pos (t) (ht : t ∈ Icc a b) := lo.trans_le (table.hold_bounds hy hd lo t ht).1
  have df (t) (ht : t ∈ Icc a b) : HasDerivWithinAt f (g t) (Icc a b) t := by
    have dh := ((speed_deriv hy pos t ht).const_sub table.vp).add
      ((gap_deriv hy pos t ht).const_mul p)
    rw [show g t = -table.acceleration (x t).1 u + p * (table.vp - (x t).1) by
      unfold g; ring]
    exact dh
  have dg (t) (ht : t ∈ Icc a b) : HasDerivWithinAt g (h t) (Icc a b) t := by
    rw [show h t = p * -table.acceleration (x t).1 u -
      (-((5 + (x t).1 / 2) / 1650) * table.acceleration (x t).1 u) by unfold h; ring]
    exact
      (((speed_deriv hy pos t ht).const_sub table.vp).const_mul p).sub (accel_deriv hy pos t ht)
  have start : -q * f a ≤ g a := by
    have hs := hh.2.1
    unfold Model.cap at hs
    unfold g f level Model.acceleration
    rw [sub_div]
    unfold rel at *
    linarith only [hs]
  have hg : -4 * f a ≤ g a :=
    (mul_le_mul_of_nonneg_right (neg_le_neg hq') hl).trans start
  have hat : table.acceleration (x a).1 u ≤ 8 * f a := by
    have hf : table.vp - (x a).1 ≤ f a :=
      le_add_of_nonneg_right (mul_nonneg (by linarith : 0 ≤ p) (sub_nonneg.mpr hz))
    unfold g at hg
    linarith only [hg, mul_le_mul_of_nonneg_left hf (by linarith : 0 ≤ p),
      mul_le_mul_of_nonneg_right hp' (show 0 ≤ f a from hl)]
  have hh' (t) (ht : t ∈ Icc a b) : -32 * f a ≤ h t := by
    have hd' := accel_bounds hy hΔ hv h24 hd t ht
    have hb : table.acceleration (x t).1 u ≤ 8 * f a := by
      rcases le_total 0 (table.acceleration (x a).1 u) with ha | ha
      · exact (hd'.1 ha).2.trans hat
      exact (hd'.2 ha).2.trans (le_trans
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) ha)
        (mul_nonneg (by norm_num) hl))
    obtain ⟨hs, ht'⟩ := slope_bounds hy hΔ hv h24 hd t ht
    have hl' : 0 ≤ p - (5 + (x t).1 / 2) / 1650 := by linarith only [hp, ht']
    have hu : p - (5 + (x t).1 / 2) / 1650 ≤ 4 := by linarith only [hp', hs]
    unfold h
    linarith only [mul_le_mul_of_nonneg_left hb hl',
      mul_le_mul_of_nonneg_right hu (show 0 ≤ f a from hl)]
  have hl' := envelope hΔ (show 0 ≤ f a from hl) hg df dg hh'
  have gap' := nonneg_of_deriv_nonneg_of_neg_on (a := a) (b := b)
    (y := fun t ↦ (x t).2 - table.l₀) (dy := fun t ↦ table.vp - (x t).1)
    (sub_nonneg.mpr hz) (gap_deriv hy pos) (fun t ht hn ↦ by
      have hy' := (mul_nonneg (by norm_num : (0 : ℝ) ≤ 11/25) hl).trans (hl' t ht)
      exact hy'.trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
        (by linarith : 0 ≤ p) hn.le)))
  exact fun t ht ↦ ⟨sub_nonneg.mp (gap' t ht), hl' t ht⟩

end
end Examples.ACCResistance.Optimal
