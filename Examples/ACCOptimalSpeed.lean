module

public import Examples.ACCOptimalFlow
public import Examples.ACCOptimalForce
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Speed on one optimal hold for Table 4.1

Only the input chosen at the initial sample is tested against (4.36).
The envelope follows the acceleration of the actual constant-force solution.
-/

open Set SafeAutonomyCBF
open Examples.ACC (rel)

namespace Examples.ACCResistance.Optimal

@[expose] public noncomputable section

variable {x : ℝ → ℝ × ℝ} {a b p q : ℝ} {d : ℝ × ℝ}

/-- At every instant of a hold the candidate stays nonnegative and at least
half of the sampling-time speed error remains, also for an active speed row. -/
theorem speed_on (hp : 0 < p) (hq : 0 < q)
    (hy : IsSolutionOn (table.system.closedLoop fun _ ↦ d.1) x (Icc a b))
    (hΔ : b - a = step) (hv : 6 ≤ (x a).1) (h24 : (x a).1 < 24)
    (hz : table.l₀ ≤ (x a).2) (hc : 0 ≤ table.candidate p q (x a))
    (hd : (qp p q (x a)).IsOptimal d) (t : ℝ) (ht : t ∈ Icc a b) :
    6 ≤ (x t).1 ∧ (x t).1 < 24 ∧ 0 ≤ table.candidate p q (x t) ∧
      (24 - (x a).1) / 2 ≤ 24 - (x t).1 := by
  have hhard : table.Hard p q (x a) d.1 := hd.1.1
  have hu := accel_lt hv h24 hhard.1
  have htime : b - a = 1 / 10 := hΔ
  have hm : 0 < (x a).1 - 5 * (b - a) := by linarith only [hv, htime]
  have hpos (s : ℝ) (hs : s ∈ Icc a b) := hm.trans_le (table.hold_bounds hy hu hm s hs).1
  have hder := speed_deriv hy hpos
  have hb := accel_bounds hy hΔ hv h24 hu
  -- Below the lead speed the optimizer cannot brake. Above it there is
  -- enough headroom even for the coarse speed envelope.
  have hlow : 6 ≤ (x t).1 := by
    rcases le_total (x a).1 table.vp with h | h
    · have h₀ := accel_nonneg hp hq hv h hz hd
      apply sub_nonneg.mp
      exact nonneg_of_deriv_nonneg_of_neg_on (y := fun s ↦ (x s).1 - 6)
        (dy := fun s ↦ table.acceleration (x s).1 d.1) (sub_nonneg.mpr hv)
        (fun s hs ↦ (hder s hs).sub_const _) (fun s hs _ ↦ ((hb s hs).1 h₀).1) t ht
    have hvp : 13 ≤ table.vp := by norm_num [table]
    linarith only [h, hvp, htime, (table.hold_bounds hy hu hm t ht).1]
  let m := max 0 (table.acceleration (x a).1 d.1)
  have hm₀ : 0 ≤ m := le_max_left _ _
  have ha (s : ℝ) (hs : s ∈ Icc a b) : table.acceleration (x s).1 d.1 ≤ m := by
    rcases le_total 0 (table.acceleration (x a).1 d.1) with h | h
    · exact ((hb s hs).1 h).2.trans (le_max_right _ _)
    exact ((hb s hs).2 h).2.trans
      ((mul_nonpos_of_nonneg_of_nonpos (by norm_num) h).trans hm₀)
  have hline := nonneg_of_deriv_nonneg_of_neg_on
    (y := fun s ↦ (x a).1 + m * (s - a) - (x s).1)
    (dy := fun s ↦ m * 1 - table.acceleration (x s).1 d.1) (a := a) (b := b) (by simp)
    (fun s hs ↦ ((((hasDerivWithinAt_id s _).sub_const a).const_mul m).const_add _).sub
      (hder s hs))
    (fun s hs _ ↦ by rw [mul_one]; exact sub_nonneg.mpr (ha s hs))
  have hvinc : (x t).1 - (x a).1 ≤ m * (1 / 10) := by
    have hh : t - a ≤ 1 / 10 := by linarith only [ht.2, htime]
    linarith only [hline t ht, mul_le_mul_of_nonneg_left hh hm₀]
  have hmax : m ≤ 5 * (24 - (x a).1) :=
    max_le (by linarith only [h24]) (accel_le hp hq hv h24 hd)
  have herr : (24 - (x a).1) / 2 ≤ 24 - (x t).1 := by linarith only [hvinc, hmax]
  refine ⟨hlow, by linarith only [herr, h24], ?_, herr⟩
  have hmcap : ratio p q * m ≤ table.candidate p q (x a) := by
    unfold m
    rcases le_total 0 (table.acceleration (x a).1 d.1) with h | h
    · rw [max_eq_right h, Model.acceleration, sub_div, mul_sub]
      linarith only [hhard.2.2]
    rwa [max_eq_left h, mul_zero]
  have hinc := mul_le_mul_of_nonneg_left
    (show (x t).1 - (x a).1 ≤ m by linarith only [hvinc, hm₀]) (ratio_pos hp hq).le
  unfold Model.candidate rel at hmcap ⊢
  linarith only [hinc, hmcap]

end
end Examples.ACCResistance.Optimal
