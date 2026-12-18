module

public import Examples.ACCTable
public import Examples.ACCInterval
import Examples.ACCHoldBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Acceleration at the optimum of the physical ACC problem

The force comparisons use the full force/slack objective of (4.36) at
an update. Between updates the force stays fixed and the drag changes.
-/

open Examples.ACC (gap rel)

namespace Examples.ACCResistance.Optimal

@[expose] public noncomputable section

/-- The physical input interval, tracking target and weights of Table 4.1. -/
def qp (p q : ℝ) (x : ℝ × ℝ) :=
  table.program p q desired rate penalty positive.2.2.1.le x

variable {p q : ℝ} {x d : ℝ × ℝ}

private theorem drag_bounds (hv : 6 ≤ x.1) (h24 : x.1 < 24) :
    0 < table.resistance x.1 ∧ table.resistance x.1 < 265 := by
  have h : 0 < x.1 := by linarith
  refine ⟨table.resistance_pos h, (table.resistance_mono h h24.le).trans_lt ?_⟩
  norm_num [table, Model.resistance, Real.sign_of_pos]

/-- Uniform strict bound at the update, including both actuator limits. -/
theorem accel_lt {u : ℝ} (hv : 6 ≤ x.1) (h24 : x.1 < 24) (hu : u ∈ table.system.inputs) :
    |table.acceleration x.1 u| < 5 := by
  obtain ⟨h₁, h₂⟩ := drag_bounds hv h24
  change table.lower ≤ u ∧ u ≤ table.upper at hu
  rw [limits.1, limits.2] at hu
  change |(u - table.resistance x.1) / 1650| < 5
  rw [abs_lt]
  constructor <;> linarith

/-- Above 5 times the tracking error, reducing the force to that acceleration
allows zero slack, preserves both hard ceilings and strictly improves cost. -/
theorem accel_le (hp : 0 < p) (hq : 0 < q) (hv : 6 ≤ x.1) (h24 : x.1 < 24)
    (hd : (qp p q x).IsOptimal d) :
    table.acceleration x.1 d.1 ≤ 5 * (24 - x.1) := by
  by_contra! h
  let b := 5 * (24 - x.1)
  let u := table.resistance x.1 + b * table.mass
  have hb : 0 < b := mul_pos (by norm_num) (sub_pos.mpr h24)
  have hu : 0 < u := add_pos (drag_bounds hv h24).1 (mul_pos hb table.mass_pos)
  have ha : table.acceleration x.1 u = b := by
    rw [Model.acceleration, show u - table.resistance x.1 = b * table.mass from
      add_sub_cancel_left _ _, mul_div_cancel_right₀ _ table.mass_pos.ne']
  have hu' : u < d.1 := by
    have h' : b * table.mass < d.1 - table.resistance x.1 :=
      (lt_div_iff₀ table.mass_pos).mp h
    exact (lt_sub_iff_add_lt'.mp h')
  have hf : (qp p q x).Feasible (u, 0) := by
    refine ⟨?_, ?_⟩
    · have hh := hd.1.1
      rw [qp, table.hard_interval p q _ _ _ _ _ hp hq] at hh ⊢
      exact ⟨(show table.lower ≤ 0 by rw [limits.1]; norm_num).trans hu.le,
        hu'.le.trans hh.2⟩
    change 2 * (x.1 - 24) * table.acceleration x.1 u + 10 * (x.1 - 24) ^ 2 ≤ 0
    rw [ha]
    exact le_of_eq (by unfold b; ring)
  have hc := hd.2 (u, 0) hf
  change table.acceleration x.1 d.1 ^ 2 + 1 * d.2 ^ 2 ≤
    table.acceleration x.1 u ^ 2 + 1 * (0 : ℝ) ^ 2 at hc
  rw [ha] at hc
  linarith only [hc, sq_nonneg d.2, (sq_lt_sq₀ hb.le (hb.trans h).le).mpr h]

/-- At or below the lead speed, compensating drag preserves every hard row.
It also lowers effort and weakens the soft row compared with braking. -/
theorem accel_nonneg (hp : 0 < p) (hq : 0 < q) (hv : 6 ≤ x.1) (hlead : x.1 ≤ table.vp)
    (hz : table.l₀ ≤ x.2) (hd : (qp p q x).IsOptimal d) :
    0 ≤ table.acceleration x.1 d.1 := by
  by_contra! h
  have h24 : x.1 < 24 := hlead.trans_lt (by norm_num [table])
  let u := table.resistance x.1
  have ha : table.acceleration x.1 u = 0 := by simp [Model.acceleration, u]
  have hw : 0 ≤ rel table.vp x := sub_nonneg.mpr hlead
  have hg : 0 ≤ gap table.l₀ x := sub_nonneg.mpr hz
  have hh : table.Hard p q x u := by
    refine ⟨?_, ?_, ?_⟩
    · change table.lower ≤ u ∧ u ≤ table.upper
      rw [limits.1, limits.2]
      obtain ⟨hl, hr⟩ := drag_bounds hv h24
      unfold u
      constructor <;> linarith
    · exact (le_add_of_nonneg_right (mul_nonneg (add_pos hp hq).le hw)).trans
        (le_add_of_nonneg_right (mul_nonneg (mul_pos hp hq).le hg))
    exact le_add_of_nonneg_right (add_nonneg (mul_nonneg (ratio_pos hp hq).le hw)
      (mul_pos table.cd_pos table.gravity_pos).le)
  have hf : (qp p q x).Feasible (u, d.2) := by
    refine ⟨hh, le_trans ?_ hd.1.2⟩
    change 2 * (x.1 - 24) * table.acceleration x.1 u + 10 * (x.1 - 24) ^ 2 ≤
      2 * (x.1 - 24) * table.acceleration x.1 d.1 + 10 * (x.1 - 24) ^ 2
    rw [ha, mul_zero]
    exact add_le_add_left (mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos zero_le_two (sub_nonpos.mpr h24.le)) h.le) _
  have hc := hd.2 (u, d.2) hf
  change table.acceleration x.1 d.1 ^ 2 + 1 * d.2 ^ 2 ≤
    table.acceleration x.1 u ^ 2 + 1 * d.2 ^ 2 at hc
  rw [ha] at hc
  linarith only [hc, sq_pos_of_ne_zero h.ne]

end
end Examples.ACCResistance.Optimal
