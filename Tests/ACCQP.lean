module

import Examples.ACCInterval
import Examples.ACCTable
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact checks against Table 4.1 and Figs. 4.5–4.8

The same first optimizer applies to all five plotted gain pairs. Neither
this first step nor the speed ceilings certify a simulated trajectory.
-/

open Examples.ACC (gap rel output)
open Examples.ACCResistance

namespace ACCPointTests

noncomputable section

def qp (p q : ℝ) (x : ℝ × ℝ) := table.program p q desired rate penalty positive.2.2.1.le x
def firstDecision : ℝ × ℝ := (32373 / 5, 852387 / 275)

theorem first_hard {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : 1 ≤ p + q) :
    table.Hard p q initial firstDecision.1 := by
  refine ⟨?_, ?_, ?_⟩
  · change table.lower ≤ _ ∧ _ ≤ table.upper
    norm_num [limits.1, limits.2, firstDecision]
  · norm_num [initial, firstDecision, Model.cap, Model.resistance, Real.sign_of_pos,
      table, gap, rel]
    linarith only [hs, mul_pos hp hq]
  · have hr := ratio_pos hp hq
    norm_num [initial, firstDecision, table, Model.candidate, Model.resistance,
      Real.sign_of_pos, rel]
    linarith only [hr]

/-- This decision saturates propulsion and has strictly positive slack. -/
theorem first_optimal {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : 1 ≤ p + q) :
    (qp p q initial).IsOptimal firstDecision := by
  let a := table.acceleration initial.1
  let U := firstDecision.1
  let D := firstDecision.2
  have ha : a U = 12871 / 3300 := by
    norm_num [a, U, initial, firstDecision, table, Model.acceleration, Model.resistance,
      Real.sign_of_pos]
  have hr (u : ℝ) : (qp p q initial).residual u = -36 * a u + 3240 := by
    change 2 * (6 - 24) * a u + 10 * (6 - 24) ^ 2 = _
    ring
  have he : -36 * a U + 3240 = D := by rw [ha]; norm_num [D, firstDecision]
  refine ⟨⟨first_hard hp hq hs, (hr U).le.trans he.le⟩, ?_⟩
  rintro ⟨u, δ⟩ ⟨hh, hd⟩
  have hu : u ≤ table.upper := hh.1.2
  rw [limits.2] at hu
  have hu' : a u ≤ a U :=
    div_le_div_of_nonneg_right (sub_le_sub hu le_rfl) table.mass_pos.le
  rw [hr] at hd
  have hD : 0 ≤ D := by norm_num [D, firstDecision]
  have hm : 0 ≤ 36 * D - a U := by rw [ha]; norm_num [D, firstDecision]
  have hδ : 0 ≤ δ - D - 36 * (a U - a u) := by linarith only [hd, he]
  change a U ^ 2 + 1 * D ^ 2 ≤ a u ^ 2 + 1 * δ ^ 2
  linarith only [sq_nonneg (a U - a u), sq_nonneg (δ - D),
    mul_nonneg hm (sub_nonneg.mpr hu'), mul_nonneg hD hδ]

theorem first_unique {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : 1 ≤ p + q) (z : ℝ × ℝ) :
    (qp p q initial).IsOptimal z ↔ z = firstDecision := by
  have h := first_optimal hp hq hs
  have h₁ := (table.unique_iff p q desired rate penalty positive.2.2.1.le initial hp hq).mpr
    ⟨positive.2.2.1, firstDecision, h.1⟩
  exact ⟨fun hz ↦ h₁.unique hz h, by rintro rfl; exact h⟩

theorem five_cases (z : ℝ × ℝ) :
    ((qp 1 1 initial).IsOptimal z ↔ z = firstDecision) ∧
    ((qp 1 2 initial).IsOptimal z ↔ z = firstDecision) ∧
    ((qp 2 2 initial).IsOptimal z ↔ z = firstDecision) ∧
    ((qp 4 4 initial).IsOptimal z ↔ z = firstDecision) ∧
    ((qp (1 / 2) 1 initial).IsOptimal z ↔ z = firstDecision) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply first_unique <;> norm_num

/-- Fig. 4.5: exceeding the cap alone does not imply pointwise infeasibility,
even with the derivative constraint included. No invariance claim is made. -/
theorem above :
    table.speedLimit 1 2 < 20 ∧ (qp 1 2 (20, 100)).HasUniqueOptimum := by
  refine ⟨by norm_num [Model.speedLimit, table], ?_⟩
  rw [qp, table.unique_iff 1 2 _ _ _ _ _ one_pos zero_lt_two,
    table.feasible_iff_lower 1 2 _ _ _ _ _ one_pos zero_lt_two]
  refine ⟨positive.2.2.1, ⟨le_rfl, table.ordered⟩, ?_, ?_⟩ <;>
    norm_num [Model.cap, Model.candidate, ratio, Model.lower, table, Model.resistance,
      Real.sign_of_pos, rel, gap]

/-- For the printed form the very first optimal physical force is excluded. -/
theorem excludes_first : ¬ table.limitsBlock .printed firstDecision := by
  rw [table.printed_iff, limits.1]
  norm_num [firstDecision]

end
end ACCPointTests
