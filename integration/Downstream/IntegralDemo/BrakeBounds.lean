module

public import IntegralDemo.HighExtrema
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Uniform error bounds for the braking and parking holds

Both model coordinates have displacement radius one. The state error,
its first derivative and its highest derivative each have radius 1/8.
The envelope records a joint lower bound on the input-independent sum.
-/

open Set SafeAutonomyCBF.EventDriven
open IntegralDemo.HighHold

namespace IntegralDemo.BrakeTail

@[expose] public noncomputable section

def cell (z : E) : HighData E ℝ Bool Unit 2 :=
  { P with center := z, w := fun _ ↦ 1 / 8, v := fun _ _ ↦ 1 / 8, s := fun _ ↦ 1 }

def bounds (z : E) : Envelope Unit :=
  ⟨z.1 + 2 * z.2 - 7 / 2, 0, 0, fun _ ↦ 1, fun _ ↦ 1⟩

/-- At order two, only the position component of each error slot enters. -/
theorem base_value (z : E) (p : J × E) :
    (cell z).base p = p.1.1.1 + 2 * p.1.1.2 + (p.1.2 0).1 + 2 * (p.1.2 1).1 + p.2.1 := by
  change P.drift p + P.remainder p + upper p.1 + P.noise p = _
  rw [frozen, remainder_value, highest_term, upper, base]
  ring

theorem bound (z : E) : HighBound (cell z) (bounds z) := by
  refine ⟨?_, fun p _ i ↦ (column i p).ge, fun p _ i ↦ (column i p).le⟩
  intro p hp
  have hx : z.1 - 1 ≤ p.1.1.1 := (hp.1.2 false).1
  have hy : z.2 - 1 ≤ p.1.1.2 := (hp.1.2 true).1
  have hz : -(1 / 8) ≤ (p.1.2 0).1 := (abs_le.mp (hp.2.1 false)).1
  have he : -(1 / 8) ≤ (p.1.2 1).1 := (abs_le.mp (hp.2.2.1 1 (by decide) false)).1
  have hd : -(1 / 8) ≤ p.2.1 := (abs_le.mp (hp.2.2.2.2 false)).1
  rw [base_value]
  change z.1 + 2 * z.2 - 7 / 2 + 0 + 0 ≤ _
  linarith only [hx, hy, hz, he, hd]

/-- Changing the box leaves the lifted dynamics and lower recursion unchanged. -/
theorem consistent (z : E) (j : J) (u : ℝ) (d : E) : (cell z).Consistent j u d := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact baseMap.differentiableAt
    · exact upperMap.differentiableAt
  · intro i hi
    obtain rfl : i = 0 := by omega
    change upper j = fderiv ℝ (⇑baseMap) j (P.velocity j u d) + base j
    rw [baseMap.hasFDerivAt.fderiv]
    change upper j = (j.1.2 + 0 + 0 + ((j.2 1).1 + 0 + 0)) + base j
    simp [upper]

/-- When the lower corner meets both safety levels it realizes the base
bound. This is a point of the search box, not an executed error trace. -/
theorem base_minimum (z : E) (hx : 9 / 8 ≤ z.1) (hy : 9 / 4 ≤ z.1 + z.2) :
    IsLeast ((cell z).base '' (cell z).points) (z.1 + 2 * z.2 - 7 / 2) := by
  let p : J × E := (((z.1 - 1, z.2 - 1), fun _ ↦ (-(1 / 8), 0)), (-(1 / 8), 0))
  refine ⟨⟨p, ?_, ?_⟩, ?_⟩
  · refine ⟨⟨mem_univ _, ?_⟩, ?_, ?_, ?_, ?_⟩
    · rintro (_ | _) <;> norm_num [cell, P, coord, p] <;> linarith
    · rintro (_ | _) <;> norm_num [cell, P, coord, p, errorZero]
    · intro k _
      rintro (_ | _) <;> norm_num [cell, P, coord, p]
    · intro i hi
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · change 0 ≤ z.1 - 1 + -(1 / 8)
        linarith only [hx]
      · change 0 ≤ z.2 - 1 + -(1 / 8) + (z.1 - 1 + -(1 / 8))
        linarith only [hy]
    · rintro (_ | _) <;> norm_num [cell, P, coord, p]
  · rw [base_value]
    dsimp only [p]
    ring
  · rintro _ ⟨q, hq, rfl⟩
    simpa only [bounds, add_zero] using (bound z).base q hq

theorem brake_minimum :
    IsLeast ((cell (4, 1)).base '' (cell (4, 1)).points) (5 / 2) := by
  convert base_minimum (4, 1) (by norm_num) (by norm_num) using 1
  norm_num

theorem stop_minimum :
    IsLeast ((cell (9 / 2, 0)).base '' (cell (9 / 2, 0)).points) 1 := by
  convert base_minimum (9 / 2, 0) (by norm_num) (by norm_num) using 1
  norm_num

end

end IntegralDemo.BrakeTail
