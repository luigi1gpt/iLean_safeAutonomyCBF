module

public import Examples.ACCHoldExistence
public import Examples.ACCTable
import Examples.ACCOptimalFlow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A full-throttle hold near the ACC distance boundary

On the physical trajectory the force stays fixed while the resistance varies.
First bound the acceleration on a coarse speed interval. Integrating the two
acceleration bounds twice gives a positive gap even at the next update.
-/

open Set SafeAutonomyCBF
open Examples.ACC (gap)

namespace Examples.ACCResistance.Stopping

@[expose] public noncomputable section

private theorem initial_accel : |table.acceleration 13.90 table.upper| < 4 := by
  norm_num [Model.acceleration, Model.upper, Model.resistance, Real.sign_of_pos, table]

/-- Existence on the entire sampling interval for the actual Table 4.1 dynamics. -/
theorem push_exists : ∃ y : ℝ → ℝ × ℝ, y 0 = (13.90, 10.025) ∧
    IsSolutionOn (table.system.closedLoop fun _ ↦ table.upper) y (Icc 0 step) := by
  obtain ⟨y, hi, hy, _⟩ := table.hold_exists (x := (13.90, 10.025)) positive.2.2.2
    initial_accel (by norm_num [step])
  exact ⟨y, hi, hy⟩

variable {y : ℝ → ℝ × ℝ}

private theorem coarse (hi : y 0 = (13.90, 10.025))
    (hy : IsSolutionOn (table.system.closedLoop fun _ ↦ table.upper) y (Icc 0 step))
    (t : ℝ) (ht : t ∈ Icc 0 step) :
    0 < (y t).1 ∧ 3.8 ≤ table.acceleration (y t).1 table.upper ∧
      table.acceleration (y t).1 table.upper ≤ 4 ∧
      table.resistance (y t).1 / table.mass < 0.08 := by
  obtain ⟨hl, hu, _⟩ := table.hold_bounds hy (d := 4) (by rw [hi]; exact initial_accel)
    (by rw [hi]; norm_num [step]) t ht
  have hv : 0 < (y t).1 := lt_of_lt_of_le (by rw [hi]; norm_num [step]) hl
  have hmax : (y t).1 ≤ 14.3 := hu.trans (by rw [hi]; norm_num [step])
  have hr : table.resistance (y t).1 / table.mass < 0.08 :=
    (div_le_div_of_nonneg_right (table.resistance_mono hv hmax) table.mass_pos.le).trans_lt
      (by norm_num [table, Model.resistance, Real.sign_of_pos])
  have hpos := div_pos (table.resistance_pos hv) table.mass_pos
  have ha : table.acceleration (y t).1 table.upper =
      3.924 - table.resistance (y t).1 / table.mass := by
    rw [Model.acceleration, sub_div, limits.2]
    norm_num [table]
  exact ⟨hv, by linarith only [hr, ha], by linarith only [hpos, ha], hr⟩

private theorem compare_on {f g df dg : ℝ → ℝ}
    (hf : ∀ t ∈ Icc 0 step, HasDerivWithinAt f (df t) (Icc 0 step) t)
    (hg : ∀ t ∈ Icc 0 step, HasDerivWithinAt g (dg t) (Icc 0 step) t)
    (h₀ : f 0 ≤ g 0) (hd : ∀ t ∈ Icc 0 step, df t ≤ dg t) :
    ∀ t ∈ Icc 0 step, f t ≤ g t := by
  intro t ht
  apply sub_nonneg.mp
  exact nonneg_of_deriv_nonneg_of_neg_on (y := fun s ↦ g s - f s) (dy := fun s ↦ dg s - df s)
    (sub_nonneg.mpr h₀) (fun s hs ↦ (hg s hs).sub (hf s hs))
    (fun s hs _ ↦ sub_nonneg.mpr (hd s hs)) t ht

private theorem line (c t : ℝ) (_ : t ∈ Icc 0 step) :
    HasDerivWithinAt (fun s ↦ 13.90 + c * s) c (Icc 0 step) t := by
  simpa only [mul_one] using
    (((hasDerivAt_id' t).const_mul c).const_add 13.90).hasDerivWithinAt (s := Icc 0 step)

private theorem quadratic (c t : ℝ) (_ : t ∈ Icc 0 step) :
    HasDerivWithinAt (fun s ↦ 0.025 - 0.01 * s - c * s ^ 2) (-0.01 - 2 * c * t)
      (Icc 0 step) t := by
  have h := hasDerivAt_id' t
  have hd := ((h.const_mul 0.01).const_sub 0.025).sub ((h.pow 2).const_mul c)
  convert! hd.hasDerivWithinAt using 1
  norm_num
  ring

/-- Pointwise speed, gap and normalized resistance bounds, valid for every solution. -/
theorem push_bounds (hi : y 0 = (13.90, 10.025))
    (hy : IsSolutionOn (table.system.closedLoop fun _ ↦ table.upper) y (Icc 0 step))
    (t : ℝ) (ht : t ∈ Icc 0 step) :
    13.90 + 3.8 * t ≤ (y t).1 ∧ (y t).1 ≤ 13.90 + 4 * t ∧
      0.025 - 0.01 * t - 2 * t ^ 2 ≤ gap table.l₀ (y t) ∧
      gap table.l₀ (y t) ≤ 0.025 - 0.01 * t - 1.9 * t ^ 2 ∧
      table.resistance (y t).1 / table.mass < 0.08 := by
  have h := coarse hi hy
  have hv (s : ℝ) (hs : s ∈ Icc 0 step) := (h s hs).1
  have hd := Optimal.speed_deriv hy hv
  have hz := Optimal.gap_deriv hy hv
  have hlow := compare_on (df := fun _ ↦ 3.8) (line 3.8) hd
    (by rw [hi]; norm_num) (fun s hs ↦ (h s hs).2.1)
  have hupp := compare_on (dg := fun _ ↦ 4) hd (line 4)
    (by rw [hi]; norm_num) (fun s hs ↦ (h s hs).2.2.1)
  have hp : table.vp = 13.89 := by norm_num [table]
  refine ⟨hlow t ht, hupp t ht, ?_, ?_, (h t ht).2.2.2⟩
  · exact compare_on (df := fun s ↦ -0.01 - 2 * 2 * s) (quadratic 2) hz
      (by rw [hi]; norm_num [table]) (fun s hs ↦ by linarith only [hupp s hs, hp]) t ht
  · exact compare_on (dg := fun s ↦ -0.01 - 2 * 1.9 * s) hz (quadratic 1.9)
      (by rw [hi]; norm_num [table]) (fun s hs ↦ by linarith only [hlow s hs, hp]) t ht

/-- The moving vehicle continues to accelerate throughout the hold. -/
theorem push_motion (hi : y 0 = (13.90, 10.025))
    (hy : IsSolutionOn (table.system.closedLoop fun _ ↦ table.upper) y (Icc 0 step))
    (t : ℝ) (ht : t ∈ Icc 0 step) :
    13.90 ≤ (y t).1 ∧ (y t).1 ≤ 14.3 ∧ 3.8 ≤ table.acceleration (y t).1 table.upper ∧
      table.acceleration (y t).1 table.upper ≤ 4 := by
  obtain ⟨hl, hu, _⟩ := push_bounds hi hy t ht
  obtain ⟨_, ha, hb, _⟩ := coarse hi hy t ht
  have h : t ≤ 1 / 10 := ht.2
  exact ⟨by linarith only [hl, ht.1], by linarith only [hu, h], ha, hb⟩

/-- Even the lower gap envelope stays strictly above the safety boundary. -/
theorem push_gap (hi : y 0 = (13.90, 10.025))
    (hy : IsSolutionOn (table.system.closedLoop fun _ ↦ table.upper) y (Icc 0 step))
    (t : ℝ) (ht : t ∈ Icc 0 step) : 0.004 ≤ gap table.l₀ (y t) := by
  have h : t ≤ 1 / 10 := ht.2
  exact le_trans (by linarith only [h, pow_le_pow_left₀ ht.1 h 2])
    (push_bounds hi hy t ht).2.2.1

/-- The next update has a positive gap but a substantially increased closing speed. -/
theorem push_end (hi : y 0 = (13.90, 10.025))
    (hy : IsSolutionOn (table.system.closedLoop fun _ ↦ table.upper) y (Icc 0 step)) :
    0.39 ≤ (y step).1 - table.vp ∧ (y step).1 - table.vp ≤ 0.41 ∧
      0.004 ≤ gap table.l₀ (y step) ∧ gap table.l₀ (y step) ≤ 0.005 ∧
      table.resistance (y step).1 / table.mass < 0.08 := by
  obtain ⟨hl, hu, hz, hw, hr⟩ := push_bounds hi hy step (right_mem_Icc.mpr positive.2.2.2.le)
  have hp : table.vp = 13.89 := by norm_num [table]
  have hs : step = 1 / 10 := rfl
  refine ⟨?_, ?_, ?_, ?_, hr⟩
  · linarith only [hl, hs, hp]
  · linarith only [hu, hs, hp]
  · exact le_trans (by norm_num [step]) hz
  · exact hw.trans (by norm_num [step])

end
end Examples.ACCResistance.Stopping
