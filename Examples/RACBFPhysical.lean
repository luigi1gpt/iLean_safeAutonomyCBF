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

/-! # Physical witness for the safety implication in Section 6.3.3

Keep the book's drag law and use a different initial speed and separation.
One constant force suffices for the entire thirty seconds. Its normalized
value bounds acceleration from above since the vehicle stays in motion.
-/

open Set SafeAutonomyCBF Examples.ACCResistance
open Examples.ACC (gap)

namespace Examples.RACBFPhysical

@[expose] public noncomputable section

def start : ℝ × ℝ := (1889 / 100, 39)

def force : ℝ := -825

def Sol (y : ℝ → ℝ × ℝ) : Prop :=
  y 0 = start ∧ IsSolutionOn (table.system.closedLoop fun _ ↦ force) y (Icc 0 30)

def Safe (y : ℝ → ℝ × ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 30, (0 < (y t).1 ∧ (y t).1 ≤ 30) ∧ 4 ≤ gap table.l₀ (y t)

private theorem initial_bound : |table.acceleration start.1 force| < 0.62 := by
  norm_num [start, force, Model.acceleration, Model.resistance, Real.sign_of_pos, table]

theorem exists_sol : ∃ y, Sol y := by
  obtain ⟨y, h₀, hy, _⟩ := table.hold_exists (x := start) (Δ := 30)
    (by norm_num) initial_bound (by norm_num [start])
  exact ⟨y, h₀, hy⟩

private theorem parabola (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 29 - 5 * s + 1 / 4 * s ^ 2) (-5 + 1 / 2 * t) t := by
  have h := hasDerivAt_id' t
  convert! ((h.const_mul 5).const_sub 29).add ((h.pow 2).const_mul (1 / 4)) using 1
  norm_num
  ring

/-- Enclosures valid between samples as well as at every update. -/
theorem bounds {y : ℝ → ℝ × ℝ} (hy : Sol y) (t : ℝ) (ht : t ∈ Icc 0 30) :
    0 < (y t).1 ∧ (y t).1 ≤ 1889 / 100 - 1 / 2 * t ∧
      29 - 5 * t + 1 / 4 * t ^ 2 ≤ gap table.l₀ (y t) := by
  have pos (s : ℝ) (hs : s ∈ Icc 0 30) : 0 < (y s).1 := by
    have hl := (table.hold_bounds hy.2 (d := 0.62) (by rw [hy.1]; exact initial_bound)
      (by rw [hy.1]; norm_num [start]) s hs).1
    exact lt_of_lt_of_le (by rw [hy.1]; norm_num [start]) hl
  have vel (s : ℝ) (hs : s ∈ Icc 0 30) : (y s).1 ≤ 1889 / 100 - 1 / 2 * s := by
    apply sub_nonneg.mp
    refine nonneg_of_deriv_nonneg_of_neg_on
      (y := fun w ↦ 1889 / 100 - 1 / 2 * w - (y w).1)
      (dy := fun w ↦ -(1 / 2 * 1) - table.acceleration (y w).1 force)
      (a := 0) (b := 30) (by rw [hy.1]; norm_num [start]) ?_ ?_ s hs
    · intro w hw
      exact (((hasDerivAt_id' w).const_mul (1 / 2)).const_sub (1889 / 100)).hasDerivWithinAt.sub
        (Optimal.speed_deriv hy.2 pos w hw)
    · intro w hw _
      have hr := table.resistance_pos (pos w hw)
      rw [Model.acceleration, force, show table.mass = 1650 by rfl]
      linarith only [hr]
  refine ⟨pos t ht, vel t ht, sub_nonneg.mp ?_⟩
  refine nonneg_of_deriv_nonneg_of_neg_on
    (y := fun w ↦ gap table.l₀ (y w) - (29 - 5 * w + 1 / 4 * w ^ 2))
    (dy := fun w ↦ table.vp - (y w).1 - (-5 + 1 / 2 * w))
    (a := 0) (b := 30) (by rw [hy.1]; norm_num [start, gap, table]) ?_ ?_ t ht
  · exact fun w hw ↦ (Optimal.gap_deriv hy.2 pos w hw).sub (parabola w).hasDerivWithinAt
  · intro w hw _
    linarith only [vel w hw, show table.vp = 1389 / 100 by rfl]

theorem safe {y : ℝ → ℝ × ℝ} (hy : Sol y) : Safe y := by
  intro t ht
  obtain ⟨hp, hv, hg⟩ := bounds hy t ht
  exact ⟨⟨hp, by linarith only [hv, ht.1]⟩, by linarith only [hg, sq_nonneg (t - 10)]⟩

theorem physical :
    force ∈ Icc (-(23 / 100) * table.mass * table.gravity) (table.ca * table.mass * table.gravity) ∧
      ∃ y, Sol y ∧ Safe y := by
  obtain ⟨y, hy⟩ := exists_sol
  exact ⟨by norm_num [force, table], y, hy, safe hy⟩

end
end Examples.RACBFPhysical
