module

public import Examples.ACCStoppingQP
public import Examples.ACCStoppingFlow
public import ILeanSafeAutonomyCBF.SampledData.StoppingMargin
import Examples.ACCOptimalFlow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A sufficient pre-hold test for the stopping-distance QP

The acceleration bound must cover the actual constant-force segment.
The conclusion concerns re-optimization at each state of that segment.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.SampledData
open Examples.ACC (gap rel)

namespace Examples.ACCResistance.Stopping

@[expose] public noncomputable section

/-- Gap needed for a hold of duration h with absolute acceleration at most C. -/
def budget (x : ℝ × ℝ) (C h : ℝ) : ℝ :=
  |x.1 - table.vp| * h + C * h ^ 2 / 2 +
    (|x.1 - table.vp| + C * h) ^ 2 / (2 * (table.cd * table.gravity))

theorem point_feasible {x : ℝ × ℝ} (hv : 0 < x.1) (hs : 0 ≤ table.stopping x) :
    (qp x).IsFeasible := by
  apply (feasible_iff x).mpr
  apply table.stopping_feasible hv hs _ (by norm_num)
  intro hw
  rw [← table.moving_eq hv]
  norm_num [Model.movingResistance, Model.upper, table] at hw ⊢
  nlinarith

/-- At positive speed the certified margin gives a nonempty force set and
a unique optimizer throughout the hold, including at the next sample. -/
theorem safe_segment {a d u C : ℝ} {y : ℝ → ℝ × ℝ}
    (hy : IsSolutionOn (table.system.closedLoop fun _ ↦ u) y (Icc a d))
    (hv : ∀ s ∈ Icc a d, 0 < (y s).1) (hC : 0 ≤ C)
    (ha : ∀ s ∈ Icc a d, |table.acceleration (y s).1 u| ≤ C)
    (hg : budget (y a) C (d - a) ≤ gap table.l₀ (y a)) (t : ℝ) (ht : t ∈ Icc a d) :
    0 ≤ table.stopping (y t) ∧ (qp (y t)).IsFeasible ∧ (qp (y t)).HasUniqueOptimum := by
  have h := stopping_safe_of_accel_bound (mul_pos table.cd_pos table.gravity_pos) hC
    (w := fun s ↦ (y s).1 - table.vp) (b := fun s ↦ gap table.l₀ (y s))
    (acc := fun s ↦ table.acceleration (y s).1 u)
    (fun s hs ↦ (Optimal.speed_deriv hy hv s hs).sub_const _)
    (fun s hs ↦ by rw [neg_sub]; exact Optimal.gap_deriv hy hv s hs) ha hg ht
  have hs : 0 ≤ table.stopping (y t) := by
    rw [Model.stopping, rel, ← neg_sub (y t).1 table.vp, neg_sq, mul_comm, ← div_eq_mul_inv]
    exact h
  have hf := point_feasible (hv t ht) hs
  exact ⟨hs, hf, (unique_iff _).mpr hf⟩

end

end Examples.ACCResistance.Stopping
