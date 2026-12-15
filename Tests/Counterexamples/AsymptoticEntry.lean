module

import ILeanSafeAutonomyCBF
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Counterexample 27: attraction need not give finite-time entry

The half-line is closed and nonempty, and the violation equals the distance.
Both sufficient conditions for attraction apply to this same trajectory.
-/

open SafeAutonomyCBF Set Filter Topology

namespace AsymptoticEntry

noncomputable section

def x (t : ℝ) : ℝ := -Real.exp (-t)

theorem solution : IsSolution (fun p : ℝ × ℝ ↦ -p.2) x := by
  intro t _
  simpa [x] using! ((hasDerivAt_id' t).neg.exp.neg).hasDerivWithinAt (s := Ici 0)

theorem negative (t : ℝ) : x t < 0 := neg_neg_of_pos (Real.exp_pos _)

theorem zero_safe : (0 : ℝ) ∈ safeSet id := by simp [safeSet]

theorem distance (t : ℝ) :
    Metric.infDist (x t) (safeSet id) = barrierViolation id (x t) := by
  have hn := (negative t).le
  rw [barrierViolation, id_eq, max_eq_right (neg_nonneg.mpr hn)]
  apply le_antisymm
  · refine (Metric.infDist_le_dist_of_mem zero_safe).trans ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonpos hn]
  · refine (Metric.le_infDist ⟨_, zero_safe⟩).mpr ?_
    intro y hy
    rw [dist_comm, Real.dist_eq, sub_eq_add_neg]
    exact (le_add_of_nonneg_left (show 0 ≤ y from hy)).trans (le_abs_self _)

theorem derivative (s : ℝ) (hs : 0 ≤ s) :
    HasDerivWithinAt (id ∘ x) (-x s) (Ici 0) s := solution s hs

theorem row (s : ℝ) (_ : 0 ≤ s) : 0 ≤ -x s + 1 * id (x s) := by simp

/-- Equality in the exponential estimate, with a strictly positive violation. -/
theorem sharp (t : ℝ) (ht : 0 ≤ t) :
    barrierViolation id (x t) = Real.exp (-1 * (t - 0)) * barrierViolation id (x 0) := by
  apply le_antisymm (barrierViolation_le_exp derivative row ht)
  simp [barrierViolation, x, (Real.exp_pos _).le]

theorem vanishing : Tendsto (fun t ↦ barrierViolation id (x t)) atTop (𝓝 0) :=
  tendsto_barrierViolation zero_lt_one derivative row

/-- The compact-tail version supplies a safe point in the compact set, which
does not have to be attained by the trajectory. -/
theorem compact_comparison :
    (Icc (-1 : ℝ) 0 ∩ safeSet id).Nonempty ∧
      Tendsto (fun t ↦ Metric.infDist (x t) (safeSet id)) atTop (𝓝 0) := by
  refine tendsto_infDist_of_compact vanishing isCompact_Icc ?_ continuousOn_id
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact ⟨neg_le_neg (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)), (negative t).le⟩

/-- Even exact distance comparison, compactness and exponential decay do not
imply a finite hitting time under the linear inequality (2.9). -/
theorem no_finite_entry :
    Tendsto (fun t ↦ Metric.infDist (x t) (safeSet id)) atTop (𝓝 0) ∧
      ¬ ∃ t ≥ 0, x t ∈ safeSet id := by
  refine ⟨tendsto_infDist_of_errorBound (ω := id) vanishing continuousAt_id rfl
    (Eventually.of_forall fun t ↦ (distance t).le), ?_⟩
  rintro ⟨t, _, ht⟩
  exact (negative t).not_ge ht

end

end AsymptoticEntry

-- A crossing is allowed too. For t ↦ t - 1 the positive part has a corner at 1.
example (t : ℝ) (ht : 0 ≤ t) :
    barrierViolation id (t - 1) ≤ Real.exp (-1 * (t - 0)) * barrierViolation id (0 - 1) := by
  refine barrierViolation_le_exp (b := id) (x := fun s ↦ s - 1) (d := fun _ ↦ 1)
    (fun s _ ↦ ((hasDerivAt_id' s).sub_const 1).hasDerivWithinAt) ?_ ht
  intro s hs
  simpa [add_comm] using hs
