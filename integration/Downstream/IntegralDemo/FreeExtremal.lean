module

import ILeanSafeAutonomyCBF
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Free-time stationarity and global optimality in a new unit trip (§8.2.1)

The time price is four, the speed cap three. We certify a candidate via
the best cost over each duration, then recover the necessary equations
from optimality. An admissible slower plan fails the terminal test.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.QuadraticTrip

namespace IntegralDemo.FreeExtremal

noncomputable section

theorem zeroRate : ∀ _ : ℝ, (0 : ℝ) ≤ 0 := fun _ ↦ le_rfl

def problem := P (fun _ ↦ 0) zeroRate 3
def F := value (fun _ ↦ 0) 4
def best := trip (1/2)

theorem domain : {T : ℝ | 0 < T ∧ 1 / T ≤ 3} = Ici (1 / 3 : ℝ) := by
  ext T
  change 0 < T ∧ 1 / T ≤ 3 ↔ 1 / 3 ≤ T
  constructor
  · rintro ⟨ht, hu⟩
    rw [div_le_iff₀ ht, mul_comm] at hu
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr hu
  · intro h
    have ht : 0 < T := lt_of_lt_of_le (by norm_num) h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3), mul_comm] at h
    exact ⟨ht, (div_le_iff₀ ht).mpr h⟩

/-- Covers arbitrary valid rivals, including those with nonconstant input. -/
theorem fixed_time : problem.TimeProfile 4 (Ici (1/3)) F := by
  rw [← domain]
  exact QuadraticTrip.profile zeroRate continuous_const 3 4

theorem formula (T : ℝ) : F T = 4 * T + 1 / T := by
  simp [F, value]

theorem derivative {T : ℝ} (ht : 0 < T) : HasDerivAt F (4 - (1 / T) ^ 2) T := by
  simpa only [F, add_zero] using
    (hasDerivAt_value (r := fun _ ↦ 0) continuous_const 4 ht)

theorem convex : ConvexOn ℝ (Ici (1/3)) F := by
  have ha : (0 : ℝ) < 1 / 3 := by norm_num
  have hp {x : ℝ} (hx : x ∈ interior (Ici (1/3 : ℝ))) : 0 < x :=
    ha.trans_le (interior_subset hx)
  apply MonotoneOn.convexOn_of_deriv (convex_Ici _)
  · exact fun _ hx ↦ (derivative (ha.trans_le hx)).continuousAt.continuousWithinAt
  · exact fun _ hx ↦ (derivative (hp hx)).differentiableAt.differentiableWithinAt
  intro x hx y hy hxy
  rw [(derivative (hp hx)).deriv, (derivative (hp hy)).deriv]
  exact sub_le_sub_left (pow_le_pow_left₀ (one_div_pos.mpr (hp hy)).le
    (one_div_le_one_div_of_le (hp hx) hxy) 2) 4

theorem valid : problem.Valid best :=
  valid_trip zeroRate continuous_const (by norm_num) (by norm_num)

theorem inactive : ∀ t ∈ Icc (0 : ℝ) (1/2), problem.Inactive (best.x t) (best.u t) :=
  inactive_trip zeroRate (by norm_num) (by norm_num)

/-- The time derivative vanishes at 1/2 and this trip attains its slice value. -/
theorem optimal : problem.IsOptimal 4 best := by
  rw [fixed_time.optimal_iff_stationary valid convex
    (by norm_num [interior_Ici, best, trip]) (derivative (by norm_num [best, trip]))]
  exact ⟨cost_trip zeroRate continuous_const 3 4 (by norm_num), by norm_num [best, trip]⟩

theorem minimum : problem.cost 4 best = 4 := by
  rw [((fixed_time.optimal_iff valid).mp optimal).1, formula]
  norm_num [best, trip]

/-- Apply the global test to every optimum, before eliminating the active-cap case. -/
theorem required (p : Plan ℝ ℝ) (hp : problem.IsOptimal 4 p) :
    1 / p.T = 3 ∨ problem.Extremal 0 (ContinuousLinearMap.id ℝ ℝ) 4 p
      (fun _ ↦ FreeOCP.price (-2 * (1 / p.T))) (FreeOCP.price (-2 * (1 / p.T))) :=
  QuadraticTrip.necessary zeroRate continuous_const 3 4 p hp

theorem duration {p : Plan ℝ ℝ} (hp : problem.IsOptimal 4 p) : p.T = 1/2 := by
  have ht : 0 < p.T := hp.1.1.time
  have he : problem.cost 4 p = 4 :=
    (le_antisymm (hp.2 best valid) (optimal.2 p hp.1)).trans minimum
  rw [((fixed_time.optimal_iff hp.1).mp hp).1, formula] at he
  field_simp at he
  nlinarith only [he, sq_nonneg (2 * p.T - 1)]

theorem path {p : Plan ℝ ℝ} (hp : problem.IsOptimal 4 p) (t : ℝ) (ht : t ∈ Icc 0 p.T) :
    p.x t = 2 * t ∧ p.u t = 2 := by
  have h := timeLocal_path hp.timeLocal continuous_const t ht
  rw [duration hp] at h
  norm_num at h
  exact h

theorem extremal : problem.Extremal 0 (ContinuousLinearMap.id ℝ ℝ) 4 best
    (fun _ ↦ FreeOCP.price (-4)) (FreeOCP.price (-4)) := by
  have h := timeLocal_extremal optimal.timeLocal continuous_const
    (by norm_num [best, trip])
  rw [show -2 * (1 / best.T) = -4 by norm_num [best, trip]] at h
  exact h

theorem slow : problem.Valid (trip 1) ∧ problem.cost 4 (trip 1) = 5 := by
  refine ⟨valid_trip zeroRate continuous_const one_pos (by norm_num), ?_⟩
  change (P _ zeroRate 3).cost 4 (trip 1) = 5
  rw [cost_trip zeroRate continuous_const 3 4 one_pos]
  norm_num [value]

/-- No terminal covector can reconcile stationarity with transversality at speed one. -/
theorem slow_not_extremal (l : ℝ → ℝ →L[ℝ] ℝ) (ν : ℝ →L[ℝ] ℝ) :
    ¬ problem.Extremal 0 (ContinuousLinearMap.id ℝ ℝ) 4 (trip 1) l ν := by
  intro h
  have hd := (h.stationary 1 (by norm_num [problem, P, trip])).hasDerivAt
  have ht := h.transversality
  norm_num [problem, FreeOCP.hamiltonian, P, trip] at hd ht
  have h₁ := ((hasDerivAt_id' (1 : ℝ)).fun_pow 2).fun_add (l 1).hasDerivAt
  have he := h₁.unique hd
  norm_num at he
  linarith only [he, ht]

theorem slow_not_optimal : ¬ problem.IsOptimal 4 (trip 1) := by
  intro h
  rcases required _ h with he | he
  · norm_num [trip] at he
  · exact slow_not_extremal _ _ he

end

end IntegralDemo.FreeExtremal
