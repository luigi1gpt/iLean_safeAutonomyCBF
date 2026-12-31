module

import ILeanSafeAutonomyCBF.OptimalControl.TripStationarity
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 170. A strict local minimum in terminal time can lose globally (§8.2.1)

Even an interior feasible extremal minimizing its Hamiltonian at every time
can be beaten at a different horizon. The running cost is explicitly time dependent.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.QuadraticTrip

namespace Counterexamples.FreeStationarity

noncomputable section

def rate (t : ℝ) : ℝ := 7 / 8 * (2 - t) ^ 2

theorem nonneg (t : ℝ) : 0 ≤ rate t :=
  mul_nonneg (by norm_num) (sq_nonneg _)

theorem continuous_rate : Continuous rate := by
  unfold rate
  fun_prop

def F := value rate (1 / 8)

/-- Integrating the time-dependent charge leaves a scalar optimization in T. -/
theorem closed_form (T : ℝ) :
    F T = 1 / T + T / 8 + 7 / 24 * ((T - 2) ^ 3 + 8) := by
  have hd : ∀ t ∈ uIcc 0 T, HasDerivAt (fun s ↦ 7 / 24 * (s - 2) ^ 3) (rate t) t := by
    intro t _
    convert (((hasDerivAt_id' t).sub_const 2).pow 3).const_mul (7 / 24) using 1
    unfold rate
    ring
  rw [F, value, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (continuous_rate.intervalIntegrable _ _)]
  ring

theorem first_value : F 1 = 19 / 6 := by norm_num [closed_form]

theorem second_value : F 2 = 37 / 12 := by norm_num [closed_form]

theorem gap {T : ℝ} (ht : 0 < T) :
    F T - F 1 = (T - 1) ^ 2 * (7 * (T - 2) ^ 2 - 4) / (24 * T) := by
  rw [closed_form, first_value, eq_div_iff (mul_pos (by norm_num) ht).ne']
  have h := one_div_mul_cancel ht.ne'
  linear_combination 24 * h

theorem strict_gap {T : ℝ} (ht : 0 < T) (hn : |T - 1| < 1 / 5) (hne : T ≠ 1) :
    F 1 < F T := by
  have hu : T - 2 < -(4 / 5) := by linarith only [(abs_lt.mp hn).2]
  have hpoly : 0 < 7 * (T - 2) ^ 2 - 4 := by
    nlinarith only [sq_nonneg (T - 2 + 4 / 5), hu]
  rw [← sub_pos, gap ht]
  exact div_pos (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) hpoly)
    (mul_pos (by norm_num) ht)

def problem := P rate nonneg 2

def A := trip 1

def B := trip 2

/-- The horizontal projection of the domain is exactly [1/2,∞). -/
theorem time_range (T : ℝ) : (∃ q, problem.Valid q ∧ q.T = T) ↔ 1 / 2 ≤ T := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    have ht : 0 < q.T := hq.1.time
    have h : 1 / q.T ≤ 2 := mean_le_cap hq.1
    rw [div_le_iff₀ ht, mul_comm] at h
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr h
  intro ht
  have hp : 0 < T := lt_of_lt_of_le (by norm_num) ht
  refine ⟨trip T, valid_trip nonneg continuous_rate hp ?_, rfl⟩
  rw [div_le_iff₀ hp, mul_comm]
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp ht

/-- All time-varying admissible controls are included in the slice comparison. -/
theorem fixed_time {T : ℝ} (ht : 1 / 2 ≤ T) :
    problem.Valid (trip T) ∧ problem.cost (1 / 8) (trip T) = F T ∧
      ∀ p, problem.Valid p → p.T = T → F T ≤ problem.cost (1 / 8) p := by
  have hp : 0 < T := lt_of_lt_of_le (by norm_num) ht
  refine ⟨valid_trip nonneg continuous_rate hp ?_,
    cost_trip nonneg continuous_rate 2 (1 / 8) hp, ?_⟩
  · rw [div_le_iff₀ hp, mul_comm]
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp ht
  · rintro p hv rfl
    exact value_le hv continuous_rate _

theorem valid_A : problem.Valid A := (fixed_time (T := 1) (by norm_num)).1

theorem valid_B : problem.Valid B := (fixed_time (T := 2) (by norm_num)).1

theorem cost_A : problem.cost (1 / 8) A = 19 / 6 :=
  (fixed_time (T := 1) (by norm_num)).2.1.trans first_value

theorem cost_B : problem.cost (1 / 8) B = 37 / 12 :=
  (fixed_time (T := 2) (by norm_num)).2.1.trans second_value

theorem strict_nearby {p : Plan ℝ ℝ} (hp : problem.Valid p) (hn : |p.T - A.T| < 1 / 5)
    (hne : p.T ≠ A.T) : problem.cost (1 / 8) A < problem.cost (1 / 8) p := by
  rw [cost_A, ← first_value]
  exact (strict_gap hp.1.time hn hne).trans_le (value_le hp continuous_rate _)

theorem local_A : problem.TimeLocal (1 / 8) A := by
  refine ⟨valid_A, 1 / 5, by norm_num, fun p hp hn ↦ ?_⟩
  by_cases he : p.T = A.T
  · rw [cost_A, ← first_value]
    exact (fixed_time (T := 1) (by norm_num)).2.2 p hp he
  exact (strict_nearby hp hn he).le

/-- A tie in the neighbourhood forces the same horizon, state and control
at every time in the closed interval. Values outside that interval are immaterial. -/
theorem nearby_tie {p : Plan ℝ ℝ} (hp : problem.Valid p) (hn : |p.T - A.T| < 1 / 5)
    (he : problem.cost (1 / 8) p = problem.cost (1 / 8) A) :
    p.T = 1 ∧ ∀ t ∈ Icc 0 1, p.x t = t ∧ p.u t = 1 := by
  have ht : p.T = A.T := by
    by_contra hne
    exact (strict_nearby hp hn hne).ne he.symm
  have hl : problem.TimeLocal (1 / 8) p := by
    refine ⟨hp, ?_⟩
    rw [ht, he]
    exact local_A.2
  change p.T = 1 at ht
  refine ⟨ht, fun t h ↦ ?_⟩
  simpa only [ht, div_one, one_mul] using timeLocal_path hl continuous_rate t (ht.symm ▸ h)

theorem improvement : problem.cost (1 / 8) B < problem.cost (1 / 8) A := by
  rw [cost_A, cost_B]
  norm_num

theorem not_optimal_A : ¬ problem.IsOptimal (1 / 8) A :=
  fun h ↦ improvement.not_ge (h.2 B valid_B)

/-- The objective has a global minimum, but not at either exhibited trip. -/
theorem attained : problem.HasOptimum (1 / 8) := by
  have hc : ContinuousOn F (Icc (1 / 2) 26) := by
    rw [show F = fun T ↦ 1 / T + T / 8 + 7 / 24 * ((T - 2) ^ 3 + 8) from funext closed_form]
    have hdiv : ContinuousOn (fun T : ℝ ↦ 1 / T) (Icc (1 / 2) 26) :=
      continuousOn_const.div continuousOn_id (fun _ ht ↦
        (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) ht.1).ne')
    exact (hdiv.add (by fun_prop)).add (by fun_prop)
  obtain ⟨T, hT, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by norm_num)) hc
  obtain ⟨hv, he, _⟩ := fixed_time hT.1
  refine ⟨trip T, ⟨hv, fun p hp ↦ ?_⟩⟩
  rw [he]
  have ht := (time_range p.T).mp ⟨p, hp, rfl⟩
  by_cases hu : p.T ≤ 26
  · exact (hmin ⟨ht, hu⟩).trans (value_le hp continuous_rate _)
  have hbound : F T ≤ F 1 := hmin (show (1 : ℝ) ∈ Icc (1/2) 26 by norm_num)
  refine hbound.trans (le_trans ?_ (hp.1.toAdmissible.time_cost_le (1 / 8)))
  rw [first_value, show problem.t₀ = 0 from rfl]
  linarith only [hu]

/-- Neither plan touches a path constraint. In particular, (8.11) applies. -/
theorem interior_A : ∀ t ∈ Icc 0 A.T, problem.Inactive (A.x t) (A.u t) :=
  inactive_trip nonneg (T := 1) one_pos (by norm_num)

theorem interior_B : ∀ t ∈ Icc 0 B.T, problem.Inactive (B.x t) (B.u t) :=
  inactive_trip nonneg (T := 2) (by norm_num) (by norm_num)

theorem model_eq : problem.LinearModel 0 (ContinuousLinearMap.id ℝ ℝ) :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

theorem equations_A :
    problem.Extremal 0 (ContinuousLinearMap.id ℝ ℝ) (1 / 8) A
      (fun _ ↦ FreeOCP.price (-2)) (FreeOCP.price (-2)) := by
  have he : 1 / 8 + rate 1 = (1 / 1) ^ 2 := by norm_num [rate]
  simpa only [problem, A, one_div, inv_one, mul_one] using extremal_trip nonneg 2 (1 / 8) 1 he

/-- Evaluate (8.11) at A's state and costate, leaving the input variable. -/
def H (t v : ℝ) : ℝ :=
  problem.hamiltonian 0 (ContinuousLinearMap.id ℝ ℝ) (1 / 8) t (A.x t) v (FreeOCP.price (-2))

theorem square (t v : ℝ) :
    H t v = (v - 1)^2 + 7 / 8 * ((2 - t)^2 - 1) := by
  simp [H, problem, FreeOCP.hamiltonian, P, FreeOCP.price, rate]
  ring

/-- Pointwise minimization holds even over all real inputs. -/
theorem minimum (t v : ℝ) :
    H t (A.u t) ≤ H t v ∧ (H t (A.u t) = H t v ↔ v = A.u t) := by
  rw [square, square, show A.u t = 1 by norm_num [A, trip]]
  simp [sq_nonneg, sub_eq_zero]

theorem terminal_only : H A.T (A.u A.T) = 0 ∧ H 0 (A.u 0) = 21 / 8 := by
  norm_num [square, A, trip]

/-- B witnesses strict improvement but fails the interior time balance. -/
theorem not_local_B : ¬ problem.TimeLocal (1 / 8) B := by
  intro h
  have he := time_balance h continuous_rate (by norm_num [B, trip])
  norm_num [rate, B, trip] at he

/-- Strict local optimality with respect to the horizon does not suffice, even
together with the first-order equations and pointwise Hamiltonian minimization. -/
theorem counterexample170 :
    problem.LinearModel 0 (ContinuousLinearMap.id ℝ ℝ) ∧
    problem.Valid A ∧ problem.Valid B ∧
    (∀ t ∈ Icc 0 A.T, problem.Inactive (A.x t) (A.u t)) ∧
    (∀ t ∈ Icc 0 B.T, problem.Inactive (B.x t) (B.u t)) ∧
    problem.Extremal 0 (ContinuousLinearMap.id ℝ ℝ) (1 / 8) A
      (fun _ ↦ FreeOCP.price (-2)) (FreeOCP.price (-2)) ∧
    (∀ t v, H t (A.u t) ≤ H t v ∧ (H t (A.u t) = H t v ↔ v = A.u t)) ∧
    H A.T (A.u A.T) = 0 ∧ H 0 (A.u 0) = 21 / 8 ∧
    problem.TimeLocal (1 / 8) A ∧
    (∀ p, problem.Valid p → |p.T - A.T| < 1 / 5 → p.T ≠ A.T →
      problem.cost (1 / 8) A < problem.cost (1 / 8) p) ∧
    (∀ p, problem.Valid p → |p.T - A.T| < 1 / 5 → problem.cost (1 / 8) p =
      problem.cost (1 / 8) A → p.T = 1 ∧ ∀ t ∈ Icc 0 1, p.x t = t ∧ p.u t = 1) ∧
    problem.cost (1 / 8) B < problem.cost (1 / 8) A ∧
    ¬ problem.IsOptimal (1 / 8) A ∧ ¬ problem.TimeLocal (1 / 8) B ∧
    problem.HasOptimum (1 / 8) :=
  ⟨model_eq, valid_A, valid_B, interior_A, interior_B, equations_A, minimum,
    terminal_only.1, terminal_only.2, local_A, fun _ ↦ strict_nearby, fun _ ↦ nearby_tie,
    improvement,
    not_optimal_A, not_local_B, attained⟩

/-- A change of time price in the same model reverses the local comparison. -/
theorem peak_gap {T : ℝ} (ht : 0 < T) :
    (value rate (65 / 288) T - value rate (65 / 288) (3 / 2)) * T =
      (T - 3 / 2)^2 * (84 * (T - 3 / 2)^2 - 61) / 288 := by
  have shift (s : ℝ) : value rate (65 / 288) s = F s + 29 / 288 * s := by
    unfold F value
    ring
  rw [shift, shift, closed_form, closed_form]
  linear_combination one_div_mul_cancel ht.ne'

def peak := trip (3 / 2)

def peakH (t v : ℝ) : ℝ :=
  problem.hamiltonian 0 (ContinuousLinearMap.id ℝ ℝ) (65 / 288) t
    (peak.x t) v (FreeOCP.price (-4 / 3))

/-- The extremal and the Hamiltonian minimum need not even give a local
minimum over terminal times. Take a slightly longer constant-speed trip. -/
theorem stationary_not_local :
    problem.Valid peak ∧
    (∀ t ∈ Icc 0 peak.T, problem.Inactive (peak.x t) (peak.u t)) ∧
    problem.Extremal 0 (ContinuousLinearMap.id ℝ ℝ) (65 / 288) peak
      (fun _ ↦ FreeOCP.price (-4 / 3)) (FreeOCP.price (-4 / 3)) ∧
    (∀ t v, peakH t v - peakH t (peak.u t) = (v - 2 / 3)^2) ∧
    ¬ problem.TimeLocal (65 / 288) peak := by
  refine ⟨valid_trip nonneg continuous_rate (by norm_num) (by norm_num),
    inactive_trip nonneg (T := 3 / 2) (by norm_num) (by norm_num), ?_, ?_, ?_⟩
  · have h := extremal_trip nonneg 2 (65 / 288) (3 / 2) (by norm_num [rate])
    rwa [show (-2 : ℝ) * (1 / (3 / 2)) = -4 / 3 by norm_num] at h
  · intro t v
    simp [peakH, peak, problem, FreeOCP.hamiltonian, P, FreeOCP.price, trip]
    ring
  · rintro ⟨_, ε, he, hmin⟩
    let d := min (ε / 2) (1 / 2)
    have hd : 0 < d := lt_min (half_pos he) (by norm_num)
    have hb : d ≤ 1 / 2 := min_le_right _ _
    have ht : 0 < 3 / 2 + d := by linarith
    have hq : problem.Valid (trip (3 / 2 + d)) :=
      valid_trip nonneg continuous_rate ht ((div_le_iff₀ ht).mpr (by linarith))
    have hj := hmin _ hq (by
      change |3 / 2 + d - 3 / 2| < ε
      rw [add_sub_cancel_left, abs_of_pos hd]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self he))
    unfold problem peak at hj
    rw [cost_trip nonneg continuous_rate 2 _ (by norm_num),
      cost_trip nonneg continuous_rate 2 _ ht] at hj
    have hn := mul_nonneg (sub_nonneg.mpr hj) ht.le
    rw [peak_gap ht, add_sub_cancel_left] at hn
    have hneg : 84 * d^2 - 61 < 0 := by nlinarith [mul_le_mul_of_nonneg_left hb hd.le]
    exact (not_lt.mpr hn) (div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (sq_pos_of_pos hd) hneg) (by norm_num))

end

end Counterexamples.FreeStationarity
