module

import Examples.RobotDiskRows
import ILeanSafeAutonomyCBF.Dynamics.ConstantInput
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 97. One feasible decision does not imply a feasible horizon

For the two-disk robot of §5.2.6, the first optimum at the closer start
requires maximum braking. Its exact hold ends at a strictly infeasible QP.
The more distant start admits sixty optimal decisions on the same clock.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.Learning
open Examples.RobotDisks

namespace RobotHorizonCounterexample

noncomputable section

private theorem project {y : ℝ × State} {z : Input × ℝ}
    (h : (O.problem () y).Feasible z) :
    ((O.isolated false).problem () y).Feasible z := by
  obtain ⟨hu, hh, hv⟩ := Online.feasible_iff.mp h
  exact Online.feasible_iff.mpr ⟨hu, fun _ ↦ hh false, hv⟩

private theorem lift_optimal {y : ℝ × State} {z : Input × ℝ}
    (hf : (O.problem () y).Feasible z)
    (ho : ((O.isolated false).problem () y).IsOptimal z) :
    (O.problem () y).IsOptimal z :=
  ⟨hf, fun w hw ↦ ho.2 w (project hw)⟩

private theorem axis_feasible (t x a : ℝ) (ha : a ∈ Icc (-0.5) 0)
    (hx : x ≤ 15) (hr : x + a ≤ 12) :
    (O.problem () (t, axis x 1.5)).Feasible (!₂[0, a], 0) := by
  refine Online.feasible_iff.mpr ⟨(inputs _).mpr ?_, ?_, ?_⟩
  · change (-0.2 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 0.2) ∧ -0.5 ≤ a ∧ a ≤ 0.5
    exact ⟨by norm_num, ha.1, ha.2.trans (by norm_num)⟩
  · intro j
    cases j
    · rw [axis_row _ _ _ hx]
      change 0 ≤ 15 - x - 2 * 1.5 - a
      linarith
    · exact far_row _ _ _ _ hx (by norm_num) ha
  · change S.clfValue O.V O.rate (axis x 1.5) !₂[0, a] ≤ 0
    rw [clf_axis]
    norm_num

theorem bad_screened : ({ O with initial := bad } : Online Unit State Input Bool).InitialOK () :=
  fun j ↦ ⟨show 0 < 2 by decide, axis_levels 12.5 1.5 (O.τ.tick 0)
    (by norm_num) (by norm_num) (by norm_num) j⟩

def brake : Input := !₂[0, -0.5]

private theorem brake_feasible (t : ℝ) : (O.problem () (t, bad)).Feasible (brake, 0) :=
  axis_feasible t 12.5 (-0.5) (by norm_num) (by norm_num) (by norm_num)

theorem bad_one : O.HasQPPath () 1 bad :=
  Online.hasQPPath_one_iff.mpr ⟨_, brake_feasible _⟩

/-- The near disk alone forces the second control coordinate. -/
private theorem forced {t : ℝ} {z : Input × ℝ}
    (h : ((O.isolated false).problem () (t, bad)).Feasible z) : z.1 1 = -0.5 := by
  obtain ⟨hu, hh, _⟩ := Online.feasible_iff.mp h
  have hr : 0 ≤ O.value () false (t, axis 12.5 1.5) z.1 := hh ()
  rw [axis_row _ _ _ (by norm_num)] at hr
  linarith [((inputs z.1).mp hu).2.1]

private theorem cost {t : ℝ} {z : Input × ℝ}
    (h : ((O.isolated false).problem () (t, bad)).Feasible z) :
    ((O.isolated false).problem () (t, bad)).cost z = z.1 0 ^ 2 + (-0.5) ^ 2 + z.2 ^ 2 := by
  change ‖z.1‖ ^ 2 + 1 * z.2 ^ 2 = _
  rw [norm_sq, forced h, one_mul]

private theorem brake_optimal (t : ℝ) :
    ((O.isolated false).problem () (t, bad)).IsOptimal (brake, 0) := by
  have hf := project (brake_feasible t)
  refine ⟨hf, fun z hz ↦ ?_⟩
  rw [cost hf, cost hz]
  change 0 ^ 2 + (-0.5 : ℝ) ^ 2 + 0 ^ 2 ≤ _
  linarith [sq_nonneg (z.1 0), sq_nonneg z.2]

private theorem unique_brake {t : ℝ} {z : Input × ℝ}
    (hf : ((O.isolated false).problem () (t, bad)).Feasible z)
    (hc : ((O.isolated false).problem () (t, bad)).cost z ≤
      ((O.isolated false).problem () (t, bad)).cost (brake, 0)) :
    z = (brake, 0) := by
  rw [cost hf, cost (brake_optimal t).1] at hc
  change _ ≤ 0 ^ 2 + (-0.5 : ℝ) ^ 2 + 0 ^ 2 at hc
  have h₀ : z.1 0 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (z.1 0), sq_nonneg z.2])
  have hδ : z.2 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (z.1 0), sq_nonneg z.2])
  refine Prod.ext ?_ hδ
  ext i
  fin_cases i
  · exact h₀
  · exact forced hf

/-- The unique full optimum fixes turn, acceleration and CLF slack. -/
theorem bad_optimal_iff (t : ℝ) (z : Input × ℝ) :
    (O.problem () (t, bad)).IsOptimal z ↔ z = (brake, 0) := by
  have hf := brake_feasible t
  exact ⟨fun h ↦ unique_brake (project h.1) (h.2 _ hf),
    fun he ↦ he.symm ▸ lift_optimal hf (brake_optimal t)⟩

def braking : Trial State Input where
  x t := axis (12.5 + 1.5 * t - 0.25 * t ^ 2) (1.5 - 0.5 * t)
  z _ := (brake, 0)

theorem bad_replay : O.ReplaysTo () bad braking 1 where
  start := by norm_num [braking, tick, bad]
  optimal := by
    intro i hi
    obtain rfl : i = 0 := by omega
    have hs : braking.x (O.τ.tick 0) = bad := by norm_num [braking, tick, bad]
    rw [hs, bad_optimal_iff]
    rfl
  ode := by
    intro i _ t _
    have d := hasDerivAt_id' t
    have dx : HasDerivAt (fun s ↦ 12.5 + 1.5 * s - 0.25 * s ^ 2) (1.5 - 0.5 * t) t := by
      convert! ((d.const_mul 1.5).const_add 12.5).sub ((d.fun_pow 2).const_mul 0.25) using 1
      ring
    have dv : HasDerivAt (fun s ↦ 1.5 - 0.5 * s) (-0.5) t := by
      simpa using (d.const_mul 0.5).const_sub 1.5
    change HasDerivWithinAt braking.x (S.closedLoop (fun _ ↦ brake) (t, braking.x t)) _ t
    rw [closedLoop, dynamics]
    simp only [flow, braking, axis, Real.cos_zero, Real.sin_zero, mul_one, mul_zero]
    exact (dx.prodMk ((hasDerivAt_const t (28 : ℝ)).prodMk
      ((hasDerivAt_const t (0 : ℝ)).prodMk dv))).hasDerivWithinAt

/-- Even the best admissible acceleration has a negative residual at 0.1 s. -/
theorem second_max :
    IsGreatest (O.value () false (O.τ.tick 1, braking.x (O.τ.tick 1)) '' S.inputs)
      (-19 / 400) := by
  have hs : braking.x (O.τ.tick 1) = axis (5059 / 400) (29 / 20) := by
    norm_num [tick, braking]
  rw [hs]
  refine ⟨⟨brake, (inputs _).mpr (by norm_num [brake]), ?_⟩, ?_⟩
  · rw [axis_row _ _ _ (by norm_num)]
    norm_num [brake]
  · rintro _ ⟨u, hu, rfl⟩
    rw [axis_row _ _ _ (by norm_num)]
    linarith [((inputs u).mp hu).2.1]

private theorem second_fails :
    ¬ ((O.isolated false).problem () (O.τ.tick 1, braking.x (O.τ.tick 1))).IsFeasible := by
  rw [Online.isolated_feasible_iff]
  rintro ⟨u, hu, hr⟩
  exact (by norm_num : ¬ (0 : ℝ) ≤ -19 / 400) (hr.trans (second_max.2 ⟨u, hu, rfl⟩))

theorem bad_negative {n : ℕ} (hn : 1 < n) : O.QPLabel () n bad braking (-1) := by
  refine Online.negative_label_iff.mpr ⟨1, hn, bad_replay, ?_⟩
  rintro ⟨z, hz⟩
  exact second_fails ⟨z, project hz⟩

/-- Equality on the entire closed hold rules out a different state at its end. -/
theorem first_hold_unique {r : Trial State Input} (h : O.ReplaysTo () bad r 1) :
    EqOn r.x braking.x (Icc (O.τ.tick 0) (O.τ.tick 1)) := by
  have ho := h.optimal 0 (by decide)
  rw [h.start, bad_optimal_iff] at ho
  have hd := h.ode 0 (by decide)
  rw [ho] at hd
  exact constantInput_unique hd (bad_replay.ode 0 (by decide))
    (h.start.trans bad_replay.start.symm)

private theorem after_first {r : Trial State Input} (h : O.ReplaysTo () bad r 1) :
    ¬ ((O.isolated false).problem () (O.τ.tick 1, r.x (O.τ.tick 1))).IsFeasible := by
  have he := first_hold_unique h (right_mem_Icc.mpr (O.τ.strict.monotone (Nat.zero_le 1)))
  rw [he]
  exact second_fails

theorem bad_no_two : ¬ O.HasQPPath () 2 bad := by
  rintro ⟨r, hr⟩
  obtain ⟨_, hp, hf⟩ := Online.positive_label_iff.mp hr
  obtain ⟨z, hz⟩ := hf 1 (by decide)
  exact after_first hp ⟨z, project hz⟩

theorem bad_no_sixty : ¬ O.HasQPPath () 60 bad :=
  fun h ↦ bad_no_two (h.prefix (by decide) (by decide))

private theorem isolated_no_two : ¬ (O.isolated false).HasQPPath () 2 bad := by
  rintro ⟨r, hr⟩
  obtain ⟨_, hp, hf⟩ := Online.positive_label_iff.mp hr
  refine after_first (r := r) ⟨hp.start, ?_, hp.ode⟩ (hf 1 (by decide))
  intro i hi
  obtain rfl : i = 0 := by omega
  have ho := hp.optimal 0 hi
  rw [hp.start] at ho
  have hs : r.x (O.τ.tick 0) = bad := hp.start
  rw [hs, bad_optimal_iff]
  exact unique_brake ho.1 (ho.2 _ (brake_optimal _).1)

private theorem cruise_feasible (n : ℕ) (hn : n < O.steps) :
    (O.problem () (O.τ.tick n, cruise.x (O.τ.tick n))).Feasible (cruise.z n) := by
  have ht : O.τ.tick n ≤ 6 := by
    have h : (n : ℝ) < 60 := by exact_mod_cast (show n < 60 from hn)
    rw [tick]
    linarith
  have h0 : (!₂[0, 0] : Input) = 0 := by
    ext i
    fin_cases i <;> rfl
  have hf := axis_feasible (O.τ.tick n) (1 + 1.5 * O.τ.tick n) 0
    (by norm_num) (by linarith) (by linarith)
  rw [h0] at hf
  exact hf

private theorem cruise_optimal (n : ℕ) (hn : n < O.steps) :
    ((O.isolated false).problem () (O.τ.tick n, cruise.x (O.τ.tick n))).IsOptimal
      (cruise.z n) := by
  refine ⟨project (cruise_feasible n hn), fun z _ ↦ ?_⟩
  change ‖(0 : Input)‖ ^ 2 + 1 * (0 : ℝ) ^ 2 ≤ ‖z.1‖ ^ 2 + 1 * z.2 ^ 2
  norm_num
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- The full SP1 replay includes the last hold up to six seconds. -/
theorem solves : O.Solves () cruise where
  screened := fun j ↦ ⟨show 0 < 2 by decide, axis_levels 1 1.5 (O.τ.tick 0)
    (by norm_num) (by norm_num) (by norm_num) j⟩
  start := by
    change straight (O.τ.tick 0) = good
    norm_num [tick, straight, good]
  optimal := fun n hn ↦ lift_optimal (cruise_feasible n hn) (cruise_optimal n hn)
  ode := by
    intro n _ t _
    have dx : HasDerivAt (fun s ↦ 1 + 1.5 * s) 1.5 t := by
      simpa using ((hasDerivAt_id' t).const_mul 1.5).const_add 1
    change HasDerivWithinAt straight (S.closedLoop (fun _ ↦ 0) (t, straight t)) _ t
    rw [closedLoop, dynamics]
    simp only [flow, straight, axis, Real.cos_zero, Real.sin_zero, mul_one, mul_zero]
    exact (dx.prodMk (hasDerivAt_const t ((28, 0, 1.5) : ℝ × ℝ × ℝ))).hasDerivWithinAt

theorem good_sixty : O.HasQPPath () 60 good :=
  ⟨cruise, solves.positive_label (show 0 < 60 by decide)⟩

/-- Definition 5.1 tests a single disk. The second disk is unnecessary
for the dependence of the label on the starting state. -/
theorem irregular {D : Set State} (hg : good ∈ D) (hb : bad ∈ D) :
    O.IsIrregularObstacle () false D := by
  have hi : (O.isolated false).Solves () cruise :=
    ⟨fun _ ↦ solves.screened false, solves.start, cruise_optimal, solves.ode⟩
  refine ⟨show 0 < 60 by decide, good, hg, bad, hb,
    ⟨cruise, hi.positive_label (show 0 < 60 by decide)⟩, ?_⟩
  exact fun h ↦ isolated_no_two (h.prefix (by decide) (show 2 ≤ 60 by decide))

end
end RobotHorizonCounterexample
