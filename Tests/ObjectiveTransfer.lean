module

import all Tests.Counterexamples.ObjectiveReversal
import ILeanSafeAutonomyCBF.EventDriven.ObjectiveTransfer
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Comparing decisions on the same hold as counterexample 159

The same command admits a cheaper time-dependent slack. On the other hand,
a different assignment of constant slacks exactly preserves the OCP ranking.
-/

open Set MeasureTheory SafeAutonomyCBF SafeAutonomyCBF.ModelMatching
open SafeAutonomyCBF.EventDriven Counterexamples.ObjectiveReversal

namespace ObjectiveTransferTests

noncomputable section

theorem const_comparison {x y : ℝ → ℝ} {v : Unit → ℝ} {d : ℝ}
    (hv : Q.FeasibleOn 1 (field model) 0 x y v (fun _ ↦ d)) :
    1 / 5 ≤ Q.integral 1 (fun _ ↦ command Q.dir v) (fun _ ↦ d) := by
  have h := Q.const_hold_le_of_optimal optimum
    (hold (u := 2 / 5) (d := 1 / 5) (by norm_num) (by norm_num)).1 hv
  rw [physical, show coord (2 / 5) () = 2 / 5 from rfl, reversal.1] at h
  exact h

/-- The advantage of A is 1/20. Its additional penalty gap is 7/100. -/
theorem strict_overshoot :
    Q.penaltyGap P (path (2 / 5)) (fun _ ↦ 1 / 5) = 8 / 25 ∧
    Q.penaltyGap P (path (1 / 2)) (fun _ ↦ 0) = 1 / 4 ∧
    P.cost (path (1 / 2)) (fun _ ↦ 1 / 2) < P.cost (path (2 / 5)) (fun _ ↦ 2 / 5) := by
  have g (u d : ℝ) : Q.penaltyGap P (path u) (fun _ ↦ d) = (u - 1) ^ 2 - d ^ 2 := by
    rw [Q.penaltyGap_const]
    simp [P, Q, path, Real.norm_eq_abs, sq_abs]
  refine ⟨by rw [g]; norm_num, by rw [g]; norm_num, ?_⟩
  apply (Q.ocp_reverse_iff_gap P (fun _ _ ↦ rfl) _ _
    (original (u := 2 / 5) (by norm_num)).2
    (hold (u := 2 / 5) (d := 1 / 5) (by norm_num) (by norm_num)).2
    (original (u := 1 / 2) (by norm_num)).2
    (hold (u := 1 / 2) (d := 0) (by norm_num) (by norm_num)).2).mpr
  rw [g, g, show P.T = 1 from rfl, event_cost, event_cost]
  norm_num

/-- A comparison on a family of actual feasible holds, with the slack chosen
equal to the terminal distance. This does not optimize over the slack. -/
theorem aligned {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (1 / 2)) :
    Q.FeasibleOn 1 (field model) 0 (path u) (path u) (coord u) (fun _ ↦ 1 - u) ∧
    Q.penaltyGap P (path u) (fun _ ↦ 1 - u) = 0 ∧
    P.cost (path u) (fun _ ↦ u) = Q.point.cost (coord u, 1 - u) := by
  have hg : Q.penaltyGap P (path u) (fun _ ↦ 1 - u) = 0 := by
    rw [Q.penaltyGap_const]
    simp [P, Q, path, Real.norm_eq_abs, sq_abs]
    ring
  refine ⟨(hold hu (by linarith [hu.1])).1, hg, ?_⟩
  have h := Q.ocp_cost_const P (fun _ _ ↦ rfl) (path u) (coord u) (1 - u)
  rw [hg, add_zero, show P.T = 1 from rfl, one_mul, physical] at h
  exact h

theorem aligned_order {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) (1 / 2))
    (hv : v ∈ Icc (0 : ℝ) (1 / 2)) :
    P.cost (path u) (fun _ ↦ u) ≤ P.cost (path v) (fun _ ↦ v) ↔
    Q.integral 1 (fun _ ↦ u) (fun _ ↦ 1 - u) ≤
      Q.integral 1 (fun _ ↦ v) (fun _ ↦ 1 - v) :=
  Q.ocp_le_iff_of_gap_eq P (fun _ _ ↦ rfl) _ _ intervalIntegrable_const
    intervalIntegrable_const intervalIntegrable_const intervalIntegrable_const
    ((aligned hu).2.1.trans (aligned hv).2.1.symm)

def taper (t : ℝ) := (1 - t) / 5

/-- The model and the command remain unchanged throughout. -/
theorem varying_feasible :
    Q.FeasibleOn 1 (field model) 0 (path (2 / 5)) (path (2 / 5)) (coord (2 / 5)) taper := by
  have h := (hold (u := 2 / 5) (d := 1 / 5) (by norm_num) (by norm_num)).1
  refine ⟨h.duration, h.plant_start, h.model_start, h.run, h.robust, ?_⟩
  intro t ht
  rw [clf, physical]
  simp only [path, coord, taper]
  nlinarith [ht.1, mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]

theorem varying_integrable : Q.CostIntegrable 1 (fun _ ↦ 2 / 5) taper := by
  have h : Continuous taper := (continuous_const.sub continuous_id).div_const _
  exact (continuous_const.add (continuous_const.mul (h.pow 2))).intervalIntegrable _ _

theorem varying_cost : Q.integral 1 (fun _ ↦ 2 / 5) taper = 13 / 75 := by
  let G : ℝ → ℝ := fun t ↦ (t ^ 3 / 3 - t ^ 2 + 5 * t) / 25
  have hd (t : ℝ) : HasDerivAt G (‖(2 / 5 : ℝ)‖ ^ 2 + Q.p * (taper t) ^ 2) t := by
    have h := hasDerivAt_id' t
    convert ((((h.pow 3).div_const 3).sub (h.pow 2)).add (h.const_mul 5)).div_const 25 using 1
    norm_num [Real.norm_eq_abs, Q, taper]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) varying_integrable
  exact h.trans (by norm_num [G])

/-- The best constant pair fails to minimize (7.17) over time-dependent slacks. -/
theorem not_hold_optimal : ¬ Q.IsOptimalOn 1 (field model) 0
    (path (2 / 5)) (path (2 / 5)) (coord (2 / 5)) (fun _ ↦ 1 / 5) := by
  intro ho
  have hi : Q.CostIntegrable 1 (fun _ ↦ command Q.dir (coord (2 / 5))) taper := by
    rw [physical]
    exact varying_integrable
  have h := ho.2.2 _ _ _ _ varying_feasible hi
  rw [physical, show coord (2 / 5) () = 2 / 5 from rfl, reversal.1, varying_cost] at h
  norm_num at h

section Rest

/-- When the target is the initial state, the zero-input witness also
minimizes the integral over arbitrary integrable slack profiles. -/
abbrev R : Program ℝ ℝ Unit := { Q with target := 0 }
abbrev S : OCP ℝ ℝ Unit := { P with target := 0 }

theorem rest : R.IsOptimalOn 1 (field model) 0 (path 0) (path 0) (coord 0) 0 := by
  have hf : R.FeasibleOn 1 (field model) 0 (path 0) (path 0) (coord 0) 0 := by
    refine ⟨one_pos, mul_zero _, mul_zero _, run (by norm_num), ?_, ?_⟩
    · change 0 ≤ Q.R.row (coord 0)
      rw [row]
      norm_num [coord]
    intro t _
    simp [Q, command, coord, path, model, ControlAffineSystem.clfValue,
      ControlAffineSystem.lieF, ControlAffineSystem.lieG]
  refine ⟨hf, (R.integral_const 1 (coord 0) 0).1, ?_⟩
  intro a b v η _ hi
  apply intervalIntegral.integral_mono_on zero_le_one (R.integral_const 1 (coord 0) 0).1 hi
  intro t _
  change ‖command Q.dir (coord 0)‖ ^ 2 + 1 * (0 : ℝ) ^ 2 ≤
    ‖command Q.dir v‖ ^ 2 + 1 * η t ^ 2
  rw [physical]
  simpa [coord] using add_nonneg (sq_nonneg ‖command Q.dir v‖) (sq_nonneg (η t))

theorem rest_transfer : S.IsOptimal (path 0) (fun _ ↦ command R.dir (coord 0)) := by
  have hx : S.Feasible (path 0) (fun _ ↦ command R.dir (coord 0)) := by
    have h := (original (u := 0) (by norm_num)).1
    rw [show command R.dir (coord 0) = 0 from physical _]
    exact ⟨⟨h.start, h.solution, h.inputs⟩, h.safe⟩
  have he : R.integral S.T (fun _ ↦ command R.dir (coord 0)) 0 = 0 := by
    change Q.integral 1 (fun _ ↦ command Q.dir (coord 0)) (fun _ ↦ (0 : ℝ)) = 0
    rw [physical, event_cost]
    norm_num [coord]
  apply R.ocp_isOptimal_of_hold_bound (a := 1) (c := 0) one_pos rest hx intervalIntegrable_const
  · rw [he]
    norm_num [OCP.cost, S, P, R, Q, coord, command, path, intervalIntegral.integral_const]
  intro r v _ _
  refine ⟨_, _, _, _, rest.1, rest.2.1, ?_⟩
  rw [he, mul_zero, zero_add]
  exact add_nonneg (intervalIntegral.integral_nonneg S.T_pos.le fun _ _ ↦ sq_nonneg _)
    (mul_nonneg S.weight_nonneg (sq_nonneg _))

/-- The full-competitor criterion with a common comparison slack. -/
theorem rest_budget {y v : ℝ → ℝ} (h : S.Feasible y v) (i : S.CostIntegrable v) :
    R.penaltyGap S (path 0) 0 - R.penaltyGap S y 0 ≤
      R.integral S.T v 0 - R.integral S.T (fun _ ↦ command R.dir (coord 0)) 0 := by
  have hi (z : ℝ → ℝ) (hz : S.CostIntegrable z) : R.CostIntegrable S.T z 0 := by
    change IntervalIntegrable (fun t ↦ ‖z t‖ ^ 2 + R.p * (0 : ℝ) ^ 2) volume 0 S.T
    change IntervalIntegrable (fun t ↦ ‖z t‖ ^ 2) volume 0 S.T at hz
    exact hz.add intervalIntegrable_const
  exact (R.ocp_isOptimal_iff_gap S (fun _ _ ↦ rfl) rest_transfer.1 rest_transfer.2.1
    (hi _ rest_transfer.2.1) (fun _ _ ↦ 0) (fun _ _ _ ↦ hi _)).mp rest_transfer y v h i

end Rest

end

end ObjectiveTransferTests
