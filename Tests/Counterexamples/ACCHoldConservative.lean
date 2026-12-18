module

import Examples.ACCOptimalForce
import Examples.ACCSampled
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Counterexample 71: an optimal safe hold rejected by every rate bound

At the candidate speed cap the physical optimizer exactly compensates drag.
The force and slack remain optimal throughout the hold. In contrast to
counterexample 68, the successor QP has a unique solution.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open Examples.ACC (gap rel)
open Examples.ACCResistance

namespace Counterexamples.ACCHoldConservative

noncomputable section

/-- A positive-duration reserve test strictly tightens both upper bounds.
In particular either active row precludes such a certificate. -/
theorem strict_of_check {A : Model} {p q u d Δ : ℝ} {x : ℝ × ℝ}
    (hp : 0 < p) (hq : 0 < q) (hΔ : 0 < Δ) (hc : A.HoldCheck p q x u d Δ) :
    u / A.mass < A.cap p q x ∧
    ratio p q * (u / A.mass) < ratio p q * (A.resistance x.1 / A.mass) + A.candidate p q x := by
  have hs := mul_pos ((abs_nonneg _).trans_lt hc.rate) hΔ
  have hr := div_le_div_of_nonneg_right
    (A.resistance_mono hc.moving (sub_le_self _ hs.le)) A.mass_pos.le
  have hw : A.vp - (x.1 + d * Δ) < rel A.vp x :=
    sub_lt_sub_left (lt_add_of_pos_right _ hs) _
  have hz : A.distanceFloor x d Δ - A.l₀ ≤ gap A.l₀ x :=
    sub_le_sub (sub_le_self _ (mul_nonneg (le_max_left _ _) hΔ.le)) le_rfl
  have hρ := ratio_pos hp hq
  exact ⟨hc.safety.trans_lt (add_lt_add_of_lt_of_le
    (add_lt_add_of_le_of_lt hr (mul_lt_mul_of_pos_left hw (add_pos hp hq)))
    (mul_le_mul_of_nonneg_left hz (mul_pos hp hq).le)),
    hc.speed.trans_lt (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hr hρ.le)
      (add_lt_add_left (mul_lt_mul_of_pos_left hw hρ) _))⟩

def speed : ℝ := 2472 / 125
def path (t : ℝ) : ℝ × ℝ := (speed, 100 - 2943 / 500 * t)
def force := table.resistance speed
def slack := 10 * (24 - speed) ^ 2
def Q := Optimal.qp 1 2
def select (x : ℝ × ℝ) (u : ℝ) := ∃ δ, (Q x).IsOptimal (u, δ)

theorem cap : speed = table.speedLimit 1 2 := by norm_num [speed, Model.speedLimit, table]

theorem legal : force ∈ table.system.inputs := by
  change table.lower ≤ force ∧ force ≤ table.upper
  rw [limits.1, limits.2]
  norm_num [force, speed, Model.resistance, table, Real.sign_of_pos]

theorem level (t : ℝ) : table.candidate 1 2 (path t) = 0 := by
  norm_num [path, speed, table, Model.candidate, ratio, rel]

theorem active (t : ℝ) :
    ratio 1 2 * (force / table.mass) =
      ratio 1 2 * (table.resistance (path t).1 / table.mass) + table.candidate 1 2 (path t) := by
  rw [level, add_zero]
  rfl

theorem solution :
    IsSolutionOn (table.system.closedLoop fun _ ↦ force) path (Icc 0 step) := by
  intro t _
  rw [closedLoop, table.dynamics (x := path t) (by norm_num [path, speed]), Model.acceleration,
    show table.resistance (path t).1 = force from rfl, sub_self, zero_div,
    show rel table.vp (path t) = -(2943 / 500) by norm_num [rel, path, table, speed]]
  have hz := ((hasDerivAt_id' t).const_mul (2943 / 500)).const_sub 100
  unfold path
  simpa only [mul_one] using ((hasDerivAt_const t speed).prodMk hz).hasDerivWithinAt
    (s := Icc 0 step)

theorem safe (t : ℝ) (ht : t ∈ Icc 0 step) :
    path t ∈ table.sampleDomain 1 ∧ table.Hard 1 2 (path t) force := by
  have h : t ≤ 1 / 10 := ht.2
  refine ⟨⟨?_, ?_, ?_⟩, legal, ?_, (active t).le⟩
  · norm_num [path, speed]
  · change (10 : ℝ) ≤ 100 - 2943 / 500 * t
    linarith
  · norm_num [path, speed, rel, gap, table]
    linarith
  rw [Model.cap, show table.resistance (path t).1 = force from rfl]
  rw [add_assoc]
  apply le_add_of_nonneg_right
  norm_num [rel, gap, path, speed, table]
  linarith

/-- The active candidate forces every feasible acceleration to be nonpositive.
Since the target speed is higher, braking cannot reduce the slack penalty. -/
theorem optimal (t : ℝ) (ht : t ∈ Icc 0 step) : (Q (path t)).IsOptimal (force, slack) := by
  have hs : table.acceleration (path t).1 force = 0 := by
    rw [Model.acceleration, show table.resistance (path t).1 = force from rfl, sub_self, zero_div]
  refine ⟨⟨(safe t ht).2, ?_⟩, ?_⟩
  · change table.soft desired rate (path t) force ≤ slack
    rw [Model.soft, hs]
    norm_num [path, speed, desired, rate, slack]
  rintro ⟨u, δ⟩ ⟨hu, hδ⟩
  have hh : table.Hard 1 2 (path t) u := hu
  have hforce : u ≤ force := (div_le_div_iff_of_pos_right table.mass_pos).mp
    ((mul_le_mul_iff_right₀ (ratio_pos one_pos zero_lt_two)).mp
      (hh.2.2.trans_eq (active t).symm))
  have ha : table.acceleration (path t).1 u ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hforce) table.mass_pos.le
  have hd : slack ≤ δ := by
    apply le_trans _ (show table.soft desired rate (path t) u ≤ δ from hδ)
    rw [Model.soft]
    have hn := mul_nonneg_of_nonpos_of_nonpos
      (show 2 * ((path t).1 - desired) ≤ 0 by norm_num [path, speed, desired]) ha
    exact le_trans (by norm_num [path, speed, slack, desired, rate]) (le_add_of_nonneg_left hn)
  change table.acceleration (path t).1 force ^ 2 + 1 * slack ^ 2 ≤
    table.acceleration (path t).1 u ^ 2 + 1 * δ ^ 2
  rw [hs, zero_pow (by decide : 2 ≠ 0), one_mul, one_mul]
  exact add_le_add (sq_nonneg _) (pow_le_pow_left₀ (by norm_num [slack, speed]) hd 2)

theorem unique (t : ℝ) (ht : t ∈ Icc 0 step) : (Q (path t)).HasUniqueOptimum :=
  (table.unique_iff 1 2 desired rate penalty positive.2.2.1.le (path t) one_pos zero_lt_two).mpr
    ⟨positive.2.2.1, _, (optimal t ht).1⟩

theorem rejected (d : ℝ) : ¬ table.HoldCheck 1 2 (path 0) force d step := by
  intro h
  exact (strict_of_check one_pos zero_lt_two positive.2.2.2 h).2.ne (active 0)

theorem counterexample71 :
    speed = table.speedLimit 1 2 ∧
    (Q (path 0)).IsOptimal (force, slack) ∧ (Q (path 0)).HasUniqueOptimum ∧
    IsSolutionOn (table.system.closedLoop fun _ ↦ force) path (Icc 0 step) ∧
    (∀ t ∈ Icc 0 step, path t ∈ table.sampleDomain 1 ∧ table.candidate 1 2 (path t) = 0 ∧
      ratio 1 2 * (force / table.mass) =
        ratio 1 2 * (table.resistance (path t).1 / table.mass) + table.candidate 1 2 (path t) ∧
      table.Hard 1 2 (path t) force ∧ (Q (path t)).IsOptimal (force, slack)) ∧
    table.holdStep select step (path 0) (path step) ∧
    (Q (path step)).IsFeasible ∧ (Q (path step)).HasUniqueOptimum ∧
    ∀ d, ¬ table.HoldCheck 1 2 (path 0) force d step := by
  have hi := left_mem_Icc.mpr positive.2.2.2.le
  have he := right_mem_Icc.mpr positive.2.2.2.le
  refine ⟨cap, optimal 0 hi, unique 0 hi, solution, fun t ht ↦ ⟨(safe t ht).1, level t, active t,
    (safe t ht).2, optimal t ht⟩, ?_, ⟨_, (optimal step he).1⟩, unique step he, rejected⟩
  exact ⟨positive.2.2.2, force, legal, ⟨slack, optimal 0 hi⟩, path, rfl, rfl, solution,
    fun t ht ↦ (safe t ht).1.1⟩

end
end Counterexamples.ACCHoldConservative
