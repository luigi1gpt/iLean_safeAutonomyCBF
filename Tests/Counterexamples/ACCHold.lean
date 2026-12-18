module

import Examples.ACCSampled
import Examples.ACCInterval
import Examples.ACCTable
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 68: the next ACC QP can fail after a sampled optimum

Use the physical, tracking and sampling parameters of Table 4.1. The gains
(8,8) and initial state (14.69,10.2) are chosen for this test. The exact
hold remains inside both high-order levels and the speed cap, but loses
the last high-order inequality strictly before the next sample.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open Examples.ACC (gap rel output)
open Examples.ACCResistance

namespace ACCHold

noncomputable section

def path (t : ℝ) : ℝ × ℝ := (1469 / 100, 51 / 5 - 4 / 5 * t)
def force : ℝ := 5099961 / 40000
def slack : ℝ := 866761 / 1000
def Q := table.program 8 8 desired rate penalty positive.2.2.1.le
def select (x : ℝ × ℝ) (u : ℝ) := ∃ δ, (Q x).IsOptimal (u, δ)

theorem drag (t : ℝ) : table.resistance (path t).1 = force := by
  norm_num [path, Model.resistance, table, force,
    Real.sign_of_pos (by norm_num : (0 : ℝ) < 1469 / 100)]

theorem solution :
    IsSolutionOn (table.system.closedLoop fun _ ↦ force) path (Icc 0 step) := by
  intro t _
  rw [closedLoop, table.dynamics (x := path t) (by norm_num [path]), Model.acceleration, drag,
    sub_self, zero_div, show rel table.vp (path t) = -(4 / 5) by norm_num [rel, table, path]]
  have hv := hasDerivAt_const t (1469 / 100 : ℝ)
  have hz := ((hasDerivAt_id' t).const_mul (4 / 5)).const_sub (51 / 5)
  unfold path
  simpa only [mul_one] using (hv.prodMk hz).hasDerivWithinAt (s := Icc 0 step)

theorem levels (t : ℝ) :
    gap table.l₀ (path t) = 1 / 5 - 4 / 5 * t ∧
    rel table.vp (path t) + 8 * gap table.l₀ (path t) = 4 / 5 - 32 / 5 * t ∧
    table.candidate 8 8 (path t) = 181 / 250 ∧
    table.cap 8 8 (path t) = force / table.mass - 256 / 5 * t := by
  rw [Model.cap, drag]
  norm_num [gap, rel, Model.candidate, ratio, table, path]
  repeat' first | constructor | ring1

theorem safe (t : ℝ) (ht : t ∈ Icc 0 step) :
    path t ∈ table.sampleDomain 8 ∧ 0 < table.candidate 8 8 (path t) ∧
    force ∈ table.system.safeInputs (table.candidate 8 8) id (path t) := by
  have hpos : 0 < (path t).1 := by norm_num [path]
  obtain ⟨hb, hψ, hc, _⟩ := levels t
  have hle : t ≤ 1 / 10 := ht.2
  refine ⟨⟨hpos, sub_nonneg.mp (show 0 ≤ gap table.l₀ (path t) by linarith only [hb, hle]),
    by linarith only [hψ, hle]⟩, by linarith only [hc], ?_, ?_⟩
  · change table.lower ≤ force ∧ force ≤ table.upper
    norm_num [limits.1, limits.2, force]
  · rw [table.candidate_row 8 8 hpos, drag, hc]
    exact le_add_of_nonneg_right (by norm_num)

theorem optimal : (Q (path 0)).IsOptimal (force, slack) := by
  have hpos : 0 < (path 0).1 := by norm_num [path]
  have hc := (safe 0 (left_mem_Icc.mpr positive.2.2.2.le)).2.2
  have hh : table.cap 8 8 (path 0) = force / table.mass := by
    rw [(levels 0).2.2.2, mul_zero, sub_zero]
  refine ⟨⟨⟨hc.1, hh.ge, (table.candidate_row 8 8 hpos force).mp hc.2⟩, ?_⟩, ?_⟩
  · change table.soft desired rate (path 0) force ≤ slack
    rw [Model.soft, Model.acceleration, drag]
    norm_num [desired, rate, path, slack]
  · rintro ⟨u, δ⟩ ⟨hu, hδ⟩
    have hforce : u ≤ force := (div_le_div_iff_of_pos_right table.mass_pos).mp
      ((show u / table.mass ≤ table.cap 8 8 (path 0) from hu.2.1).trans_eq hh)
    have hacc : table.acceleration (path 0).1 u ≤ 0 := by
      rw [Model.acceleration, drag]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hforce) table.mass_pos.le
    have hslack : slack ≤ δ := by
      apply le_trans _ (show table.soft desired rate (path 0) u ≤ δ from hδ)
      rw [Model.soft]
      have hn := mul_nonneg_of_nonpos_of_nonpos
        (show 2 * ((path 0).1 - desired) ≤ 0 by norm_num [path, desired]) hacc
      exact le_trans (by norm_num [path, slack, rate, desired]) (le_add_of_nonneg_left hn)
    change table.effort (path 0).1 force + penalty * slack ^ 2 ≤
      table.effort (path 0).1 u + penalty * δ ^ 2
    have hz : table.effort (path 0).1 force = 0 := by
      rw [Model.effort, Model.acceleration, drag]; norm_num
    rw [hz]
    exact add_le_add (sq_nonneg _) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num [slack]) hslack 2) positive.2.2.1.le)

/-- The old force fails immediately, before the last feasible instant.
The right-hand side is the exact time of zero maximum margin. -/
theorem timeline (t : ℝ) (ht : t ∈ Icc 0 step) :
    (table.Hard 8 8 (path t) force ↔ t = 0) ∧
    ((Q (path t)).IsFeasible ↔ t ≤ (force / table.mass + table.cd * table.gravity) * 5 / 256) := by
  obtain ⟨hx, hs, _⟩ := safe t ht
  have hcap := (table.speed_iff 8 8 (by norm_num) (by norm_num)).mp hs.le
  constructor
  · constructor
    · intro h
      linarith only [(levels t).2.2.2, h.2.1, ht.1]
    · rintro rfl
      exact optimal.1.1
  · rw [Q, table.program_iff _ _ _ _ _ _ (by norm_num) (by norm_num) hx.1 hcap,
      Model.margin, (levels t).2.2.2]
    constructor <;> intro h <;> linarith only [h]

theorem infeasible : ¬ (Q (path step)).IsFeasible := by
  rw [(timeline step (right_mem_Icc.mpr positive.2.2.2.le)).2]
  norm_num [step, table, force]

/-- Even a current optimizer with the physical force interval, a strictly
positive speed candidate and a legal hold can lead to an empty next QP. -/
theorem counterexample68 :
    (Q (path 0)).IsOptimal (force, slack) ∧
    (Q (path 0)).HasUniqueOptimum ∧
    IsSolutionOn (table.system.closedLoop fun _ ↦ force) path (Icc 0 step) ∧
    (∀ t ∈ Icc 0 step, path t ∈ table.sampleDomain 8 ∧ 0 < table.candidate 8 8 (path t) ∧
      force ∈ table.system.safeInputs (table.candidate 8 8) id (path t)) ∧
    table.holdStep select step (path 0) (path step) ∧ ¬ (Q (path step)).IsFeasible ∧
    ¬ IsFeasibilityConstraintOn (table.sampleDomain 8) (fun x ↦ (Q x).IsFeasible)
      (table.holdStep select step) (table.candidate 8 8) := by
  have h₀ := safe 0 (left_mem_Icc.mpr positive.2.2.2.le)
  have hh : table.holdStep select step (path 0) (path step) :=
    ⟨positive.2.2.2, force, h₀.2.2.1, ⟨slack, optimal⟩, path, rfl, rfl, solution,
      fun t ht ↦ (safe t ht).1.1⟩
  have huniq : (Q (path 0)).HasUniqueOptimum :=
    (table.unique_iff 8 8 desired rate penalty positive.2.2.1.le (path 0)
      (by norm_num) (by norm_num)).mpr ⟨positive.2.2.1, _, optimal.1⟩
  exact ⟨optimal, huniq, solution, safe, hh, infeasible, fun h ↦
    infeasible ((h _ h₀.1 ⟨_, optimal.1⟩ h₀.2.1.le).2 _ hh)⟩

/-- Exact last instant. At equality the QP still admits a force. -/
theorem threshold (t : ℝ) (ht : t ∈ Icc 0 step) :
    (Q (path t)).IsFeasible ↔ t ≤ 88027987 / 1126400000 := by
  rw [(timeline t ht).2]
  norm_num [force, table]

/-- The proposed sample test rejects this optimal decision for every rate. -/
theorem rejected (d : ℝ) : ¬ table.HoldCheck 8 8 (path 0) force d step := by
  intro hc
  have h₀ := safe 0 (left_mem_Icc.mpr positive.2.2.2.le)
  exact infeasible (table.safe_hold 8 8 desired rate penalty positive.2.2.1.le
    (by norm_num) (by norm_num) le_rfl solution (d := d) (by rwa [sub_zero]) h₀.1 h₀.2.1.le
    step (right_mem_Icc.mpr positive.2.2.2.le)).2.2

end
end ACCHold
