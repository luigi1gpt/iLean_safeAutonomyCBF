module

import ILeanSafeAutonomyCBF.Recovery.Recursion
import Examples.DoubleIntegrator
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Counterexample 179 — recomputing the positive degree in (8.40)

A smooth bounded-input execution switches from degree 2 to 1 at the
velocity sign change. The first row jumps even though both open phases
satisfy their terminal inequalities. The claim concerns the switch on
[0, 2], without any assertion of perpetual failure to recover.
-/

open Set Filter Topology SafeAutonomyCBF SafeAutonomyCBF.Recovery
open SafeAutonomyCBF.ControlAffineSystem Examples.DoubleIntegrator

namespace Counterexamples.PositiveDegree

noncomputable section

def plant : ControlAffineSystem (ℝ × ℝ) ℝ :=
  { integrator with inputs := Icc (-1) 1, closed_inputs := isClosed_Icc }

theorem degree_two : plant.HasRelativeDegreeOn Prod.fst univ 2 := by
  refine ⟨univ_nonempty, by decide, ?_, ?_, position_degree.leading⟩
  · intro i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact position_degree.smooth 0 hi
    · exact position_degree.smooth 1 hi
  · intro i hi
    obtain rfl : i = 0 := by omega
    exact position_degree.lower 0 hi

def pos (t : ℝ) : ℝ := (t - 1) ^ 2 / 2 - 1

def vel (t : ℝ) : ℝ := t - 1

def state (t : ℝ) : ℝ × ℝ := (pos t, vel t)

def jet : ℕ → ℝ → ℝ
  | 0 => pos
  | 1 => vel
  | _ => fun _ ↦ 1

theorem pos_deriv (t : ℝ) : HasDerivAt pos (vel t) t := by
  refine (((((hasDerivAt_id' t).sub_const 1).pow 2).div_const 2).sub_const 1).congr_deriv ?_
  unfold vel
  ring

theorem vel_deriv (t : ℝ) : HasDerivAt vel 1 t := (hasDerivAt_id' t).sub_const 1

theorem solution : IsSolutionOn (plant.closedLoop (fun _ ↦ 1)) state (Icc 0 2) := by
  intro t _
  simpa [closedLoop, plant, integrator, state] using!
    ((pos_deriv t).prodMk (vel_deriv t)).hasDerivWithinAt (s := Icc 0 2)

theorem actual_jet : JetOn 2 jet 0 2 := by
  intro i hi t _
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact (pos_deriv t).hasDerivWithinAt
  · exact (vel_deriv t).hasDerivWithinAt

theorem outside (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) : pos t ≤ -1 / 2 := by
  unfold pos
  nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]

theorem before (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : positiveDegree 2 jet t = 2 := by
  apply positiveDegree_eq_top_iff.mpr
  intro i hi
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact (outside t ⟨ht.1, ht.2.trans (by norm_num)⟩).trans (by norm_num)
  · exact sub_nonpos.mpr ht.2

theorem after (t : ℝ) (ht : t ∈ Ioc (1 : ℝ) 2) : positiveDegree 2 jet t = 1 := by
  refine (positiveDegree_eq_iff (by decide : 1 < 2)).mpr ⟨sub_pos.mpr ht.1, ?_⟩
  intro i hi
  obtain rfl : i = 0 := by omega
  exact (outside t ⟨zero_le_one.trans ht.1.le, ht.2⟩).trans (by norm_num)

def first (t : ℝ) := liveLayer 2 jet t 1 1 id (jet 0 t) (jet 1 t)

theorem first_left (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : first t = vel t := by
  rw [first, liveLayer, before t ht]
  rfl

theorem first_right (t : ℝ) (ht : t ∈ Ioc (1 : ℝ) 2) : first t = vel t - 1 := by
  rw [first, liveLayer, after t ht]
  rfl

theorem first_switch : first 1 = 0 := by
  rw [first_left 1 (by norm_num)]
  exact sub_self 1

theorem right_limit : Tendsto first (𝓝[>] (1 : ℝ)) (𝓝 (-1)) := by
  have h : Tendsto (fun t ↦ vel t - 1) (𝓝[>] (1 : ℝ)) (𝓝 (-1)) := by
    simpa [vel] using ((vel_deriv 1).sub_const 1).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 1))
  refine h.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)] with t ht
  exact (first_right t ht).symm

theorem jump : ¬ ContinuousAt first 1 := by
  intro hc
  have h := tendsto_nhds_unique right_limit (hc.continuousWithinAt (s := Ioi 1))
  norm_num [first_switch] at h

theorem no_derivative : ¬ DifferentiableAt ℝ first 1 := fun h ↦ jump h.continuousAt

theorem no_right_derivative (d : ℝ) : ¬ HasDerivWithinAt first d (Ioi 1) 1 := by
  intro hd
  have h := tendsto_nhds_unique right_limit hd.continuousWithinAt
  norm_num [first_switch] at h

theorem no_interval_derivative (d : ℝ) : ¬ HasDerivWithinAt first d (Icc 0 2) 1 := by
  intro hd
  exact no_derivative (hd.hasDerivAt (Icc_mem_nhds (by norm_num) (by norm_num))).differentiableAt

theorem strict_witness :
    positiveDegree 2 jet (3 / 2) = 1 ∧ jet 1 (3 / 2) = 1 / 2 ∧ first (3 / 2) = -1 / 2 := by
  refine ⟨after _ (by norm_num), ?_, ?_⟩
  · norm_num [jet, vel]
  · rw [first_right _ (by norm_num)]
    norm_num [vel]

theorem threshold : positiveDegree 2 jet 2 = 1 ∧ first 2 = 0 := by
  refine ⟨after _ (by norm_num), ?_⟩
  rw [first_right _ (by norm_num)]
  norm_num [vel]

/-- Unit acceleration is a genuine derivative of the switched first row
away from the switch, including the one-sided endpoints 0 and 2. -/
theorem phases (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) (h : t ≠ 1) :
    HasDerivWithinAt first 1 (Icc 0 2) t ∧
      0 ≤ liveLayer 2 jet t 2 1 id (first t) 1 := by
  rcases lt_or_gt_of_ne h with hl | hr
  · refine ⟨(vel_deriv t).hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ ht, ?_⟩
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hl)] with s hs hs'
      exact first_left s ⟨hs.1, hs'.le⟩
    · rw [liveLayer, before t ⟨ht.1, hl.le⟩]
      exact sub_nonneg.mpr le_rfl
  · have hr' : t ∈ Ioc (1 : ℝ) 2 := ⟨hr, ht.2⟩
    refine ⟨((vel_deriv t).sub_const 1).hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ ht, ?_⟩
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hr)] with s hs hs'
      exact first_right s ⟨hs', hs.2⟩
    · rw [liveLayer, after t hr', first_right t hr']
      change 0 ≤ 1 + (t - 1 - 1)
      linarith

/-- No choice of signals or gains can realize both live rows on the
full interval. The first output is forced by the actual derivative of
position, and would itself have to possess a derivative at the switch. -/
theorem no_live (ψ slope gain : ℕ → ℝ → ℝ) : ¬ LiveRecursion 2 1 jet ψ slope gain 0 2 := by
  intro h
  have eq : ∀ t ∈ Icc (0 : ℝ) 2, first t = ψ 1 t := by
    intro t ht
    have hu := uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 2) t ht
    have hs : slope 0 t = jet 1 t :=
      ((h.deriv 0 (by decide) t ht).derivWithin hu).symm.trans
        (((actual_jet 0 (by decide) t ht).congr_of_mem h.base ht).derivWithin hu)
    have hr : ψ 1 t = liveLayer 2 jet t 1 1 (gain 0) (ψ 0 t) (slope 0 t) :=
      h.at_row (i := 0) (by decide) ht
    rw [hr, hs, first, liveLayer, liveLayer]
    rcases le_or_gt t 1 with hl | hr'
    · rw [before t ⟨ht.1, hl⟩]
      rfl
    · rw [after t ⟨hr', ht.2⟩]
      rfl
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 2 := by norm_num
  exact no_interval_derivative _ ((h.deriv 1 (by decide) 1 h1).congr_of_mem eq h1)

theorem counterexample179 :
    plant.HasRelativeDegreeOn Prod.fst univ 2 ∧ (1 : ℝ) ∈ plant.inputs ∧
    IsSolutionOn (plant.closedLoop (fun _ ↦ 1)) state (Icc 0 2) ∧
    jet 0 = Prod.fst ∘ state ∧ JetOn 2 jet 0 2 ∧
    (∀ t ∈ Icc (0 : ℝ) 2, pos t ≤ -1 / 2) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, positiveDegree 2 jet t = 2) ∧
    (∀ t ∈ Ioc (1 : ℝ) 2, positiveDegree 2 jet t = 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 2, t ≠ 1 → HasDerivWithinAt first 1 (Icc 0 2) t ∧
      0 ≤ liveLayer 2 jet t 2 1 id (first t) 1) ∧
    first 1 = 0 ∧ Tendsto first (𝓝[>] (1 : ℝ)) (𝓝 (-1)) ∧
    ¬ ContinuousAt first 1 ∧ ¬ DifferentiableAt ℝ first 1 ∧
    (∀ ψ slope gain, ¬ LiveRecursion 2 1 jet ψ slope gain 0 2) ∧
    (∀ d, ¬ HasDerivWithinAt first d (Icc 0 2) 1) ∧
    positiveDegree 2 jet (3 / 2) = 1 ∧ jet 1 (3 / 2) = 1 / 2 ∧ first (3 / 2) = -1 / 2 :=
  ⟨degree_two, by change (1 : ℝ) ∈ Icc (-1) 1; norm_num, solution, rfl, actual_jet,
    outside, before, after, phases, first_switch, right_limit, jump, no_derivative,
    no_live, no_interval_derivative, strict_witness⟩

end

end Counterexamples.PositiveDegree
