module

import ILeanSafeAutonomyCBF.Dynamics.ConstantInput
import ILeanSafeAutonomyCBF.Feasibility.FiniteHorizon
import ILeanSafeAutonomyCBF.Synthesis.FeasibilityQP
import all Tests.FeasibilityStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Definition 4.1 with two-second sampling and two different horizons

The same first hold ends at the terminal time for T = 2 and at an actual
decision time for T = 4. Only the sampled auxiliary row is required at
the initial state. The physical solution loses feasibility before the tick.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.SampledData
open FeasibilityStepTests

namespace FeasibilityHorizonTests

noncomputable section

def P4 : OCP ℝ ℝ Unit := { P with T := 4, T_pos := by norm_num }

def D4 : P4.CBFData where
  α := D.α
  classK := D.classK
  ε := D.ε
  ε_pos := D.ε_pos
  form := D.form
  pos := D.pos

def clock : Schedule := Schedule.periodic 0 2 zero_lt_two

theorem same_qp (x : ℝ) : D4.pointwise x = D.pointwise x := rfl

theorem first_optimal (d : ℝ × ℝ) :
    (D4.pointwise P4.initial).IsOptimal d ↔ d = (-1, 1) := by
  have h := D.pointwise_hasUniqueOptimum 1 (InputBox.isCompact_scalar (-1) 0)
    ⟨_, optimal.1⟩ zero_lt_one (fun _ ↦ rfl)
  exact ⟨fun hd ↦ ExistsUnique.unique h hd optimal, fun hd ↦ hd ▸ optimal⟩

/-- The original transition relation describes exactly the actual ODE endpoints. -/
theorem sampled_iff_solution (x z : ℝ) :
    sampled x z ↔ ∃ (d : ℝ × ℝ) (y : ℝ → ℝ), (D4.pointwise x).IsOptimal d ∧
      0 ≤ P4.sys.cbfValue B id x d.1 ∧ y 0 = x ∧
      IsSolutionOn (P4.sys.closedLoop fun _ ↦ d.1) y (Icc 0 2) ∧ y 2 = z := by
  constructor
  · rintro ⟨u, δ, ho, hb, rfl⟩
    exact ⟨(u, δ), fun t ↦ x + t * u, ho, hb, by simp, segment x u 2, rfl⟩
  · rintro ⟨⟨u, δ⟩, y, ho, hb, hi, hy, rfl⟩
    have he := constantInput_unique hy (segment x u 2) (by simpa using hi)
    exact ⟨u, δ, ho, hb, he (right_mem_Icc.mpr zero_lt_two.le)⟩

theorem first_hold :
    P4.sys.cbfValue B id P4.initial (-1) = 0 ∧
    IsSolutionOn (P4.sys.closedLoop fun _ ↦ -1) (fun t ↦ 1 - t) (Icc 0 2) ∧
    sampled P4.initial (-1) :=
  ⟨sample_only.2.1, sample_only.2.2.1, sample_only.2.2.2.1⟩

theorem first_successor (z : ℝ) : sampled P4.initial z ↔ z = -1 := by
  constructor
  · rintro ⟨u, δ, ho, _, rfl⟩
    have hu : u = -1 := congrArg Prod.fst ((first_optimal (u, δ)).mp ho)
    change 1 + 2 * u = -1
    norm_num [hu]
  · rintro rfl
    exact first_hold.2.2

/-- Re-optimization is possible through t = 1, although the held input
violates the auxiliary row at every positive time. -/
theorem during_hold (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) :
    P4.sys.cbfValue B id (1 - t) (-1) = -t ∧
    ((D4.pointwise (1 - t)).IsFeasible ↔ t ≤ 1) := by
  refine ⟨(row (1 - t) (-1)).trans (by linarith), ?_⟩
  rw [same_qp, feasible (show 1 - t ∈ X from sub_le_self _ ht.1), sub_nonneg]

theorem no_decision (z : ℝ) (hz : sampled P4.initial z) :
    ¬ (D4.pointwise z).IsFeasible := by
  rw [(first_successor z).mp hz, same_qp]
  exact sample_only.2.2.2.2.1

/-- There is no scheduled decision after the first hold in the old problem. -/
theorem two_no_next (i : ℕ) : ¬ clock.HasNextSolve P.T i := by
  have ht : P.T = clock.tick 1 := by norm_num [P, clock, Schedule.periodic]
  rw [ht, clock.hasNextSolve_tick_iff (by norm_num [clock, Schedule.periodic])]
  exact Nat.not_lt.mpr (Nat.succ_le_succ (Nat.zero_le _))

/-- The terminal failure coexists with a vacuous finite-horizon obligation. -/
theorem two_terminal :
    clock.tick 1 = P.T ∧ ¬ (D.pointwise (-1)).IsFeasible ∧
    ¬ IsFeasibilityConstraintOn X (fun x ↦ (D.pointwise x).IsFeasible) sampled B ∧
    clock.IsFeasibilityConstraintUntil P.T X (fun x ↦ (D.pointwise x).IsFeasible)
      (fun _ ↦ sampled) B :=
  ⟨by norm_num [P, clock, Schedule.periodic], sample_only.2.2.2.2.1,
    sample_only.2.2.2.2.2, fun i hi ↦ (two_no_next i hi).elim⟩

theorem four_next (i : ℕ) : clock.HasNextSolve P4.T i ↔ i = 0 := by
  have ht : P4.T = clock.tick 2 := by norm_num [P4, clock, Schedule.periodic]
  rw [ht, clock.hasNextSolve_tick_iff (by norm_num [clock, Schedule.periodic])]
  exact Nat.succ_lt_succ_iff.trans Nat.lt_one_iff

theorem second_interval :
    0 < clock.tick 1 ∧ clock.tick 1 = 2 ∧ clock.tick 1 < P4.T ∧
    clock.tick 2 = P4.T ∧ Ico (clock.tick 1) (clock.tick 2) = Ico (2 : ℝ) 4 ∧
    (Ico (clock.tick 1) (clock.tick 2)).Nonempty := by
  have h₁ : clock.tick 1 = 2 := by norm_num [clock, Schedule.periodic]
  have h₂ : clock.tick 2 = 4 := by norm_num [clock, Schedule.periodic]
  rw [h₁, h₂]
  norm_num [P4, nonempty_Ico]

/-- No choice of future states and controls can satisfy the pointwise QPs
on the entire next interval, even before imposing their own dynamics. -/
theorem no_extension {d : ℝ × ℝ} (ho : (D4.pointwise P4.initial).IsOptimal d)
    {y : ℝ → ℝ} (hi : y 0 = P4.initial)
    (hy : IsSolutionOn (P4.sys.closedLoop fun _ ↦ d.1) y (Icc 0 2)) :
    EqOn y (fun t ↦ 1 - t) (Icc 0 2) ∧ y (clock.tick 1) = -1 ∧
    ¬ ∃ (w : ℝ → ℝ) (v : ℝ → ℝ × ℝ), w (clock.tick 1) = y (clock.tick 1) ∧
      ∀ t ∈ Ico (clock.tick 1) (clock.tick 2), (D4.pointwise (w t)).Feasible (v t) := by
  obtain rfl := (first_optimal d).mp ho
  have he := constantInput_unique hy first_hold.2.1 (by rw [hi, sub_zero]; rfl)
  have hz : y (clock.tick 1) = -1 := by
    rw [second_interval.2.1, he (right_mem_Icc.mpr zero_lt_two.le)]
    norm_num
  refine ⟨he, hz, ?_⟩
  rintro ⟨w, v, hw, hv⟩
  have hf := hv _ (left_mem_Ico.mpr (clock.strict (by decide : 1 < 2)))
  rw [hw, hz] at hf
  exact no_decision _ first_hold.2.2 ⟨_, hf⟩

/-- The allowed first hold is nonempty, and every allowed result prevents
even a single feasible decision at the start of the second interval. -/
theorem four_failure :
    clock.HasNextSolve P4.T 0 ∧
    (D4.pointwise P4.initial).IsFeasible ∧ 0 ≤ B P4.initial ∧
    (∃ z, sampled P4.initial z) ∧
    (∀ z, sampled P4.initial z → ¬ (D4.pointwise z).IsFeasible) ∧
    ¬ clock.IsFeasibilityConstraintUntil P4.T X (fun x ↦ (D4.pointwise x).IsFeasible)
      (fun _ ↦ sampled) B := by
  have ht := (four_next 0).mpr rfl
  have hf : (D4.pointwise P4.initial).IsFeasible := ⟨_, optimal.1⟩
  have hb : 0 ≤ B P4.initial := by rw [level]; exact zero_le_one
  refine ⟨ht, hf, hb, ⟨_, first_hold.2.2⟩, no_decision, ?_⟩
  intro h
  exact no_decision _ first_hold.2.2 ((h 0 ht P4.initial le_rfl hf hb).2 _ first_hold.2.2)

/-- The sharp cutoff is the first update. Even a partial second interval
requires a decision at t = 2. Below the cutoff there is no successor check. -/
theorem cutoff (T : ℝ) :
    clock.IsFeasibilityConstraintUntil T X (fun x ↦ (D.pointwise x).IsFeasible)
      (fun _ ↦ sampled) B ↔ T ≤ 2 := by
  rw [clock.isFeasibilityConstraintUntil_const_iff]
  constructor
  · intro h
    by_contra! ht
    have h₀ : clock.HasNextSolve T 0 := by
      norm_num [Schedule.HasNextSolve, clock, Schedule.periodic, ht]
    exact sample_only.2.2.2.2.2 (h ⟨0, h₀⟩)
  · rintro ht ⟨i, hi⟩
    have hn : ¬ clock.HasNextSolve P.T i := two_no_next i
    exact (hn ⟨hi.1, hi.2.trans_le ht⟩).elim

end

end FeasibilityHorizonTests
