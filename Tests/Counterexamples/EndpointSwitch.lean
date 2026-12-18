module

import ILeanSafeAutonomyCBF.Feasibility.Endpoint
import ILeanSafeAutonomyCBF.Synthesis.HeldFeasibility
import all Tests.FeasibilityStep
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.NormNum

/-! # Counterexample 75. The feasible state at a switch and the new input

For the bounded integrator the state is zero for one second. At the
switch the command changes from 0 to −1. The state has a feasible input
at that instant, although the newly applied input violates the row.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.SampledData
open FeasibilityStepTests

namespace Counterexamples.EndpointSwitch

noncomputable section

def clock := Schedule.periodic 0 1 zero_lt_one

theorem tick (n : ℕ) : clock.tick n = (n : ℝ) := by simp [clock, Schedule.periodic]

def command : ℕ → ℝ
  | 0 => 0
  | _ + 1 => -1

def pieces : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 0
  | _ + 1 => fun t ↦ 1 - t

def y := clock.stitch pieces

def v := clock.hold command

theorem held : IsHeldExecution clock P.sys command pieces := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    apply InputBox.mem_scalar.mpr
    cases n <;> norm_num [command]
  · intro n t _
    change HasDerivWithinAt (pieces n) (0 + command n) _ t
    rw [zero_add]
    cases n with
    | zero => exact hasDerivWithinAt_const _ _ 0
    | succ => exact ((hasDerivAt_id' t).const_sub 1).hasDerivWithinAt
  · intro n
    cases n with
    | zero => simp [pieces, tick]
    | succ => rfl

theorem state {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : y t = 0 := by
  exact held.execution.stitch_eq (n := 0) (by simpa [tick] using ht)

theorem first {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : v t = 0 := by
  exact clock.hold_eq command (n := 0) (by simpa [tick] using ht)

theorem domain (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : y t ∈ X := by
  rw [state ht]
  exact zero_le_one

/-- P2-03 also certifies the closed segment with its own fixed command. -/
theorem certified_first : P.sys.IsCertifiedHoldOn B id X 0 1 0 y := by
  have h := held.certifiedHoldOn (B := B) (αf := id) (X := X) 0
    (fun _ _ ↦ zero_le_one) (fun t _ ↦ by norm_num [row, pieces, command])
  simpa [tick, command, y] using h

theorem active (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
    v t ∈ P.sys.safeInputs P.b D.α (y t) ∧
    P.sys.feasibilityResidual P.b D.α 0 id (y t) (v t) = 0 := by
  rw [first ht, state (Ico_subset_Icc_self ht)]
  refine ⟨⟨corner.1, ?_⟩, ?_⟩
  · change 0 ≤ B 0
    rw [level, id_eq]
  · change P.sys.cbfValue B id 0 0 - B 0 = 0
    rw [row, level]
    norm_num

theorem actual : IsSolutionOn (P.sys.closedLoop fun p ↦ v p.1) y (Ico 0 1) := by
  simpa [tick, y, v] using held.solution_hold 0

theorem left : ContinuousWithinAt y (Ico 0 1) 1 := by
  have h : ContinuousOn y (Icc 0 1) := by
    simpa [tick, y] using held.execution.continuousOn_prefix 0
  exact (h 1 (right_mem_Icc.mpr zero_le_one)).mono Ico_subset_Icc_self

theorem next_command : v 1 = -1 := by
  simpa [tick, command, v] using clock.hold_tick command 1

/-- The ODE with the actual signal does not extend to the closed interval. -/
theorem not_closed : ¬ IsSolutionOn (P.sys.closedLoop fun p ↦ v p.1) y (Icc 0 1) := by
  intro h
  have ht := right_mem_Icc.mpr (show (0 : ℝ) ≤ 1 from zero_le_one)
  have hu := uniqueDiffOn_Icc zero_lt_one 1 ht
  have he := ((certified_first.solution 1 ht).derivWithin hu).symm.trans
    ((h 1 ht).derivWithin hu)
  change (0 : ℝ) + 0 = 0 + v 1 at he
  norm_num [next_command] at he

theorem switch :
    v 1 ∈ P.sys.inputs ∧ P.sys.cbfValue P.b D.α (y 1) (v 1) = -1 ∧
    v 1 ∉ P.sys.safeInputs P.b D.α (y 1) := by
  rw [next_command, state (right_mem_Icc.mpr zero_le_one)]
  have h : P.sys.cbfValue P.b D.α 0 (-1) = -1 := by
    change Examples.SingleIntegrator.integrator.cbfValue id id 0 (-1) = -1
    rw [Examples.SingleIntegrator.value, add_zero]
  exact ⟨held.inputs 1, h, fun hm ↦ neg_one_lt_zero.not_ge (h ▸ hm.2)⟩

theorem negative {x : ℝ} (hn : x < 0) : ¬ (P.sys.safeInputs P.b D.α x).Nonempty := by
  rw [corner.feasible_iff (show x ∈ X from hn.le.trans zero_le_one)]
  change ¬ 0 ≤ B x
  rw [level]
  exact hn.not_ge

theorem loss (t : ℝ) (ht : t ∈ Ioc (1 : ℝ) 2) :
    y t < 0 ∧ ¬ (P.sys.safeInputs P.b D.α (y t)).Nonempty := by
  have he : y t = 1 - t := by
    exact held.execution.stitch_eq (n := 1) (by
      simpa [tick] using (Ioc_subset_Icc_self ht))
  have hn : y t < 0 := he.trans_lt (sub_neg.mpr ht.1)
  exact ⟨hn, negative hn⟩

/-- Dynamic proof with the auxiliary row reconstructed only on [0,1). -/
theorem comparison : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ B (y t) ∧ 0 ∈ P.sys.safeInputs P.b D.α (y t) := by
  refine barrier_of_values_Ico (αf := id) corner.1 actual left ?_ ?_ (fun _ h ↦ h.le)
    (fun t ht ↦ (active t ht).1.2) (fun t ht ↦ (active t ht).2.ge)
  · change 0 ≤ B (y 0)
    rw [level, state (left_mem_Icc.mpr zero_le_one)]
    exact le_rfl
  · change ContDiff ℝ 1 B
    rw [level]
    exact contDiff_id

/-- Use only the membership information strictly before the switch. -/
theorem terminal :
    0 ≤ B (y 1) ∧ 0 ∈ P.sys.safeInputs P.b D.α (y 1) := by
  refine corner.endpoint_of_nonempty_Ico (β := D.α) (y := y) zero_lt_one
    (fun t ht ↦ domain t (Ico_subset_Icc_self ht)) ?_ (fun t ht ↦ ⟨v t, (active t ht).1⟩)
  change ContinuousWithinAt (B ∘ y) (Ico 0 1) 1
  rw [level, Function.id_comp]
  exact left

theorem counterexample75 :
    IsHeldExecution clock P.sys command pieces ∧
    IsSolutionOn (P.sys.closedLoop fun p ↦ v p.1) y (Ico 0 1) ∧
    ContinuousWithinAt y (Ico 0 1) 1 ∧
    (∀ t ∈ Ico (0 : ℝ) 1, v t ∈ P.sys.safeInputs P.b D.α (y t) ∧
      P.sys.feasibilityResidual P.b D.α 0 id (y t) (v t) = 0) ∧
    y 1 = 0 ∧ 0 ∈ P.sys.safeInputs P.b D.α (y 1) ∧ (D.pointwise (y 1)).IsFeasible ∧
    v 1 = -1 ∧ v 1 ∈ P.sys.inputs ∧ P.sys.cbfValue P.b D.α (y 1) (v 1) = -1 ∧
    v 1 ∉ P.sys.safeInputs P.b D.α (y 1) ∧
    ¬ IsSolutionOn (P.sys.closedLoop fun p ↦ v p.1) y (Icc 0 1) ∧
    ∀ t ∈ Ioc (1 : ℝ) 2, y t < 0 ∧ ¬ (P.sys.safeInputs P.b D.α (y t)).Nonempty := by
  exact ⟨held, actual, left, active, state (right_mem_Icc.mpr zero_le_one), terminal.2,
    (D.pointwise_isFeasible_iff _).mpr ⟨0, terminal.2⟩, next_command, switch.1, switch.2.1,
    switch.2.2, not_closed, loss⟩

/-! ## Two boundary tests for the passage to the endpoint -/

/-- The same trace up to time one, with only the endpoint changed on [0,1]. -/
def jump (t : ℝ) : ℝ := if t < 1 then y t else -1

theorem jump_agrees (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : jump t = y t := ite_eq_left ht.2

theorem jump_solution : IsSolutionOn (P.sys.closedLoop fun p ↦ v p.1) jump (Ico 0 1) := by
  intro t ht
  rw [jump_agrees t ht]
  exact (actual t ht).congr jump_agrees (jump_agrees t ht)

theorem jump_active (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
    v t ∈ P.sys.safeInputs P.b D.α (jump t) ∧
    P.sys.feasibilityResidual P.b D.α 0 id (jump t) (v t) = 0 := by
  rw [jump_agrees t ht]
  exact active t ht

theorem jump_failure : jump 1 ∈ X ∧ ¬ (P.sys.safeInputs P.b D.α (jump 1)).Nonempty := by
  have hn : jump 1 < 0 := by norm_num [jump]
  exact ⟨hn.le.trans zero_le_one, negative hn⟩

/-- Even a solution on the half-open interval needs a condition linking
its prescribed terminal value to the values along the interval. -/
theorem jump_discontinuous : ¬ ContinuousWithinAt (B ∘ jump) (Ico 0 1) 1 := by
  intro h
  have hX : ∀ t ∈ Ico (0 : ℝ) 1, jump t ∈ X := by
    intro t ht
    rw [jump_agrees t ht]
    exact domain t (Ico_subset_Icc_self ht)
  have he := corner.endpoint_of_nonempty_Ico (β := D.α) (y := jump) zero_lt_one hX h
    (fun t ht ↦ ⟨v t, (jump_active t ht).1⟩)
  exact jump_failure.2 ⟨0, he.2⟩

/-- A singleton needs an initial certificate. Continuity and the empty
half-open universal alone carry no information. -/
theorem zero_duration :
    ContinuousWithinAt (B ∘ fun _ : ℝ ↦ -1) (Ico 1 1) 1 ∧
    (∀ _t ∈ Ico (1 : ℝ) 1, (P.sys.safeInputs P.b D.α (-1)).Nonempty) ∧
    ¬ (P.sys.safeInputs P.b D.α (-1)).Nonempty := by
  exact ⟨continuousWithinAt_const, fun _ ht ↦ (ht.2.not_ge ht.1).elim, negative neg_one_lt_zero⟩

end

end Counterexamples.EndpointSwitch
