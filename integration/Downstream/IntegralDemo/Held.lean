module

public import IntegralDemo.Model
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A held command and a changing plant input

In this scalar plant the entire physical input is the auxiliary state.
During the first second the auxiliary command is 1/2. At t = 1 the new
command is zero and the physical input continues at 1/2.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.SampledData

namespace IntegralDemo.Held

@[expose] public noncomputable section

def clock := Schedule.periodic 0 1 zero_lt_one

def cmd : ℕ → ℝ × ℝ
  | 0 => (0, 1 / 2)
  | _ + 1 => (0, 0)

def piece : ℕ → ℝ → ℝ × ℝ
  | 0 => fun t ↦ (t ^ 2 / 4, t / 2)
  | _ + 1 => fun t ↦ (t / 2 - 1 / 4, 1 / 2)

theorem tick (n : ℕ) : clock.tick n = n := by simp [clock, Schedule.periodic]

/-- The two closed traces agree at one. Each has its own one-sided derivative. -/
theorem run : IsHeldExecution clock W.system cmd piece := by
  refine ⟨fun n ↦ ?_, ?_, ?_⟩
  · cases n <;> exact ⟨rfl, mem_univ _⟩
  · intro n t _
    rw [dynamics]
    have hd := (hasDerivAt_id' t).div_const 2
    cases n with
    | zero =>
      have h := (((hasDerivAt_id' t).pow 2).div_const 4).prodMk hd
      convert h.hasDerivWithinAt using 1
      · rfl
      · ext <;> dsimp [piece, cmd]
        ring
    | succ n =>
      exact ((hd.sub_const (1 / 4)).prodMk (hasDerivAt_const t (1 / 2 : ℝ))).hasDerivWithinAt
  · intro n
    cases n <;> norm_num [piece, tick]

/-- Check admissibility independently of the projection of the differential equations. -/
theorem admissible (n : ℕ) (t : ℝ) (ht : t ∈ Icc (clock.tick n) (clock.tick (n + 1))) :
    (piece n t).2 ∈ plant.inputs ∧ cmd n ∈ W.inputs id gains 2 (t, piece n t) := by
  change (piece n t).2 ∈ Icc (0 : ℝ) 1 ∧ cmd n ∈ W.inputs id gains 2
    (t, (piece n t).1, (piece n t).2)
  rw [IntegralExtension.inputs, domain]
  simp only [mem_ofPred_eq, mem_prod, mem_singleton_iff, mem_Icc, value]
  cases n <;> norm_num [cmd, piece, tick] at ht ⊢
  · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      by linarith [sq_nonneg t]⟩
  · linarith

def level (t : ℝ) := (clock.stitch piece t).1
def input (t : ℝ) := (clock.stitch piece t).2

/-- HSD-008 supplies both projected equations on each active half-open interval. -/
theorem equations (n : ℕ) {t : ℝ} (ht : t ∈ Ico (clock.tick n) (clock.tick (n + 1))) :
    HasDerivWithinAt level (input t) (Ico (clock.tick n) (clock.tick (n + 1))) t ∧
    HasDerivWithinAt input (cmd n).2 (Ico (clock.tick n) (clock.tick (n + 1))) t := by
  obtain ⟨hx, hz⟩ := run.solution_hold_project n
  constructor
  · simpa [ControlAffineSystem.closedLoop, W, plant, input] using! hx t ht
  · simpa [ControlAffineSystem.closedLoop, W, aux, plant, input, clock.hold_eq cmd ht]
      using! hz t ht

/-- The plant sees the ramp, even though the decision has not changed. -/
theorem first (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
    clock.hold cmd t = (0, 1 / 2) ∧ input t = t / 2 ∧
    HasDerivWithinAt level (t / 2) (Ico 0 1) t ∧ HasDerivWithinAt input (1 / 2) (Ico 0 1) t := by
  have h : t ∈ Ico (clock.tick 0) (clock.tick (0 + 1)) := by simpa [tick]
  have he : input t = t / 2 := by
    rw [input, run.execution.stitch_eq (Ico_subset_Icc_self h)]
    rfl
  exact ⟨clock.hold_eq cmd h, he, by simpa [tick, cmd, he] using equations 0 h⟩

/-- The shared state is read with the new auxiliary decision, starting at t = 1. -/
theorem switch :
    clock.stitch piece 1 = (1 / 4, 1 / 2) ∧ clock.hold cmd 1 = (0, 0) ∧
    HasDerivWithinAt level (1 / 2) (Ico 1 2) 1 ∧ HasDerivWithinAt input 0 (Ico 1 2) 1 := by
  have ht : (1 : ℝ) ∈ Ico (clock.tick 1) (clock.tick (1 + 1)) := by norm_num [tick]
  have he : clock.stitch piece 1 = (1 / 4, 1 / 2) := by
    rw [run.execution.stitch_eq (Ico_subset_Icc_self ht)]
    norm_num [piece]
  refine ⟨he, clock.hold_eq cmd ht, ?_⟩
  simpa [tick, input, he, cmd] using equations 1 ht

end

end IntegralDemo.Held
