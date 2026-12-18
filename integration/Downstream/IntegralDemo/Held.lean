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

namespace IntegralDemo.Held

@[expose] public noncomputable section

/-- Store the measured state alongside the command. Only the first component
is applied to the physical plant, for one second at a time. -/
def halfDecision (_ : ℕ) (y : ℝ) (d : ℝ × ℝ) : Prop := d = ((1 - y) / 2, y)

private theorem halfStep (n : ℕ) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
    ∃ d r, halfDecision n y d ∧ d.1 ∈ plant.inputs ∧ r (clock.tick n) = y ∧
      IsSolutionOn (plant.closedLoop fun _ ↦ d.1) r
        (Icc (clock.tick n) (clock.tick (n + 1))) ∧ r (clock.tick (n + 1)) ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hs, he⟩ := trajectory (clock.tick n) y ((1 - y) / 2)
  refine ⟨((1 - y) / 2, y), fun t ↦ y + (t - clock.tick n) * ((1 - y) / 2),
    rfl, ?_, he, IsSolutionOn.mono (T := Ici _) hs Icc_subset_Ici_self, ?_⟩
  · change (1 - y) / 2 ∈ Icc (0 : ℝ) 1
    constructor <;> linarith [hy.1, hy.2]
  simp only [tick, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, one_mul, mem_Icc]
  constructor <;> linarith [hy.1, hy.2]

/-- Derive the affine path from the returned execution's own ODE. -/
private theorem affineTrace {a b u : ℝ} {x : ℝ → ℝ}
    (hx : IsSolutionOn (plant.closedLoop fun _ ↦ u) x (Icc a b)) (t : ℝ) (ht : t ∈ Icc a b) :
    x t = x a + (t - a) * u := by
  have hd (s) (hs : s ∈ Icc a b) : HasDerivWithinAt x u (Icc a b) s := by
    simpa [ControlAffineSystem.closedLoop, plant] using hx s hs
  have hl (s : ℝ) : HasDerivWithinAt (fun w ↦ x a + (w - a) * u) u (Icc a b) s := by
    simpa only [one_mul, id_eq] using!
      (((hasDerivWithinAt_id s (Icc a b)).sub_const a).mul_const u).const_add (x a)
  apply le_antisymm
  · exact sub_nonneg.mp (nonneg_of_deriv_nonneg_of_neg_on
      (y := fun s ↦ x a + (s - a) * u - x s) (dy := fun _ ↦ u - u)
      (by simp) (fun s hs ↦ (hl s).sub (hd s hs)) (fun _ _ _ ↦ by simp) t ht)
  exact sub_nonneg.mp (nonneg_of_deriv_nonneg_of_neg_on
    (y := fun s ↦ x s - (x a + (s - a) * u)) (dy := fun _ ↦ u - u)
    (by simp) (fun s hs ↦ (hd s hs).sub (hl s)) (fun _ _ _ ↦ by simp) t ht)

/-- The decision halves the remaining distance to 1. The first two held
inputs differ, and the stitched trajectory stays in the unit interval. -/
theorem halfExecution :
    ∃ (d : ℕ → ℝ × ℝ) (r : ℕ → ℝ → ℝ), r 0 (clock.tick 0) = 0 ∧
      IsHeldExecution clock plant (fun n ↦ (d n).1) r ∧
      (∀ n, halfDecision n (r n (clock.tick n)) (d n)) ∧
      d 0 = (1 / 2, 0) ∧ d 1 = (1 / 4, 1 / 2) ∧
      ∀ t ≥ 0, clock.stitch r t ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨d, r, h₀, run, choices⟩ := exists_heldExecution_of_step clock plant Prod.fst
    halfDecision (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩) halfStep
  have hfirst : d 0 = (1 / 2, 0) := by
    simpa [halfDecision, h₀] using (choices 0).2
  have hn : r 1 (clock.tick 1) = 1 / 2 := by
    rw [← run.execution.join 0, affineTrace (run.execution.solution 0) _
      (right_mem_Icc.mpr (clock.strict (Nat.lt_succ_self 0)).le), h₀, hfirst]
    norm_num [tick]
  refine ⟨d, r, h₀, run, fun n ↦ (choices n).2, hfirst, ?_, ?_⟩
  · have h := (choices 1).2
    norm_num [halfDecision, hn] at h
    exact h
  have cov := clock.covers_of_tendsto (Schedule.periodic_tendsto 0 1 zero_lt_one)
  rw [tick, Nat.cast_zero] at cov
  refine run.execution.safe_of_step cov (choices 0).1 ?_
  intro i hi s hs
  rw [affineTrace (run.execution.solution i) s hs]
  have hu : 0 ≤ (d i).1 := (run.inputs i).1
  have hlast := (choices (i + 1)).1.2
  rw [← run.execution.join i, affineTrace (run.execution.solution i) _
    (right_mem_Icc.mpr (clock.strict (Nat.lt_succ_self i)).le)] at hlast
  exact ⟨add_nonneg hi.1 (mul_nonneg (sub_nonneg.mpr hs.1) hu),
    le_trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (sub_le_sub hs.2 le_rfl) hu)) hlast⟩

end

end IntegralDemo.Held
