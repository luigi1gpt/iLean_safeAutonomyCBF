module

import ILeanSafeAutonomyCBF
import all IntegralDemo.GapMarginPath
import all IntegralDemo.GapMarginDecision
import all IntegralDemo.GapMargin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Independent ACC client with a physical disturbance switch

At 50 ms the range disturbance drops from zero to -1 and the acceleration
disturbance rises to 1/10. At unit gain the new optimum 2.9 keeps the
speed at one. No later switch changes the disturbance. The same client
checks the smooth hold and the old shared-rate example independently.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.EventDriven
open SafeAutonomyCBF.EventDriven.Gap SafeAutonomyCBF.SampledData
open IntegralDemo.GapMargin

namespace IntegralDemo.GapNoise

noncomputable section

def D : GapReset.Data := ⟨1, one_pos, 2, 1, 0, 0, 1, 0, fun _ ↦ 3, A.drag⟩
def noise : GapReset.Noise := ⟨1/10, -1, 1, 0⟩
def post : Gap.Model := { A with h₁ := 1/10, h₂ := -1 }
def level : ℝ := 5 + 1/20
def constantGap (_ : ℝ) : Reading := ⟨1, level, 0, 0, 0⟩

/-- The new force has not yet been chosen in the first equality. -/
theorem transition :
    D.resampledModel noise 0 3 = post ∧
    D.resampledReading noise 0 3 (29/10) level = constantGap (clock.tick 1) ∧
    post.rate (constantGap (clock.tick 1)) = A.rate (steady (clock.tick 1)) + (-1) := by
  have h : D.resample noise 0 3 = (1/10, -1) := by
    rw [D.resample_eq]
    norm_num [D, A, noise, GapReset.Data.withNoise, GapReset.update, GapReset.Data.sample]
  unfold GapReset.Data.resampledModel GapReset.Data.resampledReading
  rw [h]
  norm_num [D, noise, post, A, GapReset.Data.withNoise,
    GapReset.Data.sample, constantGap, steady, Model.rate]

def nextQ : Decision :=
  { stage (1/20) (29/10) with
    A := post
    minimum := (stage (1/20) (29/10)).minimum }

theorem after_run (T : Set ℝ) : Follows post (29/10) constantGap T := by
  constructor <;> intro t _ <;> norm_num [constantGap, post, A, Model.speedDrift] <;>
    exact (hasDerivAt_const t _).hasDerivWithinAt

theorem after_reserve {u : ℝ} (hu : u = 3 ∨ u = 29/10) :
    nextQ.WindowReserve u 1 level 0 0 := by
  rcases hu with rfl | rfl <;> constructor <;>
    norm_num [nextQ, stage, post, A, box, level, max_def, min_def]

theorem after_opt {u : ℝ} (hu : u = 3 ∨ u = 29/10) :
    (nextQ.limited u 1).IsOptimal (29/10, 0) := by
  refine nextQ.limited_optimal ?_ ?_
  · refine ⟨⟨?_, by norm_num [nextQ, Decision.qp, stage, box]⟩, fun z _ ↦ ?_⟩
    · rw [Decision.hard_iff, nextQ.minimum.robust_iff]
      norm_num [nextQ, stage, post, A, box, Box.corner, Reading.gap, Model.row,
        Model.second, Model.rate]
    · norm_num [PointProblem.cost, nextQ, stage, Decision.qp, post, A]
      positivity
  · rcases hu with rfl | rfl <;> norm_num

theorem reset_inside :
    GapReset.Inside ((constantGap (clock.tick 1)).r, (constantGap (clock.tick 1)).d)
      nextQ.B.ν nextQ.B.μ := by
  have hr := D.resampled_restart noise 0 (η := 1/20) (after_opt (.inl rfl)).1
    (by norm_num) (by norm_num [nextQ, stage, box]) (by norm_num)
    (by norm_num [D, noise, nextQ, stage, box])
  rw [← transition.2.1]
  exact hr.1

def afterBudget (a b u : ℝ) : HoldBudget nextQ.B constantGap a b u 1 (29/10) where
  L _ := 0
  base := 0
  gain := 0
  gain_nonneg := le_rfl
  accel := by norm_num [constantGap]
  slack := by norm_num [nextQ, stage, box]
  rate := by norm_num [nextQ, stage, box, constantGap]
  growth _ := le_rfl
  change _ _ _ := by simp [constantGap]
  budget i _ := by
    cases i <;> norm_num [nextQ, stage, box, Box.radius, Box.signal, constantGap, level]
  buffer := by norm_num [nextQ, stage, box]

def program : ℕ → Decision
  | 0 => stage 0 3
  | _ + 1 => nextQ

def trace : ℕ → ℝ → Reading
  | 0 => steady
  | _ + 1 => constantGap

def rateAt : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 1
  | _ + 1 => fun _ ↦ 0

def choice : ℕ → ℝ × ℝ
  | 0 => (3, 0)
  | _ + 1 => (29/10, 0)

def previous : ℕ → ℝ
  | 0 => 3
  | i + 1 => (choice i).1

def radiusAt : ℕ → ℝ
  | 0 => 1/2
  | _ + 1 => 1

def loss : ℕ → ℝ
  | 0 => 1
  | _ + 1 => 0

def clearance (t : ℝ) : ℝ := 5 + min t (1/20)

theorem zero_tick : clock.tick 0 = 0 := by norm_num [clock, Schedule.periodic]

theorem after (i : ℕ) {t : ℝ} (h : clock.tick (i+1) ≤ t) : clearance t = level := by
  rw [period] at h
  rw [clearance, min_eq_right (by linarith [tick_nonneg i])]
  rfl

theorem old_choice (i : ℕ) : previous (i+1) = 3 ∨ previous (i+1) = 29/10 := by
  cases i <;> simp [previous, choice]

theorem execute_noise (N : ℕ) :
    JumpExecution clock program previous radiusAt trace choice clearance rateAt
      (fun i ↦ -loss i) N := by
  constructor
  · intro i _
    refine ⟨0, ?_⟩
    cases i with
    | zero =>
      rw [zero_tick, show clearance 0 = 5 + 0 by norm_num [clearance]]
      exact stage_reserve 0 3
    | succ i =>
      rw [after i le_rfl]
      exact after_reserve (old_choice i)
  · intro i _ _
    cases i with
    | zero => exact cruise_opt le_rfl
    | succ i => exact after_opt (old_choice i)
  · intro i _ _
    cases i with
    | zero =>
      rw [period, zero_tick]
      exact ⟨steady_run _, ⟨steadyBudget 0⟩⟩
    | succ i => exact ⟨after_run _, ⟨afterBudget _ _ _⟩⟩
  · intro i _ t ht
    cases i with
    | zero =>
      have h := ht.2
      rw [period, zero_tick, zero_add] at h
      norm_num [trace, steady, Reading.gap, clearance, min_eq_left h, program, stage, A,
        Model.rate, rateAt]
    | succ i =>
      rw [after i ht.1]
      norm_num [trace, constantGap, Reading.gap, program, nextQ, post, A, Model.rate, rateAt]
  · exact fun _ _ ↦ rfl
  · intro i _
    cases i <;> norm_num [rateAt, loss]

theorem predict (i : ℕ) :
    loss i ≤ Real.exp (-(clock.tick (i+1) - clock.tick i)) *
      (rateAt i (clock.tick i) + clearance (clock.tick i)) := by
  rw [period, add_sub_cancel_left]
  cases i with
  | zero =>
    rw [zero_tick]
    norm_num [rateAt, clearance, loss]
    linarith [Real.add_one_le_exp (-(1/20))]
  | succ i =>
    rw [after i le_rfl]
    exact mul_nonneg (Real.exp_pos _).le (by norm_num [rateAt, level])

theorem certified (N : ℕ) :
    JumpExecution.Certified clock program previous radiusAt trace choice clearance rateAt N :=
  (execute_noise N).of_jump_bound (by norm_num [zero_tick, clearance])
    (by norm_num [zero_tick, rateAt, clearance]) loss (fun _ _ ↦ le_rfl) (fun i _ ↦ predict i)

theorem thirty_seconds_with_jump :
    (∀ i ≤ 600, ((program i).limited (previous i) (radiusAt i)).HasUniqueOptimum) ∧
    (∀ i < 600, ((program i).limited (previous i) (radiusAt i)).IsOptimal (choice i)) ∧
    (∀ t ∈ Icc (0 : ℝ) 30, 0 ≤ clearance t) ∧
    0 ≤ rateAt 0 (clock.tick 1) + clearance (clock.tick 1) ∧
    0 ≤ rateAt 1 (clock.tick 1) + clearance (clock.tick 1) := by
  have C := certified 600
  have h := C.safe
  rw [zero_tick, show clock.tick 600 = 30 by norm_num [clock, Schedule.periodic]] at h
  exact ⟨fun i hi ↦ (C.feasible i hi).2, C.optimal, h,
    (C.segment 0 (by decide) _ (right_mem_Icc.mpr (clock.strict (by decide : 0 < 1)).le)).2,
    (C.tick 1 (by decide)).2⟩

/-- A real constant-speed solution of (7.33) on each closed segment.
The shared physical distance has a corner at the first tick. -/
theorem physical (i : ℕ) {t : ℝ} (ht : t ∈ Icc (clock.tick i) (clock.tick (i+1))) :
    let n : GapReset.Noise := if i = 0 then ⟨0, 0, 1, 0⟩ else noise
    HasDerivWithinAt (fun _ : ℝ ↦ (1 : ℝ))
      (n.σ₁ + n.σ₃ / D.mass * (choice i).1 - D.realForce 1 / D.mass)
      (Icc (clock.tick i) (clock.tick (i+1))) t ∧
    HasDerivWithinAt clearance (n.σ₂ + D.vp - 1)
      (Icc (clock.tick i) (clock.tick (i+1))) t := by
  have E := execute_noise (i+1)
  obtain ⟨run, _⟩ := E.hold i i.lt_succ_self ((certified (i+1)).optimal i i.lt_succ_self)
  have hq : HasDerivWithinAt clearance (rateAt i t)
      (Icc (clock.tick i) (clock.tick (i+1))) t := by
    rw [← (E.physical i i.lt_succ_self t ht).2]
    exact (run.gap_deriv ht).congr (fun s hs ↦ (E.physical i i.lt_succ_self s hs).1.symm)
      (E.physical i i.lt_succ_self t ht).1.symm
  cases i <;> norm_num [choice, D, noise, rateAt] at hq ⊢ <;>
    exact ⟨(hasDerivAt_const t _).hasDerivWithinAt, hq⟩

/-- The zero-jump embedding is checked against an existing 600-hold client. -/
theorem shared_rate_regression :
    JumpExecution.Certified clock (Q 599) (old 599) (radius 599) (obs 599)
      (decision 599) (gap 599) (fun _ ↦ rate 599) 600 := by
  obtain ⟨hg, hp⟩ := initial 599
  have E := execute 599
  apply (E.no_jump.recursive_iff hg hp).mpr
  intro i hi
  have h := (E.recursive hg hp).2.2 (clock.tick (i+1))
    ⟨clock.strict.monotone (Nat.zero_le _), clock.strict.monotone hi⟩
  exact neg_nonpos.mpr h.2

/-- The regular route builds its guard from derivative bounds. -/
def firstGuard : Guard (stage 0 3).B steady (Icc 0 (1/20)) :=
  (steady_run _).guard _ (fun _ ↦ 0) (fun c ↦ match c with
    | .distance => 1
    | _ => 0)
    (fun t _ ↦ (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt)
    (fun i ↦ by cases i <;> norm_num)
    (fun t _ i ↦ by cases i <;> norm_num [monitorSlope, A, Model.speedDrift, steady])
    (fun i ↦ by cases i <;> norm_num [Box.signal, Box.radius, steady, stage, box])

theorem regular_hold :
    ContinuousOn (pathRate (fun _ ↦ 0) (fun _ ↦ 1) 2) (Icc 0 (1/20)) ∧
    ∀ t ∈ Icc (0 : ℝ) (1/20), 0 ≤ (steady t).gap ∧ 0 ≤ A.rate (steady t) + (steady t).gap := by
  have h : RegularRate (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
      (Icc 0 (1/20)) 0 0 := by
    constructor
    · exact fun t _ ↦ (hasDerivAt_const t _).hasDerivWithinAt
    · exact fun t _ ↦ (hasDerivAt_const t _).hasDerivWithinAt
    · simp
    · simp
  exact ⟨h.continuous 2, Decision.safe_hold (Q := stage 0 3) firstGuard (steady_run _)
    (stage_opt (a := 0) (r := 3) le_rfl (by norm_num)).1.1
    (by norm_num [steady, Reading.gap])
    (by norm_num [stage, steady, Reading.gap, Model.rate, A])⟩

end

end IntegralDemo.GapNoise
