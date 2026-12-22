module

import Examples.RobotDiskPolicy
import Examples.RobotDiskPrefix
import ILeanSafeAutonomyCBF.Feasibility.HighOrder
import all Tests.Counterexamples.RobotDeadline
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 104. Late failures of actual two-disk replays

Start with the certified 60 holds of counterexample 97. Delete the first
coasting hold and reset the clock. Conversely, prepend that same hold to
any shifted replay. All shifted 59-hold windows therefore reach the same
safe endpoint, where the next QP is infeasible.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.Learning Examples.RobotDisks
open RobotDeadlineCounterexample (last sixty failed coasting)

namespace RobotStoppingCounterexample

noncomputable section

abbrev initial := RobotDeadlineCounterexample.initial

def shifted := axis 4.05 1.5

theorem safe_initial : Safe initial := safe_axis _ _ (by norm_num) (by norm_num)

theorem safe_shifted : Safe shifted := safe_axis _ _ (by norm_num) (by norm_num)

theorem screened_initial :
    ({ O with initial := initial } : Online Unit State Input Bool).InitialOK () :=
  RobotDeadlineCounterexample.screened

theorem screened_shifted :
    ({ O with initial := shifted } : Online Unit State Input Bool).InitialOK () :=
  fun j ↦ ⟨show 0 < 2 by decide, axis_levels 4.05 1.5 (O.τ.tick 0)
    (by norm_num) (by norm_num) (by norm_num) j⟩

theorem first_hold : ForcedPrefix initial 1 shifted := by
  have he : (3.9 : ℝ) + 1.5 * (1 : ℕ) / 10 = 4.05 := by norm_num
  unfold shifted
  exact he ▸ (coasting 1 (by decide)).forced

private theorem verdict {x : State} {n : ℕ} (hp : ForcedPrefix x n last)
    (hf : ¬ (O.problem () (O.τ.tick n, last)).IsFeasible) :
    O.feedbackLabel () (n + 1) none x (-1) (n + 1) := by
  obtain ⟨r, hr⟩ := hp.1
  exact ⟨n, Nat.lt_succ_self n, rfl, r, hr.start, hr.optimal, hr.ode, .inr ⟨rfl, by
    rw [hp.2 r hr]
    exact hf⟩⟩

theorem negative61 : O.feedbackLabel () 61 none initial (-1) 61 :=
  verdict sixty.forced failed

/-- Both physical rows are autonomous. The change of origin preserves
the whole feasible set, not just the trajectory's chosen decision. -/
private theorem feasible_time (s t : ℝ) (y : State) (z : Input × ℝ) :
    (O.problem () (s, y)).Feasible z ↔ (O.problem () (t, y)).Feasible z := by
  have same (j : Bool) : O.value () j (s, y) z.1 = O.value () j (t, y) z.1 := by
    change S.hocbfValue (b j ∘ Prod.snd) (O.gain () j) (1 + 1) (s, y) z.1 =
      S.hocbfValue (b j ∘ Prod.snd) (O.gain () j) (1 + 1) (t, y) z.1
    rw [S.hocbfValue_eq_cbfValue_last, S.hocbfValue_eq_cbfValue_last]
  simp only [Online.feasible_iff, same]

/-- Normalize the objective before transporting optimality. Keeping the
two time indices out of the cost comparison avoids reducing the entire
HOCBF problem during kernel replay. -/
private theorem cost_at (s : ℝ) (y : State) (z : Input × ℝ) :
    (O.problem () (s, y)).cost z = O.C ‖z.1‖ + O.weight * z.2 ^ 2 := rfl

private theorem transfer {A B : PointProblem Input} {z : Input × ℝ}
    (hf : ∀ w, A.Feasible w ↔ B.Feasible w) (hc : ∀ w, A.cost w = B.cost w)
    (h : A.IsOptimal z) : B.IsOptimal z := by
  refine ⟨(hf z).mp h.1, fun w hw ↦ ?_⟩
  rw [← hc, ← hc]
  exact h.2 w ((hf w).mpr hw)

private theorem optimal_time {s t : ℝ} {y : State} {z : Input × ℝ}
    (h : (O.problem () (s, y)).IsOptimal z) : (O.problem () (t, y)).IsOptimal z :=
  transfer (feasible_time s t y) (fun w ↦ (cost_at s y w).trans (cost_at t y w).symm) h

private theorem moved {x y : ℝ → State} {u : Input} {i j : ℕ} (c : ℝ)
    (h : IsSolutionOn (O.S.closedLoop fun _ ↦ u) x (Icc (O.τ.tick i) (O.τ.tick (i + 1))))
    (hc : c + O.τ.tick j = O.τ.tick i)
    (he : ∀ t ∈ Icc (O.τ.tick j) (O.τ.tick (j + 1)), y t = x (c + t)) :
    IsSolutionOn (O.S.closedLoop fun _ ↦ u) y (Icc (O.τ.tick j) (O.τ.tick (j + 1))) := by
  let T := Icc (O.τ.tick j) (O.τ.tick (j + 1))
  have hm : MapsTo (fun t ↦ c + t) T (Icc (O.τ.tick i) (O.τ.tick (i + 1))) := by
    intro t ht
    have hl := ht.1
    have hu := ht.2
    rw [tick] at hl
    rw [tick, Nat.cast_succ] at hu
    rw [tick, tick] at hc
    change c + t ∈ Icc _ _
    rw [tick, tick, Nat.cast_succ]
    constructor <;> linarith
  intro t ht
  have hs : HasDerivWithinAt (fun r ↦ c + r) 1 T t :=
    ((hasDerivAt_id' t).const_add c).hasDerivWithinAt
  have hd := (h _ (hm ht)).scomp t hs hm
  simp only [one_smul, Function.comp_def, ControlAffineSystem.closedLoop] at hd
  rw [he t ht]
  exact hd.congr he (he t ht)

theorem clock (i : ℕ) : 0.1 + O.τ.tick i = O.τ.tick (i + 1) := by
  rw [tick, tick, Nat.cast_succ]
  ring

def dropFirst (r : Trial State Input) : Trial State Input :=
  ⟨fun t ↦ r.x (0.1 + t), fun i ↦ r.z (i + 1)⟩

theorem tail_window {r : Trial State Input} (h : O.Window () none initial r 60) :
    O.Window () none shifted (dropFirst r) 59 where
  start := by
    change r.x (0.1 + O.τ.tick 0) = shifted
    rw [clock]
    exact first_hold.2 r ⟨h.start, fun i hi ↦ h.optimal i (by omega),
      fun i hi ↦ h.ode i (by omega)⟩
  optimal := by
    intro i hi
    change (O.problem () (O.τ.tick i, r.x (0.1 + O.τ.tick i))).IsOptimal (r.z (i + 1))
    rw [clock]
    exact optimal_time (s := O.τ.tick (i + 1)) (h.optimal (i + 1) (by omega))
  ode := fun i hi ↦ moved 0.1 (h.ode (i + 1) (by omega)) (clock i) (fun _ _ ↦ rfl)

/-- The converse translation rules out a different optimal branch
making the final call feasible after shortening the trial. -/
private theorem prepend {r : Trial State Input} (h : O.Window () none shifted r 59) :
    ∃ s, O.Window () none initial s 60 ∧ ∀ t ≥ 0, s.x (0.1 + t) = r.x t := by
  obtain ⟨p, hp⟩ := first_hold.1
  let s : Trial State Input := ⟨fun t ↦ if t ≤ O.τ.tick 1 then p.x t else r.x (-0.1 + t),
    fun i ↦ if i = 0 then p.z 0 else r.z (i - 1)⟩
  have left (t : ℝ) (ht : t ≤ O.τ.tick 1) : s.x t = p.x t := ite_eq_left ht
  have right (t : ℝ) (ht : O.τ.tick 1 ≤ t) : s.x t = r.x (-0.1 + t) := by
    rcases ht.eq_or_lt with rfl | hlt
    · rw [left _ le_rfl, first_hold.2 p hp,
        show -0.1 + O.τ.tick 1 = O.τ.tick 0 by norm_num [tick], h.start]
    · exact ite_eq_right hlt.not_ge
  have shift (i : ℕ) : -0.1 + O.τ.tick (i + 1) = O.τ.tick i := by
    rw [← clock]
    ring
  have cmd (i : ℕ) : s.z (i + 1) = r.z i := by simp [s]
  refine ⟨s, ⟨(left _ (O.τ.strict.monotone (Nat.zero_le 1))).trans hp.start, ?_, ?_⟩, ?_⟩
  · rintro (_ | i) hi
    · rw [left _ (O.τ.strict.monotone (Nat.zero_le 1))]
      exact hp.optimal 0 Nat.zero_lt_one
    · rw [right _ (O.τ.strict.monotone (Nat.succ_pos i)), shift, cmd]
      exact optimal_time (s := O.τ.tick i) (t := O.τ.tick (i + 1)) (y := r.x (O.τ.tick i))
        (h.optimal i (by omega))
  · rintro (_ | i) hi
    · exact moved 0 (hp.ode 0 Nat.zero_lt_one) (zero_add _) fun t ht ↦ by
        rw [left _ ht.2, zero_add]
    · rw [cmd]
      exact moved (-0.1) (h.ode i (by omega)) (shift i) fun t ht ↦
        right t ((O.τ.strict.monotone (Nat.succ_pos i)).trans ht.1)
  · intro t ht
    rw [right _ (by norm_num [tick]; linarith), neg_add_cancel_left]

theorem shifted_holds : ForcedPrefix shifted 59 last := by
  refine ⟨?_, ?_⟩
  · obtain ⟨r, hr⟩ := sixty.forced.1
    exact ⟨dropFirst r, tail_window hr⟩
  · intro r hr
    obtain ⟨s, hs, he⟩ := prepend hr
    rw [← he _ (by norm_num [tick]), clock]
    exact sixty.forced.2 s hs

theorem shifted_safe {r : Trial State Input} (h : O.Window () none shifted r 59) :
    ∀ t ∈ Icc (0 : ℝ) 5.9, Safe (r.x t) := by
  obtain ⟨s, hs, he⟩ := prepend h
  intro t ht
  rw [← he _ ht.1]
  exact RobotDeadlineCounterexample.intersample hs _ ⟨by linarith [ht.1], by linarith [ht.2]⟩

theorem shifted_failure : ¬ (O.problem () (O.τ.tick 59, last)).IsFeasible := by
  rintro ⟨z, hz⟩
  exact failed ⟨z, (feasible_time _ _ _ _).mp hz⟩

theorem negative60 : O.feedbackLabel () 60 none shifted (-1) 60 :=
  verdict shifted_holds shifted_failure

theorem shifted_cutoff (n : ℕ) (hn : 0 < n) : O.HasQPPath () n shifted ↔ n ≤ 59 := by
  refine ⟨fun hp ↦ ?_, fun h ↦ (shifted_holds.positive (by decide)).prefix hn h⟩
  by_contra h
  exact shifted_holds.failure shifted_failure (hp.prefix (by decide) (by omega))

end
end RobotStoppingCounterexample
