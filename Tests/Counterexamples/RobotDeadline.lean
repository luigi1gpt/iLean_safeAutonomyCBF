module

import Examples.RobotDiskHold
import Examples.RobotDiskPolicy
import Examples.RobotDiskPrefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 97, exact cutoff at 60 QP calls

With the same disks, gains, clock, CLF and decision cost, move the robot's
start so that tick 54 is at x = 12. The first 55 commands are zero. Five
forced braking holds then take the system outside the QP feasible region.
All terminating decimals below are exact.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.Learning Examples.RobotDisks

namespace RobotDeadlineCounterexample

noncomputable section

def initial := axis 3.9 1.5
def last := axis 12.86581563048703125 1.329691655990625

theorem screened : ({ O with initial := initial } : Online Unit State Input Bool).InitialOK () :=
  fun j ↦ ⟨show 0 < 2 by decide, axis_levels 3.9 1.5 (O.τ.tick 0)
    (by norm_num) (by norm_num) (by norm_num) j⟩

structure SafePrefix (n : ℕ) (z : State) : Prop where
  forced : ForcedPrefix initial n z
  safe : ∀ r, O.Window () none initial r n →
    ∀ t ∈ Icc (O.τ.tick 0) (O.τ.tick n), Safe (r.x t)

private theorem hold_safe {n : ℕ} {x v a t : ℝ}
    (hx : x ≤ 14) (hv : v ∈ Icc (1 : ℝ) 1.5) (ha : a ∈ Icc (-0.5 : ℝ) 0)
    (ht : t ∈ Icc (O.τ.tick n) (O.τ.tick (n + 1))) :
    Safe (axisHold n x v a t) := by
  have hi : t - O.τ.tick n ≤ 0.1 := by
    have he := ht.2
    rw [tick, Nat.cast_succ] at he
    rw [tick]
    linarith
  have hl := sub_nonneg.mpr ht.1
  have hvd := mul_le_mul_of_nonneg_right hv.2 hl
  have hmin := mul_le_mul_of_nonneg_right ha.1 hl
  have hmax := mul_nonpos_of_nonpos_of_nonneg ha.2 hl
  apply safe_axis
  · linarith [mul_nonpos_of_nonpos_of_nonneg ha.2 (sq_nonneg (t - O.τ.tick n))]
  · exact ⟨by linarith [hv.1], by linarith [hv.2]⟩

private theorem advance {n : ℕ} {x v : ℝ} (h : SafePrefix n (axis x v))
    (a : ℝ) (hx : x ≤ 14) (hv : v ∈ Icc (1 : ℝ) 1.5)
    (ha : a ∈ Icc (-0.5 : ℝ) 0) (hb : a ≤ 15 - x - 2 * v)
    (hc : (a = 0 ∧ v = 1.5) ∨ a = 15 - x - 2 * v) :
    SafePrefix (n + 1) (axis (x + v/10 + a/200) (v + a/10)) := by
  rw [← axisHold_end n x v a]
  have opt := step_optimal (O.τ.tick n) x v a (by linarith)
    ⟨by linarith [hv.1], hv.2⟩ ha hb hc
  refine ⟨h.forced.next opt (axisHold_start n x v a) (axisHold_ode n x v a), ?_⟩
  intro r hr t ht
  have old : O.Window () none initial r n :=
    ⟨hr.start, fun i hi ↦ hr.optimal i (by omega), fun i hi ↦ hr.ode i (by omega)⟩
  rcases le_total t (O.τ.tick n) with ht' | ht'
  · exact h.safe r old t ⟨ht.1, ht'⟩
  have hz := h.forced.2 r old
  have ho := hr.optimal n (Nat.lt_succ_self n)
  rw [hz] at ho
  have hd := hr.ode n (Nat.lt_succ_self n)
  rw [(opt _).mp ho] at hd
  have sel := ControlAffineSystem.constantInput_unique hd (axisHold_ode n x v a)
    (hz.trans (axisHold_start n x v a).symm) (show t ∈ _ from ⟨ht', ht.2⟩)
  rw [sel]
  exact hold_safe hx hv ha ⟨ht', ht.2⟩

theorem coasting (n : ℕ) (hn : n ≤ 55) :
    SafePrefix n (axis (3.9 + 1.5 * (n : ℝ) / 10) 1.5) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zero_div, add_zero]
    refine ⟨ForcedPrefix.zero initial, fun r hr t ht ↦ ?_⟩
    rw [le_antisymm ht.2 ht.1, hr.start]
    exact safe_axis _ _ (by norm_num) (by norm_num)
  | succ n ih =>
    have hle : (n : ℝ) ≤ 54 := by exact_mod_cast (show n ≤ 54 by omega)
    have h := advance (ih (by omega)) 0 (by linarith) (by norm_num)
      (by norm_num) (by linarith) (.inl ⟨rfl, rfl⟩)
    rw [Nat.cast_succ, show (3.9 : ℝ) + 1.5 * (n + 1) / 10 =
      3.9 + 1.5 * n / 10 + 1.5 / 10 + 0 / 200 by ring]
    simpa only [zero_div, add_zero] using h

private theorem braking {x v : ℝ} {n : ℕ} (h : SafePrefix n (axis x v))
    (hx : x ≤ 14) (hv : v ∈ Icc (1 : ℝ) 1.5)
    (ha : 15 - x - 2 * v ∈ Icc (-0.5 : ℝ) 0) {y w : ℝ}
    (hy : x + v / 10 + (15 - x - 2 * v) / 200 = y)
    (hw : v + (15 - x - 2 * v) / 10 = w) : SafePrefix (n+1) (axis y w) :=
  hy ▸ hw ▸ advance h _ hx hv ha le_rfl (.inr rfl)

theorem sixty : SafePrefix 60 last := by
  have h55 : SafePrefix 55 (axis 12.15 1.5) := by
    have he : (3.9 : ℝ) + 1.5 * (55 : ℕ) / 10 = 12.15 := by norm_num
    exact he ▸ coasting 55 (by decide)
  have h56 : SafePrefix 56 (axis 12.29925 1.485) := by
    apply braking h55 <;> norm_num
  have h57 : SafePrefix 57 (axis 12.44640375 1.458075) := by
    apply braking h56 <;> norm_num
  have h58 : SafePrefix 58 (axis 12.59039848125 1.421819625) := by
    apply braking h57 <;> norm_num
  have h59 : SafePrefix 59 (axis 12.73041025509375 1.378415851875) := by
    apply braking h58 <;> norm_num
  unfold last
  apply braking h59 <;> norm_num

theorem intersample {r : Trial State Input} (h : O.Window () none initial r 60) :
    ∀ t ∈ Icc (0 : ℝ) 6, Safe (r.x t) := by
  have hs := sixty.safe r h
  norm_num [tick] at hs
  exact fun t ht ↦ hs t ht.1 ht.2

theorem endpoint :
    Safe last ∧ IsGreatest (O.value () false (O.τ.tick 60, last) '' S.inputs)
      (-0.02519894246828125) := by
  refine ⟨safe_axis _ _ (by norm_num) (by norm_num),
    ⟨!₂[0, -0.5], (inputs _).mpr (by norm_num), ?_⟩, ?_⟩
  · rw [last, axis_row _ _ _ (by norm_num)]
    norm_num
  · rintro _ ⟨u, hu, rfl⟩
    rw [last, axis_row _ _ _ (by norm_num)]
    linarith [((inputs u).mp hu).2.1]

theorem failed : ¬ (O.problem () (O.τ.tick 60, last)).IsFeasible := by
  rintro ⟨z, hz⟩
  obtain ⟨hu, hr, _⟩ := Online.feasible_iff.mp hz
  exact (by norm_num : ¬ (0 : ℝ) ≤ -0.02519894246828125)
    ((hr false).trans (endpoint.2.2 ⟨_, hu, rfl⟩))

theorem exact_cutoff (n : ℕ) (hn : 0 < n) : O.HasQPPath () n initial ↔ n ≤ 60 := by
  refine ⟨fun hp ↦ ?_, fun h ↦ (sixty.forced.positive (by decide)).prefix hn h⟩
  by_contra h
  exact sixty.forced.failure failed (hp.prefix (by decide) (by omega))

theorem signed_replay :
    ∃ r, ({ O with initial := initial } : Online Unit State Input Bool).Solves () r ∧
      O.QPLabel () 60 initial r 1 ∧ O.QPLabel () 61 initial r (-1) := by
  obtain ⟨r, h⟩ := sixty.forced.1
  have hs : ({ O with initial := initial } : Online Unit State Input Bool).Solves () r :=
    ⟨screened, h.start, h.optimal, h.ode⟩
  have hp := Online.window_none_iff.mp h
  refine ⟨r, hs, ⟨59, by decide, ?_, .inl ⟨rfl, rfl, _, (hp.optimal 59 (by decide)).1⟩⟩,
    60, by decide, hp, .inr ⟨rfl, ?_⟩⟩
  · exact ⟨hp.start, fun i hi ↦ hp.optimal i (by omega), fun i hi ↦ hp.ode i (by omega)⟩
  · rw [sixty.forced.2 r h]
    exact failed

end

end RobotDeadlineCounterexample
