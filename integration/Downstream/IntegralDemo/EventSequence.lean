module

import ILeanSafeAutonomyCBF
import Mathlib.Tactic.Linarith

/-! # A repeating first contact and a last hold with no successor

A scalar integrator uses the unit input until its model displacement
hits 1. One execution repeats this forever. A second execution stops
at the third contact, changes input to zero and keeps a stationary
model and plant. No artificial contact is used on the final ray.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven SafeAutonomyCBF.SampledData

namespace IntegralDemo.EventSequence

noncomputable section

def S : ControlAffineSystem ℝ ℝ where
  f _ := 0
  g _ := ContinuousLinearMap.id ℝ ℝ
  inputs := Icc (-2) 2
  closed_inputs := isClosed_Icc
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def C (a : ℝ) : Cell ℝ Unit where
  c _ := ContinuousLinearMap.id ℝ ℝ
  X := univ
  center := a
  w _ := 1
  v _ := 1
  s _ := 1
  b := id

def R : Envelope Unit := ⟨0, 0, -1, fun _ ↦ 1, fun _ ↦ 1⟩

def τ : Schedule := Schedule.periodic 0 1 zero_lt_one

theorem tick (n : ℕ) : τ.tick n = n := by simp [τ, Schedule.periodic]

theorem next_tick (n : ℕ) : τ.tick (n + 1) = τ.tick n + 1 := by simp [tick]

theorem degree : HasInputDegreeOn (field S) id univ 1 := by
  refine hasInputDegreeOn_field_iff.mpr (hasRelativeDegreeOn_one_iff.mpr
    ⟨univ_nonempty, fun _ _ ↦ differentiableAt_id, ?_⟩)
  intro z _ he
  rw [lieG, fderiv_id] at he
  exact one_ne_zero (DFunLike.congr_fun he 1)

/-- In the cell centered at 3 the comparison term is at least 1.
This tighter bound supports the switch to zero input. -/
theorem bound {a j : ℝ} (hj : j = -1 ∨ (a = 3 ∧ j = 0)) :
    Bound (C a) S id (fun _ ↦ 1) R j := by
  have hcol (p : ℝ × ℝ × ℝ) : (C a).col S 1 p = 1 := by
    simp [Cell.col, C, S, fderiv_id]
  refine ⟨?_, fun p _ _ ↦ (hcol p).ge, fun p _ _ ↦ (hcol p).le⟩
  intro p hp
  have he : -1 ≤ p.2.1 := (abs_le.mp (hp.2.1 ())).1
  have hv : -1 ≤ p.2.2 := (abs_le.mp (hp.2.2.2 ())).1
  have hy : a - 1 ≤ p.1 := (hp.1.2 ()).1
  have hk : 0 ≤ p.1 + p.2.1 := hp.2.2.1
  simp [Cell.base, Cell.drift, Cell.comparison, Cell.noise, C, S, fderiv_id]
  rcases hj with rfl | ⟨rfl, rfl⟩ <;> linarith

theorem cmd (u : ℝ) : command (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ u) = u := by
  simp [command]

def M (x : ℝ → ℝ) (a u : ℝ) := observe (C a).c (field S) S x x u a
    (C a).w (C a).v (C a).s

theorem inside {x : ℝ → ℝ} {a t : ℝ} (u : ℝ) (h : |x t - x a| < 1) :
    (M x a u).Inside t := by
  simpa [M, Monitor.Inside, observe, C, stateError, errorRate] using h

theorem first {x : ℝ → ℝ} {a b : ℝ} (hb : b = a + 1) (hx : EqOn x id (Icc a b)) :
    FirstAfter (M x a 1).Hit a b := by
  have hab : a < b := by linarith
  have ha : x a = a := hx (left_mem_Icc.mpr hab.le)
  refine ⟨hab, Or.inr (Or.inr ⟨(), ?_⟩), ?_⟩
  · change |x b - x a| = 1
    rw [ha, hx (right_mem_Icc.mpr hab.le)]
    simp [hb]
  · intro t ht
    apply Monitor.Inside.not_hit
    apply inside
    rw [ha, hx ⟨ht.1.le, ht.2.le⟩, id_eq, abs_of_pos (sub_pos.mpr ht.1)]
    linarith [ht.2]

def stop (t : ℝ) := min t 3

theorem before_stop {n : ℕ} (hn : n < 3) :
    EqOn stop id (Icc (τ.tick n) (τ.tick (n + 1))) := by
  intro t ht
  have h : τ.tick (n + 1) ≤ 3 := by rw [tick]; exact_mod_cast hn
  exact min_eq_left (ht.2.trans h)

theorem after_stop : EqOn stop (fun _ ↦ 3) (Ici (τ.tick 3)) := by
  intro t ht
  exact min_eq_right (show 3 ≤ t by simpa [tick] using ht)

theorem run {x : ℝ → ℝ} {u : ℝ} {T : Set ℝ} (hu : u ∈ S.inputs)
    (hd : ∀ t ∈ T, HasDerivWithinAt x u T t) :
    IsJointRunOn (field S) S (fun _ ↦ command (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ u)) x x T := by
  rw [cmd]
  refine ⟨fun _ _ ↦ hu, ?_, ?_⟩ <;> intro t ht <;>
    change HasDerivWithinAt x (0 + u) _ t <;> rw [zero_add] <;> exact hd t ht

theorem moving {x : ℝ → ℝ} {T : Set ℝ} (hx : EqOn x id T) :
    ∀ t ∈ T, HasDerivWithinAt x 1 T t :=
  fun t ht ↦ (hasDerivAt_id t).hasDerivWithinAt.congr (fun _ hs ↦ hx hs) (hx ht)

theorem stationary :
    ∀ t ∈ Ici (τ.tick 3), HasDerivWithinAt stop 0 (Ici (τ.tick 3)) t :=
  fun t ht ↦ (hasDerivAt_const t (3 : ℝ)).hasDerivWithinAt.congr
    (fun _ hs ↦ after_stop hs) (after_stop ht)

theorem uniform (n : ℕ) : (M id (τ.tick n) 1).Dwell (τ.tick n) (τ.tick (n + 1)) 1 1 := by
  refine ⟨fun _ ↦ ⟨?_, ?_⟩, fun _ ↦ ⟨?_, ?_⟩, fun _ ↦ ⟨?_, ?_⟩⟩
  all_goals first
    | intro t ht
      simp [M, observe, C, stateError, errorRate, sub_nonneg.mpr ht.1,
        abs_of_nonneg (sub_nonneg.mpr ht.1)]
    | simp [M, observe, C, stateError, errorRate]

theorem covers : τ.Covers (Ici (τ.tick 0)) := by
  apply τ.covers_of_tendsto
  apply tendsto_of_uniform_dwell (show (0 : ℝ) < 1 / 1 by norm_num)
  intro n
  exact (uniform n).dwell_le zero_lt_one (first (next_tick n) (fun _ _ ↦ rfl))

def move {x : ℝ → ℝ} (n : ℕ) (hx : EqOn x id (Icc (τ.tick n) (τ.tick (n + 1)))) :
    LowPiece Unit Unit (field S) id x (τ.tick n) (Icc (τ.tick n) (τ.tick (n + 1))) where
  y := x
  A := S
  C := C (τ.tick n)
  α := id
  dir _ := 1
  u _ := 1
  R := R
  j := -1
  D := univ
  out := rfl
  bound := bound (.inl rfl)
  row := by norm_num [R, Robust.robustRow, Robust.signedTerm]
  zero := rfl
  center := (hx (left_mem_Icc.mpr (τ.strict n.lt_succ_self).le)).symm
  degree := degree
  plant _ _ := mem_univ _
  model _ _ := mem_univ _
  run := run (by change (1 : ℝ) ∈ Icc (-2) 2; norm_num) (moving hx)
  velocity := by simp only [field, S]; exact continuousOn_const
  inside := by
    apply inside
    simp

theorem move_hit {x : ℝ → ℝ} (n : ℕ) (hx : EqOn x id (Icc (τ.tick n) (τ.tick (n + 1)))) :
    FirstAfter (move n hx).monitor.Hit (τ.tick n) (τ.tick (n + 1)) := by
  change FirstAfter (M x (τ.tick n)
    (command (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ 1))).Hit _ _
  rw [cmd]
  exact first (next_tick n) hx

theorem reset (x : ℝ → ℝ) (n : ℕ) :
    IsModelReset S S (x (τ.tick n)) (x (τ.tick n)) (x (τ.tick n)) 0 :=
  ⟨rfl, (add_zero _).symm⟩

/-- Each hit is genuine. Divergence supplies the coverage of the ray. -/
theorem forever_moving : ∀ t ∈ Ici (0 : ℝ), 0 ≤ id t := by
  have hs := theorem71_multi (τ := τ) (x := id)
    (fun n ↦ move n (fun _ _ ↦ rfl)) (fun n ↦ move_hit n (fun _ _ ↦ rfl))
    (by simp [tick]) covers
  simpa only [tick, Nat.cast_zero, id_eq] using hs

def rest : LowPiece Unit Unit (field S) id stop (τ.tick 3) (Ici (τ.tick 3)) where
  y := stop
  A := S
  C := C 3
  α := id
  dir _ := 1
  u _ := 0
  R := R
  j := 0
  D := univ
  out := rfl
  bound := bound (.inr ⟨rfl, rfl⟩)
  row := by norm_num [R, Robust.robustRow, Robust.signedTerm]
  zero := rfl
  center := (after_stop le_rfl).symm
  degree := degree
  plant _ _ := mem_univ _
  model _ _ := mem_univ _
  run := run (by change (0 : ℝ) ∈ Icc (-2) 2; norm_num) stationary
  velocity := by simp only [field, S]; exact continuousOn_const
  inside := by
    exact inside (x := stop) (a := τ.tick 3) (t := τ.tick 3)
      (command (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ 0)) (by simp)

theorem no_more (t : ℝ) (ht : t ∈ Ioi (τ.tick 3)) : ¬ rest.monitor.Hit t := by
  apply Monitor.Inside.not_hit
  change (M stop (τ.tick 3)
    (command (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ 0))).Inside t
  apply inside
  rw [after_stop (le_of_lt ht), after_stop le_rfl]
  norm_num

/-- The old velocity at the switch is one. The new command starts the
permanent hold at rest and leaves all three monitor channels interior. -/
theorem stop_after_three : ∀ t ∈ Ici (0 : ℝ), 0 ≤ stop t := by
  have hs := theorem71_tail (τ := τ) (N := 3)
    (fun n hn ↦ ⟨move n (before_stop hn), move_hit n (before_stop hn)⟩)
    (by simp [stop, tick]) rest no_more
  simpa only [tick, Nat.cast_zero, id_eq] using hs

end

end IntegralDemo.EventSequence
