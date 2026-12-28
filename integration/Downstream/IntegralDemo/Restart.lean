module

import ILeanSafeAutonomyCBF
import all IntegralDemo.RobustHold
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Restarting the scalar hold with a family of uncertain plant gains

Reuse the exact envelope of the unit integrator from the downstream example.
The plant has gain k in [3/4, 5/4]. The model is unchanged at the reset, but
the command changes from zero to the unique, nonzero event optimum.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven
open IntegralDemo.RobustHold

namespace IntegralDemo.Restart

noncomputable section

def Q : Program ℝ ℝ Unit where
  model := S
  y := 0
  target := 0
  ε := 1
  ε_pos := one_pos
  box := InputBox.scalar (-2) 2
  inputs_eq := by ext v; rw [InputBox.mem_scalar]; rfl
  dir _ := 1
  R := R
  ordered _ := le_rfl
  p := 1
  p_pos := one_pos

def choice : (Unit → ℝ) × ℝ := (fun _ ↦ 1, 0)

theorem physical (v : Unit → ℝ) : command Q.dir v = v () := by
  simp [command, Q, smul_eq_mul]

theorem floor_of_feasible {z : (Unit → ℝ) × ℝ} (h : Q.point.Feasible z) : 1 ≤ z.1 () := by
  have hrow := ((Q.feasible_iff z.1 z.2).mp h).2.1
  simp [Q, R, Envelope.row, Robust.robustRow, Robust.signedTerm] at hrow
  linarith

theorem cost (z : (Unit → ℝ) × ℝ) : Q.point.cost z = z.1 () ^ 2 + z.2 ^ 2 := by
  change ‖command Q.dir z.1‖ ^ 2 + 1 * z.2 ^ 2 = _
  rw [physical, Real.norm_eq_abs, sq_abs, one_mul]

theorem optimum : Q.point.IsOptimal choice := by
  refine ⟨?_, ?_⟩
  · rw [choice, Program.feasible_iff, physical]
    norm_num [Q, R, S, Envelope.row, Robust.robustRow, Robust.signedTerm, clfValue, lieF, lieG]
  intro z hz
  rw [cost, cost]
  change (1 : ℝ) ^ 2 + 0 ^ 2 ≤ _
  nlinarith [floor_of_feasible hz, sq_nonneg z.2]

theorem unique (z : (Unit → ℝ) × ℝ) : Q.point.IsOptimal z ↔ z = choice := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact optimum⟩
  have hle := h.2 choice optimum.1
  rw [cost, cost] at hle
  change _ ≤ (1 : ℝ) ^ 2 + 0 ^ 2 at hle
  have hlow := floor_of_feasible h.1
  have hv : z.1 () = 1 := by nlinarith [sq_nonneg z.2]
  rw [hv] at hle
  exact Prod.ext (funext fun i ↦ show z.1 i = 1 from hv)
    (show z.2 = 0 by nlinarith [sq_nonneg z.2])

def plant (k _x v : ℝ) := k * v
def path (k t : ℝ) := k * t
def trace (k : ℝ) := observe C.c (plant k) S (path k) id 1 0 C.w C.v C.s

theorem reset : IsModelReset S S 0 0 0 0 := ⟨rfl, (zero_add 0).symm⟩

variable {k : ℝ} (hk : k ∈ Icc (3 / 4 : ℝ) (5 / 4))

include hk

theorem offset : |k - 1| ≤ 1 / 4 := by
  rw [abs_le]
  constructor <;> linarith [hk.1, hk.2]

theorem mismatch (u : ℝ) (hu : u ∈ S.inputs) :
    |resetMismatch (plant k) S S 0 0 0 u| ≤ 1 / 2 := by
  have hu' : |u| ≤ 2 := abs_le.mpr hu
  change |(k * u - k * 0) - (u - 0)| ≤ 1 / 2
  rw [mul_zero, sub_zero, sub_zero, ← sub_one_mul, abs_mul]
  exact (mul_le_mul (offset hk) hu' (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem strict (u : ℝ) (hu : u ∈ S.inputs) :
    ∀ i, |C.c i (errorRate (plant k) S 0 0 u)| < C.v i := by
  apply reset.strict_for_inputs (plant k) C.c C.v (fun _ ↦ 1 / 2) 0
    (fun v hv _ ↦ mismatch hk v hv) _ u hu
  intro i
  norm_num [C, S, field, plant]

theorem output : MatchesOutput (plant k) S C.b univ univ 1 := by
  refine ⟨⟨univ_nonempty, one_pos, ?_, ?_, ?_⟩, matched.2⟩
  · intro i hi z _
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    exact differentiableAt_id
  · intro i hi
    exact False.elim ((Nat.not_lt_of_le (Nat.succ_le_succ (Nat.zero_le i))) hi)
  · intro z _
    refine ⟨1, ?_⟩
    simp [rate, chain, C, plant]
    linarith [hk.1]

omit hk in
theorem joint (k : ℝ) :
    IsJointRunOn (plant k) S (fun _ ↦ 1) (path k) id (Icc 0 1) := by
  refine ⟨run.admissible, ?_, run.model⟩
  intro t _
  exact ((hasDerivAt_id' t).const_mul k).hasDerivWithinAt

theorem initial : (trace k).Inside 0 := by
  have hs : IsModelReset S S (path k 0) 0 (id 0) 0 := by simpa [path] using reset
  apply (inside_reset_iff hs (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one)).mpr
  simpa [path] using strict hk 1 (by change (1 : ℝ) ∈ Icc (-2) 2; norm_num)

theorem rate_bound (t : ℝ) : |(trace k).de t ()| ≤ 1 / 4 := by
  simpa [trace, observe, C, S, field, errorRate, plant] using offset hk

theorem contact : FirstAfter (trace k).Hit 0 1 := by
  refine ⟨zero_lt_one, .inr (.inr ⟨(), ?_⟩), ?_⟩
  · change |(1 : ℝ) - 0| = 1
    norm_num
  intro t ht
  apply Monitor.Inside.not_hit
  refine ⟨?_, fun _ ↦ (rate_bound hk t).trans_lt (by change (1 : ℝ) / 4 < 1; norm_num), ?_⟩
  · intro i
    change |k * t - t| < 1
    rw [← sub_one_mul, abs_mul, abs_of_pos ht.1]
    exact (mul_le_mul (offset hk) ht.2.le ht.1.le (by norm_num)).trans_lt (by norm_num)
  · intro i
    change |t - 0| < 1
    rw [sub_zero, abs_of_pos ht.1]
    exact ht.2

/-- Safety and the physical barrier residual through the first event. -/
theorem confirmed (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ path k t ∧ 0 ≤ k + path k t := by
  have h := theorem71_on_hold (x := path k) (y := id) (a := 0) (b := 1)
    extrema tight.ge rfl rfl (output hk) (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _)
    (by simp [C, path]) (by rw [unit_command]; exact joint k)
    continuousOn_const (by rw [unit_command]; exact initial hk)
    (by rw [unit_command]; exact contact hk) t ht
  simpa [C, rate, plant, unit_command] using h

/-- This bound is available before the choice of command or the value of k. -/
def G (_u : ℝ) (_i : Unit) : ℝ := 1 / 2

theorem certifies : Q.Certifies C (plant k) G := by
  apply Q.certifies_of_reset reset 0
  intro u hu i
  have hbox : command Q.dir u ∈ S.inputs := by
    change command Q.dir u ∈ Q.model.inputs
    rw [Q.inputs_eq]
    exact hu.1
  have h := mismatch hk _ hbox
  simpa [G, C, Q, S, field, plant] using h

omit hk in
theorem guarded_optimum : (Q.guarded C G (1 / 2)).IsOptimal choice :=
  Q.guarded_optimal_of_optimal optimum (by intro i; norm_num [G, C])

omit hk in
theorem guarded_unique (z : (Unit → ℝ) × ℝ) :
    (Q.guarded C G (1 / 2)).IsOptimal z ↔ z = choice := by
  refine ⟨fun h ↦ (unique z).mp ⟨(Q.guarded_feasible_iff.mp h.1).1, ?_⟩,
    by rintro rfl; exact guarded_optimum⟩
  exact fun w hw ↦ le_trans (h.2 choice guarded_optimum.1) (optimum.2 w hw)

/-- Direct downstream use of the guard-to-safety theorem with a certified
positive buffer. The command that drives the two states is the optimum. -/
theorem guarded_confirmed (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ path k t ∧ 0 ≤ k + path k t := by
  have hs : IsModelReset S Q.model (path k 0) 0 (id 0) 0 := by simpa [Q, path] using reset
  have h := Q.guarded_safe_on_hold (x := path k) (y := id) (a := 0) (b := 1)
    (certifies hk) (by norm_num : (0 : ℝ) < 1 / 2) guarded_optimum.1 hs rfl
    (fun _ ↦ one_pos) (fun _ ↦ one_pos) extrema rfl rfl (output hk)
    (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) (by simp [C, path])
    (by rw [physical]; exact joint k)
    continuousOn_const (by rw [physical]; exact contact hk) t ht
  rw [physical] at h
  simpa [C, rate, plant, choice] using h

end

end IntegralDemo.Restart
