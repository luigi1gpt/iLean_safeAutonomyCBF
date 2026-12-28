module

import all Tests.Counterexamples.FixedEscapeModel
import all Tests.Counterexamples.FixedEscapePath
import ILeanSafeAutonomyCBF.EventDriven.Dwell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Counterexample 155. Fixed dynamics, optimal holds and finite escape

The only face reached is the unit displacement of the third coordinate.
At every reset the margin is uniform, but the exact growth constants
from the reset are unbounded. Physical levels remain constant on all
covered holds. No continuous state at the limiting time is possible.
-/

open Set Filter SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven SafeAutonomyCBF.SampledData
open scoped Topology

namespace Counterexamples.FixedEscape

noncomputable section

abbrev a (n : ℕ) := τ.tick n
abbrev W (n : ℕ) := eventWindow τ n
def innovation (n : ℕ) := errorRate (field sys) sys (x (a n)) (x (a n)) 0

theorem reset (n : ℕ) : IsModelReset sys sys (x (a n)) (x (a n)) (x (a n))
    (driftSum innovation n) := by
  refine ⟨rfl, ?_⟩
  simp [driftSum, innovation, errorRate]

theorem errors : stateError x x = fun _ ↦ 0 := by
  funext t
  exact sub_self _

theorem rates (T : Set ℝ) (k : ℕ) : iteratedDerivWithin k (stateError x x) T = 0 := by
  rw [errors]
  funext t
  simp

theorem hold_run (n : ℕ) :
    IsJointRunOn (field sys) sys (fun _ ↦ 0) x x (W n) :=
  joint_run (fun _ ht ↦ ht.2.trans_lt (below _))

def M (n : ℕ) := highObserve (m := 2) c x x (W n) (a n)
  (P (n + 1)).w (P (n + 1)).v (P (n + 1)).s

theorem observation (n : ℕ) (t : ℝ) :
    (∀ i, (M n).e t i = 0) ∧ (∀ k i, (M n).de k t i = 0) ∧
    (M n).shift t 0 = 0 ∧ (M n).shift t 1 = 0 ∧
      (M n).shift t 2 = aux t - (n + 1) := by
  simp [M, highObserve, errors, c, x, center, vec, a, sampled]

theorem inside (n : ℕ) {t : ℝ} (ht : t ∈ Ico (a n) (a (n + 1))) : (M n).Inside t := by
  obtain ⟨he, hd, hp, hv, hr⟩ := observation n t
  refine ⟨fun i ↦ ?_, fun k _ _ i ↦ ?_, ?_⟩
  · rw [he]
    norm_num [M, highObserve, P]
  · rw [hd]
    norm_num [M, highObserve, P]
  intro i
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  · rw [hp]
    norm_num [M, highObserve, P]
  · rw [hv]
    norm_num [M, highObserve, P]
  · rw [hr]
    change |aux t - (n + 1)| < 1
    have h₀ := aux_strict.monotoneOn (below n) (ht.2.trans (below _)) ht.1
    have h₁ := aux_strict (ht.2.trans (below _)) (below (n + 1)) ht.2
    rw [sampled] at h₀ h₁
    rw [abs_of_nonneg (sub_nonneg.mpr h₀)]
    push_cast at h₁
    linarith

theorem shift_end (n : ℕ) : (M n).shift (a (n + 1)) 2 = 1 := by
  rw [(observation _ _).2.2.2.2, a, sampled]
  push_cast
  ring

theorem first (n : ℕ) : FirstAfter (M n).Hit (a n) (a (n + 1)) := by
  refine ⟨τ.strict n.lt_succ_self, Or.inr (Or.inr ⟨2, ?_⟩),
    fun _ ht ↦ (inside n (Ioo_subset_Ico_self ht)).not_hit⟩
  rw [shift_end, abs_one]
  rfl

def speed (n : ℕ) : ℝ := (n + 1 : ℝ) * (n + 2)

theorem delta {s t : ℝ} (hs : s < 1) (ht : t < 1) :
    aux t - aux s = aux t * aux s * (t - s) := by
  have hs' := (sub_pos.mpr hs).ne'
  have ht' := (sub_pos.mpr ht).ne'
  unfold aux
  field_simp
  ring

/-- A common margin and individually valid growth bounds, with the best
possible slope measured from the left endpoint of each hold. -/
theorem local_dwell (n : ℕ) :
    (M n).Dwell (a n) (a (n + 1)) (1 / 8) (speed n) := by
  have h₀ : 0 < speed n := by unfold speed; positivity
  have h (f : ℝ → ℝ) (hf : ∀ t, f t = 0) :
      FaceDwell f (1/8) (a n) (a (n + 1)) (1/8) (speed n) := by
    refine ⟨by simp [hf], fun t ht ↦ ?_⟩
    rw [hf, hf, sub_zero, abs_zero]
    exact mul_nonneg h₀.le (sub_nonneg.mpr ht.1)
  refine ⟨fun i ↦ h _ (fun t ↦ (observation n t).1 i),
    fun k _ _ i ↦ h _ (fun t ↦ (observation n t).2.1 k i), ?_⟩
  intro i
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  · exact h _ (fun t ↦ (observation n t).2.2.1)
  · exact h _ (fun t ↦ (observation n t).2.2.2.1)
  refine ⟨?_, ?_⟩
  · rw [(observation _ _).2.2.2.2, a, sampled]
    change |(n + 1 : ℝ) - (n + 1)| + 1 / 8 ≤ 1
    norm_num
  intro t ht
  have ht' : t < 1 := ht.2.trans_lt (below _)
  have hmin := aux_strict.monotoneOn (below n) ht' ht.1
  have hmax := aux_strict.monotoneOn ht' (below (n+1)) ht.2
  rw [(observation _ _).2.2.2.2, (observation _ _).2.2.2.2, sub_sub_sub_cancel_right,
    abs_of_nonneg (sub_nonneg.mpr hmin), delta (below _) ht']
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr ht.1)
  rw [sampled]
  rw [sampled] at hmax
  push_cast at hmax
  rw [mul_comm, speed]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem speed_required {η L : ℝ} {n : ℕ}
    (h : (M n).Dwell (a n) (a (n + 1)) η L) : speed n ≤ L := by
  have hg := (h.2.2 2).growth (a (n+1)) ⟨(first n).1.le, le_rfl⟩
  rw [shift_end, (observation _ _).2.2.2.2, a, a, sampled, sub_self, sub_zero, abs_one,
    gap, ← mul_div_assoc, mul_one] at hg
  exact (one_le_div (by unfold speed; positivity : 0 < speed n)).mp hg

theorem no_uniform : ¬ ∃ η L : ℝ, ∀ n, (M n).Dwell (a n) (a (n + 1)) η L := by
  rintro ⟨η, L, h⟩
  obtain ⟨n, hn⟩ := exists_nat_gt L
  have he := speed_required (h n)
  unfold speed at he
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem uniform (r : ℝ) : (P r).UniformOn univ :=
  fun u _ p _ ↦ consistent _ _ u p.2

theorem applied (r : ℝ) : command (P r).dir 0 = 0 := physical r 0

def piece (n : ℕ) : HighPiece (Fin 3) Unit (field sys) (c 0) x (fun _ ↦ id) 2 (a n) (W n) where
  y := x
  P := P (n + 1)
  u := 0
  R := R.withRemainder (-(1/4))
  out := rfl
  gains := rfl
  bound := (exact_bounds _).bound
  row := by rw [row, Pi.zero_apply]; norm_num
  model _ _ := mem_univ _
  center := by rw [x, a, sampled]; rfl
  run := by rw [applied]; exact hold_run n
  smooth := by rw [errors]; exact contDiffOn_const
  consistent _ _ := consistent _ _ _ _
  strict _ _ _ := Or.inl (by rw [row, Pi.zero_apply]; norm_num)
  sign _ _ _ ht := ht.le
  zero := rfl
  inside := inside n ⟨le_rfl, (first n).1⟩

theorem levels (T : Set ℝ) (i : ℕ) :
    physicalLevel (c 0 ∘ x) (fun _ ↦ id) T i = fun _ ↦ 2 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [physicalLevel, ih]
    simp

theorem link (n : ℕ) : LayerLink (c 0 ∘ x) (fun _ ↦ id) 2 (W n) (W (n + 1)) (a (n + 1)) :=
  fun _ _ ↦ by rw [levels, levels]

theorem safe : ∀ t ∈ Ico (0 : ℝ) 1, 0 ≤ c 0 (x t) := by
  refine theorem72_multi (τ := τ) (by decide : 1 < 2) piece first ?_ link
    (covers_iff.mpr Subset.rfl)
  intro i _
  rw [levels]
  norm_num

theorem decision (n : ℕ) (z : (Unit → ℝ) × ℝ) :
    (Q (n + 1)).point.IsOptimal z ↔ z = ((piece n).u, slack (n + 1)) :=
  unique (by positivity) z

/-- Even exact robust bounds, a unique optimal command and reset consistency
do not produce time coverage or rule out finite escape. -/
theorem counterexample155 :
    CoordinatesMatch (field sys) sys c univ univ order ∧
    MatchesOutput (field sys) sys (c 0) univ univ 2 ∧
    x 0 = center 1 ∧ IsJointRunOn (field sys) sys (fun _ ↦ 0) x x (Ico 0 1) ∧
    (∀ n, IsModelReset sys sys (x (a n)) (x (a n)) (x (a n)) (driftSum innovation n)) ∧
    (∀ n k, iteratedDerivWithin k (stateError x x) (W n) = 0) ∧
    (∀ n, HighExact (piece n).P R (-(1/4)) ∧ (piece n).P.UniformOn univ ∧
      (piece n).R.row (piece n).u = 9 / 8 ∧
      (∀ z, (Q (n + 1)).point.IsOptimal z ↔ z = ((piece n).u, slack (n + 1))) ∧
      FirstAfter (piece n).monitor.Hit (a n) (a (n + 1)) ∧
      (piece n).monitor.Dwell (a n) (a (n + 1)) (1 / 8) (speed n)) ∧
    (¬ ∃ η L : ℝ, ∀ n, (M n).Dwell (a n) (a (n + 1)) η L) ∧
    (∀ n, a (n + 1) - a n = 1 / (speed n)) ∧
    Tendsto τ.tick atTop (𝓝 1) ∧ τ.Covers (Ico 0 1) ∧ ¬ τ.Covers (Icc 0 1) ∧
    (∀ t ∈ Ico (0 : ℝ) 1, 0 ≤ c 0 (x t)) ∧
    (∀ n, ∀ t ∈ W n, ∀ i ≤ 2, physicalLevel (c 0 ∘ x) (fun _ ↦ id) (W n) i t = 2) ∧
    Tendsto aux (𝓝[<] 1) atTop ∧
    (¬ ∃ y : ℝ → E, ContinuousOn y (Icc 0 1) ∧ EqOn y x (Ico 0 1)) ∧
    ∀ b : ℝ, 0 ≤ b → ((∃ (z : ℝ → E) (u : ℝ → ℝ), z 0 = center 1 ∧
      (∀ t ∈ Icc 0 b, u t ∈ sys.inputs) ∧
      IsSolutionOn (fun p ↦ field sys p.2 (u p.1)) z (Icc 0 b)) ↔ b < 1) := by
  refine ⟨coordinates, matched, initial, joint_run (fun _ ht ↦ ht.2), reset,
    fun n ↦ rates (W n), fun n ↦ ⟨exact_bounds _, uniform _, ?_, decision n, first n,
      local_dwell n⟩, no_uniform, gap, limit, covers_iff.mpr Subset.rfl, misses.1, safe,
    fun _ _ _ _ _ ↦ by rw [levels], escape, no_extension, fun _ hb ↦ horizon_iff hb⟩
  change (R.withRemainder (-(1/4))).row 0 = _
  rw [row, Pi.zero_apply, zero_add]

end

end Counterexamples.FixedEscape
