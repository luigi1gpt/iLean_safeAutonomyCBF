module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Distance lost relative to coasting under held braking

Compare with motion from the same initial state at constant speed. The
nonnegative quantity b is the magnitude of braking on each uniform hold.
No optimality or terminal goal is assumed. Energy counts acceleration only.
-/

@[expose] public noncomputable section

namespace SafeAutonomyCBF.BrakingLoss

/-- Exact double-integrator samples under constant acceleration `-b i`. -/
structure Run (h : ℝ) (x v b : ℕ → ℝ) : Prop where
  pos : 0 < h
  nonneg : ∀ i, 0 ≤ b i
  position : ∀ i, x (i+1) = x i + h * v i - h ^ 2 * b i / 2
  speed : ∀ i, v (i+1) = v i - h * b i

def energy (h : ℝ) (b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, h * (b i) ^ 2

namespace Run

variable {h c : ℝ} {x v b : ℕ → ℝ} (r : Run h x v b)
include r

theorem speed_sum (n : ℕ) : v n = v 0 - h * ∑ i ∈ Finset.range n, b i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [r.speed, ih, Finset.sum_range_succ]
    ring

/-- Each unit of braking loses half a hold of displacement immediately
and a full hold on every subsequent step. -/
theorem distance_sum (n : ℕ) :
    x 0 + (n : ℝ) * h * v 0 - x n =
      h ^ 2 * ∑ i ∈ Finset.range n, ((n : ℝ) - i - 1/2) * b i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : (∑ i ∈ Finset.range n, ((n : ℝ) + 1 - i - 1/2) * b i) =
        (∑ i ∈ Finset.range n, ((n : ℝ) - i - 1/2) * b i) + ∑ i ∈ Finset.range n, b i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [Nat.cast_succ, Finset.sum_range_succ, hs, r.position, r.speed_sum n]
    linarith only [ih]

theorem speed_le (n : ℕ) : v n ≤ v 0 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [r.speed]
    exact (sub_le_self _ (mul_nonneg r.pos.le (r.nonneg _))).trans ih

theorem distance_le (n : ℕ) : x n ≤ x 0 + (n : ℝ) * h * v 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [r.position, Nat.cast_succ]
    linarith only [ih, mul_le_mul_of_nonneg_left (r.speed_le n) r.pos.le,
      mul_nonneg (sq_nonneg h) (r.nonneg n)]

theorem distance_iff (n : ℕ) :
    x n = x 0 + (n : ℝ) * h * v 0 ↔ ∀ i < n, b i = 0 := by
  constructor
  · induction n with
    | zero => simp
    | succ n ih =>
      rw [r.position, Nat.cast_succ]
      intro he
      have hb := mul_nonneg (sq_nonneg h) (r.nonneg n)
      have hv := mul_le_mul_of_nonneg_left (r.speed_le n) r.pos.le
      have hx := r.distance_le n
      intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hl
      · exact (mul_eq_zero.mp (show h ^ 2 * b i = 0 by linarith)).resolve_left
          (pow_ne_zero 2 r.pos.ne')
      · exact ih (by linarith) i hl
  · intro hz
    have he := r.distance_sum n
    rw [Finset.sum_eq_zero (fun i hi ↦ by rw [hz i (Finset.mem_range.mp hi), mul_zero]),
      mul_zero] at he
    exact (sub_eq_zero.mp he).symm

theorem distance_lt_iff (n : ℕ) :
    x n < x 0 + (n : ℝ) * h * v 0 ↔ ∃ i < n, 0 < b i := by
  rw [lt_iff_le_and_ne, and_iff_right (r.distance_le _), ne_eq, r.distance_iff]
  push Not
  exact exists_congr fun i ↦ and_congr_right fun _ ↦
    ⟨fun hn ↦ lt_of_le_of_ne (r.nonneg i) (Ne.symm hn), fun hp ↦ hp.ne'⟩

theorem energy_iff (n : ℕ) : energy h b n = 0 ↔ ∀ i < n, b i = 0 := by
  induction n with
  | zero => simp [energy]
  | succ n ih =>
    have he : energy h b (n+1) = energy h b n + h * b n ^ 2 := Finset.sum_range_succ _ _
    have hp : 0 ≤ energy h b n := by
      exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg r.pos.le (sq_nonneg _)
    rw [he, Nat.forall_lt_succ_right, ← ih]
    constructor
    · intro hz
      have ht := mul_nonneg r.pos.le (sq_nonneg (b n))
      have hn : b n ^ 2 = 0 :=
        (mul_eq_zero.mp (show h * b n ^ 2 = 0 by linarith)).resolve_left r.pos.ne'
      exact ⟨by linarith, sq_eq_zero_iff.mp hn⟩
    · rintro ⟨h₁, h₂⟩
      simp [h₁, h₂]

/-- A uniform braking cap bounds the lost distance even when braking varies. -/
theorem distance_lower (hb : ∀ i, b i ≤ c) (n : ℕ) :
    x 0 + (n : ℝ) * h * v 0 - ((n : ℝ) * h) ^ 2 * c / 2 ≤ x n := by
  suffices x 0 + (n : ℝ) * h * v 0 - ((n : ℝ) * h) ^ 2 * c / 2 ≤ x n ∧
      v 0 - (n : ℝ) * h * c ≤ v n from this.1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [r.position, r.speed, Nat.cast_succ]
    constructor
    · linarith only [ih.1, mul_le_mul_of_nonneg_left ih.2 r.pos.le,
        mul_le_mul_of_nonneg_left (hb n) (sq_nonneg h)]
    · linarith only [ih.2, mul_le_mul_of_nonneg_left (hb n) r.pos.le]

end Run
end SafeAutonomyCBF.BrakingLoss
