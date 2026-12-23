module

public import Examples.RobotCapSteps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Certified six-second endpoint of the quarter-slope cap

Use one denominator d = 8 · 800^i for distance, score and braking.
The acceleration energy has denominator d². At slope 1/4 the relation
v = 4(H+B) eliminates subtraction from all five integer recurrences.
The kernel checks six strict integer inequalities, and the induction
relates them to the real-valued samples without rounding any step.
-/

open Set

namespace Examples.RobotDisks.CapRun

@[expose] public noncomputable section

private structure Exact where
  d : ℕ
  x : ℕ
  h : ℕ
  b : ℕ
  e : ℕ

private def exactRun : ℕ → Exact
  | 0 => ⟨8, 8, 0, 3, 0⟩
  | i + 1 =>
    let z := exactRun i
    ⟨800 * z.d, 800 * z.x + 320 * z.h + 316 * z.b, 720 * z.h + z.b,
      80 * z.h + 779 * z.b, 640000 * z.e + 64000 * z.b ^ 2⟩

private def Within (z : Exact) : Prop :=
    0 < z.d ∧
    5654796 * z.d < 1000000 * z.x ∧ 1000000 * z.x < 5654797 * z.d ∧
    334945 * z.d < 4000000 * (z.h + z.b) ∧ 4000000 * (z.h + z.b) < 334946 * z.d ∧
    268002 * z.d ^ 2 < 1000000 * z.e ∧ 1000000 * z.e < 268003 * z.d ^ 2

private theorem check60 : Within (exactRun 60) := by
  unfold Within
  decide +kernel

private def Scaled (z : Exact) (x v b e : ℝ) : Prop :=
  x * z.d = z.x ∧ v * z.d = 4 * (z.h + (z.b : ℝ)) ∧
  b * z.d = z.b ∧ e * z.d ^ 2 = z.e

private theorem scaled (i : ℕ) :
    Scaled (exactRun i) (X (1/4) i) (V (1/4) i) (B (1/4) i) (E (1/4) i) := by
  induction i with
  | zero =>
    rw [B_eq, X_zero, V_zero, E_zero]
    norm_num [Scaled, exactRun]
  | succ i ih =>
    obtain ⟨hx, hv, hb, he⟩ := ih
    have hb' : B (1/4) (i + 1) = (699 * B (1/4) i + 20 * V (1/4) i) / 800 := by
      rw [B_eq, X_succ, V_succ, B_eq]
      ring
    rw [hb', X_succ, V_succ, E_succ]
    simp only [Scaled, exactRun, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination 800 * hx + 80 * hv - 4 * hb
    · linear_combination 800 * hv - 80 * hb
    · linear_combination 699 * hb + 20 * hv
    · have hs := congrArg (fun u : ℝ ↦ u ^ 2) hb
      linear_combination 640000 * he + 64000 * hs

private theorem endpoint {z : Exact} {x v b e : ℝ} (hs : Scaled z x v b e) (c : Within z) :
    x ∈ Ioo (5.654796 : ℝ) 5.654797 ∧
    v ∈ Ioo (0.334945 : ℝ) 0.334946 ∧
    e ∈ Ioo (0.268002 : ℝ) 0.268003 := by
  obtain ⟨hx, hv, _, he⟩ := hs
  obtain ⟨hd, xl, xu, vl, vu, el, eu⟩ := c
  have hp : (0 : ℝ) < z.d := by exact_mod_cast hd
  have hp2 : (0 : ℝ) < (z.d : ℝ) ^ 2 := pow_pos hp 2
  have hxl : 5654796 * (z.d : ℝ) < 1000000 * z.x := by exact_mod_cast xl
  have hxu : 1000000 * (z.x : ℝ) < 5654797 * z.d := by exact_mod_cast xu
  have hvl : 334945 * (z.d : ℝ) < 4000000 * (z.h + (z.b : ℝ)) := by exact_mod_cast vl
  have hvu : 4000000 * (z.h + (z.b : ℝ)) < 334946 * z.d := by exact_mod_cast vu
  have hel : 268002 * (z.d : ℝ)^2 < 1000000 * z.e := by exact_mod_cast el
  have heu : 1000000 * (z.e : ℝ) < 268003 * (z.d : ℝ)^2 := by exact_mod_cast eu
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · apply lt_of_mul_lt_mul_right _ hp.le
    linarith only [hx, hxl]
  · apply lt_of_mul_lt_mul_right _ hp.le
    linarith only [hx, hxu]
  · apply lt_of_mul_lt_mul_right _ hp.le
    linarith only [hv, hvl]
  · apply lt_of_mul_lt_mul_right _ hp.le
    linarith only [hv, hvu]
  · apply lt_of_mul_lt_mul_right _ hp2.le
    linarith only [he, hel]
  · apply lt_of_mul_lt_mul_right _ hp2.le
    linarith only [he, heu]

theorem bounds :
    X (1/4) 60 ∈ Ioo (5.654796 : ℝ) 5.654797 ∧
    V (1/4) 60 ∈ Ioo (0.334945 : ℝ) 0.334946 ∧
    E (1/4) 60 ∈ Ioo (0.268002 : ℝ) 0.268003 :=
  endpoint (scaled 60) check60

/-- Percentage of the original nine metres lost, accounting for the start at x = 1. -/
theorem distance_loss :
    100 * (10 - X (1/4) 60) / 9 ∈ Ioo (48.28 : ℝ) 48.29 := by
  have pct {x : ℝ} (hx : x ∈ Ioo (5.654796 : ℝ) 5.654797) :
      100 * (10 - x) / 9 ∈ Ioo (48.28 : ℝ) 48.29 := by
    constructor <;> linarith only [hx.1, hx.2]
  exact pct bounds.1

end
end Examples.RobotDisks.CapRun
