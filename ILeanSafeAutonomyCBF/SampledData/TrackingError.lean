module

public import ILeanSafeAutonomyCBF.SampledData.Schedule
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-! # Finite-time tracking error under a cubic rate bound

A bound on the decrease of a positive scalar error over each hold
limits the growth of its inverse square. The step size condition is
local and no infinite continuation of the prefix is required.
-/

public section

open Set

namespace SafeAutonomyCBF.SampledData

variable {L K : ℝ}

/-- A single step, also valid for any elapsed part of a hold. -/
theorem inv_sq_step {x y s : ℝ} (hx : 0 < x) (hs : 0 ≤ s) (hL : 0 ≤ L)
    (hK : 2 * L * s ≤ K) (hy : x - L * x ^ 3 / (1 + K * x ^ 2) * s ≤ y) :
    0 < y ∧ 1 / y ^ 2 ≤ 1 / x ^ 2 + 2 * L * s := by
  let z := L * s * x ^ 2
  have hz : 0 ≤ z := by unfold z; positivity
  have hd : 0 < 1 + 2 * z := by positivity
  have hden : 1 + 2 * z ≤ 1 + K * x ^ 2 := by
    unfold z
    linarith only [mul_le_mul_of_nonneg_right hK (sq_nonneg x)]
  have hm : x * (1 + z) / (1 + 2 * z) ≤ y := by
    calc
      _ = x - L * x ^ 3 / (1 + 2 * z) * s := by
        field_simp
        unfold z
        ring
      _ ≤ _ := le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity) hd hden) hs) _) hy
  have hp : 0 < x * (1 + z) / (1 + 2 * z) := by positivity
  have hsquare : x ^ 2 / (1 + 2 * z) ≤ y ^ 2 := by
    refine le_trans ?_ ((sq_le_sq₀ hp.le (hp.trans_le hm).le).mpr hm)
    rw [div_pow, mul_pow]
    field_simp
    nlinarith only [sq_nonneg z]
  refine ⟨hp.trans_le hm, (one_div_le_one_div_of_le (by positivity) hsquare).trans_eq ?_⟩
  unfold z
  field_simp

/-- Convert an upper bound on inverse squared error to a lower bound on error. -/
theorem error_of_inv_sq {x B : ℝ} (hx : 0 < x) (hb : 1 / x ^ 2 ≤ B) :
    1 / Real.sqrt B ≤ x := by
  have h := Real.sqrt_le_sqrt hb
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hx.le] at h
  simpa only [one_div, inv_inv] using one_div_le_one_div_of_le (by positivity) h

namespace Schedule

variable {τ : Schedule} {N : ℕ} {e : ℝ → ℝ} {t : ℝ}
  (he : 0 < e (τ.tick 0)) (hL : 0 ≤ L)
  (hK : ∀ i < N, 2 * L * (τ.tick (i + 1) - τ.tick i) ≤ K)
  (hstep : ∀ i < N, 0 < e (τ.tick i) → ∀ s ∈ Icc (τ.tick i) (τ.tick (i + 1)),
    e (τ.tick i) - L * e (τ.tick i) ^ 3 / (1 + K * e (τ.tick i) ^ 2) *
      (s - τ.tick i) ≤ e s)

include he hL hK hstep

/-- Positivity propagates from the first sample. The accumulated bound
uses elapsed time, including a possible last partial hold. -/
theorem inv_sq_prefix (ht : t ∈ Icc (τ.tick 0) (τ.tick N)) :
    0 < e t ∧ 1 / e t ^ 2 ≤ 1 / e (τ.tick 0) ^ 2 + 2 * L * (t - τ.tick 0) := by
  induction N generalizing t with
  | zero =>
    rw [le_antisymm ht.2 ht.1]
    exact ⟨he, by simp⟩
  | succ n ih =>
    have prev := fun {u} (hu : u ∈ Icc (τ.tick 0) (τ.tick n)) ↦
      ih (fun i hi ↦ hK i (hi.trans n.lt_succ_self))
        (fun i hi ↦ hstep i (hi.trans n.lt_succ_self)) hu
    rcases le_total t (τ.tick n) with h | h
    · exact prev ⟨ht.1, h⟩
    obtain ⟨hp, hb⟩ := prev (right_mem_Icc.mpr (τ.strict.monotone (Nat.zero_le n)))
    have hc : 2 * L * (t - τ.tick n) ≤ K :=
      (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 _) (by positivity)).trans
        (hK n n.lt_succ_self)
    obtain ⟨hp', hb'⟩ := inv_sq_step hp (sub_nonneg.mpr h) hL hc
      (hstep n n.lt_succ_self hp t ⟨h, ht.2⟩)
    exact ⟨hp', by linarith only [hb, hb']⟩

/-- Time-resolved tracking error throughout the closed prefix, including N = 0. -/
theorem error_prefix (ht : t ∈ Icc (τ.tick 0) (τ.tick N)) :
    1 / Real.sqrt (1 / e (τ.tick 0) ^ 2 + 2 * L * (t - τ.tick 0)) ≤ e t := by
  obtain ⟨hp, hb⟩ := inv_sq_prefix he hL hK hstep ht
  exact error_of_inv_sq hp hb

/-- Uniform bound on the full horizon using its terminal sampling time. -/
theorem error_horizon (ht : t ∈ Icc (τ.tick 0) (τ.tick N)) :
    1 / Real.sqrt (1 / e (τ.tick 0) ^ 2 + 2 * L * (τ.tick N - τ.tick 0)) ≤ e t := by
  obtain ⟨hp, hb⟩ := inv_sq_prefix he hL hK hstep ht
  exact error_of_inv_sq hp (hb.trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 _) (by positivity)) _))

/-- Reaching a given tolerance requires at least this much elapsed time.
The undivided form also covers a zero rate. -/
theorem tolerance_time {ε : ℝ} (ht : t ∈ Icc (τ.tick 0) (τ.tick N)) (hε : e t ≤ ε) :
    1 / ε ^ 2 - 1 / e (τ.tick 0) ^ 2 ≤ 2 * L * (t - τ.tick 0) := by
  obtain ⟨hp, hb⟩ := inv_sq_prefix he hL hK hstep ht
  have hl := one_div_le_one_div_of_le (by positivity)
    ((sq_le_sq₀ hp.le (hp.trans_le hε).le).mpr hε)
  linarith only [hl, hb]

end Schedule
end SafeAutonomyCBF.SampledData
