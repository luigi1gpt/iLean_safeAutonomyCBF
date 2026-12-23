module

import ILeanSafeAutonomyCBF
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Timing a brake pulse on a double integrator

The initial position is zero and the speed is two. Two successive half-second
holds apply accelerations -p and -q, followed by coasting. Swapping the holds
preserves terminal speed and acceleration energy but can change displacement.
-/

open Set SafeAutonomyCBF.BrakingLoss

namespace IntegralDemo.BrakingLoss

noncomputable section

def brake (p q : ℝ) : ℕ → ℝ
  | 0 => p
  | 1 => q
  | _ + 2 => 0

def speed (p q : ℝ) : ℕ → ℝ
  | 0 => 2
  | i + 1 => speed p q i - brake p q i / 2

def position (p q : ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => position p q i + speed p q i / 2 - brake p q i / 8

def x (p q : ℝ) (i : ℕ) (s : ℝ) :=
  position p q i + speed p q i * s - brake p q i * s ^ 2 / 2

def v (p q : ℝ) (i : ℕ) (s : ℝ) := speed p q i - brake p q i * s

/-- Each discrete update is the endpoint of an exact held solution. -/
theorem hold (p q : ℝ) (i : ℕ) :
    (∀ s : ℝ, HasDerivAt (x p q i) (v p q i s) s ∧
      HasDerivAt (v p q i) (-brake p q i) s) ∧
    x p q i 0 = position p q i ∧ v p q i 0 = speed p q i ∧
    x p q i (1/2) = position p q (i+1) ∧ v p q i (1/2) = speed p q (i+1) := by
  refine ⟨fun s ↦ ?_, by simp [x], by simp [v], ?_, ?_⟩
  · have h := hasDerivAt_id' s
    constructor
    · unfold x
      convert! ((h.const_mul (speed p q i)).const_add (position p q i)).sub
        (((h.fun_pow 2).const_mul (brake p q i)).div_const 2) using 1
      unfold v
      norm_num
      ring
    · simpa only [mul_one] using! (h.const_mul (brake p q i)).const_sub (speed p q i)
  · rw [x, position]
    ring
  · rw [v, speed]
    ring

variable {p q : ℝ}

theorem run (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Run (1/2) (position p q) (speed p q) (brake p q) where
  pos := by norm_num
  nonneg i := by
    match i with
    | 0 => exact hp
    | 1 => exact hq
    | _ + 2 => exact le_rfl
  position i := by rw [position]; ring
  speed i := by rw [speed]; ring

/-- During the first second p + q ≤ 4 suffices to prevent reversal. -/
theorem forward (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p + q ≤ 4)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1/2)) :
    v p q 0 s ∈ Icc (0 : ℝ) 2 ∧ v p q 1 s ∈ Icc (0 : ℝ) 2 := by
  simp only [v, speed, brake, mem_Icc]
  have hp' := mul_le_mul_of_nonneg_left hs.2 hp
  have hq' := mul_le_mul_of_nonneg_left hs.2 hq
  have hp₀ := mul_nonneg hp hs.1
  have hq₀ := mul_nonneg hq hs.1
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The n-step reference distance is n, since each hold covers one metre at
the original speed. The empty window is included. -/
theorem cruise_iff (hp : 0 ≤ p) (hq : 0 ≤ q) (n : ℕ) :
    (position p q n = (n : ℝ) ↔ ∀ i < n, brake p q i = 0) ∧
    (position p q n = (n : ℝ) ↔ energy (1/2) (brake p q) n = 0) ∧
    (position p q n < (n : ℝ) ↔ ∃ i < n, 0 < brake p q i) := by
  have r := run hp hq
  have e : position p q 0 + (n : ℝ) * (1/2) * speed p q 0 = n := by
    rw [position, speed]
    ring
  have he := r.distance_iff n
  have hl := r.distance_lt_iff n
  rw [e] at he hl
  exact ⟨he, he.trans (r.energy_iff n).symm, hl⟩

theorem terminal (hp : 0 ≤ p) (hq : 0 ≤ q) :
    2 - position p q 2 = (3 * p + q) / 8 ∧
    speed p q 2 = 2 - (p + q) / 2 ∧
    energy (1/2) (brake p q) 2 = (p ^ 2 + q ^ 2) / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have hx := (run hp hq).distance_sum 2
    norm_num [Finset.sum_range_succ, brake, speed, show position p q 0 = 0 from rfl] at hx
    linarith
  · rw [(run hp hq).speed_sum 2]
    norm_num [Finset.sum_range_succ, brake, speed]
    ring
  · norm_num [energy, Finset.sum_range_succ, brake]
    ring

/-- The uniform cap gives a sharp bound on the loss at one second.
Equality requires using the full cap on both holds. -/
theorem loss_bound (hp : 0 ≤ p) (hq : 0 ≤ q) {c : ℝ} (hp' : p ≤ c) (hq' : q ≤ c) :
    2 - position p q 2 ≤ c / 2 ∧
    (2 - position p q 2 = c / 2 ↔ p = c ∧ q = c) := by
  have hb (i : ℕ) : brake p q i ≤ c := by
    match i with
    | 0 => exact hp'
    | 1 => exact hq'
    | _ + 2 => exact hp.trans hp'
  have hx := (run hp hq).distance_lower hb 2
  norm_num [show position p q 0 = 0 from rfl, show speed p q 0 = 2 from rfl] at hx
  refine ⟨by linarith, ?_⟩
  rw [(terminal hp hq).1]
  constructor
  · intro h
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    ring

/-- The larger of the two braking commands causes strictly greater loss
when applied earlier, even with identical effort and terminal speed. -/
theorem swap_holds (hp : 0 ≤ p) (hq : 0 ≤ q) :
    speed p q 2 = speed q p 2 ∧
    energy (1/2) (brake p q) 2 = energy (1/2) (brake q p) 2 ∧
    (position p q 2 < position q p 2 ↔ q < p) := by
  obtain ⟨hx, hv, he⟩ := terminal hp hq
  obtain ⟨hx', hv', he'⟩ := terminal hq hp
  refine ⟨by rw [hv, hv']; ring, by rw [he, he']; ring, ?_⟩
  constructor <;> intro <;> linarith

theorem pulse :
    position 1 0 2 = 13/8 ∧ position 0 1 2 = 15/8 ∧
    speed 1 0 2 = 3/2 ∧ speed 0 1 2 = 3/2 ∧
    energy (1/2) (brake 1 0) 2 = 1/2 ∧ energy (1/2) (brake 0 1) 2 = 1/2 ∧
    position 1 0 2 < position 0 1 2 ∧ position 0 1 2 < 2 := by
  obtain ⟨hx, hv, he⟩ := terminal zero_le_one (le_refl 0)
  obtain ⟨hx', hv', he'⟩ := terminal (le_refl 0) zero_le_one
  have hs := (swap_holds zero_le_one (le_refl 0)).2.2.mpr zero_lt_one
  have hl := (cruise_iff (le_refl 0) zero_le_one 2).2.2.mpr
    ⟨1, by decide, zero_lt_one⟩
  norm_num at hx hv he hx' hv' he' hl
  exact ⟨by linarith, by linarith, by linarith, by linarith, he, he', hs, hl⟩

end
end IntegralDemo.BrakingLoss
