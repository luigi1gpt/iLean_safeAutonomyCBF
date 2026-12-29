module

public import ILeanSafeAutonomyCBF.EventDriven.SampleGuard
public import ILeanSafeAutonomyCBF.EventDriven.RateDwell
public import ILeanSafeAutonomyCBF.SampledData.IntervalSafety
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Measurement, scheduling and restart conditions for Algorithm 1

Separate the accepted samples from the next check that requests a switch.
The old command must remain covered until the response actually takes effect.
The new command needs its own initial reading and growth estimate.
-/

@[expose] public noncomputable section

open Set SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.SampledData

namespace SafeAutonomyCBF.EventDriven

variable {d L Δ τ a b m r η : ℝ} {f : ℝ → ℝ}

/-- If both terms of a scalar difference are measured, their error bounds
add. Either bound can be zero, for example for an exact internal model. -/
theorem difference_noise {x y p q dx dy : ℝ} (hx : |x - p| ≤ dx) (hy : |y - q| ≤ dy) :
    |(x - y) - (p - q)| ≤ dx + dy := by
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add hx hy)

/-- Exact worst-case test for independent error and increment intervals.
A fixed system can impose additional correlations not modeled here. -/
theorem earlyThreshold_robust_iff (hd : 0 ≤ d) (hL : 0 ≤ L) (hΔ : 0 ≤ Δ) (hτ : 0 ≤ τ) :
    |m| < earlyThreshold r d L Δ τ ↔
    ∀ z w : ℝ, |z - m| ≤ d → |w - z| ≤ L * (Δ + τ) → |w| < r := by
  rw [lt_earlyThreshold_iff]
  constructor
  · intro hs z w hz hw
    linarith only [hs, hz, hw, abs_sub_abs_le_abs_sub w z, abs_sub_abs_le_abs_sub z m]
  · intro h
    have hn := mul_nonneg hL (add_nonneg hΔ hτ)
    rcases le_total 0 m with hm | hm
    · have hp := h (m + d) (m + d + L * (Δ + τ))
        (by rw [add_sub_cancel_left, abs_of_nonneg hd])
        (by rw [add_sub_cancel_left, abs_of_nonneg hn])
      rwa [abs_of_nonneg (add_nonneg (add_nonneg hm hd) hn), ← abs_of_nonneg hm] at hp
    · have hp := h (m - d) (m - d - L * (Δ + τ))
        (by rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_nonneg hd])
        (by rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_nonneg hn])
      rw [abs_of_nonpos hm]
      linarith only [(abs_lt.mp hp).1]

namespace SampleGuard

/-- At equality a shorter age still gives strict slack if growth is
positive. At a full-age endpoint only the closed estimate is guaranteed. -/
theorem Closed.inside_of_recent {T : Set ℝ} {g : SampleGuard f T Δ τ} {s t : ℝ}
    (h : g.Closed r) (hl : 0 < g.L) (hs : s ∈ g.samples) (hsT : s ∈ T)
    (ht : t ∈ T) (hst : s ≤ t) (age : t - s < Δ + τ) : |f t| < r := by
  have h₁ := g.sensor s hs hsT
  have h₂ := lt_of_le_of_lt (g.change s hs hsT t ht hst age.le)
    (mul_lt_mul_of_pos_left age hl)
  linarith only [h₁, h₂, le_earlyThreshold_iff.mp (h s hs hsT),
    abs_sub_abs_le_abs_sub (f t) (f s), abs_sub_abs_le_abs_sub (f s) (g.readout s)]

/-- Checks 0 through N authorized continuation. At the next check the
controller can stop authorizing, with the old hold ending no later than
the response deadline. No infinite clock or sampling after that check is used. -/
theorem cover_through_response (σ : Schedule) (N : ℕ)
    (gap : ∀ i ≤ N, σ.tick (i + 1) - σ.tick i ≤ Δ)
    (lag : b - σ.tick (N + 1) ∈ Icc (0 : ℝ) τ) :
    ∀ t ∈ Icc (σ.tick 0) b, ∃ s ∈ σ.tick '' Iic N,
      s ∈ Icc (σ.tick 0) b ∧ s ≤ t ∧ t - s ≤ Δ + τ := by
  intro t ht
  have hτ : 0 ≤ τ := lag.1.trans lag.2
  rcases le_total t (σ.tick (N + 1)) with he | he
  · obtain ⟨i, hi, hi₀, hi₁⟩ := σ.cover_prefix N ⟨ht.1, he⟩
    exact ⟨_, ⟨i, hi, rfl⟩, ⟨σ.strict.monotone (Nat.zero_le _), hi₀.trans ht.2⟩, hi₀,
      by linarith only [hi₁, gap i hi, hτ]⟩
  · have hnt := (σ.strict N.lt_succ_self).le.trans he
    exact ⟨_, ⟨N, mem_Iic.mpr le_rfl, rfl⟩,
      ⟨σ.strict.monotone (Nat.zero_le _), hnt.trans ht.2⟩, hnt,
      by linarith only [ht.2, lag.2, gap N le_rfl]⟩

/-- Construct a guard directly from a finite schedule and a temporal
Lipschitz estimate, for instance one supplied by the joint run. -/
def of_schedule (σ : Schedule) (N : ℕ) (readout : ℝ → ℝ)
    (hΔ : 0 ≤ Δ) (hd : 0 ≤ d)
    (gap : ∀ i ≤ N, σ.tick (i + 1) - σ.tick i ≤ Δ)
    (lag : b - σ.tick (N + 1) ∈ Icc (0 : ℝ) τ)
    (sensor : ∀ i ≤ N, |f (σ.tick i) - readout (σ.tick i)| ≤ d)
    {K : NNReal} (growth : LipschitzOnWith K f (Icc (σ.tick 0) b)) :
    SampleGuard f (Icc (σ.tick 0) b) Δ τ where
  samples := σ.tick '' Iic N
  readout := readout
  d := d
  L := K
  step_nonneg := hΔ
  delay_nonneg := lag.1.trans lag.2
  noise_nonneg := hd
  growth_nonneg := K.coe_nonneg
  cover := cover_through_response σ N gap lag
  sensor := by
    rintro _ ⟨i, hi, rfl⟩ _
    exact sensor i hi
  change s _ hs t ht hst _ := by
    simpa only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)] using
      growth.dist_le_mul t ht s hs

/-- The response endpoint is included even when the last check raises
an alarm. Only samples strictly before that check are tested here. -/
theorem strict_of_schedule (σ : Schedule) (N : ℕ) (readout : ℝ → ℝ)
    (hΔ : 0 ≤ Δ) (hd : 0 ≤ d)
    (gap : ∀ i ≤ N, σ.tick (i + 1) - σ.tick i ≤ Δ)
    (lag : b - σ.tick (N + 1) ∈ Icc (0 : ℝ) τ)
    (sensor : ∀ i ≤ N, |f (σ.tick i) - readout (σ.tick i)| ≤ d)
    {K : NNReal} (growth : LipschitzOnWith K f (Icc (σ.tick 0) b))
    (accept : ∀ i ≤ N, |readout (σ.tick i)| < earlyThreshold r d K Δ τ) :
    (of_schedule σ N readout hΔ hd gap lag sensor growth).Strict r := by
  rintro _ ⟨i, hi, rfl⟩ _
  exact accept i hi

end SampleGuard

/-- A single fresh measurement and a growth certificate relative to the
start suffice for holds no longer than one sampling and response window. -/
theorem FaceDwell.sampled_strict (h : FaceDwell f r a b η L)
    (hΔ : 0 ≤ Δ) (hτ : 0 ≤ τ) (hL : 0 ≤ L) (dur : b - a ≤ Δ + τ)
    (sensor : |f a - m| ≤ d) (ok : |m| < earlyThreshold r d L Δ τ) :
    ∃ g : SampleGuard f (Icc a b) Δ τ, g.Strict r := by
  let g : SampleGuard f (Icc a b) Δ τ :=
    { samples := {a}
      readout := fun _ ↦ m
      d := d
      L := L
      step_nonneg := hΔ
      delay_nonneg := hτ
      noise_nonneg := (abs_nonneg _).trans sensor
      growth_nonneg := hL
      cover := fun _ ht ↦ ⟨a, mem_singleton _, ⟨le_rfl, ht.1.trans ht.2⟩, ht.1,
        (sub_le_sub ht.2 (le_refl a)).trans dur⟩
      sensor := by
        rintro s hs _
        obtain rfl : s = a := hs
        exact sensor
      change := by
        rintro s hs _ t ht _ _
        obtain rfl : s = a := hs
        exact h.growth t ht }
  exact ⟨g, fun _ _ _ ↦ ok⟩

/-- Re-evaluate the initial velocity reading for the new model and command.
An exact correction and mismatch translation preserve the old sensor bound.
This requires the actual mismatch, or separate control of its estimation error. -/
theorem IsModelReset.sampled_rate {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {F : E → U → E} {A B : ControlAffineSystem E U} {x y : ℝ → E}
    {z δ : E} {u v : U} (h : IsModelReset A B (x a) z (y a) δ) (c : E →L[ℝ] ℝ)
    (sensor : |c (F (x a) u - field A z u) - m| ≤ d)
    (ok : |m - c δ + c (resetMismatch F A B (x a) z u v)| < earlyThreshold r d L Δ τ)
    (hΔ : 0 ≤ Δ) (hτ : 0 ≤ τ) (hL : 0 ≤ L) (dur : b - a ≤ Δ + τ)
    (growth : FaceDwell (fun t ↦ c (errorRate F B (x t) (y t) v)) r a b η L) :
    ∃ g : SampleGuard (fun t ↦ c (errorRate F B (x t) (y t) v)) (Icc a b) Δ τ, g.Strict r := by
  apply growth.sampled_strict hΔ hτ hL dur _ ok
  rw [errorRate, h.residual F u v, map_add, map_sub _ _ δ, add_sub_add_right_eq_sub,
    sub_sub_sub_cancel_right]
  exact sensor

end SafeAutonomyCBF.EventDriven
