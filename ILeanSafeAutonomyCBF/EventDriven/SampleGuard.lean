module

public import ILeanSafeAutonomyCBF.EventDriven.Safety
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-!
# Sampled monitoring on one hold of Algorithm 1

Each point, including the old command's terminal point, needs an earlier
or simultaneous reading from this hold. Only samples used to justify
continuation belong to the certificate. A later alarm can initiate a switch
while a previous certificate still covers the response time.
-/

@[expose] public noncomputable section

open Set SafeAutonomyCBF.ModelMatching

namespace SafeAutonomyCBF.EventDriven

/-- Subtract sensor uncertainty, the sampling gap and the response time.
A nonpositive threshold admits no strictly accepted reading. -/
def earlyThreshold (r d L Δ τ : ℝ) : ℝ := r - d - L * (Δ + τ)

variable {r d L Δ τ m : ℝ}

/-- The early comparison is the strict uncertainty budget. -/
theorem lt_earlyThreshold_iff :
    |m| < earlyThreshold r d L Δ τ ↔ |m| + d + L * (Δ + τ) < r := by
  unfold earlyThreshold
  constructor <;> intro h <;> linarith

/-- Equality can certify a closed bound, without providing open slack. -/
theorem le_earlyThreshold_iff :
    |m| ≤ earlyThreshold r d L Δ τ ↔ |m| + d + L * (Δ + τ) ≤ r := by
  unfold earlyThreshold
  constructor <;> intro h <;> linarith

/-- An early test that admits at least one reading must reserve strictly
less than the entire radius. -/
theorem exists_lt_earlyThreshold_iff :
    (∃ z : ℝ, |z| < earlyThreshold r d L Δ τ) ↔ d + L * (Δ + τ) < r := by
  constructor
  · rintro ⟨z, hz⟩
    linarith only [lt_earlyThreshold_iff.mp hz, abs_nonneg z]
  · intro h
    exact ⟨0, lt_earlyThreshold_iff.mpr (by simpa using h)⟩

/-- Scalar evidence for actual sample ages on a single hold. Measurements
are bounded at the samples only. Growth is needed only over their windows. -/
structure SampleGuard (f : ℝ → ℝ) (T : Set ℝ) (Δ τ : ℝ) where
  samples : Set ℝ
  readout : ℝ → ℝ
  d : ℝ
  L : ℝ
  step_nonneg : 0 ≤ Δ
  delay_nonneg : 0 ≤ τ
  noise_nonneg : 0 ≤ d
  growth_nonneg : 0 ≤ L
  cover : ∀ t ∈ T, ∃ s ∈ samples, s ∈ T ∧ s ≤ t ∧ t - s ≤ Δ + τ
  sensor : ∀ s ∈ samples, s ∈ T → |f s - readout s| ≤ d
  change : ∀ s ∈ samples, s ∈ T → ∀ t ∈ T, s ≤ t → t - s ≤ Δ + τ →
    |f t - f s| ≤ L * (t - s)

namespace SampleGuard

variable {T : Set ℝ} {f : ℝ → ℝ} {t s : ℝ} {g : SampleGuard f T Δ τ}

/-- All readings certifying continuation pass the open test. -/
def Strict (g : SampleGuard f T Δ τ) (r : ℝ) : Prop :=
  ∀ s ∈ g.samples, s ∈ T → |g.readout s| < earlyThreshold r g.d g.L Δ τ

/-- The corresponding test with equality allowed. -/
def Closed (g : SampleGuard f T Δ τ) (r : ℝ) : Prop :=
  ∀ s ∈ g.samples, s ∈ T → |g.readout s| ≤ earlyThreshold r g.d g.L Δ τ

theorem Strict.closed (h : g.Strict r) : g.Closed r :=
  fun s hs ht ↦ (h s hs ht).le

/-- This estimate uses the noisy measurement, not a bound on the unknown
true signal at the sampling instant as an additional assumption. -/
theorem magnitude (g : SampleGuard f T Δ τ) (hs : s ∈ g.samples) (hsT : s ∈ T)
    (ht : t ∈ T) (hst : s ≤ t) (ha : t - s ≤ Δ + τ) :
    |f t| ≤ |g.readout s| + g.d + g.L * (Δ + τ) := by
  have h₁ := g.sensor s hs hsT
  have h₂ := (g.change s hs hsT t ht hst ha).trans
    (mul_le_mul_of_nonneg_left ha g.growth_nonneg)
  linarith only [h₁, h₂, abs_sub_abs_le_abs_sub (f t) (f s),
    abs_sub_abs_le_abs_sub (f s) (g.readout s)]

/-- Closed comparison certifies the true signal on the covered domain. -/
theorem Closed.within (h : g.Closed r) (ht : t ∈ T) : |f t| ≤ r := by
  obtain ⟨s, hs, hsT, hst, ha⟩ := g.cover t ht
  exact (g.magnitude hs hsT ht hst ha).trans (le_earlyThreshold_iff.mp (h s hs hsT))

/-- The true signal stays strictly inside, including the response window. -/
theorem Strict.inside (h : g.Strict r) (ht : t ∈ T) : |f t| < r := by
  obtain ⟨s, hs, hsT, hst, ha⟩ := g.cover t ht
  exact lt_of_le_of_lt (g.magnitude hs hsT ht hst ha) (lt_earlyThreshold_iff.mp (h s hs hsT))

/-- At the start of a nonempty closed hold a covering sample is necessarily
fresh. A previous command's pre-reset measurement alone cannot supply it. -/
theorem fresh {a b : ℝ} (g : SampleGuard f (Icc a b) Δ τ) (hab : a ≤ b) :
    a ∈ g.samples := by
  obtain ⟨s, hs, hsT, hsa, _⟩ := g.cover a ⟨le_rfl, hab⟩
  exact (le_antisymm hsa hsT.1) ▸ hs

end SampleGuard

namespace Monitor

variable {ι : Type*} {M : Monitor ι} {T : Set ℝ} {t : ℝ}

/-- Allow different samples per coordinate. State error and displacement
need closed bounds. The velocity coordinates keep strict slack for safety. -/
def Sampled (M : Monitor ι) (T : Set ℝ) (Δ τ : ℝ) : Prop :=
  (∀ i, ∃ g : SampleGuard (fun t ↦ M.e t i) T Δ τ, g.Closed (M.w i)) ∧
  (∀ i, ∃ g : SampleGuard (fun t ↦ M.de t i) T Δ τ, g.Strict (M.v i)) ∧
  ∀ i, ∃ g : SampleGuard (fun t ↦ M.shift t i) T Δ τ, g.Closed (M.s i)

/-- Velocity error has strict slack at every covered point. -/
theorem Sampled.rate_strict (h : M.Sampled T Δ τ) (ht : t ∈ T) :
    ∀ i, |M.de t i| < M.v i := by
  intro i
  obtain ⟨g, hg⟩ := h.2.1 i
  exact hg.inside ht

/-- All three families satisfy the closed monitor bounds. -/
theorem Sampled.within (h : M.Sampled T Δ τ) (ht : t ∈ T) : M.Within t := by
  refine ⟨?_, fun i ↦ (h.rate_strict ht i).le, ?_⟩
  · intro i
    obtain ⟨g, hg⟩ := h.1 i
    exact hg.within ht
  · intro i
    obtain ⟨g, hg⟩ := h.2.2 i
    exact hg.within ht

end Monitor

variable {E U ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [Finite ι] [Fintype κ]
  {C : Cell E ι} {A : ControlAffineSystem E U} {F : E → U → E} {α : ℝ → ℝ}
  {dir : κ → U} {R : Envelope κ} {j a b : ℝ} {u : κ → ℝ} {x y : ℝ → E} {D : Set E}

/-- Sampled counterpart of the one-hold bound in Theorem 7.1. The
certificate must cover the actual hold up to the switch, not just the
first alarm. A feasible successor command is a separate obligation. -/
theorem Bound.sampled_on_hold (h : Bound C A α dir R j)
    (hr : 0 ≤ Robust.robustRow j R.lo R.hi u) (hα : α 0 = 0) (hc : C.center = y a)
    (hd : HasInputDegreeOn F C.b D 1) (hx : MapsTo x (Icc a b) D) (hy : MapsTo y (Icc a b) C.X)
    (ha : 0 ≤ C.b (x a)) (run : IsJointRunOn F A (fun _ ↦ command dir u) x y (Icc a b))
    (guard : (observe C.c F A x y (command dir u) a C.w C.v C.s).Sampled (Icc a b) Δ τ) :
    ∀ t ∈ Icc a b, 0 ≤ C.b (x t) ∧ 0 ≤ rate F C.b (x t) (command dir u) + α (C.b (x t)) :=
  h.on_hold hr hα hc hd hx hy ha run (fun _ ht ↦ guard.within ht)
    (fun _ ht ↦ guard.rate_strict ⟨ht.1, ht.2.le⟩)

end SafeAutonomyCBF.EventDriven
