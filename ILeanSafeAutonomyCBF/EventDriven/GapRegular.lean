module

public import ILeanSafeAutonomyCBF.EventDriven.GapHold
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Regular disturbance paths on closed ACC holds

The range disturbance and the physical speed have common values at a switch,
but each closed piece has its own derivative witnesses. A value bound alone
does not supply these witnesses. Monitoring the error acceleration also
needs a separate variation bound, here obtained from a derivative bound.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.EventDriven.Gap

/-- The physical range rate in (7.33), with constant lead speed. -/
def pathRate (σ₂ v : ℝ → ℝ) (lead t : ℝ) := σ₂ t + lead - v t

/-- A segment-local hypothesis. The two derivatives may have different
one-sided values on successive segments. -/
structure RegularRate (σ₂ v dσ₂ dv : ℝ → ℝ) (T : Set ℝ) (Lσ Lv : ℝ) : Prop where
  sigma : ∀ t ∈ T, HasDerivWithinAt σ₂ (dσ₂ t) T t
  speed : ∀ t ∈ T, HasDerivWithinAt v (dv t) T t
  boundσ : ∀ t ∈ T, |dσ₂ t| ≤ Lσ
  boundv : ∀ t ∈ T, |dv t| ≤ Lv

variable {σ₂ v dσ₂ dv : ℝ → ℝ} {T : Set ℝ} {Lσ Lv a b c s t u : ℝ}
  {A A' : Model} {x y : ℝ → Reading}

theorem RegularRate.deriv (h : RegularRate σ₂ v dσ₂ dv T Lσ Lv) (lead : ℝ) (ht : t ∈ T) :
    HasDerivWithinAt (pathRate σ₂ v lead) (dσ₂ t - dv t) T t :=
  ((h.sigma t ht).add_const lead).sub (h.speed t ht)

theorem RegularRate.continuous (h : RegularRate σ₂ v dσ₂ dv T Lσ Lv) (lead : ℝ) :
    ContinuousOn (pathRate σ₂ v lead) T :=
  fun _ ht ↦ (h.deriv lead ht).continuousWithinAt

theorem RegularRate.change (h : RegularRate σ₂ v dσ₂ dv (Icc a b) Lσ Lv)
    (lead : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    |pathRate σ₂ v lead t - pathRate σ₂ v lead s| ≤ (Lσ + Lv) * (t - s) := by
  have bound (r : ℝ) (hr : r ∈ Icc a b) : ‖dσ₂ r - dv r‖ ≤ Lσ + Lv := by
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add (h.boundσ r hr) (h.boundv r hr))
  have H := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun r ↦ dσ₂ r - dv r) (fun _ hr ↦ h.deriv lead hr) bound hs ht
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)] using H

/-- The measured derivative of distance error is the actual rate minus
the nominal one. The model speed need not equal the physical speed. -/
def TracksRate (A : Model) (x : ℝ → Reading) (σ₂ v : ℝ → ℝ) (T : Set ℝ) : Prop :=
  ∀ t ∈ T, (x t).r = σ₂ t - A.h₂ + (x t).v - v t

theorem TracksRate.rate (h : TracksRate A x σ₂ v T) (ht : t ∈ T) :
    A.rate (x t) = pathRate σ₂ v A.lead t := by
  rw [Model.rate, h t ht, pathRate]
  ring

/-- On a nondegenerate time domain, the model plus error acceleration
must agree with the derivative of the physical rate. -/
theorem RegularRate.second (h : RegularRate σ₂ v dσ₂ dv T Lσ Lv)
    (run : Follows A u x T) (track : TracksRate A x σ₂ v T)
    (ht : t ∈ T) (unique : UniqueDiffWithinAt ℝ T t) :
    A.second (x t) u = dσ₂ t - dv t := by
  have eq : HasDerivWithinAt (pathRate σ₂ v A.lead) (A.second (x t) u) T t :=
    (run.rate_deriv ht).congr (fun _ hr ↦ (track.rate hr).symm) (track.rate ht).symm
  exact unique.eq_deriv _ eq (h.deriv _ ht)

/-- Closed pieces sharing physical data agree on the first layer even
when the correction, model speed and force are all reset. -/
theorem TracksRate.link (h : TracksRate A x σ₂ v (Icc a b))
    (hR : TracksRate A' y σ₂ v (Icc b c)) (ha : a ≤ b) (hb : b ≤ c)
    (hlead : A.lead = A'.lead) (hg : (x b).gap = (y b).gap) :
    A.rate (x b) = A'.rate (y b) ∧
      A.rate (x b) + (x b).gap = A'.rate (y b) + (y b).gap := by
  rw [h.rate (right_mem_Icc.mpr ha), hR.rate (left_mem_Icc.mpr hb), hlead, hg]
  exact ⟨rfl, rfl⟩

/-- The first four slopes follow from the held equations. The last slope
is the jerk of the error channel, supplied independently. -/
def monitorSlope (A : Model) (u : ℝ) (p : Reading) (j : ℝ) : Channel → ℝ
  | .speed => A.speedDrift p.v + u / A.mass
  | .distance => A.h₂ + A.lead - p.v
  | .error => p.r
  | .rate => p.d
  | .accel => j

theorem Follows.slope (run : Follows A u x T) (B : Box) (ht : t ∈ T) {j : ℝ}
    (hj : HasDerivWithinAt (fun r ↦ (x r).d) j T t) (i : Channel) :
    HasDerivWithinAt (fun r ↦ B.signal (x r) i) (monitorSlope A u (x t) j i) T t := by
  cases i
  · exact (run.speed t ht).sub_const B.v
  · exact (run.distance t ht).sub_const B.z
  · exact run.error t ht
  · exact run.rate t ht
  · exact hj

theorem Follows.change (run : Follows A u x (Icc a b)) (B : Box)
    (jerk : ℝ → ℝ) (L : Channel → ℝ)
    (hj : ∀ r ∈ Icc a b, HasDerivWithinAt (fun p ↦ (x p).d) (jerk r) (Icc a b) r)
    (hL : ∀ r ∈ Icc a b, ∀ i, |monitorSlope A u (x r) (jerk r) i| ≤ L i)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) (i : Channel) :
    |B.signal (x t) i - B.signal (x s) i| ≤ L i * (t - s) := by
  have H := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun r ↦ monitorSlope A u (x r) (jerk r) i) (C := L i)
    (fun r hr ↦ run.slope B hr (hj r hr) i)
    (fun r hr ↦ by rw [Real.norm_eq_abs]; exact hL r hr i) hs ht
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)] using H

/-- One exact sample and five derivative bounds suffice to use the
sampled safety theorem. The buffer may be tight at the terminal time. -/
def Follows.guard (run : Follows A u x (Icc a b)) (B : Box)
    (jerk : ℝ → ℝ) (L : Channel → ℝ)
    (hj : ∀ r ∈ Icc a b, HasDerivWithinAt (fun p ↦ (x p).d) (jerk r) (Icc a b) r)
    (hn : ∀ i, 0 ≤ L i)
    (hL : ∀ r ∈ Icc a b, ∀ i, |monitorSlope A u (x r) (jerk r) i| ≤ L i)
    (hb : ∀ i, |B.signal (x a) i| + L i * (b - a) ≤ B.radius i) :
    Guard B x (Icc a b) where
  samples := {a}
  δ := b - a
  measured t := B.signal (x t)
  noise := 0
  L := L
  growth := hn
  cover _ ht := ⟨a, rfl, ⟨le_rfl, ht.1.trans ht.2⟩, ht.1, sub_le_sub_right ht.2 a⟩
  sensor := by simp
  change _ _ hs _ ht hst _ := run.change B jerk L hj hL hs ht hst
  buffer s hs _ i := by
    rw [mem_singleton_iff] at hs
    subst s
    simpa using hb i

end SafeAutonomyCBF.EventDriven.Gap
