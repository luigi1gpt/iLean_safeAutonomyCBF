module

public import ILeanSafeAutonomyCBF.Learning.Replay
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Order.Filter.Finite

set_option linter.style.header false

/-! # Actual first-activation scores and exact search slopes (§5.1)

The score is a partial graph. A differentiable objective can stand for it
only where the selected experiments actually give this objective locally.
The finite-grid certificate uses persistence of equality at one tick and
continuity with nonzero values at earlier ticks.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace SafeAutonomyCBF.Learning.Offline

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  (A : Offline P)

/-- Local realization of the score of the designated observation. This
does not require the parameter to pass the separate feasibility test. -/
def RealizesNear (D : P → ℝ) (p : P) : Prop :=
  ∀ᶠ q in 𝓝 p, (A.observe q).Score (D q)

variable {A} {p : P} {D G H : P → ℝ} {β : ℝ → ℝ} {box : Set P} {ν : P}

omit [NormedSpace ℝ P] in
/-- Missing contact at the base point rules out every local realization. -/
theorem not_realizesNear (h : ¬ ∃ d, (A.observe p).Score d) (D : P → ℝ) :
    ¬ A.RealizesNear D p :=
  fun g ↦ h ⟨D p, (show ∀ᶠ q in 𝓝 p, (A.observe q).Score (D q) from g).self_of_nhds⟩

omit [NormedSpace ℝ P] in
/-- The single-valued graph fixes the germ of any realizing function. -/
theorem RealizesNear.eventuallyEq (h : A.RealizesNear D p) (g : A.RealizesNear G p) :
    D =ᶠ[𝓝 p] G :=
  (Filter.Eventually.and h g).mono fun _ hq ↦ hq.1.unique hq.2

/-- Differentiability does not depend on the chosen total extension. -/
theorem RealizesNear.differentiableAt_iff (h : A.RealizesNear D p) (g : A.RealizesNear G p) :
    DifferentiableAt ℝ D p ↔ DifferentiableAt ℝ G p :=
  (h.eventuallyEq g).differentiableAt_iff

/-- Equality of Lean's derivative operators. Use the differentiability
hypothesis separately before interpreting either side as a slope. -/
theorem RealizesNear.fderiv_eq (h : A.RealizesNear D p) (g : A.RealizesNear G p) :
    fderiv ℝ D p = fderiv ℝ G p :=
  (h.eventuallyEq g).fderiv_eq

/-- Transport a certified derivative to any other actual score realization. -/
theorem RealizesNear.hasFDerivAt (h : A.RealizesNear D p) (g : A.RealizesNear G p)
    {L : P →L[ℝ] ℝ} (hg : HasFDerivAt G L p) : HasFDerivAt D L p :=
  hg.congr_of_eventuallyEq (h.eventuallyEq g)

/-- The exact LP in (5.12) is independent of the realization. Equality of
the objective values at p alone does not supply the two local hypotheses. -/
theorem RealizesNear.exactGuided_iff (h : A.RealizesNear D p) (g : A.RealizesNear G p) :
    IsExactGuidedMin H D β box p ν ↔ IsExactGuidedMin H G β box p ν := by
  unfold IsExactGuidedMin
  rw [h.differentiableAt_iff g, h.fderiv_eq g]

/-- Chain rule (5.11) for a locally measured score with independently
certified parameter derivative L, also at search-time endpoints. -/
theorem RealizesNear.along_flow {x v : ℝ → P} {a b t : ℝ}
    (h : A.RealizesNear D (x t)) (g : A.RealizesNear G (x t))
    {L : P →L[ℝ] ℝ} (hg : HasFDerivAt G L (x t)) (hf : IsParameterFlow x v p a b)
    (ht : t ∈ Icc a b) :
    HasDerivWithinAt (D ∘ x) (L (v t)) (Icc a b) t := by
  have hd := h.hasFDerivAt g hg
  simpa only [hd.fderiv] using hf.hasDerivWithinAt ht hd.differentiableAt

omit [NormedSpace ℝ P] in
/-- A tested equality must persist locally. Nonzero earlier samples persist
automatically by continuity, using finiteness of the strict prefix. -/
theorem first_grid {τ : ℕ → ℝ} {k n : ℕ} (hτ : StrictMono τ) (hk : k < n)
    (hw : ∀ᶠ q in 𝓝 p, (A.observe q).window = τ '' Iio n)
    (hz : ∀ᶠ q in 𝓝 p, (A.observe q).residual (τ k) = 0)
    (he : ∀ i < k, (A.observe p).residual (τ i) ≠ 0)
    (hc : ∀ i < k, ContinuousAt (fun q ↦ (A.observe q).residual (τ i)) p) :
    ∀ᶠ q in 𝓝 p, (A.observe q).First (τ k) := by
  have earlier : ∀ᶠ q in 𝓝 p, ∀ i ∈ Iio k, (A.observe q).residual (τ i) ≠ 0 :=
    (eventually_all_finite (finite_Iio k)).mpr fun i hi ↦
      (hc i hi).eventually_ne (he i hi)
  filter_upwards [hw, hz, earlier] with q hq hzero hprev
  refine ⟨⟨hq.symm ▸ mem_image_of_mem τ hk, hzero⟩, ?_⟩
  rintro t ⟨ht, ht0⟩
  rw [hq] at ht
  obtain ⟨i, _, rfl⟩ := ht
  exact hτ.monotone (le_of_not_gt fun hi ↦ hprev i hi ht0)

omit [NormedSpace ℝ P] in
/-- On a stable grid branch the margin at the fixed tick realizes (5.5). -/
theorem realizesNear_grid {τ : ℕ → ℝ} {k n : ℕ} (hτ : StrictMono τ) (hk : k < n)
    (hw : ∀ᶠ q in 𝓝 p, (A.observe q).window = τ '' Iio n)
    (hz : ∀ᶠ q in 𝓝 p, (A.observe q).residual (τ k) = 0)
    (he : ∀ i < k, (A.observe p).residual (τ i) ≠ 0)
    (hc : ∀ i < k, ContinuousAt (fun q ↦ (A.observe q).residual (τ i)) p) :
    A.RealizesNear (fun q ↦ (A.observe q).margin (τ k)) p :=
  (first_grid hτ hk hw hz he hc).mono fun _ hq ↦ ⟨_, hq, rfl⟩

end SafeAutonomyCBF.Learning.Offline
