module

public import ILeanSafeAutonomyCBF.Invariance.Interval
public import ILeanSafeAutonomyCBF.Invariance.RegularBoundary
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope

set_option linter.style.header false

/-!
# Nagumo's criterion for a regular superlevel set (Equation (2.6))

Necessity uses one solution through the zero-level point at the time in question.
Sufficiency uses the ascent direction in `forwardInvariant_of_boundary`, without
an existence hypothesis. A time-dependent field requires separate restart times.
-/

public section

open Filter Set Topology

namespace SafeAutonomyCBF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : ℝ × E → E} {b : E → ℝ} {x : ℝ → E} {z : E} {a d : ℝ}

/-- A solution safe immediately to the right of a zero has nonnegative barrier
derivative there. The time domain must contain a right neighborhood, including `a`. -/
theorem IsSolutionOn.boundary_nonneg {I : Set ℝ} (hx : IsSolutionOn F x I)
    (ha : I ∈ 𝓝[≥] a) (hb : DifferentiableAt ℝ b (x a)) (hz : b (x a) = 0)
    (hs : ∀ᶠ t in 𝓝[>] a, x t ∈ safeSet b) :
    0 ≤ fderiv ℝ b (x a) (F (a, x a)) := by
  have hd := hb.hasFDerivAt.comp_hasDerivWithinAt a
    ((hx a (mem_of_mem_nhdsWithin self_mem_Ici ha)).mono_of_mem_nhdsWithin ha)
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left] at hd
  apply ge_of_tendsto hd
  filter_upwards [self_mem_nhdsWithin, hs] with t ht hsafe
  exact (slope_nonneg_iff_of_le (le_of_lt ht)).2 (hz.le.trans hsafe)

/-- Invariance on a nontrivial interval tests the field at its left endpoint
provided a solution through the point exists on that interval. -/
theorem IsForwardInvariantOn.boundary_nonneg (hinv : IsForwardInvariantOn F (safeSet b) a d)
    (had : a < d) (hb : DifferentiableAt ℝ b z) (hz : b z = 0)
    (hex : ∃ x, IsSolutionOn F x (Icc a d) ∧ x a = z) :
    0 ≤ fderiv ℝ b z (F (a, z)) := by
  obtain ⟨x, hx, rfl⟩ := hex
  apply hx.boundary_nonneg (Icc_mem_nhdsGE had) hb hz
  filter_upwards [Ioc_mem_nhdsGT had] with t ht
  exact hinv x hx hz.ge t (Ioc_subset_Icc_self ht)

/-- Invariance from `a` yields the boundary inequality at `a`, for each point
admitting a solution on that ray. No extension of finite solutions is assumed. -/
theorem IsForwardInvariantFrom.boundary_nonneg (hinv : IsForwardInvariantFrom F (safeSet b) a)
    (hb : DifferentiableAt ℝ b z) (hz : b z = 0)
    (hex : ∃ x, IsSolutionFrom F x a ∧ x a = z) :
    0 ≤ fderiv ℝ b z (F (a, z)) := by
  obtain ⟨x, hx, rfl⟩ := hex
  apply IsSolutionOn.boundary_nonneg (I := Ici a) hx self_mem_nhdsWithin hb hz
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact hinv x hx hz.ge t (le_of_lt ht)

/-- Translate the sufficient regular-boundary criterion to any starting time. -/
theorem forwardInvariantFrom_of_boundary (hF : LocallyLipschitz F) (hb : ContDiff ℝ 1 b)
    (hreg : ∀ z, b z = 0 → ∃ v, 0 < fderiv ℝ b z v)
    (hin : ∀ t ≥ a, ∀ z, b z = 0 → 0 ≤ fderiv ℝ b z (F (t, z))) :
    IsForwardInvariantFrom F (safeSet b) a := by
  let G (p : ℝ × E) := F (a + p.1, p.2)
  have hG : LocallyLipschitz G :=
    hF.comp (((LipschitzWith.const a).add LipschitzWith.prod_fst).prodMk
      LipschitzWith.prod_snd).locallyLipschitz
  have h := forwardInvariant_of_boundary hG hb hreg
    (fun t ht ↦ hin (a + t) (le_add_of_nonneg_right ht))
  intro y hy hy₀ t ht
  let shift (s : ℝ) := a + s
  have hmap : MapsTo shift (Ici 0) (Ici a) := fun _ hs ↦ le_add_of_nonneg_right hs
  have hsol : IsSolution G (y ∘ shift) := by
    intro s hs
    have hshift : HasDerivWithinAt shift 1 (Ici 0) s :=
      ((hasDerivAt_id' s).const_add a).hasDerivWithinAt
    simpa only [one_smul, G, shift, Function.comp_apply] using (hy _ (hmap hs)).scomp s hshift hmap
  simpa only [Function.comp_apply, shift, add_sub_cancel] using
    h _ hsol (by simpa [shift] using hy₀) (t - a) (sub_nonneg.mpr ht)

/-- For a time-dependent field, test invariance from every start at or after `a`.
Only the zero-level initial states need ray solutions for the forward implication. -/
theorem forall_forwardInvariantFrom_iff_boundary (hF : LocallyLipschitz F)
    (hb : ContDiff ℝ 1 b) (hreg : ∀ z, b z = 0 → ∃ v, 0 < fderiv ℝ b z v)
    (hex : ∀ t ≥ a, ∀ z, b z = 0 → ∃ x, IsSolutionFrom F x t ∧ x t = z) :
    (∀ t ≥ a, IsForwardInvariantFrom F (safeSet b) t) ↔
      ∀ t ≥ a, ∀ z, b z = 0 → 0 ≤ fderiv ℝ b z (F (t, z)) := by
  constructor
  · intro hinv t ht w hw
    exact (hinv t ht).boundary_nonneg (hb.differentiable one_ne_zero w) hw
      (hex t ht w hw)
  · intro hin t ht
    exact forwardInvariantFrom_of_boundary hF hb hreg fun s hs ↦ hin s (ht.trans hs)

/-- Equation (2.6) for an autonomous field and a regular defining function.
Time zero suffices here because the velocity does not depend on the start time. -/
theorem forwardInvariant_iff_boundary_autonomous {f : E → E} (hf : LocallyLipschitz f)
    (hb : ContDiff ℝ 1 b) (hreg : ∀ z, b z = 0 → ∃ v, 0 < fderiv ℝ b z v)
    (hex : ∀ z, b z = 0 → ∃ x, IsSolution (fun p ↦ f p.2) x ∧ x 0 = z) :
    IsForwardInvariant (fun p ↦ f p.2) (safeSet b) ↔
      ∀ z, b z = 0 → 0 ≤ fderiv ℝ b z (f z) := by
  constructor
  · intro hinv w hw
    exact (isForwardInvariantFrom_zero_iff.mpr hinv).boundary_nonneg
      (hb.differentiable one_ne_zero w) hw (hex w hw)
  · intro hin
    exact forwardInvariant_of_boundary (hf.comp LipschitzWith.prod_snd.locallyLipschitz)
      hb hreg (fun _ _ ↦ hin)

end SafeAutonomyCBF
