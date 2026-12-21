module

public import ILeanSafeAutonomyCBF.Foundations.Comparison
public import ILeanSafeAutonomyCBF.Constraints.InputGeometry
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LineDeriv.Basic

set_option linter.style.header false

/-! # Feasibility-guided optimization in parameter space, §5.1.4

The clock in (5.9) is the search time. Acceptance refers only to the sign of
the learned score H. An online run and its feasibility require separate evidence.
The derivative of D in (5.11) is exact only where the activation score has a
differentiable realization. Algorithm 1 may supply an estimated linear cost.
-/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace SafeAutonomyCBF.Learning

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Direction constraints (5.10), (5.12). The derivative must exist at this point. -/
def guidedDirections (H : P → ℝ) (β : ℝ → ℝ) (box : Set P) (p : P) : Set P :=
  {ν | ν ∈ box ∧ DifferentiableAt ℝ H p ∧ 0 ≤ fderiv ℝ H p ν + β (H p)}

/-- A minimizer of the linear objective supplied to the LP, including feasibility.
The fallback in Algorithm 1 uses the original box as S. -/
def MinimizesSlope (S : Set P) (g : P →L[ℝ] ℝ) (ν : P) : Prop :=
  ν ∈ S ∧ IsMinOn g S ν

/-- The exact LP (5.12), with cost given by the derivative in (5.11). -/
def IsExactGuidedMin (H D : P → ℝ) (β : ℝ → ℝ) (box : Set P) (p ν : P) : Prop :=
  DifferentiableAt ℝ D p ∧ MinimizesSlope (guidedDirections H β box p) (fderiv ℝ D p) ν

variable {H D : P → ℝ} {β : ℝ → ℝ} {box : Set P} {p ν : P} {a b : ℝ}

/-- At a point accepted by the classifier, zero is feasible even for a flat H. -/
theorem zero_mem_guidedDirections (hH : DifferentiableAt ℝ H p)
    (hβ : IsExtendedClassK β a b) (hp : H p ∈ Ico 0 a) (hz : (0 : P) ∈ box) :
    (0 : P) ∈ guidedDirections H β box p := by
  refine ⟨hz, hH, ?_⟩
  rw [map_zero, zero_add]
  have h0 : (0 : ℝ) ∈ Ico (-b) a := ⟨neg_nonpos.mpr hβ.2.1.le, hβ.1⟩
  exact hβ.2.2.2.symm.trans_le
    (hβ.2.2.1.monotoneOn h0 ⟨h0.1.trans hp.1, hp.2⟩ hp.1)

/-- At any point, even a rejected one, test the largest attainable score slope. -/
theorem guidedDirections_nonempty_iff (hH : DifferentiableAt ℝ H p)
    (hv : ν ∈ box) (hm : IsMaxOn (fderiv ℝ H p) box ν) :
    (guidedDirections H β box p).Nonempty ↔ 0 ≤ fderiv ℝ H p ν + β (H p) := by
  constructor
  · rintro ⟨w, hw, _, hrow⟩
    exact hrow.trans (add_le_add_left (isMaxOn_iff.mp hm w hw) _)
  · exact fun hr ↦ ⟨ν, hv, hH, hr⟩

/-- A nonempty LP on a compact direction box attains any linear objective. -/
theorem exists_guidedMin (g : P →L[ℝ] ℝ) (hc : IsCompact box)
    (hne : (guidedDirections H β box p).Nonempty) :
    ∃ ν, MinimizesSlope (guidedDirections H β box p) g ν := by
  have hH := hne.choose_spec.2.1
  have hclosed : IsClosed {v | 0 ≤ fderiv ℝ H p v + β (H p)} :=
    isClosed_le continuous_const ((fderiv ℝ H p).continuous.add continuous_const)
  have compact : IsCompact (guidedDirections H β box p) := by
    simpa only [guidedDirections, hH, true_and, inter_def, mem_ofPred_eq] using
      hc.inter_right hclosed
  exact compact.exists_isMinOn hne g.continuous.continuousOn

/-- An accepted point admits an exact optimum under the component bounds of (5.12). -/
theorem exists_exactGuidedMin_euclidean {ι : Type*} [Fintype ι]
    {H D : EuclideanSpace ℝ ι → ℝ} {p : EuclideanSpace ℝ ι} {lo hi : ι → ℝ}
    (hH : DifferentiableAt ℝ H p) (hD : DifferentiableAt ℝ D p)
    (hβ : IsExtendedClassK β a b) (hp : H p ∈ Ico 0 a)
    (hb : ∀ i, lo i ≤ 0 ∧ 0 ≤ hi i) :
    ∃ ν, IsExactGuidedMin H D β (InputBox.euclidean lo hi).inputs p ν := by
  have hz : (0 : EuclideanSpace ℝ ι) ∈ (InputBox.euclidean lo hi).inputs :=
    InputBox.mem_euclidean.mpr hb
  obtain ⟨ν, hν⟩ := exists_guidedMin (fderiv ℝ D p) (InputBox.isCompact_euclidean lo hi)
    ⟨0, zero_mem_guidedDirections hH hβ hp hz⟩
  exact ⟨ν, hD, hν⟩

/-- Comparing with zero bounds the supplied slope, including for estimated costs. -/
theorem MinimizesSlope.nonpos {g : P →L[ℝ] ℝ} (hm : MinimizesSlope box g ν)
    (hz : (0 : P) ∈ box) : g ν ≤ 0 :=
  (isMinOn_iff.mp hm.2 0 hz).trans_eq (map_zero g)

/-- Exact optimality at an accepted point gives a nonpositive true derivative. -/
theorem IsExactGuidedMin.nonpos (hm : IsExactGuidedMin H D β box p ν)
    (hβ : IsExtendedClassK β a b) (hp : H p ∈ Ico 0 a) (hz : (0 : P) ∈ box) :
    fderiv ℝ D p ν ≤ 0 :=
  hm.2.nonpos (zero_mem_guidedDirections hm.2.1.2.1 hβ hp hz)

/-- Dynamics and initial value in (5.9). Acceptance along the flow is a conclusion
under the derivative condition (5.10), not part of this hypothesis. -/
def IsParameterFlow (x v : ℝ → P) (p : P) (s t : ℝ) : Prop :=
  x s = p ∧ ∀ r ∈ Icc s t, HasDerivWithinAt x (v r) (Icc s t) r

variable {x v : ℝ → P} {s t : ℝ}

/-- Chain rule (5.11) along the auxiliary dynamics, including one-sided endpoints. -/
theorem IsParameterFlow.hasDerivWithinAt (hf : IsParameterFlow x v p s t)
    {r : ℝ} (hr : r ∈ Icc s t) (hD : DifferentiableAt ℝ D (x r)) :
    HasDerivWithinAt (D ∘ x) (fderiv ℝ D (x r) (v r)) (Icc s t) r :=
  hD.hasFDerivAt.comp_hasDerivWithinAt r (hf.2 r hr)

/-- Continuous enforcement of (5.10) preserves classifier acceptance (5.8). -/
theorem IsParameterFlow.accepted (hf : IsParameterFlow x v p s t)
    (hp : 0 ≤ H p) (hβ : IsExtendedClassK β a b)
    (hl : ∀ r ∈ Icc s t, -b ≤ H (x r))
    (hrow : ∀ r ∈ Icc s t, v r ∈ guidedDirections H β box (x r)) :
    ∀ r ∈ Icc s t, 0 ≤ H (x r) := by
  refine nonneg_of_deriv_nonneg_of_neg_on (y := H ∘ x)
    (dy := fun r ↦ fderiv ℝ H (x r) (v r)) (by simpa [hf.1] using hp)
    (fun r hr ↦ hf.hasDerivWithinAt hr (hrow r hr).2.1) ?_
  intro r hr hneg
  exact (hrow r hr).2.2.trans (add_le_of_nonpos_right
    (hβ.nonpos_of_nonpos (hl r hr) hneg.le))

/-- Exact LP solutions throughout a search interval preserve acceptance and
make the objective nonincreasing. Existence of this flow is a separate premise. -/
theorem IsParameterFlow.accepted_antitone (hf : IsParameterFlow x v p s t)
    (hp : 0 ≤ H p) (hβ : IsExtendedClassK β a b)
    (hrange : ∀ r ∈ Icc s t, H (x r) ∈ Ico (-b) a) (hz : (0 : P) ∈ box)
    (hm : ∀ r ∈ Icc s t, IsExactGuidedMin H D β box (x r) (v r)) :
    (∀ r ∈ Icc s t, 0 ≤ H (x r)) ∧ AntitoneOn (D ∘ x) (Icc s t) := by
  have ha := hf.accepted hp hβ (fun r hr ↦ (hrange r hr).1) (fun r hr ↦ (hm r hr).2.1)
  have hd := fun r (hr : r ∈ Icc s t) ↦ hf.hasDerivWithinAt hr (hm r hr).1
  refine ⟨ha, antitoneOn_of_hasDerivWithinAt_nonpos
    (f' := fun r ↦ fderiv ℝ D (x r) (v r)) (convex_Icc s t)
    (fun r hr ↦ (hd r hr).continuousWithinAt)
    (fun r hr ↦ (hd r (interior_subset hr)).mono interior_subset) ?_⟩
  intro r hr
  have h := interior_subset hr
  exact (hm r h).nonpos hβ ⟨ha r h, (hrange r h).2⟩ hz

/-- A finite-step repair. With a strictly negative true slope, sufficiently short
positive holds decrease D and retain acceptance from the interior or with a
strictly inward direction on the boundary. No fixed step size is asserted. -/
theorem accepted_descent_smallStep (hH : DifferentiableAt ℝ H p)
    (hD : DifferentiableAt ℝ D p) (hd : fderiv ℝ D p ν < 0)
    (hi : 0 < H p ∨ H p = 0 ∧ 0 < fderiv ℝ H p ν) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < H (p + h • ν) ∧ D (p + h • ν) < D p := by
  have dH : HasDerivAt (fun h : ℝ ↦ H (p + h • ν)) (fderiv ℝ H p ν) 0 :=
    hH.hasFDerivAt.hasLineDerivAt ν
  have dD : HasDerivAt (fun h : ℝ ↦ D (p + h • ν)) (fderiv ℝ D p ν) 0 :=
    hD.hasFDerivAt.hasLineDerivAt ν
  refine Filter.Eventually.and ?_ ?_
  · rcases hi with hi | ⟨h0, hs⟩
    · exact dH.continuousAt.continuousWithinAt.eventually (lt_mem_nhds (by simpa using hi))
    · filter_upwards [dH.tendsto_slope_zero_right.eventually (lt_mem_nhds hs),
        self_mem_nhdsWithin] with h hh (hh' : 0 < h)
      simpa [smul_eq_mul, h0, inv_pos.mpr hh', mul_pos_iff_of_pos_left] using hh
  · filter_upwards [dD.tendsto_slope_zero_right.eventually (gt_mem_nhds hd),
      self_mem_nhdsWithin] with h hh (hh' : 0 < h)
    apply sub_neg.mp
    apply (mul_lt_mul_iff_right₀ (inv_pos.mpr hh')).mp
    simpa [smul_eq_mul] using hh

/-- Algorithm 1 with an estimated objective. One feasible direction improving
the estimate by more than the optimizer's slope error certifies true local descent.
The one-sided error bound is required only at the returned direction. -/
theorem MinimizesSlope.descent_of_error {g : P →L[ℝ] ℝ} {ε : ℝ}
    (hm : MinimizesSlope (guidedDirections H β box p) g ν)
    (hD : DifferentiableAt ℝ D p) (herr : fderiv ℝ D p ν - g ν ≤ ε)
    (hw : ∃ w ∈ guidedDirections H β box p, g w < -ε)
    (hi : 0 < H p ∨ H p = 0 ∧ 0 < fderiv ℝ H p ν) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < H (p + h • ν) ∧ D (p + h • ν) < D p := by
  obtain ⟨w, hw, hlt⟩ := hw
  have hν := (isMinOn_iff.mp hm.2 w hw).trans_lt hlt
  apply accepted_descent_smallStep hm.1.2.1 hD _ hi
  exact (sub_le_iff_le_add.mp herr).trans_lt (by
    simpa only [add_neg_cancel] using add_lt_add_right hν ε)

end SafeAutonomyCBF.Learning
