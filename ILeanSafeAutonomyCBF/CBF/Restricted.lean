module

public import ILeanSafeAutonomyCBF.CBF.Basic

set_option linter.style.header false

/-! # State-restricted CBF conditions and boundary obstructions

Only the state quantifiers in the input and regularity conditions are
restricted. The ambient differentiability and class K requirements of
Definition 2.3 are unchanged. This certificate does not keep a trajectory
inside the chosen domain.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.ControlAffineSystem

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {S : ControlAffineSystem E U}
  {b : E → ℝ} {α : ℝ → ℝ} {X Y : Set E} {x : E} {c : ℝ}

/-- Definition 2.3 with the two pointwise tests restricted to `X`. -/
structure IsCBFWithOn (S : ControlAffineSystem E U) (b : E → ℝ) (α : ℝ → ℝ)
    (X : Set E) : Prop where
  smooth : ContDiff ℝ 1 b
  classK : IsClassKFor α b
  sup_nonneg : ∀ x ∈ X, 0 ≤ b x →
    (0 : EReal) ≤ ⨆ u : S.inputs, (S.cbfValue b α x u : EReal)
  regular : ∀ x ∈ X, b x = 0 → S.lieG b x ≠ 0

/-- A global certificate works on every domain. -/
theorem IsCBFWith.restrict (h : S.IsCBFWith b α) (X : Set E) : S.IsCBFWithOn b α X :=
  ⟨h.smooth, h.classK, fun z _ ↦ h.sup_nonneg z, fun z _ ↦ h.regular z⟩

/-- Shrinking the state domain preserves the certificate with the same gain. -/
theorem IsCBFWithOn.mono (h : S.IsCBFWithOn b α X) (hYX : Y ⊆ X) : S.IsCBFWithOn b α Y :=
  ⟨h.smooth, h.classK, fun z hz ↦ h.sup_nonneg z (hYX hz), fun z hz ↦ h.regular z (hYX hz)⟩

/-- The unrestricted version coincides with the original definition. -/
theorem isCBFWithOn_univ_iff : S.IsCBFWithOn b α univ ↔ S.IsCBFWith b α :=
  ⟨fun h ↦ ⟨h.smooth, h.classK, fun z ↦ h.sup_nonneg z (mem_univ z),
    fun z ↦ h.regular z (mem_univ z)⟩, fun h ↦ h.restrict univ⟩

/-- An admissible witness at each safe state in the domain suffices. -/
theorem IsCBFWithOn.of_witness (hs : ContDiff ℝ 1 b) (hk : IsClassKFor α b)
    (hr : ∀ z ∈ X, b z = 0 → S.lieG b z ≠ 0)
    (hw : ∀ z ∈ X, 0 ≤ b z → (S.safeInputs b α z).Nonempty) : S.IsCBFWithOn b α X := by
  refine ⟨hs, hk, ?_, hr⟩
  intro z hz hb
  obtain ⟨u, hu, hv⟩ := hw z hz hb
  exact (EReal.coe_nonneg.mpr hv).trans
    (le_iSup (fun v : S.inputs ↦ (S.cbfValue b α z v : EReal)) ⟨u, hu⟩)

/-- At level zero every class K term vanishes. Any uniform upper bound
on the remaining row must be nonnegative, even without attainment. -/
theorem IsCBFWithOn.boundary_bound (h : S.IsCBFWithOn b α X) (hx : x ∈ X)
    (hb : b x = 0) (hu : ∀ u ∈ S.inputs, S.cbfValue b (fun _ ↦ 0) x u ≤ c) : 0 ≤ c := by
  apply EReal.coe_nonneg.mp
  refine (h.sup_nonneg x hx hb.ge).trans (iSup_le fun u ↦ EReal.coe_le_coe_iff.mpr ?_)
  simpa only [cbfValue, hb, h.classK.zero] using hu u u.property

/-- One boundary point with a strictly negative uniform bound refutes
every possible gain in the global certificate. -/
theorem not_isCBF_of_boundary_bound (hb : b x = 0) (hc : c < 0)
    (h : ∀ u ∈ S.inputs, S.cbfValue b (fun _ ↦ 0) x u ≤ c) : ¬ S.IsCBF b := by
  rintro ⟨_, hk⟩
  exact hc.not_ge ((hk.restrict univ).boundary_bound (mem_univ x) hb h)

end SafeAutonomyCBF.ControlAffineSystem
