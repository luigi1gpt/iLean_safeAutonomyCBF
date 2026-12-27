module

public import ILeanSafeAutonomyCBF.EventDriven.Envelope
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

set_option linter.style.header false

@[expose] public noncomputable section

open Set SafeAutonomyCBF.ModelMatching

namespace SafeAutonomyCBF.EventDriven

variable {E U ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

variable {C : Cell E ι}

/-- The extra rate variable of (7.14) does not change the search space of
(7.12), (7.13) or (7.15) after projection. -/
theorem Cell.project_iff (hv : ∀ i, 0 ≤ C.v i) (y e : E) :
    (∃ d, (y, e, d) ∈ C.points) ↔
      y ∈ modelBox C.c C.X C.center C.s ∧ (∀ i, |C.c i e| ≤ C.w i) ∧ 0 ≤ C.b (y + e) := by
  refine ⟨fun ⟨_, hp⟩ ↦ ⟨hp.1, hp.2.1, hp.2.2.1⟩,
    fun ⟨hy, he, hb⟩ ↦ ⟨0, hy, he, hb, fun i ↦ ?_⟩⟩
  simpa using hv i

/-- A safe synchronized reset already gives a witness for all the searches. -/
theorem Cell.points_nonempty (hx : C.center ∈ C.X) (hb : 0 ≤ C.b C.center)
    (hw : ∀ i, 0 ≤ C.w i) (hv : ∀ i, 0 ≤ C.v i) (hs : ∀ i, 0 ≤ C.s i) :
    C.points.Nonempty := by
  refine ⟨(C.center, 0, 0), mem_modelBox_iff.mpr ⟨hx, fun i ↦ ?_⟩,
    fun i ↦ ?_, ?_, fun i ↦ ?_⟩
  · simpa using hs i
  · simpa using hw i
  · simpa using hb
  · simpa using hv i

/-- Full finite coordinates and a closed ambient domain suffice for compactness.
Bounds on an arbitrary family of partial measurements need not be compact. -/
theorem Cell.points_compact [Finite ι] (e : E ≃L[ℝ] (ι → ℝ)) (he : ∀ z i, e z i = C.c i z)
    (hx : IsClosed C.X) (hb : Continuous C.b) : IsCompact C.points := by
  have box (l h : ι → ℝ) : IsCompact {z | ∀ i, l i ≤ C.c i z ∧ C.c i z ≤ h i} := by
    have eq : {z | ∀ i, l i ≤ C.c i z ∧ C.c i z ≤ h i} = e ⁻¹' Icc l h := by
      ext z
      change (∀ i, l i ≤ C.c i z ∧ C.c i z ≤ h i) ↔
        (∀ i, l i ≤ e z i) ∧ ∀ i, e z i ≤ h i
      simp only [he, forall_and]
    rw [eq]
    exact e.toHomeomorph.isClosedEmbedding.isCompact_preimage isCompact_Icc
  have symmBox (r : ι → ℝ) : IsCompact {z | ∀ i, |C.c i z| ≤ r i} := by
    simp only [abs_le]
    exact box (fun i ↦ -r i) r
  have model : IsCompact (modelBox C.c C.X C.center C.s) :=
    (box (fun i ↦ C.c i C.center - C.s i) (fun i ↦ C.c i C.center + C.s i)).inter_left hx
  have safe : IsClosed {p : E × E × E | 0 ≤ C.b (p.1 + p.2.1)} :=
    isClosed_le continuous_const (hb.comp (continuous_fst.add continuous_snd.fst))
  convert (model.prod ((symmBox C.w).prod (symmBox C.v)) |>.inter_right safe) using 1
  ext p
  simp only [Cell.points, mem_ofPred_eq, mem_inter_iff, mem_prod]
  tauto

/-- Existence of all extrema, including the joint minimum of Remark 7.1.
The comparison function only needs continuity on the nonnegative half-line. -/
theorem Exact.exists_with_joint (A : ControlAffineSystem E U) (dir : κ → U)
    {α : ℝ → ℝ} (hn : C.points.Nonempty) (hc : IsCompact C.points)
    (hb : ContDiff ℝ 1 C.b) (ha : ContinuousOn α (Ici 0)) :
    ∃ R : Envelope κ, Exact C A α dir R ∧
      ∃ j, IsLeast (C.base A α '' C.points) j := by
  have hs : Continuous (fun p : E × E × E ↦ p.1 + p.2.1) := continuous_fst.add continuous_snd.fst
  have hd := (hb.continuous_fderiv one_ne_zero).comp hs
  have hf : Continuous (C.drift A) := hd.clm_apply (A.drift_lip.continuous.comp continuous_fst)
  have hk : ContinuousOn (C.comparison α) C.points :=
    ha.comp (hb.continuous.comp hs).continuousOn fun _ hp ↦ hp.2.2.1
  have hv : Continuous C.noise := hd.clm_apply continuous_snd.snd
  have hg (i : κ) : Continuous (C.col A (dir i)) :=
    hd.clm_apply ((A.gain_lip.continuous.comp continuous_fst).clm_apply continuous_const)
  obtain ⟨f, h₁⟩ := (hc.image hf).exists_isLeast (hn.image _)
  obtain ⟨k, h₂⟩ := (hc.image_of_continuousOn hk).exists_isLeast (hn.image _)
  obtain ⟨d, h₃⟩ := (hc.image hv).exists_isLeast (hn.image _)
  choose lo h₄ using fun i ↦ (hc.image (hg i)).exists_isLeast (hn.image _)
  choose hi h₅ using fun i ↦ (hc.image (hg i)).exists_isGreatest (hn.image _)
  refine ⟨⟨f, k, d, lo, hi⟩, ⟨h₁, h₂, h₃, h₄, h₅⟩, ?_⟩
  exact (hc.image_of_continuousOn ((hf.continuousOn.add hk).add hv.continuousOn)).exists_isLeast
    (hn.image _)

end SafeAutonomyCBF.EventDriven
