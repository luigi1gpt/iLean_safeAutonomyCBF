module

public import ILeanSafeAutonomyCBF.Learning.StateLabels
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Order.OrderClosed

set_option linter.style.header false

/-!
# Continuous realization of the nonnegative test (5.20)

A state label only constrains scores on the comparison domain. A continuous
score on all of feature space must also accept limits of positive features.
The negative distance to that feature set realizes exactly its closure;
the empty positive class is handled separately.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.Learning

variable {E Z : Type*} {z : E → Z} {H : Z → ℝ} {F : E → Prop} {Ω D : Set E}

/-- Only the composite needs to be continuous on the comparison domain.
The positive set is closed in that subspace, even for a nonclosed domain. -/
theorem FitsStates.isClosed_on [TopologicalSpace E] (h : FitsStates z H F Ω)
    (hc : ContinuousOn (H ∘ z) Ω) :
    IsClosed ((Subtype.val : Ω → E) ⁻¹' {x | F x}) := by
  have eq : (Subtype.val : Ω → E) ⁻¹' {x | F x} =
      {x : Ω | 0 ≤ H (z x)} := Set.ext fun x ↦ (h x x.property).symm
  rw [eq]
  exact isClosed_le continuous_const (continuousOn_iff_continuous_domRestrict.mp hc)

/-- With all states compared the actual target must be closed. -/
theorem FitsStates.isClosed [TopologicalSpace E] (h : FitsStates z H (· ∈ D) univ)
    (hc : Continuous (H ∘ z)) : IsClosed D := by
  have eq : D = {x | 0 ≤ H (z x)} := Set.ext fun x ↦ (h x (mem_univ _)).symm
  rw [eq]
  exact isClosed_le continuous_const hc

/-- Continuity of the feature score forces every observed feature in
the closure of the positive features to carry a positive label. -/
theorem FitsStates.of_mem_featureClosure [TopologicalSpace Z] (h : FitsStates z H F Ω)
    (hc : Continuous H) {x : E} (hx : x ∈ Ω) (hz : z x ∈ closure (z '' {y ∈ Ω | F y})) :
    F x := by
  apply (h x hx).mp
  have sub : z '' {y ∈ Ω | F y} ⊆ {w | 0 ≤ H w} := by
    rintro _ ⟨y, ⟨hy, hf⟩, rfl⟩
    exact (h y hy).mpr hf
  exact closure_minimal sub (isClosed_le continuous_const hc) hz

section FeatureSpace

variable [PseudoMetricSpace Z]

/-- A nonpositive score, with the empty class rejected everywhere.
The positive decision uses a weak inequality, so zero counts as acceptance. -/
def distanceScore (A : Set Z) : Z → ℝ := by
  classical
  exact if A.Nonempty then fun w ↦ -Metric.infDist w A else fun _ ↦ -1

theorem lipschitz_distanceScore (A : Set Z) : LipschitzWith 1 (distanceScore A) := by
  unfold distanceScore
  split
  · exact (Metric.lipschitz_infDist_pt A).neg
  · exact (LipschitzWith.const _).weaken zero_le_one

theorem distanceScore_nonneg_iff {A : Set Z} {w : Z} :
    0 ≤ distanceScore A w ↔ w ∈ closure A := by
  rcases A.eq_empty_or_nonempty with rfl | ha
  · simp [distanceScore]
  rw [distanceScore, ite_eq_left ha, Metric.mem_closure_iff_infDist_zero ha, neg_nonneg]
  exact ⟨fun h ↦ le_antisymm h Metric.infDist_nonneg, fun h ↦ h.le⟩

/-- No negative feature can collide with, or be a limit of, positive
features. This suffices even with Lipschitz constant one. -/
theorem exists_lipschitz_fitsStates_iff :
    (∃ H, LipschitzWith 1 H ∧ FitsStates z H F Ω) ↔
      ∀ x ∈ Ω, z x ∈ closure (z '' {y ∈ Ω | F y}) → F x := by
  constructor
  · rintro ⟨H, hL, fit⟩ x hx
    exact fit.of_mem_featureClosure hL.continuous hx
  · intro h
    refine ⟨distanceScore (z '' {y ∈ Ω | F y}), lipschitz_distanceScore _, ?_⟩
    intro x hx
    rw [distanceScore_nonneg_iff]
    exact ⟨h x hx, fun hf ↦ subset_closure ⟨x, ⟨hx, hf⟩, rfl⟩⟩

/-- Exact criterion for a continuous score on feature space. This does
not require a topology on the state space or continuity of the features. -/
theorem exists_continuous_fitsStates_iff :
    (∃ H, Continuous H ∧ FitsStates z H F Ω) ↔
      ∀ x ∈ Ω, z x ∈ closure (z '' {y ∈ Ω | F y}) → F x := by
  constructor
  · rintro ⟨H, hc, fit⟩ x hx
    exact fit.of_mem_featureClosure hc hx
  · intro h
    obtain ⟨H, hL, fit⟩ := exists_lipschitz_fitsStates_iff.mpr h
    exact ⟨H, hL.continuous, fit⟩

end FeatureSpace

variable [PseudoMetricSpace E]

/-- Full state information on the whole space. Includes the empty target. -/
theorem exists_continuous_fitsStates_id_iff :
    (∃ H : E → ℝ, Continuous H ∧ FitsStates id H (· ∈ D) univ) ↔ IsClosed D := by
  constructor
  · rintro ⟨H, hc, fit⟩
    exact fit.isClosed hc
  · intro h
    refine ⟨distanceScore D, (lipschitz_distanceScore _).continuous, ?_⟩
    intro x _
    rw [distanceScore_nonneg_iff, h.closure_eq]
    rfl

/-- Relative closedness suffices even when the score must be continuous
on the entire ambient space. Its values off Ω need not classify D. -/
theorem exists_continuous_fitsStates_id_on_iff :
    (∃ H : E → ℝ, Continuous H ∧ FitsStates id H (· ∈ D) Ω) ↔
      IsClosed ((Subtype.val : Ω → E) ⁻¹' D) := by
  constructor
  · rintro ⟨H, hc, fit⟩
    exact fit.isClosed_on hc.continuousOn
  · intro h
    obtain ⟨A, ha, he⟩ := isClosed_induced_iff.mp h
    obtain ⟨H, hc, fit⟩ := exists_continuous_fitsStates_id_iff.mpr ha
    refine ⟨H, hc, fun x hx ↦ (fit x (mem_univ _)).trans ?_⟩
    exact Set.ext_iff.mp he ⟨x, hx⟩

end SafeAutonomyCBF.Learning
