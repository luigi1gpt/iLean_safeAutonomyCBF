module

public import ILeanSafeAutonomyCBF.Feasibility.Penalty
import Mathlib.Order.Filter.Finite

set_option linter.style.header false

/-!
# Strictly positive weights in the penalty method (§4.1)

These are sufficient hypotheses for a strengthening of Theorem 4.1 and
Corollary 4.1. Compactness is used on a fixed space-time domain. Inside it
the high-order region can move with the weights. A point outside the
zero-weight region has a negative level, which persists locally. Inside
that region we instead persist a strictly feasible input, chosen pointwise.

All statements concern one row. They do not construct a feedback law.
-/

public section

open Set Filter Topology

namespace SafeAutonomyCBF.ControlAffineSystem

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  {S : ControlAffineSystem E U} {b : ℝ × E → ℝ} {α : ℕ → ℝ → ℝ} {m : ℕ}
  {D : Set (ℝ × E)} {z₀ : ℝ × E}

/-- Joint continuity at zero weights and each point of the fixed domain.
The top row is tested with a fixed admissible input. Dependence on the
weight sequence uses the product topology. -/
structure PenaltyContinuousAtZero (S : ControlAffineSystem E U) (b : ℝ × E → ℝ)
    (α : ℕ → ℝ → ℝ) (m : ℕ) (D : Set (ℝ × E)) : Prop where
  level : ∀ z ∈ D, ∀ i < m, ContinuousAt
    (fun w : (ℕ → ℝ) × ℝ × E ↦ S.hocbfPsi b (penaltyGain w.1 α) i w.2) (0, z)
  row : ∀ z ∈ D, ∀ u ∈ S.inputs, ContinuousAt
    (fun w : (ℕ → ℝ) × ℝ × E ↦ S.hocbfValue b (penaltyGain w.1 α) m w.2 u) (0, z)

/-- Uniform feasibility on the moving intersection for all weights near zero.
The strictly feasible input at zero may depend on the point. Only points of
the zero-weight region need such an input. -/
theorem eventually_penalty_feasible (hD : IsCompact D)
    (hc : S.PenaltyContinuousAtZero b α m D)
    (hs : ∀ z ∈ D, z.2 ∈ S.hocbfRegion b (penaltyGain 0 α) m z.1 →
      ∃ u ∈ S.inputs, 0 < S.hocbfValue b (penaltyGain 0 α) m z u) :
    ∀ᶠ p in 𝓝 (0 : ℕ → ℝ), ∀ z ∈ D, z.2 ∈ S.hocbfRegion b (penaltyGain p α) m z.1 →
      (S.hocbfInputs b (penaltyGain p α) m z).Nonempty := by
  apply hD.eventually_forall_of_forall_eventually
  intro z hz
  by_cases h : z.2 ∈ S.hocbfRegion b (penaltyGain 0 α) m z.1
  · obtain ⟨u, hu, hv⟩ := hs z hz h
    exact ((hc.row z hz u hu).tendsto.eventually_const_lt hv).mono
      fun _ hpos _ ↦ ⟨u, hu, hpos.le⟩
  · rw [mem_hocbfRegion_iff] at h
    push Not at h
    obtain ⟨i, hi, hneg⟩ := h
    exact ((hc.level z hz i hi).tendsto.eventually_lt_const hneg).mono
      fun _ hlt hmem ↦ (hlt.not_ge (mem_hocbfRegion_iff.mp hmem i hi)).elim

/-- Preserve a prescribed initial point under small weights. Strictness is
tested at weight zero. Feasibility of the final input row is independent. -/
theorem eventually_mem_penalty_region
    (hc : ∀ i < m, ContinuousAt (fun p ↦ S.hocbfPsi b (penaltyGain p α) i z₀) 0)
    (hs : ∀ i < m, 0 < S.hocbfPsi b (penaltyGain 0 α) i z₀) :
    ∀ᶠ p in 𝓝 (0 : ℕ → ℝ), z₀.2 ∈ S.hocbfRegion b (penaltyGain p α) m z₀.1 := by
  simp only [mem_hocbfRegion_iff]
  apply (eventually_all_finite (finite_Iio m)).mpr
  intro i hi
  exact ((hc i hi).tendsto.eventually_const_lt (hs i hi)).mono fun _ h ↦ h.le

/-- A single common weight below any prescribed positive cap preserves the
chosen strict initial point and works throughout the moving region in D. -/
theorem exists_positive_penalty (hD : IsCompact D)
    (hc : S.PenaltyContinuousAtZero b α m D)
    (hs : ∀ z ∈ D, z.2 ∈ S.hocbfRegion b (penaltyGain 0 α) m z.1 →
      ∃ u ∈ S.inputs, 0 < S.hocbfValue b (penaltyGain 0 α) m z u)
    (hz : z₀ ∈ D) (hinit : ∀ i < m, 0 < S.hocbfPsi b (penaltyGain 0 α) i z₀)
    {cap : ℝ} (hcap : 0 < cap) :
    ∃ ε ∈ Ioo 0 cap, z₀.2 ∈ S.hocbfRegion b (penaltyGain (fun _ ↦ ε) α) m z₀.1 ∧
      ∀ z ∈ D, z.2 ∈ S.hocbfRegion b (penaltyGain (fun _ ↦ ε) α) m z.1 →
        (S.hocbfInputs b (penaltyGain (fun _ ↦ ε) α) m z).Nonempty := by
  have hmem := eventually_mem_penalty_region (hc := fun i hi ↦
    (hc.level z₀ hz i hi).comp (f := fun p ↦ (p, z₀))
      (continuousAt_id.prodMk continuousAt_const)) (hs := hinit)
  have ht : Tendsto (fun ε : ℝ ↦ fun _ : ℕ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_pi_nhds.mpr fun _ ↦ nhdsWithin_le_nhds
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 cap :=
    Ioo_mem_nhdsGT hcap
  exact (hsmall.and (ht.eventually (hmem.and (eventually_penalty_feasible hD hc hs)))).exists

/-- Quantitative alternative on any fixed domain, even a noncompact one.
For the same witness at each point, the zero-weight margin is at least δ
and its loss is at most Cε up to η. The endpoint δ/C is included. -/
theorem penalty_feasible_of_error_bound {δ C η ε : ℝ} (hC : 0 < C)
    (hrow : ∀ z ∈ D, ∃ u ∈ S.inputs, δ ≤ S.hocbfValue b (penaltyGain 0 α) m z u ∧
      ∀ r ∈ Ioc 0 η, S.hocbfValue b (penaltyGain 0 α) m z u -
        S.hocbfValue b (penaltyGain (fun _ ↦ r) α) m z u ≤ r * C)
    (hε : ε ∈ Ioc 0 (min η (δ / C))) :
    ∀ z ∈ D, (S.hocbfInputs b (penaltyGain (fun _ ↦ ε) α) m z).Nonempty := by
  intro z hz
  obtain ⟨u, hu, hm, hloss⟩ := hrow z hz
  obtain ⟨hη, hδ⟩ := le_min_iff.mp hε.2
  refine ⟨u, hu, ?_⟩
  exact (sub_le_self_iff _).mp
    ((hloss ε ⟨hε.1, hη⟩).trans (((le_div_iff₀ hC).mp hδ).trans hm))

end SafeAutonomyCBF.ControlAffineSystem
