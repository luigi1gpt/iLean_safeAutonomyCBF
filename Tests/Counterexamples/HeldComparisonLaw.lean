module

import all Tests.Counterexamples.HeldHOCBF
import all Tests.Counterexamples.HeldComparisonFlow
import Mathlib.Analysis.ODE.ExistUnique

/-! # A single bounded control law for counterexample 54

Clipping the affine threshold gives a Lipschitz feedback defined everywhere.
The upper clip only supplies a bounded extension when the QP is infeasible.
Along the continuous solution neither clip is active.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open Examples.DoubleIntegrator Counterexamples.HeldHOCBF

namespace Counterexamples.HeldComparison

noncomputable section

def law (p : Point) : ℝ := max 0 (min 1 (feedback p))

theorem law_lipschitz : ∃ K, LipschitzWith K law := by
  let z := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  let q := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp z
  let v := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp z
  have h := ((-160 : ℝ) • v - (6400 : ℝ) • q).lipschitzWith
  exact ⟨_, (h.const_min 1).const_max 0⟩

theorem law_continuous : Continuous law := by
  obtain ⟨_, h⟩ := law_lipschitz
  exact h.continuous

theorem law_mem (p : Point) : law p ∈ plant.inputs :=
  ⟨le_trans (by norm_num : (-1 : ℝ) ≤ 0) (le_max_left _ _),
    max_le zero_le_one (min_le_left _ _)⟩

theorem law_flow {t : ℝ} (ht : 0 ≤ t) : law (t, flow t) = feedback (t, flow t) := by
  have hb := feedback_bounds ht
  rw [law, min_eq_right hb.2.le, max_eq_right hb.1.le]

theorem continuous_solution : IsSolutionFrom (plant.closedLoop law) flow 0 := by
  intro t ht
  rw [closedLoop, law_flow ht]
  exact flow_solution t ht

theorem field_lipschitz :
    ∃ K, ∀ t : ℝ, LipschitzWith K (fun z ↦ plant.closedLoop law (t, z)) := by
  obtain ⟨K, hk⟩ := law_lipschitz
  refine ⟨max 1 (K * 1), fun t ↦ ?_⟩
  simpa [closedLoop, plant, integrator, Function.comp_def] using
    LipschitzWith.prod_snd.prodMk (hk.comp (LipschitzWith.prodMk_left t))

/-- Restrict any other solution to each closed prefix and apply uniqueness
from its left endpoint. Equality follows over the whole ray. -/
theorem continuous_unique {x : ℝ → ℝ × ℝ} (hx : IsSolutionFrom (plant.closedLoop law) x 0)
    (hi : x 0 = flow 0) : EqOn x flow (Ici 0) := by
  obtain ⟨K, hK⟩ := field_lipschitz
  intro t ht
  exact ODE_solution_unique_of_mem_Icc_right (v := fun s z ↦ plant.closedLoop law (s, z))
    (s := fun _ ↦ univ) (b := t) (K := K)
    (fun s _ ↦ (hK s).lipschitzOnWith)
    (fun s hs ↦ (hx s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs ↦ (hx s hs.1).mono (Ici_subset_Ici.mpr hs.1)) (fun _ _ ↦ mem_univ _)
    (fun s hs ↦ (continuous_solution s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs ↦ (continuous_solution s hs.1).mono (Ici_subset_Ici.mpr hs.1))
    (fun _ _ ↦ mem_univ _) hi (right_mem_Icc.mpr ht)

end

end Counterexamples.HeldComparison
