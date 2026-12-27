module

import ILeanSafeAutonomyCBF
import Examples.UnknownPlant

/-! # Section 7.1 on a non-affine plant and its affine model -/

open Set SafeAutonomyCBF SafeAutonomyCBF.ModelMatching
open Examples.DoubleIntegrator Examples.UnknownPlant

namespace UnknownPlantTests

noncomputable section

/-- Both coordinates match on the whole plane. No affine realization of the
plant is available even if we prescribe the gain at just one point. -/
theorem certificates :
    KnownCoordinateDegrees plant coord univ degree ∧
    MatchesOutput plant integrator Prod.snd univ univ 1 ∧
    MatchesOutput plant integrator Prod.fst univ univ 2 ∧
    ¬ ∃ S : ControlAffineSystem (ℝ × ℝ) ℝ, field S = plant := by
  refine ⟨known, first_order, second_order, ?_⟩
  rintro ⟨S, h⟩
  exact not_affine 0 ⟨S.f 0, S.g 0, fun u ↦ congrFun (congrFun h.symm 0) u⟩

/-- The only possible table lists position first and velocity second. -/
theorem only_table {d : Bool → ℕ} (h : KnownCoordinateDegrees plant coord univ d) :
    d false = 2 ∧ d true = 1 := by
  rw [← known.unique h]
  exact ⟨rfl, rfl⟩

/-- Recover the match directly from the model rows without invoking
the model's precomputed degree certificate. -/
theorem position_from_rows : MatchesOutput plant integrator Prod.fst univ univ 2 := by
  refine (matches_iff_rows position_input_degree univ_nonempty ?_).mpr ?_
  · intro i hi z _
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact differentiableAt_fst
    · change DifferentiableAt ℝ (integrator.lieF Prod.fst) z
      rw [lieF_position]
      exact differentiableAt_snd
  · intro i hi z _
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · change integrator.lieG Prod.fst z ≠ 0 ↔ 0 + 1 = 2
      simp [lieG_position]
    · change integrator.lieG (integrator.lieF Prod.fst) z ≠ 0 ↔ 1 + 1 = 2
      rw [lieF_position, lieG_velocity]
      refine ⟨fun _ ↦ rfl, fun _ h ↦ ?_⟩
      exact one_ne_zero (DFunLike.congr_fun h 1)

theorem from_velocity_range :
    MatchesOutput plant integrator Prod.snd univ univ 1 ∧
    MatchesOutput plant integrator Prod.fst univ univ 2 :=
  ⟨transfer velocity_input_degree, transfer position_input_degree⟩

/-- On any given solution, the first and second time derivatives of position
are velocity and the cube of the actual input. -/
theorem position_derivatives {x : ℝ → ℝ × ℝ} {u : ℝ → ℝ} {T : Set ℝ} {t : ℝ}
    (hx : IsSolutionOn (fun p ↦ plant p.2 (u p.1)) x T) (hT : UniqueDiffOn ℝ T) (ht : t ∈ T) :
    iteratedDerivWithin 1 (Prod.fst ∘ x) T t = (x t).2 ∧
    iteratedDerivWithin 2 (Prod.fst ∘ x) T t = (u t) ^ 3 := by
  have hD : MapsTo x T univ := fun _ _ ↦ mem_univ _
  have h := second_order.1
  constructor
  · have he := h.iteratedDerivWithin_eq (u := u) hx hD hT (show 1 < 2 by decide)
    exact (he ht).trans (congrFun position_chain (x t))
  · rw [h.iteratedDerivWithin_leading (u := u) hx hD hT ht, show 2 - 1 = 1 by rfl,
      position_chain, velocity_rate]

end

end UnknownPlantTests
