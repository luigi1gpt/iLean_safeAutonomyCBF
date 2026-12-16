module

import ILeanSafeAutonomyCBF
import Examples.SingleIntegrator
import Examples.DoubleIntegrator
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Definition 3.1 on scalar and double integrators -/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open Examples.DoubleIntegrator

namespace RelativeDegreeTests

noncomputable section

/-- For the scalar integrator the state output sees the input immediately. -/
theorem single_integrator_one :
    Examples.SingleIntegrator.integrator.HasRelativeDegreeOn id univ 1 := by
  refine hasRelativeDegreeOn_one_iff.mpr ⟨univ_nonempty, fun _ _ ↦ differentiableAt_id, ?_⟩
  intro z _ h
  have he := DFunLike.congr_fun h 1
  simp [lieG, Examples.SingleIntegrator.integrator, fderiv_id] at he

/-- A common state suffices for uniqueness, even for a singleton restriction. -/
theorem position_degree_iff {D : Set (ℝ × ℝ)} (hne : D.Nonempty) {m : ℕ} :
    integrator.HasRelativeDegreeOn Prod.fst D m ↔ m = 2 := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := hne
    exact h.unique_of_mem position_degree hz (mem_univ z)
  · rintro rfl
    exact position_degree.mono (subset_univ _) hne

theorem velocity_degree_unique {m : ℕ} (h : integrator.HasRelativeDegreeOn Prod.snd univ m) :
    m = 1 :=
  h.unique velocity_degree

/-- In the first two rows of position, the second alone distinguishes two inputs. -/
theorem input_dependence (z : ℝ × ℝ) {i : ℕ} (hi : i < 2) :
    let b := integrator.iteratedLieF Prod.fst i
    (∃ u v : ℝ, integrator.lieF b z + integrator.lieG b z u ≠
      integrator.lieF b z + integrator.lieG b z v) ↔ i + 1 = 2 := by
  intro b
  exact lieG_ne_zero_iff_exists_inputs.symm.trans
    (position_degree.input_ne_zero_iff (mem_univ z) hi)

/-- The derivative witnesses remain available on an arbitrary time set. -/
theorem position_chain {k : ℝ × (ℝ × ℝ) → ℝ} {x : ℝ → ℝ × ℝ} {T : Set ℝ} {t : ℝ}
    (hx : IsSolutionOn (integrator.closedLoop k) x T) (ht : t ∈ T) :
    HasDerivWithinAt (Prod.fst ∘ x) (x t).2 T t ∧
      HasDerivWithinAt (Prod.snd ∘ x) (k (t, x t)) T t := by
  constructor
  · have h := position_degree.hasDerivWithinAt_lower hx ht (mem_univ _) (show 0 + 1 < 2 by decide)
    change HasDerivWithinAt (Prod.fst ∘ x) (integrator.lieF Prod.fst (x t)) T t at h
    rwa [lieF_position] at h
  · have h := velocity_degree.hasDerivWithinAt_leading hx ht (mem_univ _)
    change HasDerivWithinAt (Prod.snd ∘ x)
      (integrator.lieF Prod.snd (x t) + integrator.lieG Prod.snd (x t) (k (t, x t))) T t at h
    simpa only [lieF_velocity, lieG_velocity, Pi.zero_apply, zero_add,
      ContinuousLinearMap.id_apply] using h

/-- The test curve has constant acceleration and a nonconstant velocity. -/
def curve (t : ℝ) : ℝ × ℝ := (t * t, t + t)

theorem curve_solution : IsSolution (integrator.closedLoop (fun _ ↦ 2)) curve := by
  intro t _
  have h := hasDerivAt_id' t
  simpa [curve, closedLoop, integrator, one_add_one_eq_two] using!
    ((h.mul h).prodMk (h.add h)).hasDerivWithinAt (s := Ici 0)

/-- Check the actual second derivative on a ray, including the initial right derivative. -/
theorem curve_derivatives (t : ℝ) (ht : 0 ≤ t) :
    iteratedDerivWithin 1 (Prod.fst ∘ curve) (Ici 0) t = t + t ∧
      iteratedDerivWithin 2 (Prod.fst ∘ curve) (Ici 0) t = 2 :=
  position_derivatives curve_solution (uniqueDiffOn_Ici 0) ht

/-! An empty region, order zero or a missing derivative cannot certify a degree. -/

variable {S : ControlAffineSystem ℝ ℝ} {b : ℝ → ℝ} {D : Set ℝ} {m : ℕ}

theorem empty_region : ¬ S.HasRelativeDegreeOn b ∅ m :=
  fun h ↦ not_nonempty_empty h.nonempty

theorem zero_order : ¬ S.HasRelativeDegreeOn b D 0 :=
  fun h ↦ (lt_irrefl 0) h.pos

theorem missing_derivative {z : ℝ} (hz : z ∈ D) (hb : ¬ DifferentiableAt ℝ b z) :
    ¬ S.HasRelativeDegreeOn b D m :=
  fun h ↦ hb (h.smooth 0 h.pos z hz)

end

end RelativeDegreeTests
