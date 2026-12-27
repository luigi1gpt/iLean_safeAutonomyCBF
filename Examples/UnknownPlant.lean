module

public import ILeanSafeAutonomyCBF.Dynamics.ModelMatching
public import Examples.DoubleIntegrator
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Known coordinate degrees with a nonlinear input law (§7.1)

The plant has acceleration `u ^ 3`. Its affine model is the double integrator.
The position and velocity degrees match even though the acceleration laws differ.
-/

open Set SafeAutonomyCBF.ModelMatching Examples.DoubleIntegrator

namespace Examples.UnknownPlant

@[expose] public noncomputable section

def plant (z : ℝ × ℝ) (u : ℝ) : ℝ × ℝ := (z.2, u ^ 3)

/-- The accelerations at 0, 1 and 2 exclude any affine input law, even at one state. -/
theorem not_affine (z : ℝ × ℝ) :
    ¬ ∃ f : ℝ × ℝ, ∃ g : ℝ →L[ℝ] ℝ × ℝ, ∀ u, plant z u = f + g u := by
  rintro ⟨f, g, h⟩
  have h₀ := congrArg Prod.snd (h 0)
  have h₁ := congrArg Prod.snd (h 1)
  have h₂ := congrArg Prod.snd (h (1 + 1))
  rw [map_add] at h₂
  norm_num [plant] at h₀ h₁ h₂
  linarith

theorem velocity_rate (z : ℝ × ℝ) (u : ℝ) :
    rate plant Prod.snd z u = u ^ 3 := by
  rw [rate, fderiv_snd]
  rfl

theorem position_rate (z : ℝ × ℝ) (u : ℝ) :
    rate plant Prod.fst z u = z.2 := by
  rw [rate, fderiv_fst]
  rfl

theorem position_chain : chain plant Prod.fst 1 = Prod.snd :=
  funext fun z ↦ position_rate z 0

theorem velocity_input_degree : HasInputDegreeOn plant Prod.snd univ 1 := by
  refine ⟨univ_nonempty, by decide, ?_, ?_, ?_⟩
  · intro i hi z _
    obtain rfl : i = 0 := by omega
    exact differentiableAt_snd
  · intro i hi
    omega
  · intro z _
    refine ⟨1, ?_⟩
    change rate plant Prod.snd z 1 ≠ rate plant Prod.snd z 0
    norm_num [velocity_rate]

theorem position_input_degree : HasInputDegreeOn plant Prod.fst univ 2 := by
  refine ⟨univ_nonempty, by decide, ?_, ?_, ?_⟩
  · intro i hi z _
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact differentiableAt_fst
    · rw [position_chain]
      exact differentiableAt_snd
  · intro i hi z _ u
    obtain rfl : i = 0 := by omega
    exact (position_rate z u).trans (position_rate z 0).symm
  · intro z hz
    rw [show 2 - 1 = 1 by rfl, position_chain]
    exact velocity_input_degree.leading z hz

/-- The two coordinates are indexed by `false` (position) and `true` (velocity). -/
def coord : Bool → (ℝ × ℝ) →L[ℝ] ℝ
  | false => ContinuousLinearMap.fst ℝ ℝ ℝ
  | true => ContinuousLinearMap.snd ℝ ℝ ℝ

def degree : Bool → ℕ
  | false => 2
  | true => 1

theorem known : KnownCoordinateDegrees plant coord univ degree := by
  refine ⟨inferInstance, inferInstance, ⟨?_, ?_⟩, ?_⟩
  · intro x y h
    exact Prod.ext (congrFun h false) (congrFun h true)
  · intro f
    refine ⟨(f false, f true), ?_⟩
    funext i
    cases i <;> rfl
  · rintro (_ | _)
    · exact position_input_degree
    · exact velocity_input_degree

theorem matching : CoordinatesMatch plant integrator coord univ univ degree := by
  refine ⟨known, ?_⟩
  rintro (_ | _)
  · exact position_degree
  · exact velocity_degree

theorem first_order : MatchesOutput plant integrator Prod.snd univ univ 1 :=
  matching.output true

theorem second_order : MatchesOutput plant integrator Prod.fst univ univ 2 :=
  matching.output false

private theorem cube_onto (v : ℝ) : ∃ u : ℝ, u ^ 3 = v := by
  rcases le_total 0 v with hv | hv
  · exact ⟨_, Real.rpow_inv_natCast_pow hv (by decide : (3 : ℕ) ≠ 0)⟩
  · refine ⟨-((-v) ^ ((3 : ℝ)⁻¹)), ?_⟩
    have h := Real.rpow_inv_natCast_pow (neg_nonneg.mpr hv) (by decide : (3 : ℕ) ≠ 0)
    rw [Odd.neg_pow (by decide : Odd 3)]
    simpa using congrArg Neg.neg h

/-- An acceleration is reachable in both fields, possibly with different input values. -/
theorem velocity_range (z : ℝ × ℝ) : range (plant z) = range (field integrator z) := by
  have model (u : ℝ) : field integrator z u = (z.2, u) := by
    change (z.2, (0 : ℝ)) + (0, u) = _
    simp
  ext v
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u ^ 3, model _⟩
  · rintro ⟨u, rfl⟩
    obtain ⟨w, hw⟩ := cube_onto u
    exact ⟨w, by rw [plant, hw, model]⟩

/-- The velocity-set criterion transfers any certified output on any common domain. -/
theorem transfer {b : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} {m : ℕ}
    (h : HasInputDegreeOn plant b D m) : MatchesOutput plant integrator b D D m :=
  of_velocity_range h (fun z ↦ by simp [plant, integrator]) (fun z _ ↦ velocity_range z)

end

end Examples.UnknownPlant
