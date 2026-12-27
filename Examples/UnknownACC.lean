module

public import Examples.ACCResistance
public import Examples.ACCTracking
public import ILeanSafeAutonomyCBF.Dynamics.ModelMatching
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Ring

/-! # Unknown ACC dynamics and the adaptive model (§7.3)

The two vector fields use the literal signed resistance. The adaptive
control-affine system uses its smooth extension from positive speed.
Frozen coefficients give a structural degree, not a time-regularity claim.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.ModelMatching
open Examples.ACCResistance
open Examples.ACC (gap rel tracking)

namespace Examples.UnknownACC

@[expose] public noncomputable section

/-- Equation (7.33) at the current disturbance values. The input is force. -/
def plant (A : Model) (σ₁ σ₂ σ₃ : ℝ) (x : ℝ × ℝ) (u : ℝ) : ℝ × ℝ :=
  (σ₁ + σ₃ / A.mass * u - A.resistance x.1 / A.mass, σ₂ + A.vp - x.1)

/-- Equation (7.34). Supply the nominal coefficients in the model argument. -/
def adaptive (A : Model) (h₁ h₂ : ℝ) (x : ℝ × ℝ) (u : ℝ) : ℝ × ℝ :=
  (h₁ - A.resistance x.1 / A.mass + u / A.mass, h₂ + A.vp - x.1)

variable (A : Model) (σ₁ σ₂ σ₃ h₁ h₂ : ℝ)

/-- Use a distinct nominal resistance while retaining the mass, leader,
minimum gap and actuator limits of the plant. -/
def nominal (g₀ g₁ g₂ : ℝ) (h₀ : 0 < g₀) (h₁ : 0 < g₁) (h₂ : 0 < g₂) : Model :=
  { A with
    f₀ := g₀
    f₁ := g₁
    f₂ := g₂
    coulomb_pos := h₀
    viscous_pos := h₁
    drag_pos := h₂ }

/-- Adaptive drift on one hold, smoothly extended from positive speed. -/
def model : ControlAffineSystem (ℝ × ℝ) ℝ :=
  { A.system with
    f := fun x ↦ A.system.f x + (h₁, h₂)
    drift_lip := A.system.drift_lip.add (LipschitzWith.const _).locallyLipschitz }

theorem force (u : ℝ) : u ∈ (model A h₁ h₂).inputs ↔
    -A.cd * A.mass * A.gravity ≤ u ∧ u ≤ A.ca * A.mass * A.gravity := Iff.rfl

theorem model_dynamics {y : ℝ × ℝ} (hy : 0 < y.1) (u : ℝ) :
    field (model A h₁ h₂) y u = adaptive A h₁ h₂ y u := by
  simp [field, model, adaptive, Model.system, A.moving_eq hy, rel, div_eq_mul_inv]
  constructor <;> ring

/-- Equation (7.35) is a condition on the real distance. -/
theorem safe (x : ℝ × ℝ) : 0 ≤ gap A.l₀ x ↔ A.l₀ ≤ x.2 := sub_nonneg

/-- The printed integral uses the true resistance. Its integrand need
not coincide with the squared acceleration under disturbances. -/
def cost (x : ℝ → ℝ × ℝ) (u : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, A.effort (x t).1 (u t)

theorem cost_eq (x : ℝ → ℝ × ℝ) (u : ℝ → ℝ) (T : ℝ) :
    cost A x u T = ∫ t in (0 : ℝ)..T, ((u t - A.resistance (x t).1) / A.mass) ^ 2 := rfl

theorem acceleration (x : ℝ × ℝ) (u : ℝ) :
    (plant A σ₁ σ₂ σ₃ x u).1 =
      A.acceleration x.1 u + σ₁ + (σ₃ - 1) * u / A.mass := by
  unfold plant Model.acceleration
  ring

/-- The tracking row belongs to the adaptive velocity on this hold. -/
theorem tracking_row {y : ℝ × ℝ} (hy : 0 < y.1) (vd c u : ℝ) :
    (model A h₁ h₂).clfValue (tracking vd) c y u =
      2 * (y.1 - vd) * (adaptive A h₁ h₂ y u).1 + c * (y.1 - vd) ^ 2 := by
  unfold clfValue lieF lieG tracking
  rw [fderiv_fun_pow 2 (differentiableAt_fst.sub_const vd), fderiv_sub_const, fderiv_fst]
  simp [model, Model.system, adaptive, A.moving_eq hy, div_eq_mul_inv, two_smul]
  ring

theorem plant_gap (x : ℝ × ℝ) (u : ℝ) :
    rate (plant A σ₁ σ₂ σ₃) (gap A.l₀) x u = σ₂ + A.vp - x.1 := by
  unfold rate gap
  rw [fderiv_sub_const, fderiv_snd]
  rfl

theorem plant_chain :
    chain (plant A σ₁ σ₂ σ₃) (gap A.l₀) 1 = rel (σ₂ + A.vp) :=
  funext fun x ↦ plant_gap A σ₁ σ₂ σ₃ x 0

/-- The frozen leading rate has force coefficient `-σ₃ / M`. -/
theorem plant_leading (x : ℝ × ℝ) (u : ℝ) :
    rate (plant A σ₁ σ₂ σ₃) (chain (plant A σ₁ σ₂ σ₃) (gap A.l₀) 1) x u =
      -σ₁ + A.resistance x.1 / A.mass - σ₃ / A.mass * u := by
  rw [plant_chain]
  unfold rel
  simp [rate, fderiv_const_sub, fderiv_fst, plant]
  ring

theorem plant_degree_iff :
    HasInputDegreeOn (plant A σ₁ σ₂ σ₃) (gap A.l₀) univ 2 ↔ σ₃ ≠ 0 := by
  constructor
  · intro hd hz
    obtain ⟨u, hu⟩ := hd.leading 0 (mem_univ _)
    rw [show 2 - 1 = 1 by rfl, plant_leading, plant_leading, hz] at hu
    simp at hu
  · intro hg
    refine ⟨univ_nonempty, by decide, ?_, ?_, ?_⟩
    · intro i hi x _
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact differentiableAt_snd.sub_const _
      · rw [plant_chain]
        exact differentiableAt_fst.const_sub _
    · intro i hi x _ u
      obtain rfl : i = 0 := by omega
      exact (plant_gap A σ₁ σ₂ σ₃ x u).trans (plant_gap A σ₁ σ₂ σ₃ x 0).symm
    · intro x _
      refine ⟨1, ?_⟩
      rw [show 2 - 1 = 1 by rfl, plant_leading, plant_leading, mul_one, mul_zero, sub_zero]
      intro h
      exact div_ne_zero hg A.mass_pos.ne' (sub_eq_self.mp h)

theorem model_gap :
    (model A h₁ h₂).lieF (gap A.l₀) = rel (h₂ + A.vp) := by
  funext x
  unfold gap
  simp [lieF, fderiv_sub_const, fderiv_snd, model, Model.system, rel]
  ring

theorem model_column (x : ℝ × ℝ) (u : ℝ) :
    (model A h₁ h₂).lieG ((model A h₁ h₂).lieF (gap A.l₀)) x u = -(u / A.mass) := by
  rw [model_gap]
  unfold rel
  simp [lieG, fderiv_const_sub, fderiv_fst, model, Model.system, div_eq_mul_inv, mul_comm]

theorem model_degree : (model A h₁ h₂).HasRelativeDegreeOn (gap A.l₀) univ 2 := by
  refine ⟨univ_nonempty, by decide, ?_, ?_, ?_⟩
  · intro i hi x _
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact differentiableAt_snd.sub_const _
    · change DifferentiableAt ℝ ((model A h₁ h₂).lieF (gap A.l₀)) x
      rw [model_gap]
      exact differentiableAt_fst.const_sub _
  · intro i hi
    obtain rfl : i = 0 := by omega
    exact fun x _ ↦ A.lieG_gap x
  · intro x _ he
    exact neg_ne_zero.mpr (div_ne_zero one_ne_zero A.mass_pos.ne')
      ((model_column A h₁ h₂ x 1).symm.trans (DFunLike.congr_fun he 1))

/-- Matching does not require equality of the true and nominal resistance laws. -/
theorem matching (B : Model) (hl : B.l₀ = A.l₀) (hg : σ₃ ≠ 0) :
    MatchesOutput (plant A σ₁ σ₂ σ₃) (model B h₁ h₂) (gap A.l₀) univ univ 2 := by
  refine ⟨(plant_degree_iff A σ₁ σ₂ σ₃).mpr hg, ?_⟩
  rw [← hl]
  exact model_degree B h₁ h₂

/-- Time-dependent disturbances on a physical hold. The leading derivative
includes the derivative of the gap-rate disturbance. No differentiability
of the other disturbances, input, or signed resistance is needed. -/
theorem physical_jet {s₁ s₂ s₃ u : ℝ → ℝ} {x : ℝ → ℝ × ℝ} {T : Set ℝ} {t d : ℝ}
    (run : IsSolutionOn (fun p ↦ plant A (s₁ p.1) (s₂ p.1) (s₃ p.1) p.2 (u p.1)) x T)
    (ht : t ∈ T) (hd : HasDerivWithinAt s₂ d T t) :
    HasDerivWithinAt (gap A.l₀ ∘ x) (s₂ t + A.vp - (x t).1) T t ∧
    HasDerivWithinAt (fun r ↦ s₂ r + A.vp - (x r).1)
      (d - (s₁ t + s₃ t / A.mass * u t - A.resistance (x t).1 / A.mass)) T t := by
  have hv := hasFDerivAt_fst.comp_hasDerivWithinAt t (run t ht)
  have hz := hasFDerivAt_snd.comp_hasDerivWithinAt t (run t ht)
  exact ⟨hz.sub_const _, (hd.add_const _).sub hv⟩

/-- A moving model offset contributes its derivative to the second gap rate.
For a held offset the derivative is zero on its own hold. -/
theorem adaptive_jet {a₁ a₂ u : ℝ → ℝ} {y : ℝ → ℝ × ℝ} {T : Set ℝ} {t d : ℝ}
    (run : IsSolutionOn (fun p ↦ adaptive A (a₁ p.1) (a₂ p.1) p.2 (u p.1)) y T)
    (ht : t ∈ T) (hd : HasDerivWithinAt a₂ d T t) :
    HasDerivWithinAt (gap A.l₀ ∘ y) (a₂ t + A.vp - (y t).1) T t ∧
    HasDerivWithinAt (fun r ↦ a₂ r + A.vp - (y r).1)
      (d - (a₁ t - A.resistance (y t).1 / A.mass + u t / A.mass)) T t := by
  have hv := hasFDerivAt_fst.comp_hasDerivWithinAt t (run t ht)
  have hz := hasFDerivAt_snd.comp_hasDerivWithinAt t (run t ht)
  exact ⟨hz.sub_const _, (hd.add_const _).sub hv⟩

end

end Examples.UnknownACC
