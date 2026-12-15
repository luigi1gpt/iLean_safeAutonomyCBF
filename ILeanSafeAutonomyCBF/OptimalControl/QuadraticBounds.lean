module

public import ILeanSafeAutonomyCBF.OptimalControl.CBF
public import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option linter.style.header false

/-! # Uniform quadratic bounds centered at a fixed target

The positive diagonal of the continuous bilinear form in (2.20) gives a
uniform lower bound on the unit sphere in finite dimensions.
-/

public section

open Metric

namespace SafeAutonomyCBF.OCP.CBFData

variable {E U ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {P : OCP E U ι}

/-- The target-centered candidate is nonnegative in any dimension. -/
theorem V_nonneg (D : P.CBFData) (z : E) : 0 ≤ D.V z := by
  by_cases h : z = P.target
  · exact (D.V_eq_zero_iff.mpr h).ge
  · exact (D.pos _ (sub_ne_zero.mpr h)).le

/-- Positive quadratic bounds on the error follow from the form itself in
finite dimensions, including the zero-dimensional case. -/
theorem exists_quadratic_bounds [FiniteDimensional ℝ E] (D : P.CBFData) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ (∀ z, c₁ * ‖z - P.target‖ ^ 2 ≤ D.V z) ∧
      (∀ z, D.V z ≤ c₂ * ‖z - P.target‖ ^ 2) := by
  rcases subsingleton_or_nontrivial E with h | h
  · refine ⟨1, 1, zero_lt_one, zero_lt_one, ?_, ?_⟩ <;>
      intro z <;> simp [Subsingleton.elim z P.target, V]
  let q := fun e : E ↦ D.form e e
  have hq : Continuous q := D.form.continuous.clm_apply continuous_id
  have hne : (sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  have hcomp := isCompact_sphere (0 : E) 1
  obtain ⟨l, hl, hmin⟩ := hcomp.exists_isMinOn hne hq.continuousOn
  obtain ⟨u, hu, hmax⟩ := hcomp.exists_isMaxOn hne hq.continuousOn
  have hpos (e : E) (he : e ∈ sphere (0 : E) 1) : 0 < q e :=
    D.pos e (norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp he).trans_ne one_ne_zero))
  have hb (e : E) : q l * ‖e‖ ^ 2 ≤ q e ∧ q e ≤ q u * ‖e‖ ^ 2 := by
    by_cases he : e = 0
    · simp [he, q]
    let w := ‖e‖⁻¹ • e
    have hw : w ∈ sphere (0 : E) 1 :=
      mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) he)
    have heq : q e = q w * ‖e‖ ^ 2 := by
      calc
        q e = q (‖e‖ • w) := by rw [show ‖e‖ • w = e from
          smul_inv_smul₀ (norm_ne_zero_iff.mpr he) e]
        _ = q w * ‖e‖ ^ 2 := by
          simp only [q, map_smul, smul_apply, smul_eq_mul]
          rw [← mul_assoc, ← sq, mul_comm]
    rw [heq]
    exact ⟨mul_le_mul_of_nonneg_right (isMinOn_iff.mp hmin w hw) (sq_nonneg _),
      mul_le_mul_of_nonneg_right (isMaxOn_iff.mp hmax w hw) (sq_nonneg _)⟩
  exact ⟨q l, q u, hpos l hl, hpos u hu, fun z ↦ (hb (z - P.target)).1,
    fun z ↦ (hb (z - P.target)).2⟩

end SafeAutonomyCBF.OCP.CBFData
