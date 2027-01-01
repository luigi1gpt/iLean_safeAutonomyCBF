module

public import ILeanSafeAutonomyCBF.HOCBF.Disturbed
import ILeanSafeAutonomyCBF.Foundations.Nonnegative
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-! # First-order robust rows in (8.35) and (8.36)

The required floor on the executed derivative can be a barrier threshold or
a positive recovery rate. The disturbance sets are deterministic. No input
selection or trajectory existence is inferred from these row calculations.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.Recovery

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Drift and control contributions in (8.37). -/
def nominal (S : ControlAffineSystem E U) (b : E → ℝ) (x : E) (u : U) : ℝ :=
  fderiv ℝ b x (S.f x + S.g x u)

/-- Derivative including the actual additive disturbance. -/
def actual (S : ControlAffineSystem E U) (b : E → ℝ) (x : E) (u : U) (w : E) : ℝ :=
  nominal S b x u + fderiv ℝ b x w

/-- The same input must work for every allowed disturbance. -/
def RobustLower (S : ControlAffineSystem E U) (b : E → ℝ) (x : E) (u : U)
    (D : Set E) (c : ℝ) : Prop :=
  ∀ w ∈ D, c ≤ actual S b x u w

theorem nominal_eq (S : ControlAffineSystem E U) (b : E → ℝ) (x : E) (u : U) :
    nominal S b x u = S.lieF b x + S.lieG b x u :=
  map_add (fderiv ℝ b x) _ _

variable {S : ControlAffineSystem E U} {b : E → ℝ} {a d : ℝ} {x w : ℝ → E}
  {k : ℝ × E → U} {α : ℝ → ℝ} {D : ℝ → Set E}

theorem actual_deriv
    (hx : IsSolutionOn (fun q ↦ S.closedLoop k q + w q.1) x (Icc a d))
    (hb : ∀ t ∈ Icc a d, DifferentiableAt ℝ b (x t)) (t : ℝ) (ht : t ∈ Icc a d) :
    HasDerivWithinAt (b ∘ x) (actual S b (x t) (k (t, x t)) (w t)) (Icc a d) t := by
  rw [actual, nominal, ← map_add]
  exact (hb t ht).hasFDerivAt.comp_hasDerivWithinAt t (hx t ht)

/-- Safety after an initial or recovered nonnegative value. The gain's
sign on the negative half-line is an explicit extension condition. -/
theorem safe_on
    (hx : IsSolutionOn (fun q ↦ S.closedLoop k q + w q.1) x (Icc a d))
    (hb : ∀ t ∈ Icc a d, DifferentiableAt ℝ b (x t))
    (h₀ : 0 ≤ b (x a)) (hα : ∀ y < (0 : ℝ), α y ≤ 0)
    (hw : ∀ t ∈ Icc a d, w t ∈ D t)
    (hr : ∀ t ∈ Icc a d, RobustLower S b (x t) (k (t, x t)) (D t) (-α (b (x t)))) :
    ∀ t ∈ Icc a d, 0 ≤ b (x t) := by
  apply nonneg_of_deriv_nonneg_of_neg_on (y := b ∘ x) h₀ (actual_deriv hx hb)
  exact fun t ht hn ↦ (neg_nonneg.mpr (hα _ hn)).trans (hr t ht _ (hw t ht))

/-- The exact required margin for a derivative floor on a norm ball. -/
theorem robustLower_ball_iff (S : ControlAffineSystem E U) (b : E → ℝ) (x : E)
    (u : U) (c : ℝ) {W : ℝ} (hW : 0 ≤ W) :
    RobustLower S b x u {z | ‖z‖ ≤ W} c ↔ c + ‖fderiv ℝ b x‖ * W ≤ nominal S b x u := by
  rw [add_comm c, ← le_sub_iff_add_le, ControlAffineSystem.margin_iff_forall_add_nonneg hW]
  unfold RobustLower actual
  refine forall_congr' fun z ↦ forall_congr' fun _ ↦ ?_
  constructor <;> intro h <;> linarith only [h]

/-- Equation (8.35), written with the operator norm of the state derivative. -/
theorem norm_cbf_iff (S : ControlAffineSystem E U) (b : E → ℝ) (α : ℝ → ℝ)
    (x : E) (u : U) {W : ℝ} (hW : 0 ≤ W) :
    0 ≤ S.lieF b x + S.lieG b x u + α (b x) - ‖fderiv ℝ b x‖ * W ↔
      RobustLower S b x u {z | ‖z‖ ≤ W} (-α (b x)) := by
  rw [robustLower_ball_iff _ _ _ _ _ hW, nominal_eq]
  constructor <;> intro h <;> linarith only [h]


section Components

variable {ι : Type*} [Fintype ι]

/-- Add independent signed disturbances along finitely many directions.
Taking the coordinate unit vectors gives the usual componentwise box. -/
def componentBox (v : ι → E) (W : ι → ℝ) : Set E :=
  {z | ∃ r : ι → ℝ, (∀ i, |r i| ≤ W i) ∧ ∑ i, r i • v i = z}

/-- The row of absolute partial derivatives applied to the width vector. -/
def componentMargin (L : E →L[ℝ] ℝ) (v : ι → E) (W : ι → ℝ) : ℝ :=
  ∑ i, |L (v i)| * W i

/-- No hidden choice of metric is needed for the coordinate form of (8.36). -/
theorem mem_componentBox_iff [DecidableEq ι] (z W : ι → ℝ) :
    z ∈ componentBox (fun i ↦ Pi.single i (1 : ℝ)) W ↔ ∀ i, |z i| ≤ W i := by
  have h (r : ι → ℝ) : ∑ i, r i • Pi.single i (1 : ℝ) = r := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  change (∃ r : ι → ℝ, (∀ i, |r i| ≤ W i) ∧ _ = z) ↔ _
  simp_rw [h]
  simp

/-- The worst signed projection is attained by a corner of the box. -/
theorem component_min (L : E →L[ℝ] ℝ) (v : ι → E) {W : ι → ℝ} (hW : ∀ i, 0 ≤ W i) :
    IsLeast (L '' componentBox v W) (-componentMargin L v W) := by
  constructor
  · let r := fun i ↦ if 0 ≤ L (v i) then -W i else W i
    refine ⟨_, ⟨r, ?_, rfl⟩, ?_⟩
    · intro i
      unfold r
      split <;> simp [abs_of_nonneg (hW i)]
    · rw [map_sum, componentMargin, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      by_cases h : 0 ≤ L (v i)
      · simp [r, h, abs_of_nonneg h, mul_comm]
      · simp [r, h, abs_of_neg (lt_of_not_ge h), mul_comm]
  · rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    rw [map_sum, componentMargin, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm (r i)]
    have h : |L (v i) * r i| ≤ |L (v i)| * W i := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hr i) (abs_nonneg _)
    exact (abs_le.mp h).1

/-- Exact derivative floor for independent component bounds. -/
theorem robustLower_box_iff (S : ControlAffineSystem E U) (b : E → ℝ) (x : E)
    (u : U) (c : ℝ) (v : ι → E) {W : ι → ℝ} (hW : ∀ i, 0 ≤ W i) :
    RobustLower S b x u (componentBox v W) c ↔
      c + componentMargin (fderiv ℝ b x) v W ≤ nominal S b x u := by
  obtain ⟨⟨z, hz, he⟩, hmin⟩ := component_min (fderiv ℝ b x) v hW
  unfold RobustLower actual
  constructor
  · intro h
    linarith only [he, h z hz]
  · intro h y hy
    linarith only [h, hmin (show fderiv ℝ b x y ∈ fderiv ℝ b x '' componentBox v W from
      ⟨y, hy, rfl⟩)]

/-- Equation (8.36), including directions whose width is zero. -/
theorem component_cbf_iff (S : ControlAffineSystem E U) (b : E → ℝ) (α : ℝ → ℝ)
    (x : E) (u : U) (v : ι → E) {W : ι → ℝ} (hW : ∀ i, 0 ≤ W i) :
    0 ≤ S.lieF b x + S.lieG b x u + α (b x) - componentMargin (fderiv ℝ b x) v W ↔
      RobustLower S b x u (componentBox v W) (-α (b x)) := by
  rw [robustLower_box_iff _ _ _ _ _ _ hW, nominal_eq]
  constructor <;> intro h <;> linarith only [h]

end Components

end SafeAutonomyCBF.Recovery
