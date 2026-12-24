module

public import ILeanSafeAutonomyCBF.Optimization.QuadraticProgram
public import ILeanSafeAutonomyCBF.OptimalControl.Problem
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option linter.style.header false

/-!
# Timed boxes and PACBF objectives (Section 6.2.2)

Use n = m - 1 auxiliary blocks. The two sums in (6.21) use exactly the same
index type, as in (6.22). Normalization scales are data, not new input caps.
-/

@[expose] public noncomputable section

open Set MeasureTheory

namespace SafeAutonomyCBF.PACBF

/-- (6.17). Lipschitz endpoints do not by themselves imply compatible bounds. -/
structure TimedBox (U ι : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U] where
  coord : ι → U →L[ℝ] ℝ
  lower : ℝ → ι → ℝ
  upper : ℝ → ι → ℝ
  lower_lip : ∀ i, ∃ K, LipschitzWith K (fun t ↦ lower t i)
  upper_lip : ∀ i, ∃ K, LipschitzWith K (fun t ↦ upper t i)

variable {U ι : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {n : ℕ}

/-- The existing static box at one instant. -/
def TimedBox.atTime (B : TimedBox U ι) (t : ℝ) : InputBox U ι :=
  ⟨B.coord, B.lower t, B.upper t⟩

/-- Data for (6.16), (6.21) and (6.22). The terminal penalty variable r is
independent of the n auxiliary controls and n CLF slacks. -/
structure Objective (n : ℕ) where
  C : ℝ → ℝ
  target : ℝ
  c₀ : ℝ
  W : Fin n → ℝ
  P : Fin n → ℝ
  Q : ℝ
  effortScale : ℝ
  νScale : Fin n → ℝ
  δScale : Fin n → ℝ
  rScale : ℝ

namespace Objective

variable (D : Objective n)

/-- Conditions for (6.22), with strictly positive divisors explicitly required. -/
structure Valid : Prop where
  increasing : StrictMonoOn D.C (Ici 0)
  target_pos : 0 < D.target
  c_pos : 0 < D.c₀
  W_pos : ∀ i, 0 < D.W i
  P_pos : ∀ i, 0 < D.P i
  Q_nonneg : 0 ≤ D.Q
  total : D.c₀ + (∑ i, D.W i) + (∑ i, D.P i) + D.Q = 1
  effort_pos : 0 < D.effortScale
  ν_pos : ∀ i, 0 < D.νScale i
  δ_pos : ∀ i, 0 < D.δScale i
  r_pos : 0 < D.rScale

/-- Require a genuine supremum on the chosen reference set of physical controls. -/
def CorrectScale (B : Set U) : Prop :=
  IsLUB ((fun u ↦ D.C ‖u‖) '' B) D.effortScale

/-- Integrand of (6.21). The linear auxiliary term is signed. -/
def raw (u : U) (ν δ : Fin n → ℝ) (r : ℝ) : ℝ :=
  D.C ‖u‖ + (∑ i, D.W i * ν i) + (∑ i, D.P i * δ i ^ 2) + D.Q * (r - D.target) ^ 2

/-- Integrand of (6.22), with no change to the feasible set. -/
def normalized (u : U) (ν δ : Fin n → ℝ) (r : ℝ) : ℝ :=
  D.c₀ * (D.C ‖u‖ / D.effortScale) + (∑ i, D.W i * (ν i / D.νScale i)) +
    (∑ i, D.P i * (δ i ^ 2 / D.δScale i ^ 2)) + D.Q * ((r - D.target) ^ 2 / D.rScale ^ 2)

/-- A calibration for which the new integrand is a *common* positive multiple
of the old one. N may use different weights from D. -/
structure Matches (N : Objective n) (k : ℝ) : Prop where
  pos : 0 < k
  same_C : N.C = D.C
  same_target : N.target = D.target
  effort : N.c₀ / N.effortScale = k
  aux : ∀ i, N.W i / N.νScale i = k * D.W i
  slack : ∀ i, N.P i / N.δScale i ^ 2 = k * D.P i
  terminal : N.Q / N.rScale ^ 2 = k * D.Q

variable {D} {N : Objective n} {k : ℝ}

omit [NormedSpace ℝ U] in
/-- Exact equality of running costs after compensating the divisors. -/
theorem Matches.normalized_eq (h : D.Matches N k) (u : U) (ν δ : Fin n → ℝ) (r : ℝ) :
    N.normalized u ν δ r = k * D.raw u ν δ r := by
  have perm (a b c : ℝ) : a * (b / c) = a / c * b := by ring
  simp only [normalized, raw, perm, h.effort, h.aux, h.slack, h.terminal,
    h.same_C, h.same_target, mul_add, Finset.mul_sum, mul_assoc]

omit [NormedSpace ℝ U] in
/-- This also preserves all minimizers on a fixed pointwise domain. -/
theorem Matches.isMinOn_iff (h : D.Matches N k)
    (B : Set ((U × (Fin n → ℝ)) × ℝ × (Fin n → ℝ))) (z) :
    IsMinOn (fun w ↦ N.normalized w.1.1 w.1.2 w.2.2 w.2.1) B z ↔
    IsMinOn (fun w ↦ D.raw w.1.1 w.1.2 w.2.2 w.2.1) B z := by
  simp only [_root_.isMinOn_iff, h.normalized_eq, mul_le_mul_iff_right₀ h.pos]

/-- A strictly increasing effort law can give a nonquadratic physical objective.
The identity on the nonnegative ray gives the scalar absolute value. -/
theorem strictMono_not_quadratic :
    StrictMonoOn (fun s : ℝ ↦ s) (Ici 0) ∧ ¬ IsQuadraticObjective (fun u : ℝ ↦ ‖u‖) := by
  refine ⟨fun _ _ _ _ h ↦ h, ?_⟩
  rintro ⟨A, b, c, h⟩
  have h₀ := h 0
  have h₁ := h 1
  have hn := h (-1)
  have h₂ := h (1 + 1)
  simp only [map_add, add_apply] at h₂
  norm_num [Real.norm_eq_abs] at h₀ h₁ hn h₂
  linarith

private theorem quadratic_sum {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (he : IsQuadraticObjective (fun u : U ↦ D.C ‖u‖))
    (w : ℝ) (W P : Fin n → ℝ) (Q : ℝ) (f : X →L[ℝ] U)
    (g d : Fin n → X →L[ℝ] ℝ) (r : X →L[ℝ] ℝ) :
    IsQuadraticObjective (fun x ↦ w * D.C ‖f x‖ + (∑ i, W i * g i x) +
      (∑ i, P i * (d i x) ^ 2) + Q * (r x - D.target) ^ 2) := by
  obtain ⟨A, b, c, he⟩ := he
  refine ⟨w • A.bilinearComp f f + (∑ i, P i • (d i).smulRight (d i)) + Q • r.smulRight r,
    w • b.comp f + (∑ i, W i • g i) + (-2 * Q * D.target) • r,
    w * c + Q * D.target ^ 2, fun x ↦ ?_⟩
  simp only [he, add_apply, smul_apply,
    ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply,
    sum_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, sq]
  ring

private theorem quadratic_joint (he : IsQuadraticObjective (fun u : U ↦ D.C ‖u‖))
    (w : ℝ) (W P : Fin n → ℝ) (Q : ℝ) :
    IsQuadraticObjective (fun z : (U × (Fin n → ℝ)) × ℝ × (Fin n → ℝ) ↦
      w * D.C ‖z.1.1‖ + (∑ i, W i * z.1.2 i) + (∑ i, P i * z.2.2 i ^ 2) +
      Q * (z.2.1 - D.target) ^ 2) := by
  let L := ContinuousLinearMap.fst ℝ (U × (Fin n → ℝ)) (ℝ × (Fin n → ℝ))
  let R := ContinuousLinearMap.snd ℝ (U × (Fin n → ℝ)) (ℝ × (Fin n → ℝ))
  let π (i : Fin n) : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  exact quadratic_sum he w W P Q ((ContinuousLinearMap.fst ℝ _ _).comp L)
    (fun i ↦ (π i).comp ((ContinuousLinearMap.snd ℝ _ _).comp L))
    (fun i ↦ (π i).comp ((ContinuousLinearMap.snd ℝ _ _).comp R))
    ((ContinuousLinearMap.fst ℝ _ _).comp R)

variable (D)

/-- (6.21) is quadratic in the full decision if physical effort is quadratic. -/
theorem quadratic_raw (he : IsQuadraticObjective (fun u : U ↦ D.C ‖u‖)) :
    IsQuadraticObjective (fun z : (U × (Fin n → ℝ)) × ℝ × (Fin n → ℝ) ↦
      D.raw z.1.1 z.1.2 z.2.2 z.2.1) := by
  simpa only [raw, one_mul] using quadratic_joint he 1 D.W D.P D.Q

/-- (6.22) is quadratic under the same hypothesis. No convexity claim is needed. -/
theorem quadratic_normalized (he : IsQuadraticObjective (fun u : U ↦ D.C ‖u‖)) :
    IsQuadraticObjective (fun z : (U × (Fin n → ℝ)) × ℝ × (Fin n → ℝ) ↦
      D.normalized z.1.1 z.1.2 z.2.2 z.2.1) := by
  have perm (a b c : ℝ) : a * (b / c) = a / c * b := by ring
  simpa only [normalized, perm] using quadratic_joint he (D.c₀ / D.effortScale)
    (fun i ↦ D.W i / D.νScale i) (fun i ↦ D.P i / D.δScale i ^ 2) (D.Q / D.rScale ^ 2)

/-- The sum before normalizing the compensated coefficients. -/
def mass : ℝ :=
  D.effortScale + (∑ i, D.W i * D.νScale i) + (∑ i, D.P i * D.δScale i ^ 2) +
    D.Q * D.rScale ^ 2

/-- Retune all weights to account for their divisors, then make their sum one. -/
def compensate : Objective n :=
  { D with
    c₀ := D.mass⁻¹ * D.effortScale
    W := fun i ↦ D.mass⁻¹ * (D.W i * D.νScale i)
    P := fun i ↦ D.mass⁻¹ * (D.P i * D.δScale i ^ 2)
    Q := D.mass⁻¹ * (D.Q * D.rScale ^ 2) }

/-- This construction needs no pre-existing sum condition on the raw weights.
Even the case n = 0 and Q = 0 has positive mass. -/
theorem compensate_spec (hC : StrictMonoOn D.C (Ici 0)) (ht : 0 < D.target)
    (hW : ∀ i, 0 < D.W i) (hP : ∀ i, 0 < D.P i) (hQ : 0 ≤ D.Q)
    (he : 0 < D.effortScale) (ha : ∀ i, 0 < D.νScale i)
    (hd : ∀ i, 0 < D.δScale i) (hr : 0 < D.rScale) :
    D.compensate.Valid ∧ D.Matches D.compensate D.mass⁻¹ := by
  have hm : 0 < D.mass := by
    refine add_pos_of_pos_of_nonneg ?_ (mul_nonneg hQ (sq_nonneg _))
    refine add_pos_of_pos_of_nonneg ?_ (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hP i).le (sq_nonneg _))
    exact add_pos_of_pos_of_nonneg he (Finset.sum_nonneg fun i _ ↦
      (mul_pos (hW i) (ha i)).le)
  have hk := inv_pos.mpr hm
  refine ⟨⟨hC, ht, mul_pos hk he, fun i ↦ mul_pos hk (mul_pos (hW i) (ha i)),
    fun i ↦ mul_pos hk (mul_pos (hP i) (sq_pos_of_pos (hd i))),
    mul_nonneg hk.le (mul_nonneg hQ (sq_nonneg _)), ?_, he, ha, hd, hr⟩,
    ⟨hk, rfl, rfl, mul_div_cancel_right₀ _ he.ne', ?_, ?_, ?_⟩⟩
  · simp only [compensate, ← Finset.mul_sum, ← mul_add]
    exact inv_mul_cancel₀ hm.ne'
  · intro i
    exact (div_eq_iff (ha i).ne').mpr (mul_assoc _ _ _).symm
  · intro i
    exact (div_eq_iff (sq_pos_of_pos (hd i)).ne').mpr (mul_assoc _ _ _).symm
  · exact (div_eq_iff (sq_pos_of_pos hr).ne').mpr (mul_assoc _ _ _).symm

omit [NormedSpace ℝ U] in
/-- A correct positive effort calibration bounds this one term.
It gives no global bound on the auxiliary decision variables. -/
theorem effort_le_one (hv : D.Valid) {B : Set U} (hc : D.CorrectScale B)
    {u : U} (hu : u ∈ B) : D.C ‖u‖ / D.effortScale ≤ 1 :=
  (div_le_one hv.effort_pos).mpr (hc.1 ⟨u, hu, rfl⟩)

end Objective

/-- Continuous-time OCP data. For purely time-dependent input limits, use
unrestricted static plant inputs. Bind `hard t y w` to the full row system,
including any relaxed CLF tests evaluated with the supplied slacks. -/
structure TimedProblem (E Z U ι : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup U] [NormedSpace ℝ U]
    (n : ℕ) where
  S : ControlAffineSystem E U
  A : ControlAffineSystem Z (Fin n → ℝ)
  box : TimedBox U ι
  T : ℝ
  T_pos : 0 < T
  initial : E × Z
  b : E → ℝ
  hard : ℝ → E × Z → (U × (Fin n → ℝ)) × ℝ × (Fin n → ℝ) → Prop

namespace TimedProblem

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] (P : TimedProblem E Z U ι n)

/-- Physical dynamics and both input sets along a classical solution. -/
structure Admissible (x : ℝ → E) (u : ℝ → U) : Prop where
  start : x 0 = P.initial.1
  solution : IsSolutionOn (P.S.closedLoop fun p ↦ u p.1) x (Icc 0 P.T)
  inputs : ∀ t ∈ Icc 0 P.T, u t ∈ P.S.inputs ∩ (P.box.atTime t).inputs

/-- Safety in the original problem is required on the full horizon. -/
structure OriginalFeasible (x : ℝ → E) (u : ℝ → U) : Prop extends P.Admissible x u where
  safe : ∀ t ∈ Icc 0 P.T, 0 ≤ P.b (x t)

/-- (6.16) on a physical control process. -/
def effortCost (C : ℝ → ℝ) (u : ℝ → U) : ℝ := ∫ t in (0 : ℝ)..P.T, C ‖u t‖

/-- Original OCP with integrability required of both the optimum and its competitors. -/
def OriginalOptimal (C : ℝ → ℝ) (x : ℝ → E) (u : ℝ → U) : Prop :=
  P.OriginalFeasible x u ∧ IntervalIntegrable (fun t ↦ C ‖u t‖) volume 0 P.T ∧
    ∀ y v, P.OriginalFeasible y v → IntervalIntegrable (fun t ↦ C ‖v t‖) volume 0 P.T →
      P.effortCost C u ≤ P.effortCost C v

/-- Augmented process constraints. Physical safety is a separate proof obligation. -/
structure AugmentedFeasible (y : ℝ → E × Z)
    (w : ℝ → (U × (Fin n → ℝ)) × ℝ × (Fin n → ℝ)) : Prop
    extends P.Admissible (fun t ↦ (y t).1) (fun t ↦ (w t).1.1) where
  aux_start : (y 0).2 = P.initial.2
  aux_solution : IsSolutionOn (P.A.closedLoop fun p ↦ (w p.1).1.2)
    (fun t ↦ (y t).2) (Icc 0 P.T)
  aux_inputs : ∀ t ∈ Icc 0 P.T, (w t).1.2 ∈ P.A.inputs
  last_nonneg : ∀ t ∈ Icc 0 P.T, 0 ≤ (w t).2.1
  rows : ∀ t ∈ Icc 0 P.T, P.hard t (y t) (w t)

variable (f : U → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)

/-- Apply either objective to the decision signal in order u, ν, δ, r. -/
def running (w : ℝ → (U × (Fin n → ℝ)) × ℝ × (Fin n → ℝ)) (t : ℝ) : ℝ :=
  f (w t).1.1 (w t).1.2 (w t).2.2 (w t).2.1

/-- (6.21) and (6.22) with `f = D.raw` and `f = D.normalized`, respectively. -/
def cost (w : ℝ → (U × (Fin n → ℝ)) × ℝ × (Fin n → ℝ)) : ℝ :=
  ∫ t in (0 : ℝ)..P.T, running f w t

/-- Optimization on the augmented integrable feasible domain. -/
def IsOptimal (y : ℝ → E × Z) (w : ℝ → (U × (Fin n → ℝ)) × ℝ × (Fin n → ℝ)) : Prop :=
  P.AugmentedFeasible y w ∧ IntervalIntegrable (running f w) volume 0 P.T ∧
    ∀ x v, P.AugmentedFeasible x v → IntervalIntegrable (running f v) volume 0 P.T →
      P.cost f w ≤ P.cost f v

variable {D N : Objective n} {k : ℝ}

/-- Cost scaling commutes with integration for a fixed calibration on the horizon. -/
theorem cost_normalized_eq (h : D.Matches N k)
    (w : ℝ → (U × (Fin n → ℝ)) × ℝ × (Fin n → ℝ)) :
    P.cost N.normalized w = k * P.cost D.raw w := by
  simp only [cost, running, h.normalized_eq, intervalIntegral.integral_const_mul]

/-- With fixed compensating weights, minimizers agree even on the integral
problem. Changing relative weights or a time-dependent factor needs a new argument. -/
theorem optimal_normalized_iff (h : D.Matches N k) (y : ℝ → E × Z)
    (w : ℝ → (U × (Fin n → ℝ)) × ℝ × (Fin n → ℝ)) :
    P.IsOptimal N.normalized y w ↔ P.IsOptimal D.raw y w := by
  have hi (v : ℝ → (U × (Fin n → ℝ)) × ℝ × (Fin n → ℝ)) :
      IntervalIntegrable (running N.normalized v) volume 0 P.T ↔
      IntervalIntegrable (running D.raw v) volume 0 P.T := by
    have hr : running N.normalized v = fun t ↦ k * running D.raw v t :=
      funext fun _ ↦ h.normalized_eq _ _ _ _
    rw [hr]
    refine ⟨fun hv ↦ ?_, fun hv ↦ hv.const_mul k⟩
    simpa only [← mul_assoc, inv_mul_cancel₀ h.pos.ne', one_mul] using hv.const_mul k⁻¹
  simp only [IsOptimal, hi, P.cost_normalized_eq h, mul_le_mul_iff_right₀ h.pos]

end TimedProblem

end SafeAutonomyCBF.PACBF
