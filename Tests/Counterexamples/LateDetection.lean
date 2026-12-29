module

import all Tests.Counterexamples.VectorTrigger
import all Tests.Counterexamples.RobustVectorTrigger
import all Tests.DelayedPlant
import ILeanSafeAutonomyCBF.EventDriven.Program
import ILeanSafeAutonomyCBF.HOCBF.Book
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 162. Late processing of the first component hit

At each fixed gain the nominal hold has an exact allowance for delay.
Across gains no positive allowance is uniform. The held input is the
unique initial QP command. The example concerns only its pre-update
trajectory, with no assumption about the controller after processing.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven
open Counterexamples.VectorTrigger (coord y)
open Counterexamples.RobustVectorTrigger (model model_hocbf C R tight minimum_effort)
open DelayedPlant

namespace Counterexamples.LateDetection

noncomputable section

variable {k ε t : ℝ}

/-- Every processing delay in the window must preserve safety from reset
through the processing instant. The longest allowed delay suffices to test it. -/
theorem window_iff (hk : 1 ≤ k) (hε : 0 ≤ ε) :
    (∀ δ ∈ Icc (0 : ℝ) ε, ∀ q ∈ Icc (0 : ℝ) (1 / (2 * k) + δ), 0 ≤ C.b (x k q)) ↔
      ε ≤ 1 / (2 * k) :=
  ⟨fun h ↦ (safe_delay_iff hk hε).mp (h ε (right_mem_Icc.mpr hε)),
    fun h _ hδ ↦ (safe_delay_iff hk hδ.1).mpr (hδ.2.trans h)⟩

theorem after_boundary (hk : 1 ≤ k) (ht : 1 / k < t) : C.b (x k t) < 0 ∧ 0 < C.b (y t) := by
  have hp := (div_pos one_pos (zero_lt_one.trans_le hk)).trans ht
  exact ⟨lt_of_not_ge fun h ↦ ht.not_ge ((safe_iff hk hp.le).mp h), hp⟩

/-- The physical barrier has returned to zero. Its derivative is already
strictly negative while the model stays strictly safe. -/
theorem boundary (hk : 1 ≤ k) :
    C.b (x k (1 / k)) = 0 ∧ 0 < C.b (y (1 / k)) ∧ (mon k).de (1 / k) false = -2 ∧
    modelCBFValue model C.b id (y (1 / k)) (stateError (x k) y (1 / k))
      (errorRate (field (plant k)) model (x k (1 / k)) (y (1 / k)) 1) 1 = -1 := by
  have hp : 0 < k := zero_lt_one.trans_le hk
  have hs := mul_one_div_cancel hp.ne'
  have hb : C.b (x k (1 / k)) = 0 := by
    change 1 / k - k * (1 / k) ^ 2 = 0
    rw [sq, ← mul_assoc, hs, one_mul, sub_self]
  refine ⟨hb, div_pos one_pos hp, ?_, ?_⟩
  · rw [de0, mul_assoc, hs, mul_one]
  · rw [stateError, modelCBFValue_errorRate, rate, plant_field, hb,
      show C.b = coord false from rfl, (coord false).hasFDerivAt.fderiv]
    change 1 - 2 * k * (1 / k) + (1 - 1) * k ^ 2 * (1 / k) ^ 2 + 0 = -1
    rw [mul_assoc 2, hs]
    ring

/-- All five other faces keep strict margins even beyond the safety deadline. -/
theorem other_strict (hk : 4 ≤ k) (ht : t ∈ Ico (0 : ℝ) (2 / k)) :
    (∀ i, |(mon k).e t i| < (mon k).w i) ∧ |(mon k).de t true| < (mon k).v true ∧
    ∀ i, |(mon k).shift t i| < (mon k).s i := by
  have hp : 0 < k := by linarith
  have hd := (lt_div_iff₀ hp).mp ht.2
  have hhalf : t < 1 / 2 := by linarith [mul_le_mul_of_nonneg_left hk ht.1]
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | _)
    · rw [e0, abs_neg, abs_of_nonneg (mul_nonneg hp.le (sq_nonneg t))]
      change k * t ^ 2 < 1
      nlinarith [mul_le_mul_of_nonneg_left hd.le ht.1]
    · rw [e1, abs_zero]
      exact zero_lt_one
  · rw [de1, abs_zero]
    exact zero_lt_one
  · intro i
    rw [shift, abs_of_nonneg ht.1]
    change t < 2
    linarith

/-- A witness strictly before the latest update, with only the first
velocity-error component out of bounds. -/
theorem before_processing (hk : 4 ≤ k) (hε : 1 / (2 * k) < ε) :
    ∃ t ∈ Ioo (1 / k) (1 / (2 * k) + ε), C.b (x k t) < 0 ∧ 0 < C.b (y t) ∧
      (mon k).v false < |(mon k).de t false| ∧
      ∀ q ∈ Icc (0 : ℝ) t, (∀ i, |(mon k).e q i| < (mon k).w i) ∧
        |(mon k).de q true| < (mon k).v true ∧ ∀ i, |(mon k).shift q i| < (mon k).s i := by
  have hp : 0 < k := by linarith
  have h₁ : 1 / k < 1 / (2 * k) + ε := by linarith [twice k]
  have h₂ := div_lt_div_of_pos_right one_lt_two hp
  obtain ⟨t, ht, ht'⟩ := exists_between (lt_min h₁ h₂)
  obtain ⟨ht₁, ht₂⟩ := lt_min_iff.mp ht'
  obtain ⟨hx, hy⟩ := after_boundary (by linarith : 1 ≤ k) ht
  refine ⟨t, ⟨ht, ht₁⟩, hx, hy, ?_, fun _ hq ↦ other_strict hk ⟨hq.1, hq.2.trans_lt ht₂⟩⟩
  rw [de0, neg_mul, neg_mul, abs_neg]
  refine lt_of_lt_of_le ?_ (le_abs_self _)
  change 1 < 2 * k * t
  linarith [(div_lt_iff₀ hp).mp ht]

/-- For every strictly positive cap there is a plant with an unsafe
pre-update state inside the permitted window. The first contact here uses
the componentwise trigger, even with a continuous monitor. -/
theorem counterexample162 (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℝ, 1 ≤ k ∧ 1 / (2 * ε) < k ∧
    (plant k).inputs = model.inputs ∧
    CoordinatesMatch (field (plant k)) model coord univ univ (fun _ ↦ 1) ∧
    MatchesOutput (field (plant k)) model C.b univ univ 1 ∧
    (plant k).IsHOCBFWith (C.b ∘ Prod.snd) (fun _ ↦ id) 1 0 ∧
    model.IsHOCBFWith (C.b ∘ Prod.snd) (fun _ ↦ id) 1 0 ∧
    IsJointRunOn (field (plant k)) model (fun _ ↦ 1) (x k) y (Ici 0) ∧
    x k 0 = 0 ∧ y 0 = 0 ∧ C.b (x k 0) = 0 ∧
    observe C.c (field (plant k)) model (x k) y 1 0 C.w C.v C.s = mon k ∧
    (mon k).Regular (Ici 0) ∧ (mon k).Inside 0 ∧ (∀ i, (mon k).de 0 i = 0) ∧
    (∀ t, deriv (stateError (x k) y) t = (-2 * k * t, 0)) ∧
    Exact C model id Q.dir R ∧ (∀ u, Q.R.row u = u () - 1) ∧
    (1 : ℝ) ∈ model.inputs ∧ R.row (fun _ ↦ 1) = 0 ∧
    (∀ u ∈ Icc (-2 : ℝ) 2, 0 ≤ R.row (fun _ ↦ u) → 1 ^ 2 ≤ u ^ 2) ∧
    (∀ z, Q.point.IsOptimal z ↔ z = (fun _ ↦ 1, 0)) ∧
    (∀ z, Q.point.IsOptimal z → command Q.dir z.1 = 1) ∧
    FirstAfter (mon k).Hit 0 (1 / (2 * k)) ∧
    |(mon k).de (1 / (2 * k)) false| = (mon k).v false ∧
    (∀ t ≥ 0, (mon k).Within t ↔ t ≤ 1 / (2 * k)) ∧
    (∀ t ≥ 0, 0 ≤ C.b (x k t) ↔ t ≤ 1 / k) ∧
    C.b (x k (1 / k)) = 0 ∧ (∀ t > 1 / k, C.b (x k t) < 0 ∧ 0 < C.b (y t)) ∧
    (∀ δ ≥ 0, (∀ t ∈ Icc (0 : ℝ) (1 / (2 * k) + δ), 0 ≤ C.b (x k t)) ↔ δ ≤ 1 / (2 * k)) ∧
    1 / (2 * k) < ε ∧
    ¬ (∀ δ ∈ Icc (0 : ℝ) ε, ∀ t ∈ Icc (0 : ℝ) (1 / (2 * k) + δ), 0 ≤ C.b (x k t)) ∧
    ∃ t ∈ Ioo (1 / k) (1 / (2 * k) + ε), C.b (x k t) < 0 ∧ 0 < C.b (y t) ∧
      (mon k).v false < |(mon k).de t false| ∧
      ∀ q ∈ Icc (0 : ℝ) t, (∀ i, |(mon k).e q i| < (mon k).w i) ∧
        |(mon k).de q true| < (mon k).v true ∧ ∀ i, |(mon k).shift q i| < (mon k).s i := by
  let k := 4 + 1 / (2 * ε)
  have he : 0 < 2 * ε := mul_pos zero_lt_two hε
  have hk : 4 ≤ k := le_add_of_nonneg_right (div_pos one_pos he).le
  have h₁ : 1 ≤ k := by linarith
  have h₂ : 1 / (2 * ε) < k := lt_add_of_pos_left _ (by norm_num)
  have hlt : 1 / (2 * k) < ε := by
    rw [div_lt_iff₀ (mul_pos zero_lt_two (zero_lt_one.trans_le h₁))]
    linarith [(div_lt_iff₀ he).mp h₂]
  refine ⟨k, h₁, h₂, rfl, coordinates k, matched k, plant_hocbf k, model_hocbf, run k _,
    x_initial k, Counterexamples.VectorTrigger.initial.2.1, ?_, rfl, regular k _, start k, ?_,
    error_deriv k, tight, row, minimum_effort.1, minimum_effort.2.1, minimum_effort.2.2,
    DelayedPlant.unique, fun _ h ↦ command_eq_one h, first h₁, contact h₁,
    fun _ ht ↦ within_iff h₁ ht, fun _ ht ↦ safe_iff h₁ ht, (boundary h₁).1,
    fun _ ht ↦ after_boundary h₁ ht, fun _ hδ ↦ safe_delay_iff h₁ hδ, hlt,
    fun h ↦ hlt.not_ge ((window_iff h₁ hε.le).mp h), before_processing hk hlt⟩
  · rw [x_initial]
    rfl
  · rintro (_ | _) <;> simp [de0, de1]

end

end Counterexamples.LateDetection
