module

import ILeanSafeAutonomyCBF.Learning.Generalization
import ILeanSafeAutonomyCBF.Feasibility.HighOrder
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples 95 and 96. Extrapolation and obstacle translation

For position p and an auxiliary state v take p' = a − p + u, v' = −v,
0 ≤ u ≤ 1. A wall at c + 2 has barrier p − (c + 2) and linear gain 2.
The drift depends on an absolute reference a. Translating just the wall
and the initial position need not preserve the actual hard row.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.Learning SafeAutonomyCBF.ControlAffineSystem

namespace GeneralizationCounterexamples

noncomputable section

abbrev State := ℝ × ℝ

def barrier (c : ℝ) (x : State) := x.1 - (c + 2)

def scene (c a : ℝ) : Online Unit State ℝ Unit where
  S := {
    f := fun x ↦ (a, 0) - x
    g := fun _ ↦ ContinuousLinearMap.inl ℝ ℝ ℝ
    inputs := Icc 0 1
    closed_inputs := isClosed_Icc
    drift_lip := ((LipschitzWith.const _).sub LipschitzWith.id).locallyLipschitz
    gain_lip := (LipschitzWith.const _).locallyLipschitz }
  τ := SampledData.Schedule.periodic 0 1 zero_lt_one
  steps := 2
  initial := (c + 4, 0)
  b := fun _ ↦ barrier c ∘ Prod.snd
  Family := Unit
  kind := id
  order := fun _ ↦ 1
  scale := fun _ _ _ ↦ 2
  exponent := fun _ _ _ ↦ 1
  V := fun _ ↦ 0
  rate := 1
  C := fun r ↦ r ^ 2
  weight := 1
  weight_nonneg := zero_le_one

theorem row (c a t : ℝ) (x : State) (u : ℝ) :
    (scene c a).value () () (t, x) u = x.1 + a - 2 * c - 4 + u := by
  have hp : (scene c a).gain () () 0 = fun s ↦ 2 * s := by
    funext s
    change powerGain 2 1 s = _
    unfold powerGain
    split <;> simp
  change (scene c a).S.hocbfValue (barrier c ∘ Prod.snd) ((scene c a).gain () ()) 1 (t, x) u = _
  rw [hocbfValue_eq_cbfValue_last _ _ _ 0, hp, autonomousPsi]
  have hd : fderiv ℝ (barrier c) x = ContinuousLinearMap.fst ℝ ℝ ℝ :=
    (hasFDerivAt_fst.sub_const (c + 2)).fderiv
  simp [cbfValue, lieF, lieG, hd, barrier, scene]
  ring

theorem one (c a : ℝ) (x : State) :
    (scene c a).HasQPPath () 1 x ↔ 2 * c + 3 ≤ x.1 + a := by
  rw [Online.hasQPPath_one_iff, Online.isFeasible_iff]
  constructor
  · rintro ⟨u, hu, hh⟩
    specialize hh ()
    rw [row] at hh
    linarith [show u ≤ 1 from hu.2]
  · intro hx
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    rintro ⟨⟩
    rw [row]
    linarith

/-- Even with global Lipschitz constant one, any finite training set
admits an exact fit rejecting every sufficiently distant feasible point. -/
theorem counterexample95 {samples : Set State} (hs : samples.Finite) :
    ∃ (H : State → ℝ) (R : ℝ), LipschitzWith 1 H ∧
      FitsStates id H ((scene 0 0).HasQPPath () 1) samples ∧
      ∀ x : State, R < x.1 → x ∉ samples ∧ H x < 0 ∧ (scene 0 0).HasQPPath () 1 x := by
  obtain ⟨m, hm⟩ := (hs.image Prod.fst).bddAbove
  let R := max m 3
  have hb (x : State) (hx : x ∈ samples) : x.1 ≤ R :=
    (hm (mem_image_of_mem Prod.fst hx)).trans (le_max_left _ _)
  refine ⟨fun x ↦ min (x.1 - 3) (R - x.1), R, ?_, ?_, ?_⟩
  · have h₁ : LipschitzWith 1 (fun x : State ↦ x.1 - 3) := by
      simpa using (LipschitzWith.prod_fst (α := ℝ) (β := ℝ)).sub (LipschitzWith.const 3)
    have h₂ : LipschitzWith 1 (fun x : State ↦ R - x.1) := by
      simpa using (LipschitzWith.const R).sub (LipschitzWith.prod_fst (α := ℝ) (β := ℝ))
    simpa using h₁.min h₂
  · intro x hx
    simp only [id_eq, le_min_iff, one, sub_nonneg, hb x hx, and_true, mul_zero,
      zero_add, add_zero]
  · intro x hx
    refine ⟨fun h ↦ hx.not_ge (hb x h), (min_le_right _ _).trans_lt (sub_neg.mpr hx), ?_⟩
    rw [one]
    simpa using (le_max_right m 3).trans hx.le

/-- The same plant, same wall type and same relative state give opposite
QP labels. Both initial states have strictly positive barrier value. -/
theorem counterexample96 :
    relativeState 0 ((4, 0) : State) = relativeState 2 (6, 0) ∧
    0 < barrier 0 (4, 0) ∧ 0 < barrier 2 (6, 0) ∧
    (scene 0 0).HasQPPath () 1 (4, 0) ∧ ¬ (scene 2 0).HasQPPath () 1 (6, 0) ∧
    ¬ ∃ H, FitsStates (relativeState 0) H ((scene 0 0).HasQPPath () 1) {(4, 0)} ∧
      FitsStates (relativeState 2) H ((scene 2 0).HasQPPath () 1) {(6, 0)} := by
  have he : relativeState 0 ((4, 0) : State) = relativeState 2 (6, 0) := by
    norm_num [relativeState]
  have hp : (scene 0 0).HasQPPath () 1 (4, 0) := by norm_num [one]
  have hn : ¬ (scene 2 0).HasQPPath () 1 (6, 0) := by norm_num [one]
  refine ⟨he, by norm_num [barrier], by norm_num [barrier], hp, hn, ?_⟩
  rintro ⟨H, h₁, h₂⟩
  have ha := (h₁ (4, 0) rfl).mpr hp
  rw [he] at ha
  exact hn ((h₂ (6, 0) rfl).mp ha)

end
end GeneralizationCounterexamples
