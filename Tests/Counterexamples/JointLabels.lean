module

import ILeanSafeAutonomyCBF.Learning.CertifiedRegion
import ILeanSafeAutonomyCBF.Feasibility.HighOrder
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Counterexample 91: two exact state classifiers and no common input

Both obstacles are individually classified on the entire plane. At their
common boundary they require opposite extremal inputs, even at order one.
This tests the transfer premise of Theorem 5.1 without changing (5.3).
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.Learning SafeAutonomyCBF.ControlAffineSystem
namespace JointLabels

noncomputable section

abbrev State := ℝ × ℝ
def H (j : Bool) : State → ℝ := if j then Prod.fst else Prod.snd

def O : Online Unit State ℝ Bool where
  S := {
    f := fun _ ↦ (-1, -1)
    g := fun _ ↦ (ContinuousLinearMap.id ℝ ℝ).prod (-ContinuousLinearMap.id ℝ ℝ)
    inputs := Icc (-1) 1
    closed_inputs := isClosed_Icc
    drift_lip := (LipschitzWith.const _).locallyLipschitz
    gain_lip := (LipschitzWith.const _).locallyLipschitz }
  τ := SampledData.Schedule.periodic 0 1 zero_lt_one
  steps := 1
  initial := 0
  b := fun j ↦ H j ∘ Prod.snd
  Family := Unit
  kind := fun _ ↦ ()
  order := fun _ ↦ 1
  scale := fun _ _ _ ↦ 1
  exponent := fun _ _ _ ↦ 1
  V := fun x ↦ x.1 ^ 2 + x.2 ^ 2
  rate := 1
  C := fun r ↦ r ^ 2
  weight := 1
  weight_nonneg := zero_le_one

def C : StateClassifier State Bool := ⟨H, fun _ ↦ 1, fun _ _ ↦ id⟩

theorem row (j : Bool) (t : ℝ) (z : State) (u : ℝ) :
    O.value () j (t, z) u = -1 + H j z + (if j then u else -u) := by
  have hp : O.gain () j 0 = id := by
    funext x
    change powerGain 1 1 x = x
    unfold powerGain
    split <;> simp
  change O.S.hocbfValue (H j ∘ Prod.snd) (O.gain () j) 1 (t, z) u = _
  rw [hocbfValue_eq_cbfValue_last _ _ _ 0, hp, autonomousPsi]
  cases j <;> simp [H, cbfValue, lieF, lieG, O, fderiv_fst, fderiv_snd, add_right_comm]

theorem exact_labels (j : Bool) :
    FitsStates id (C.H j) ((O.isolated j).HasQPPath () 1) univ := by
  intro z _
  rw [Online.hasQPPath_one_iff, Online.isolated_feasible_iff]
  change 0 ≤ H j z ↔ _
  constructor
  · intro h
    refine ⟨if j then 1 else -1, ?_, ?_⟩
    · change (if j then 1 else -1) ∈ Icc (-1 : ℝ) 1
      split <;> norm_num
    · rw [row]
      split <;> linarith
  · rintro ⟨u, hu, hf⟩
    rw [row] at hf
    change -1 ≤ u ∧ u ≤ 1 at hu
    split at hf <;> linarith

theorem joint_iff (z : State) (hz : z ∈ C.accepted) :
    (O.problem () (0, z)).IsFeasible ↔ 2 ≤ z.1 + z.2 := by
  have hx : 0 ≤ z.1 := hz true
  have hy : 0 ≤ z.2 := hz false
  rw [Online.isFeasible_iff]
  constructor
  · rintro ⟨u, _, hr⟩
    have hp := hr true
    have hn := hr false
    simp [row, H] at hp hn
    linarith
  · intro h
    refine ⟨max (-1) (1 - z.1), ?_, ?_⟩
    · change -1 ≤ max (-1) (1 - z.1) ∧ max (-1) (1 - z.1) ≤ 1
      exact ⟨le_max_left _ _, max_le (by norm_num) (by linarith)⟩
    · intro j
      cases j <;> simp [row, H]
      · have he : max (-1) (1 - z.1) ≤ z.2 - 1 := max_le (by linarith) (by linarith)
        linarith
      · linarith [le_max_right (-1 : ℝ) (1 - z.1)]

theorem counterexample91 :
    (∀ j, FitsStates id (C.H j) ((O.isolated j).HasQPPath () 1) univ) ∧
      (0 : State) ∈ C.core O.S ∧ ¬ (O.problem () (0, 0)).IsFeasible ∧
      ¬ C.Sound {z | (O.problem () (0, z)).IsFeasible} := by
  have h0 : (0 : State) ∈ C.accepted := by intro j; cases j <;> exact le_rfl
  have hn : ¬ (O.problem () (0, 0)).IsFeasible := by
    rw [joint_iff _ h0]
    norm_num
  refine ⟨exact_labels, (C.core_eq_of_order_one O.S (fun _ ↦ rfl)).symm ▸ h0, hn, ?_⟩
  rw [C.sound_iff_of_labels O () (fun _ ↦ 1) _ exact_labels]
  exact fun h ↦ hn (h 0 fun j ↦ (exact_labels j 0 trivial).mp (h0 j))

example : (O.problem () (0, (1, 1))).IsFeasible := by
  have h : ((1, 1) : State) ∈ C.accepted := by intro j; cases j <;> exact zero_le_one
  rw [joint_iff _ h]
  norm_num

end
end JointLabels
