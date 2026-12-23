module

import all Tests.FeedbackPlant
import all Tests.Counterexamples.StateLabels
import ILeanSafeAutonomyCBF.Learning.Generalization
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Physical translation and score reparametrization for counterexample 113

The change of coordinates shifts the physical barrier and the CLF target.
The learned output additionally undergoes an increasing cubic transformation.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.Learning SafeAutonomyCBF.ControlAffineSystem
open StateLabelsCounterexample (O row)
open FeedbackPlant (C)
open scoped ContDiff

namespace TranslatedScore

noncomputable section

def O' : Online Unit ℝ ℝ Unit :=
  { O with initial := O.initial + 2, b := fun _ p ↦ p.2 - 2, V := fun y ↦ (y - 2) ^ 2 }

theorem physical (t x u : ℝ) : O'.value () () (t, x + 2) u = O.value () () (t, x) u := by
  have hp : powerGain 1 1 x = x := by
    unfold powerGain
    split <;> simp
  rw [row]
  change fderiv ℝ (fun p : ℝ × ℝ ↦ p.2 - 2) (t, x + 2) (1, -2) +
    powerGain 1 1 (x + 2 - 2) + fderiv ℝ (fun y : ℝ ↦ y - 2) (x + 2) u = _
  rw [add_sub_cancel_right, hp, (hasFDerivAt_snd.sub_const 2).fderiv,
    ((hasDerivAt_id' (x + 2)).sub_const 2).hasFDerivAt.fderiv]
  simp

theorem clf (x u : ℝ) :
    O'.S.clfValue O'.V O'.rate (x + 2) u = O.S.clfValue O.V O.rate x u := by
  have hs : HasDerivAt O.V (2 * x) x := by
    simpa using! (hasDerivAt_id' x).pow 2
  have ht : HasDerivAt O'.V (2 * x) (x + 2) := by
    simpa using! ((hasDerivAt_id' (x + 2)).sub_const 2).pow 2
  rw [clfValue, clfValue, lieF, lieF, lieG, lieG, hs.hasFDerivAt.fderiv, ht.hasFDerivAt.fderiv]
  have hv : O'.V (x + 2) = O.V x := by
    change (x + 2 - 2) ^ 2 = x ^ 2
    rw [add_sub_cancel_right]
  rw [hv]
  rfl

theorem translation : O.Translation O' () 2 where
  clock := rfl
  field := fun _ _ ↦ rfl
  problem := by
    intro t x
    unfold Online.problem BarrierQP.problem
    congr 1
    · ext u
      simp only [mem_jointInputs, mem_hocbfRow_iff]
      refine and_congr_right fun _ ↦ forall_congr' ?_
      rintro ⟨⟩
      change 0 ≤ O'.value () () (t, x + 2) u ↔ 0 ≤ O.value () () (t, x) u
      rw [physical]
    · funext u
      rw [relaxedCLFRow_residual, relaxedCLFRow_residual]
      exact clf x u

def φ (z : ℝ) := z + z ^ 3

def C' : StateClassifier ℝ Unit :=
  ⟨fun _ y ↦ φ (y - 3), fun _ ↦ 1, fun _ _ ↦ id⟩

theorem smooth : ContDiff ℝ ∞ φ := by
  unfold φ
  fun_prop

theorem slope (z : ℝ) : HasDerivAt φ (1 + 3 * z ^ 2) z := by
  simpa using! (hasDerivAt_id' z).add ((hasDerivAt_id' z).pow 3)

theorem increasing : StrictMono φ := by
  apply strictMono_of_deriv_pos
  intro z
  rw [(slope z).deriv]
  nlinarith [sq_nonneg z]

theorem transformed (x : ℝ) : C'.H () (x + 2) = φ (C.H () x) := by
  change φ (x + 2 - 3) = φ (x - 1)
  rw [show x + 2 - 3 = x - 1 by ring]

theorem accepted (x : ℝ) : x + 2 ∈ C'.accepted ↔ x ∈ C.accepted := by
  change (∀ _ : Unit, 0 ≤ C'.H () (x + 2)) ↔ ∀ _ : Unit, 0 ≤ C.H () x
  rw [forall_const, forall_const, transformed]
  simpa only [show φ 0 = 0 by norm_num [φ]] using
    (increasing.le_iff_le (a := 0) (b := C.H () x))

theorem target_slope (y : ℝ) : HasDerivAt (C'.H ()) (1 + 3 * (y - 3) ^ 2) y := by
  simpa using! (slope (y - 3)).comp y ((hasDerivAt_id' y).sub_const 3)

theorem source_degree : O.S.HasRelativeDegreeOn (C.H ()) univ 1 := by
  have d (x : ℝ) : HasDerivAt (C.H ()) 1 x := (hasDerivAt_id' x).sub_const 1
  refine hasRelativeDegreeOn_one_iff.mpr ⟨univ_nonempty, fun x _ ↦ (d x).differentiableAt, ?_⟩
  intro x _ h
  have he : fderiv ℝ (C.H ()) x 1 = 0 := DFunLike.congr_fun h 1
  rw [(d x).hasFDerivAt.fderiv] at he
  simp at he

theorem target_degree : O'.S.HasRelativeDegreeOn (C'.H ()) univ 1 := by
  refine hasRelativeDegreeOn_one_iff.mpr
    ⟨univ_nonempty, fun y _ ↦ (target_slope y).differentiableAt, ?_⟩
  intro y _ h
  have he : fderiv ℝ (C'.H ()) y 1 = 0 := DFunLike.congr_fun h 1
  rw [(target_slope y).hasFDerivAt.fderiv] at he
  have hz : 1 + 3 * (y - 3) ^ 2 = 0 := by simpa using he
  nlinarith [sq_nonneg (y - 3)]

private theorem regular_of_degree (b : ℝ → ℝ) (hs : ContDiff ℝ ∞ b)
    (hd : O.S.HasRelativeDegreeOn b univ 1) :
    (StateClassifier.mk (fun _ : Unit ↦ b) (fun _ ↦ 1) (fun _ _ ↦ id)).Regular O.S := by
  refine ⟨fun _ ↦ ?_, ?_, fun _ _ _ _ h ↦ h.le⟩
  · change O.S.HasHOCBFChain (b ∘ Prod.snd) (fun _ ↦ id) 1 0
    refine ⟨hasTimeRelativeDegreeOn_autonomous_iff.mpr
      (hd.mono (subset_univ _) ((nonempty_Ici.prod univ_nonempty).image _)),
      ?_, ?_, ?_, ?_, fun _ _ _ ↦ rfl⟩
    · intro t _ z
      exact ((hs.comp contDiff_snd).of_le (by simp)).contDiffAt
    · exact fun _ _ ↦ Or.inr ⟨⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩,
        strictMono_id.strictMonoOn _, rfl⟩, differentiable_id.differentiableOn⟩
    · intro i hi t _ z
      obtain rfl : i = 0 := by omega
      exact ((hs.differentiable (by simp)).comp differentiable_snd) _
    · intro i hi
      omega
  · intro j i l h
    change i + l + 1 < 1 at h
    omega

theorem regular : C.Regular O.S ∧ C'.Regular O'.S := by
  refine ⟨regular_of_degree (C.H ()) ?_ source_degree,
    regular_of_degree (C'.H ()) ?_ target_degree⟩
  · exact contDiff_id.sub contDiff_const
  · exact smooth.comp (contDiff_id.sub contDiff_const)

theorem target_row (y u : ℝ) :
    O'.S.autonomousValue (C'.H ()) (C'.gain ()) (C'.order ()) y u =
      (1 + 3 * (y - 3) ^ 2) * (-2 + u) + φ (y - 3) := by
  rw [show C'.order () = 1 from rfl, autonomousValue, Nat.sub_self, Finset.sum_range_zero,
    add_zero]
  change fderiv ℝ (C'.H ()) y (-2) + fderiv ℝ (C'.H ()) y u + φ (y - 3) = _
  rw [(target_slope y).hasFDerivAt.fderiv]
  simp
  ring

end
end TranslatedScore
