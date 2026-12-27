module

import ILeanSafeAutonomyCBF.Dynamics.ModelMatching
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.NormNum

/-! # Counterexample 145. Matching coordinate degrees can miss input cancellation

In the family x₁' = x₂ + a u, x₂' = u, compare the plant a = 1 with
the model a = 2. Both coordinates see the input immediately in each system.
For the output x₁ − x₂ the first input row vanishes only in the plant.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

namespace Counterexamples.CoordinateDegree

noncomputable section

def S (a : ℝ) : ControlAffineSystem (ℝ × ℝ) ℝ where
  f z := (z.2, 0)
  g _ := (a • ContinuousLinearMap.id ℝ ℝ).prod (ContinuousLinearMap.id ℝ ℝ)
  inputs := univ
  closed_inputs := isClosed_univ
  drift_lip := (LipschitzWith.prod_snd.prodMk (LipschitzWith.const _)).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def b (z : ℝ × ℝ) : ℝ := z.1 - z.2

theorem fst_degree {a : ℝ} (ha : a ≠ 0) : (S a).HasRelativeDegreeOn Prod.fst univ 1 := by
  refine hasRelativeDegreeOn_one_iff.mpr
    ⟨univ_nonempty, fun _ _ ↦ differentiableAt_fst, ?_⟩
  intro z _ h
  rw [lieG, fderiv_fst] at h
  have hu := DFunLike.congr_fun h 1
  change a * 1 = 0 at hu
  exact ha (by simpa using hu)

theorem snd_degree (a : ℝ) : (S a).HasRelativeDegreeOn Prod.snd univ 1 := by
  refine hasRelativeDegreeOn_one_iff.mpr
    ⟨univ_nonempty, fun _ _ ↦ differentiableAt_snd, ?_⟩
  intro z _ h
  rw [lieG, fderiv_snd] at h
  exact one_ne_zero (DFunLike.congr_fun h 1)

theorem db (z v : ℝ × ℝ) : fderiv ℝ b z v = v.1 - v.2 := by
  erw [((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).sub hasFDerivAt_snd).fderiv]
  rfl

theorem drift (a : ℝ) : (S a).lieF b = Prod.snd := by
  funext z
  rw [lieF, db]
  exact sub_zero _

theorem input_row (a : ℝ) (z : ℝ × ℝ) (u : ℝ) : (S a).lieG b z u = a * u - u :=
  db z ((S a).g z u)

theorem plant_degree : (S 1).HasRelativeDegreeOn b univ 2 := by
  refine ⟨univ_nonempty, by decide, ?_, ?_, ?_⟩
  · intro i hi z _
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact differentiableAt_fst.sub differentiableAt_snd
    · change DifferentiableAt ℝ ((S 1).lieF b) z
      rw [drift]
      exact differentiableAt_snd
  · intro i hi z _
    obtain rfl : i = 0 := by omega
    change (S 1).lieG b z = 0
    exact ContinuousLinearMap.ext fun u ↦ by simp [input_row]
  · intro z hz
    change (S 1).lieG ((S 1).lieF b) z ≠ 0
    rw [drift]
    exact (snd_degree 1).leading z hz

theorem model_degree : (S 2).HasRelativeDegreeOn b univ 1 := by
  refine hasRelativeDegreeOn_one_iff.mpr
    ⟨univ_nonempty, fun _ _ ↦ differentiableAt_fst.sub differentiableAt_snd, ?_⟩
  intro z _ h
  have hu := DFunLike.congr_fun h 1
  norm_num [input_row] at hu

theorem no_common_degree :
    ¬ ∃ m, (S 1).HasRelativeDegreeOn b univ m ∧ (S 2).HasRelativeDegreeOn b univ m := by
  rintro ⟨_, hp, hm⟩
  exact absurd ((plant_degree.unique hp).trans (hm.unique model_degree)) (by decide)

/-- Along any two solutions driven by the same time signal, the plant first
sees the input at order two, while the model sees it at order one. -/
theorem derivatives {u : ℝ → ℝ} {x y : ℝ → ℝ × ℝ} {T : Set ℝ} {t : ℝ}
    (hx : IsSolutionOn ((S 1).closedLoop (u ∘ Prod.fst)) x T)
    (hy : IsSolutionOn ((S 2).closedLoop (u ∘ Prod.fst)) y T)
    (hT : UniqueDiffOn ℝ T) (ht : t ∈ T) :
    iteratedDerivWithin 1 (b ∘ x) T t = (x t).2 ∧
    iteratedDerivWithin 2 (b ∘ x) T t = u t ∧
    iteratedDerivWithin 1 (b ∘ y) T t = (y t).2 + u t := by
  have hX : MapsTo x T univ := fun _ _ ↦ mem_univ _
  have hY : MapsTo y T univ := fun _ _ ↦ mem_univ _
  refine ⟨?_, ?_, ?_⟩
  · have h := plant_degree.iteratedDerivWithin_eq hx hX hT (show 1 < 2 by decide)
    exact (h ht).trans (congrFun (drift 1) (x t))
  · rw [plant_degree.iteratedDerivWithin_leading hx hX hT ht]
    change (S 1).lieF ((S 1).lieF b) (x t) + (S 1).lieG ((S 1).lieF b) (x t) (u t) = _
    rw [drift, lieF, lieG, fderiv_snd]
    exact zero_add _
  · rw [model_degree.iteratedDerivWithin_leading hy hY hT ht]
    change (S 2).lieF b (y t) + (S 2).lieG b (y t) (u t) = _
    rw [drift, input_row, two_mul, add_sub_cancel_right]

theorem affine_mismatch :
    (S 1).HasRelativeDegreeOn Prod.fst univ 1 ∧ (S 1).HasRelativeDegreeOn Prod.snd univ 1 ∧
    (S 2).HasRelativeDegreeOn Prod.fst univ 1 ∧ (S 2).HasRelativeDegreeOn Prod.snd univ 1 ∧
    (S 1).HasRelativeDegreeOn b univ 2 ∧ (S 2).HasRelativeDegreeOn b univ 1 ∧
    ¬ ∃ m, (S 1).HasRelativeDegreeOn b univ m ∧ (S 2).HasRelativeDegreeOn b univ m :=
  ⟨fst_degree one_ne_zero, snd_degree 1, fst_degree two_ne_zero, snd_degree 2,
    plant_degree, model_degree, no_common_degree⟩

open SafeAutonomyCBF.ModelMatching

def coord : Bool → (ℝ × ℝ) →L[ℝ] ℝ
  | false => ContinuousLinearMap.fst ℝ ℝ ℝ
  | true => ContinuousLinearMap.snd ℝ ℝ ℝ

theorem coordinates :
    CoordinatesMatch (field (S 1)) (S 2) coord univ univ (fun _ ↦ 1) := by
  refine ⟨⟨inferInstance, inferInstance, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro z w h
    exact Prod.ext (congrFun h false) (congrFun h true)
  · intro f
    refine ⟨(f false, f true), ?_⟩
    funext i
    cases i <;> rfl
  · intro i
    apply hasInputDegreeOn_field_iff.mpr
    cases i
    · exact fst_degree one_ne_zero
    · exact snd_degree 1
  · rintro (_ | _)
    · exact fst_degree two_ne_zero
    · exact snd_degree 2

/-- Assumption 7.1 holds and even the entire coordinate table agrees.
There is no common degree for the safety output. -/
theorem counterexample145 :
    CoordinatesMatch (field (S 1)) (S 2) coord univ univ (fun _ ↦ 1) ∧
    HasInputDegreeOn (field (S 1)) b univ 2 ∧ (S 2).HasRelativeDegreeOn b univ 1 ∧
    ¬ ∃ m, MatchesOutput (field (S 1)) (S 2) b univ univ m := by
  refine ⟨coordinates, hasInputDegreeOn_field_iff.mpr plant_degree, model_degree, ?_⟩
  rintro ⟨m, hp, ha⟩
  exact no_common_degree ⟨m, hasInputDegreeOn_field_iff.mp hp, ha⟩

/-- With the second gain fixed at one, the two input coefficients must
cancel exactly. This criterion is specific to the displayed family. -/
theorem matching_iff (a : ℝ) :
    (∃ m, MatchesOutput (field (S 1)) (S a) b univ univ m) ↔ a = 1 := by
  constructor
  · rintro ⟨m, hp, ha⟩
    have hm := (hasInputDegreeOn_field_iff.mp hp).unique plant_degree
    subst m
    have hz : (S a).lieG b 0 = 0 := ha.lower 0 (by decide) 0 (mem_univ _)
    have hu := DFunLike.congr_fun hz 1
    simpa [input_row, sub_eq_zero] using hu
  · rintro rfl
    exact ⟨2, hasInputDegreeOn_field_iff.mpr plant_degree, plant_degree⟩

end
end Counterexamples.CoordinateDegree
