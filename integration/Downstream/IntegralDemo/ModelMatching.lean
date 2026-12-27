module

import ILeanSafeAutonomyCBF

/-! # Matching velocity and position orders under a change of actuator gain

The plant and the model obey p' = v and v' = a u. Their gains need not
have the same sign. A shared unit command gives different trajectories.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open SafeAutonomyCBF.ModelMatching

namespace IntegralDemo.ModelMatching

noncomputable section

def system (a : ℝ) : ControlAffineSystem (ℝ × ℝ) ℝ where
  f z := (z.2, 0)
  g _ := (0 : ℝ →L[ℝ] ℝ).prod (a • ContinuousLinearMap.id ℝ ℝ)
  inputs := Icc 0 1
  closed_inputs := isClosed_Icc
  drift_lip := (LipschitzWith.prod_snd.prodMk (LipschitzWith.const _)).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

private theorem velocity : (system 1).HasRelativeDegreeOn Prod.snd univ 1 := by
  refine hasRelativeDegreeOn_one_iff.mpr
    ⟨univ_nonempty, fun _ _ ↦ differentiableAt_snd, ?_⟩
  intro z _ he
  have h := DFunLike.congr_fun he 1
  rw [lieG, fderiv_snd] at h
  exact one_ne_zero ((one_mul (1 : ℝ)).symm.trans h)

private theorem position_rate (a : ℝ) : (system a).lieF Prod.fst = Prod.snd := by
  funext z
  rw [lieF, fderiv_fst]
  rfl

private theorem position : (system 1).HasRelativeDegreeOn Prod.fst univ 2 := by
  refine ⟨univ_nonempty, by decide, ?_, ?_, ?_⟩
  · intro i hi z _
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact differentiableAt_fst
    · change DifferentiableAt ℝ ((system 1).lieF Prod.fst) z
      rw [position_rate]
      exact differentiableAt_snd
  · intro i hi z _
    obtain rfl : i = 0 := by omega
    rw [iteratedLieF_zero, lieG, fderiv_fst]
    rfl
  · intro z hz
    change (system 1).lieG ((system 1).lieF Prod.fst) z ≠ 0
    rw [position_rate]
    exact velocity.leading z hz

/-- Compare the full linear images, not the sets obtained by restricting u to [0,1]. -/
private theorem same_range {a : ℝ} (ha : a ≠ 0) (z : ℝ × ℝ) (_ : z ∈ univ) :
    range ((system 1).g z) = range ((system a).g z) := by
  ext w
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨u / a, ?_⟩
    change ((0, a * (u / a)) : ℝ × ℝ) = (0, 1 * u)
    rw [mul_div_cancel₀ _ ha, one_mul]
  · rintro ⟨u, rfl⟩
    refine ⟨a * u, ?_⟩
    change ((0, 1 * (a * u)) : ℝ × ℝ) = (0, a * u)
    rw [one_mul]

theorem first_order {a : ℝ} (ha : a ≠ 0) :
    MatchesOutput (field (system 1)) (system a) Prod.snd univ univ 1 :=
  of_same_drift velocity rfl (same_range ha)

theorem second_order {a : ℝ} (ha : a ≠ 0) :
    MatchesOutput (field (system 1)) (system a) Prod.fst univ univ 2 :=
  of_same_drift position rfl (same_range ha)

def coord : Bool → (ℝ × ℝ) →L[ℝ] ℝ
  | false => ContinuousLinearMap.fst ℝ ℝ ℝ
  | true => ContinuousLinearMap.snd ℝ ℝ ℝ

def orders : Bool → ℕ
  | false => 2
  | true => 1

/-- Both physical coordinates are included in the prescribed order table. -/
theorem coordinates {a : ℝ} (ha : a ≠ 0) :
    CoordinatesMatch (field (system 1)) (system a) coord univ univ orders := by
  refine ⟨⟨inferInstance, inferInstance, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro x y h
    exact Prod.ext (congrFun h false) (congrFun h true)
  · intro w
    refine ⟨(w false, w true), ?_⟩
    funext i
    cases i <;> rfl
  · intro i
    cases i
    · exact (second_order ha).1
    · exact (first_order ha).1
  · intro i
    cases i
    · exact (second_order ha).2
    · exact (first_order ha).2

def path (a t : ℝ) : ℝ × ℝ := (a * t * t / 2, a * t)

private theorem run (a : ℝ) :
    IsSolutionOn ((system a).closedLoop (fun _ ↦ 1)) (path a) (Ici 0) := by
  intro t _
  have hv := (hasDerivAt_id' t).const_mul a
  have hp : HasDerivAt (fun s ↦ a * s * s / 2) (a * t) t := by
    simpa only [Pi.mul_apply, mul_one, add_div, add_halves] using
      (hv.mul (hasDerivAt_id' t)).div_const 2
  change HasDerivWithinAt (path a) (a * t + 0, 0 + a * 1) (Ici 0) t
  rw [add_zero, zero_add]
  apply HasDerivAt.hasDerivWithinAt
  unfold path
  simpa using (hp.hasFDerivAt.prodMk hv.hasFDerivAt).hasDerivAt

theorem unit_run (a : ℝ) :
    IsJointRunOn (field (system 1)) (system a) (fun _ ↦ 1) (path 1) (path a) (Ici 0) :=
  ⟨fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, run 1, run a⟩

/-- Same initial state, input and order, but opposite acceleration signs. -/
theorem accelerations {t : ℝ} (ht : 0 ≤ t) :
    path 1 0 = path (-2) 0 ∧
      iteratedDerivWithin 2 (Prod.fst ∘ path 1) (Ici 0) t = 1 ∧
      iteratedDerivWithin 2 (Prod.fst ∘ path (-2)) (Ici 0) t = -2 := by
  have h := (coordinates (a := -2) (neg_ne_zero.mpr two_ne_zero)).output false
  change MatchesOutput (field (system 1)) (system (-2)) Prod.fst univ univ 2 at h
  obtain ⟨hp, hm⟩ := h.leading_on (t := t) (unit_run (-2)) (fun _ _ ↦ mem_univ _)
    (fun _ _ ↦ mem_univ _) (uniqueDiffOn_Ici 0) ht
  refine ⟨by simp [path], hp.trans ?_, hm.trans ?_⟩
  · rw [chain_field]
    change rate (field (system 1)) ((system 1).lieF Prod.fst) (path 1 t) 1 = 1
    rw [position_rate, rate, fderiv_snd]
    change (0 : ℝ) + 1 * 1 = 1
    simp
  · let A := system (-2)
    change A.lieF (A.lieF Prod.fst) _ + A.lieG (A.lieF Prod.fst) _ 1 = -2
    rw [show A.lieF Prod.fst = Prod.snd from position_rate _, lieF, lieG, fderiv_snd]
    change (0 : ℝ) + (-2) * 1 = -2
    simp

end

end IntegralDemo.ModelMatching
