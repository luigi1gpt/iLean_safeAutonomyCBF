module

import ILeanSafeAutonomyCBF.Recovery.FiniteTime
import ILeanSafeAutonomyCBF.Dynamics.RelativeDegree
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Three frozen phases of a bounded-input triple integrator

The jerk is held at the admissible upper bound 1 throughout.
At times 0, 1, 2 and 7 the positive degrees of its position are 3, 2, 1
and 0. The three targets are 1, 1/2 and 1/3. The actual velocity at time
2 reaches 1, which is needed to initialize the last phase.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.Recovery
open SafeAutonomyCBF.ControlAffineSystem

namespace ThirdOrderRecovery

noncomputable section

abbrev State := ℝ × ℝ × ℝ

def X : State →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)

def V : State →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

def A : State →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

def S : ControlAffineSystem State ℝ where
  f z := (V z, A z, 0)
  g _ := (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)
  inputs := Icc (-1) 1
  closed_inputs := isClosed_Icc
  drift_lip := (V.lipschitzWith.prodMk (A.lipschitzWith.prodMk
    (LipschitzWith.const _))).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

theorem degree : S.HasRelativeDegreeOn X univ 3 := by
  have hx : S.iteratedLieF X 1 = V := by
    funext z
    rw [iteratedLieF_succ, iteratedLieF_zero, lieF, X.hasFDerivAt.fderiv]
    rfl
  have hv : S.iteratedLieF X 2 = A := by
    funext z
    rw [iteratedLieF_succ, hx, lieF, V.hasFDerivAt.fderiv]
    rfl
  refine ⟨univ_nonempty, by decide, ?_, ?_, ?_⟩
  · intro i hi z _
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · exact X.differentiableAt
    · rw [hx]
      exact V.differentiableAt
    · rw [hv]
      exact A.differentiableAt
  · intro i hi z _
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rw [iteratedLieF_zero, lieG, X.hasFDerivAt.fderiv]
      rfl
    · rw [hx, lieG, V.hasFDerivAt.fderiv]
      rfl
  · intro z _
    change S.lieG (S.iteratedLieF X 2) z ≠ 0
    rw [hv, lieG, A.hasFDerivAt.fderiv]
    intro h
    exact one_ne_zero (DFunLike.congr_fun h 1)

def pos (t : ℝ) : ℝ := t ^ 3 / 6 - t - 4

def vel (t : ℝ) : ℝ := t ^ 2 / 2 - 1

def state (t : ℝ) : State := (pos t, vel t, t)

def jet : ℕ → ℝ → ℝ
  | 0 => pos
  | 1 => vel
  | 2 => id
  | _ => fun _ ↦ 1

theorem pos_deriv (t : ℝ) : HasDerivAt pos (vel t) t := by
  refine (((((hasDerivAt_id' t).pow 3).div_const 6).sub
    (hasDerivAt_id' t)).sub_const 4).congr_deriv ?_
  unfold vel
  ring

theorem vel_deriv (t : ℝ) : HasDerivAt vel t t := by
  refine ((((hasDerivAt_id' t).pow 2).div_const 2).sub_const 1).congr_deriv ?_
  ring

theorem solution : IsSolutionOn (S.closedLoop (fun _ ↦ 1)) state (Icc 0 7) := by
  intro t _
  change HasDerivWithinAt state (vel t + 0, t + 0, 0 + 1) (Icc 0 7) t
  rw [add_zero, add_zero, zero_add]
  exact ((pos_deriv t).prodMk ((vel_deriv t).prodMk (hasDerivAt_id' t))).hasDerivWithinAt

theorem actual_jet (a d : ℝ) : JetOn 3 jet a d := by
  intro i hi t _
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  · exact (pos_deriv t).hasDerivWithinAt
  · exact (vel_deriv t).hasDerivWithinAt
  · exact (hasDerivAt_id' t).hasDerivWithinAt

theorem start : positiveDegree 3 jet 0 = 3 := by
  apply positiveDegree_eq_top_iff.mpr
  intro i hi
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  all_goals norm_num [jet, pos, vel]

theorem at_one : positiveDegree 3 jet 1 = 2 := by
  refine (positiveDegree_eq_iff (by decide : 2 < 3)).mpr ⟨zero_lt_one, ?_⟩
  intro i hi
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals norm_num [jet, pos, vel]

theorem at_two : positiveDegree 3 jet 2 = 1 := by
  refine (positiveDegree_eq_iff (by decide : 1 < 3)).mpr ⟨by norm_num [jet, vel], ?_⟩
  intro i hi
  obtain rfl : i = 0 := by omega
  norm_num [jet, pos]

def rankThree : Phase 3 3 jet 0 1 1 :=
  Phase.highest (by decide) zero_lt_one (actual_jet _ _) (fun _ _ ↦ le_rfl)

def rankTwo : Phase 3 2 jet 1 2 1 where
  pos := by decide
  le := by decide
  rate := zero_lt_one
  jet := actual_jet _ _
  ψ i t := match i with
    | 0 => pos t
    | 1 => vel t
    | 2 => t - 1
    | _ => 1 + (t - 1)
  slope i t := jet (i + 1) t
  gain _ := id
  base _ _ := rfl
  deriv i hi t _ := by
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · exact (pos_deriv t).hasDerivWithinAt
    · exact (vel_deriv t).hasDerivWithinAt
    · exact ((hasDerivAt_id' t).sub_const 1).hasDerivWithinAt
  row i hi _ _ := by
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    all_goals rfl
  init i hi hi' := by
    obtain rfl : i = 2 := by omega
    exact sub_nonneg.mpr le_rfl
  sign _ _ _ _ _ h := h.le
  top t ht := add_nonneg zero_le_one (sub_nonneg.mpr ht.1)

theorem restart : jet 1 2 = 1 ∧ jet 0 2 = -14 / 3 := by
  norm_num [jet, vel, pos]

def rankOne : Phase 3 1 jet 2 7 1 where
  pos := by decide
  le := by decide
  rate := zero_lt_one
  jet := actual_jet _ _
  ψ i t := match i with
    | 0 => pos t
    | 1 => vel t - 1
    | 2 => t + (vel t - 1)
    | _ => (1 + t) + (t + (vel t - 1))
  slope i t := match i with
    | 0 => vel t
    | 1 => t
    | _ => 1 + t
  gain _ := id
  base _ _ := rfl
  deriv i hi t _ := by
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · exact (pos_deriv t).hasDerivWithinAt
    · exact ((vel_deriv t).sub_const 1).hasDerivWithinAt
    · exact ((hasDerivAt_id' t).add ((vel_deriv t).sub_const 1)).hasDerivWithinAt
  row i hi _ _ := by
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    all_goals rfl
  init i hi hi' := by
    obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
    · exact sub_nonneg.mpr restart.1.ge
    · exact add_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.mpr restart.1.ge)
  sign _ _ _ _ _ h := h.le
  top t ht := by
    change 0 ≤ (1 + t) + (t + (vel t - 1))
    unfold vel
    nlinarith [ht.1, sq_nonneg t]

/-- The last phase guarantees a hit by 20/3. Here the exact cubic
gives the sharper bracket (3, 4), with no earlier hit in either prior phase. -/
theorem first_hit :
    ∃ s ∈ Ioo (3 : ℝ) 4, s ≤ 20 / 3 ∧ pos s = 0 ∧
      (∀ u ∈ Ico 0 s, pos u < 0) ∧ ∀ u ∈ Ioc s 7, 0 < pos u := by
  obtain ⟨s, hs, hz, hn, hp⟩ := rankOne.hit (by norm_num [jet, pos]) (by norm_num [jet, pos])
  have h₃ : 3 < s := by
    rcases lt_trichotomy s 3 with h | h | h
    · have := hp 3 ⟨h, by norm_num⟩
      norm_num [jet, pos] at this
    · subst s
      norm_num [jet, pos] at hz
    · exact h
  have h₄ : s < 4 := by
    rcases lt_trichotomy s 4 with h | h | h
    · exact h
    · subst s
      norm_num [jet, pos] at hz
    · have := hn 4 ⟨by norm_num, h⟩
      norm_num [jet, pos] at this
  refine ⟨s, ⟨h₃, h₄⟩, ?_, hz, ?_, hp⟩
  · norm_num [jet, pos] at hs
    exact hs.2
  · intro u hu
    rcases le_total 2 u with hl | hl
    · exact hn u ⟨hl, hu.2⟩
    · unfold pos
      linarith [hu.1, pow_le_pow_left₀ hu.1 hl 3]

/-- Budgets 1, 1 and 5. A target of 1/2 for velocity at time 2
is strictly weaker than the verified restart value 1. -/
theorem schedule : Steps 3 jet 0 7 3 7 := by
  have h₁ := Steps.cons rankOne at_two (θ := 1 / 3) (by norm_num)
    (by norm_num [jet, pos]) (.nil 7)
  have h₂ := Steps.cons rankTwo at_one (θ := 1 / 2) (by norm_num)
    (by norm_num [jet, vel]) h₁
  have h₃ := Steps.cons rankThree start (θ := 1) zero_lt_one
    (by norm_num [jet]) h₂
  norm_num [jet, vel, pos] at h₃
  exact h₃

theorem at_seven : positiveDegree 3 jet 7 = 0 := by
  have h := schedule.rank_bound
  rw [start] at h
  omega

theorem duration {n : ℕ} {B : ℝ} (hs : Steps 3 jet 0 7 n B) :
    B = 7 ∧ n ≤ 3 ∧ ContinuousOn pos (Icc 0 7) := by
  have ht := hs.elapsed.2
  have hr := hs.rank_bound
  rw [start, at_seven, zero_add] at hr
  exact ⟨by simpa using ht.symm, hr, hs.continuous (by decide)⟩

theorem recovery :
    S.HasRelativeDegreeOn X univ 3 ∧ (1 : ℝ) ∈ S.inputs ∧
    IsSolutionOn (S.closedLoop (fun _ ↦ 1)) state (Icc 0 7) ∧
    jet 0 = X ∘ state ∧ JetOn 3 jet 0 7 ∧
    positiveDegree 3 jet 0 = 3 ∧ positiveDegree 3 jet 1 = 2 ∧
    positiveDegree 3 jet 2 = 1 ∧ positiveDegree 3 jet 7 = 0 ∧
    Steps 3 jet 0 7 3 7 ∧ 0 < jet 0 7 ∧ jet 0 7 = 277 / 6 := by
  exact ⟨degree, by change (1 : ℝ) ∈ Icc (-1) 1; norm_num, solution, rfl,
    actual_jet 0 7, start, at_one, at_two, at_seven, schedule,
    (schedule.finish (by decide) start.le).1, by norm_num [jet, pos]⟩

theorem contact :
    ∃ t ∈ Ico (0 : ℝ) 7, jet 0 t = 0 ∧ ∀ u ∈ Ico 0 t, jet 0 u < 0 := by
  simpa using schedule.first_contact (by decide) (by norm_num [jet, pos])
    (schedule.finish (by decide) start.le).1

/-- A local rule on the four restart times also works without providing
a schedule to the recovery theorem. The uniform bound 3 × 5 is looser. -/
theorem local_rule : CanAdvance 3 jet {0, 1, 2, 7} 15 5 := by
  intro a ha r hr hp _
  subst r
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · rw [start]
    refine ⟨1, by simp, 1, 1, ⟨rankThree⟩, zero_lt_one, ?_, by norm_num⟩
    norm_num [jet]
  · rw [at_one]
    refine ⟨2, by simp, 1, 1 / 2, ⟨rankTwo⟩, by norm_num, ?_, by norm_num⟩
    norm_num [jet, vel]
  · rw [at_two]
    refine ⟨7, by simp, 1, 1 / 3, ⟨rankOne⟩, by norm_num, ?_, by norm_num⟩
    norm_num [jet, pos]
  · rw [at_seven] at hp
    exact False.elim (lt_irrefl _ hp)

theorem uniform_bound :
    ∃ d n B, Steps 3 jet 0 d n B ∧ n ≤ 3 ∧ B ≤ 15 ∧ d = B ∧ d ≤ 15 ∧ 0 < jet 0 d := by
  have h := recovery_by (a := 0) (by decide) (by norm_num) local_rule
    (by simp) (by norm_num [start])
  norm_num [start] at h ⊢
  exact h

end

end ThirdOrderRecovery
