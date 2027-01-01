module

import ILeanSafeAutonomyCBF
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Two recovery phases of a double integrator

The admissible acceleration stays at 1 throughout. The first phase raises
the velocity from −1 to 1/2. The second uses this positive velocity margin
while the position recovers from −7/8. Only the certificate changes at
the switch. The physical position and velocity follow a single solution.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.Recovery

namespace IntegralDemo.HighRecovery

noncomputable section

abbrev State := ℝ × ℝ

def S : ControlAffineSystem State ℝ where
  f z := (z.2, 0)
  g _ := ContinuousLinearMap.inr ℝ ℝ ℝ
  inputs := Icc (-1) 1
  closed_inputs := isClosed_Icc
  drift_lip := (LipschitzWith.prod_snd.prodMk (LipschitzWith.const _)).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

theorem drift : S.lieF Prod.fst = Prod.snd := by
  funext z
  rw [lieF, fderiv_fst]
  rfl

theorem relative_degree : S.HasRelativeDegreeOn Prod.fst univ 2 := by
  refine ⟨univ_nonempty, by decide, ?_, ?_, ?_⟩
  · intro i hi z _
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact differentiableAt_fst
    · change DifferentiableAt ℝ (S.lieF Prod.fst) z
      rw [drift]
      exact differentiableAt_snd
  · intro i hi z _
    obtain rfl : i = 0 := by omega
    rw [iteratedLieF_zero, lieG, fderiv_fst]
    rfl
  · intro z _
    change S.lieG (S.lieF Prod.fst) z ≠ 0
    rw [drift, lieG, fderiv_snd]
    exact fun h ↦ one_ne_zero (show (1 : ℝ) = 0 from DFunLike.congr_fun h 1)

def x (t : ℝ) := (t - 1) ^ 2 / 2 - 1
def v (t : ℝ) := t - 1
def path (t : ℝ) : State := (x t, v t)

theorem position_deriv (t : ℝ) : HasDerivAt x (v t) t := by
  unfold x
  convert ((((hasDerivAt_id' t).sub_const 1).fun_pow 2).div_const 2).sub_const 1 using 1
  unfold v
  ring

theorem speed_deriv (t : ℝ) : HasDerivAt v 1 t :=
  (hasDerivAt_id' t).sub_const 1

theorem execution : path 0 = (-1 / 2, -1) ∧ (1 : ℝ) ∈ S.inputs ∧
    IsSolution (S.closedLoop fun _ ↦ 1) path := by
  refine ⟨by norm_num [path, x, v], by norm_num [S], ?_⟩
  intro t _
  have he : S.closedLoop (fun _ ↦ 1) (t, path t) = (v t, 1) := by
    simp [closedLoop, S, path]
  rw [he]
  exact ((position_deriv t).prodMk (speed_deriv t)).hasDerivWithinAt

def y : ℕ → ℝ → ℝ
  | 0 => x
  | 1 => v
  | _ + 2 => fun _ ↦ 1

theorem switch_values : x (3 / 2) = -7 / 8 ∧ v (3 / 2) = 1 / 2 := by
  norm_num [x, v]

theorem physical (i : ℕ) (hi : i ≤ 2) :
    executedJet S Prod.fst 2 path (fun _ ↦ 1) (fun _ ↦ 0) i = y i := by
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  · rfl
  · change (S.lieF Prod.fst) ∘ path = v
    rw [drift]
    rfl
  · funext t
    change actual S (S.lieF Prod.fst) (path t) 1 0 = 1
    rw [drift]
    simp [actual, nominal, fderiv_snd, S]

theorem jet {a : ℝ} (ha : 0 ≤ a) (d : ℝ) : JetOn 2 y a d := by
  have hx : IsSolutionOn (fun q ↦ S.closedLoop (fun _ ↦ 1) q + (0 : State)) path (Icc a d) := by
    simp only [add_zero]
    exact IsSolutionOn.mono (T := Ici 0) execution.2.2 fun _ ht ↦ ha.trans ht.1
  have h := jetOn_of_zero_lower (w := fun _ ↦ 0) relative_degree hx
    (fun _ _ ↦ mem_univ _) (fun _ _ _ _ ↦ map_zero _)
  intro i hi
  rw [← physical i hi.le, ← physical (i + 1) hi]
  exact h i hi

theorem start : positiveDegree 2 y 0 = 2 := by
  apply positiveDegree_eq_top_iff.mpr
  intro i hi
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · norm_num [y, x]
  · norm_num [y, v]

theorem restart : positiveDegree 2 y (3 / 2) = 1 := by
  apply (positiveDegree_eq_iff (by decide : 1 < 2)).mpr
  refine ⟨by norm_num [y, v], ?_⟩
  intro i hi
  obtain rfl : i = 0 := by omega
  norm_num [y, x]

/-- The first certificate is still active after the raw degree has fallen.
At t = 1 velocity is zero, and the new margin is available only at 3/2. -/
theorem margin_wait : positiveDegree 2 y 1 = 2 ∧ positiveDegree 2 y (5 / 4) = 1 ∧
    y 1 (5 / 4) < 1 / 2 := by
  refine ⟨positiveDegree_eq_top_iff.mpr ?_, (positiveDegree_eq_iff (by decide)).mpr ?_,
    by norm_num [y, v]⟩
  · intro i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · norm_num [y, x]
    · norm_num [y, v]
  · refine ⟨by norm_num [y, v], ?_⟩
    intro i hi
    obtain rfl : i = 0 := by omega
    norm_num [y, x]

theorem available (t : ℝ) : (topRow S Prod.fst 2 (path t) 0).slack 1 = 1 := by
  change S.lieF (S.lieF Prod.fst) (path t) -
    ‖fderiv ℝ (S.lieF Prod.fst) (path t)‖ * 0 - (-S.lieG (S.lieF Prod.fst) (path t)) 1 = 1
  rw [drift]
  simp [lieF, lieG, fderiv_snd, S]

theorem acceleration : ∀ t ∈ Icc (0 : ℝ) (3 / 2), 1 ≤ y 2 t := by
  rw [← physical 2 le_rfl]
  exact jet_top_lower (R := fun _ ↦ 0) (fun _ _ ↦ norm_zero.le)
    (fun t _ ↦ (available t).ge)

def launch : Phase 2 2 y 0 (3 / 2) 1 :=
  Phase.highest (by decide) one_pos (jet le_rfl _) acceleration

theorem first_rows (t : ℝ) :
    launch.ψ 0 t = x t ∧ launch.ψ 1 t = v t ∧ launch.ψ 2 t = 0 := by
  norm_num [launch, Phase.highest, y]

def second : ℕ → ℝ → ℝ
  | 0 => x
  | 1 => fun t ↦ v t - 1 / 2
  | _ + 2 => fun t ↦ 1 + (v t - 1 / 2)

def slope (i : ℕ) := y (i + 1)

theorem second_rows :
    RecursionOn 2 (fun _ ↦ 1) (1 / 2) y second slope (fun _ ↦ id) (3 / 2) (7 / 2) := by
  refine ⟨fun _ _ ↦ rfl, ?_, ?_⟩
  · intro i hi t _
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact (position_deriv t).hasDerivWithinAt
    · exact ((speed_deriv t).sub_const (1 / 2)).hasDerivWithinAt
  · intro i hi t _
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rfl
    · rfl

/-- The first target is precisely the margin needed to restart the tail. -/
theorem handoff : 0 ≤ second 1 (3 / 2) := by
  apply (second_rows.restart_iff (jet (by norm_num) _) (by norm_num) (by decide) (by decide)).mpr
  exact launch.target (θ := 1 / 2) (by norm_num) (by norm_num [y, v])

def cruise : Phase 2 1 y (3 / 2) (7 / 2) (1 / 2) where
  pos := by decide
  le := by decide
  rate := by norm_num
  jet := jet (by norm_num) _
  ψ := second
  slope := slope
  gain _ := id
  base := second_rows.base
  deriv := second_rows.deriv
  row := second_rows.row
  init i lo hi := by
    obtain rfl : i = 1 := by omega
    exact handoff
  sign _ _ _ _ _ hn := hn.le
  top t ht := by
    change 0 ≤ 1 + (t - 1 - 1 / 2)
    linarith [ht.1]

theorem speed_margin : ∀ t ∈ Icc (3 / 2 : ℝ) (7 / 2), 1 / 2 ≤ v t :=
  cruise.net (by norm_num)

theorem drops : positiveDegree 2 y (3 / 2) < 2 ∧ positiveDegree 2 y (7 / 2) < 1 :=
  ⟨launch.drop (by norm_num) (by norm_num [y, v]), cruise.drop (by norm_num) (by norm_num [y, x])⟩

/-- Hitting the boundary comes before the deadline for a strictly positive target. -/
theorem first_hit : 1 + √2 ∈ Icc (3 / 2 : ℝ) (13 / 4) ∧ x (1 + √2) = 0 ∧
    (∀ t ∈ Ico (0 : ℝ) (1 + √2), x t < 0) ∧ ∀ t ∈ Ioc (1 + √2) (7 / 2 : ℝ), 0 < x t := by
  obtain ⟨s, hs, hz, before, after⟩ := cruise.hit (by norm_num [y, x]) (by norm_num [y, x])
  change x s = 0 at hz
  have hsq : (s - 1) ^ 2 = 2 := by unfold x at hz; linarith
  have he : 1 + √2 = s := by
    rw [← hsq, Real.sqrt_sq (by linarith [hs.1])]
    ring
  rw [he]
  refine ⟨?_, hz, ?_, after⟩
  · norm_num [y, x] at hs
    exact hs
  · intro t ht
    by_cases h : 3 / 2 ≤ t
    · exact before t ⟨h, ht.2⟩
    · unfold x
      nlinarith [ht.1]

theorem boundary_rank : positiveDegree 2 y (1 + √2) = 1 := by
  apply (positiveDegree_eq_iff (by decide : 1 < 2)).mpr
  constructor
  · change 0 < 1 + √2 - 1
    linarith [first_hit.1.1]
  · intro i hi
    obtain rfl : i = 0 := by omega
    exact first_hit.2.1.le

theorem two_steps : Steps 2 y 0 (7 / 2) 2 (7 / 2) := by
  have tail := Steps.cons cruise restart (by norm_num : (0 : ℝ) < 1 / 8)
    (by norm_num [y, x]) (Steps.nil (m := 2) (y := y) (7 / 2))
  have h := Steps.cons launch start (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num [y, v]) tail
  convert h using 1
  norm_num [y, x, v]

theorem final_rank : positiveDegree 2 y (7 / 2) = 0 := by
  have h := two_steps.rank_bound
  rw [start] at h
  omega

theorem deadline : 0 < x (7 / 2) ∧ 1 / 8 ≤ x (7 / 2) :=
  ⟨(two_steps.finish (by decide) start.le).1,
   cruise.target (θ := 1 / 8) (by norm_num) (by norm_num [y, x])⟩

/-- With only a uniform phase-length bound, the resulting deadline is 4. -/
theorem uniform : ∃ d n B, Steps 2 y 0 d n B ∧ n ≤ 2 ∧ B ≤ 4 ∧ d = B ∧ d ≤ 4 ∧ 0 < x d := by
  have rule : CanAdvance 2 y {0, 3 / 2, 7 / 2} 4 2 := by
    intro a ha r hr hp _
    simp only [mem_insert_iff, mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl
    · rw [start] at hr
      subst r
      exact ⟨3 / 2, by simp, 1, 1 / 2, ⟨launch⟩, by norm_num, by norm_num [y, v]⟩
    · rw [restart] at hr
      subst r
      exact ⟨7 / 2, by simp, 1 / 2, 1 / 8, ⟨cruise⟩, by norm_num, by norm_num [y, x]⟩
    · rw [final_rank] at hr
      omega
  have h := recovery_by (a := 0) (by decide) (by norm_num) rule (by simp)
    (by norm_num [start])
  norm_num [start] at h ⊢
  exact h

def ordinary : ℕ → ℝ → ℝ
  | 0 => x
  | 1 => fun t ↦ v t + x t
  | _ + 2 => fun t ↦ 1 + v t + (v t + x t)

/-- Reinitialize both ordinary HOCBF levels and continue with identity gains. -/
theorem ordinary_safe (T : ℝ) : ∀ i < 2, ∀ t ∈ Icc (7 / 2) T, 0 ≤ ordinary i t := by
  refine two_steps.safe_after (gain := fun _ ↦ id) (by decide) start.le rfl ?_ ?_
    (fun _ _ _ _ hn ↦ hn.le) ?_
  · intro i hi t _
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · change HasDerivWithinAt x (v t + x t - x t) _ t
      rw [add_sub_cancel_right]
      exact (position_deriv t).hasDerivWithinAt
    · change HasDerivWithinAt (fun s ↦ v s + x s) (1 + v t + (v t + x t) - (v t + x t)) _ t
      rw [add_sub_cancel_right]
      exact ((speed_deriv t).add (position_deriv t)).hasDerivWithinAt
  · intro i lo hi
    obtain rfl : i = 1 := by omega
    exact add_nonneg (by norm_num [v]) deadline.1.le
  · intro t ht
    simp only [ordinary, x, v]
    nlinarith [ht.1, sq_nonneg (t - 1)]

/-- Continuing the same admissible input keeps the position strictly positive. -/
theorem safe (t : ℝ) (ht : 7 / 2 ≤ t) : 0 < x t := by
  have h : Evolves x v (7 / 2) t := jet (by norm_num) t 0 (by decide)
  have hv : ∀ u ∈ Icc (7 / 2) t, 0 ≤ v u := by
    intro u hu
    unfold v
    linarith [hu.1]
  have hg := h.growth hv (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  linarith [deadline.1]

end

end IntegralDemo.HighRecovery
