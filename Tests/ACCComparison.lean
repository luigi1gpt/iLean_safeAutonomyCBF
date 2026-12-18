module

import ILeanSafeAutonomyCBF
import Examples.ACCComparison
import all Tests.Counterexamples.ACCCandidate
import all Tests.ACCBraking
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Example 4.4: relate the concrete trajectories to the general statements -/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open Examples.ACC (gap rel output)
open Examples.ACCResistance
open ACCCandidate ACCBraking

namespace ACCComparisonTests

noncomputable section

theorem margins :
    car.margin 1 1 = B ∧ car.reduced 1 1 = hat ∧
    car.normalized 1 1 = aux ∧ car.candidate 1 1 = φ ∧ car.speedLimit 1 1 = 9 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext z
    norm_num [Model.margin, B, car]
  · funext z
    norm_num [Model.reduced, hat, car]
  · funext z
    norm_num [Model.normalized, ratio, aux, rel, gap, car]
  · funext z
    norm_num [Model.candidate, ratio, φ, rel, car]
  · norm_num [Model.speedLimit, car]

theorem idGain : ClassKOn id (Ici (0 : ℝ)) :=
  ⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩, strictMono_id.strictMonoOn _, rfl⟩

theorem speed (t : ℝ) : (path t).1 ≤ car.speedLimit 1 1 := by
  rw [margins.2.2.2.2]
  exact (held t).2.1.le

/-- Even after adding both rows, the exact cutoff remains 6/7. -/
theorem joint_cutoff (t : ℝ) :
    (∃ u ∈ car.system.hocbfInputs (output car.l₀) (gains 1 1) 2 (t, path t) ∩
      car.system.safeInputs φ id (path t), u ∈ car.system.safeInputs aux (fun s ↦ 2 * s) (path t))
        ↔ t ≤ 6 / 7 := by
  have h := car.joint_iff 1 1 one_pos one_pos (held t).1 (speed t) idGain t
  rw [margins.2.2.1, margins.2.2.2.1, one_add_one_eq_two] at h
  exact h.symm.trans ((car.margin_iff 1 1 t (held t).1).trans (feasible t))

/-- The exact distance criterion includes the equality case. -/
example : 0 ≤ car.margin 1 1 (path (6 / 7)) ∧
    car.system.hocbfInputs (output car.l₀) (gains 1 1) 2 (6 / 7, path (6 / 7)) = {-4} := by
  rw [car.margin_iff 1 1 _ (held _).1, feasible, car.inputs 1 1 _ (held _).1]
  have hc : car.cap 1 1 (path (6 / 7)) + 4 = 6 - 7 * (6 / 7) := (levels _).2.2.1
  have he : car.cap 1 1 (path (6 / 7)) = -4 := by linarith
  rw [he]
  norm_num [Model.lower, Model.upper, car]

/-- For unit gains and D = 4 the sharp uniform gap for the reduced
margin is 12. At speed 9, equality gives candidate and reduced value zero. -/
theorem uniform (z : ℝ) :
    13 ≤ z ↔ ∀ v : ℝ, 0 < v → v ≤ 9 → 0 ≤ hat (v, z) := by
  have h := car.uniformGap_iff 1 1 one_pos one_pos z
  rw [margins.2.2.2.2, margins.2.1] at h
  rw [← h]
  norm_num [Model.uniformGap, car]
  constructor <;> intro hh <;> linarith

example : φ (9, 13) = 0 ∧ hat (9, 13) = 0 ∧
    (car.system.hocbfInputs (output car.l₀) (gains 1 1) 2 (0, 9, 13)).Nonempty := by
  have he : hat (9, 13) = 0 := by norm_num [hat, rel, gap, car]
  refine ⟨by norm_num [φ], he, car.feasible_of_reduced 1 1 0 (by norm_num) ?_⟩
  rw [margins.2.1, he]

/-- Theorem 4.4 via the lower bound, executed by the decelerating feedback. -/
theorem available_on_run :
    ∀ t ∈ Icc (0 : ℝ) 1,
      (car.system.hocbfInputs (output car.l₀) (gains 1 1) 2 (t, run 8 16 t)).Nonempty := by
  have h := same_start.2.2.2
  refine car.available 1 1 one_pos one_pos same_start.2.2.1
    (fun t ht ↦ (h t ht).1.positive) ?_ zero_lt_two ?_
  · rw [margins.2.1]
    exact (h 0 (left_mem_Icc.mpr zero_le_one)).1.reduced
  · intro t ht
    rw [car.reduced_value 1 1 one_pos one_pos, margins.2.2.1]
    exact mul_nonneg (add_pos one_pos one_pos).le (h t ht).1.auxiliary.2

theorem safe_on_run :
    ∀ t ∈ Icc (0 : ℝ) 1, (run 8 16 t).1 ≤ 9 ∧ 0 ≤ hat (run 8 16 t) ∧
      run 8 16 t ∈ car.system.hocbfRegion (output car.l₀) (gains 1 1) 2 t ∧
      car.l₀ ≤ (run 8 16 t).2 := by
  have h := same_start.2.2.2
  have h₀ := h 0 (left_mem_Icc.mpr zero_le_one)
  rw [← margins.2.2.2.2, ← margins.2.1]
  refine car.safe_on 1 1 one_pos one_pos same_start.2.2.1
    (fun t ht ↦ (h t ht).1.positive) h₀.1.levels ?_ ?_ (αu := id) (fun _ hr ↦ hr.le) ?_
  · rw [margins.2.1]
    exact h₀.1.reduced
  · rw [margins.2.2.2.2]
    exact h₀.2.1.le
  · rw [margins.2.2.2.1]
    exact fun t ht ↦ ⟨(h t ht).1.high, (h t ht).1.candidate⟩

/-- The exact maximum on the smooth extension is polynomial. -/
def exactLevel := car.system.highFeasibilityBarrier (gap car.l₀) (gains 1 1) 1 car.lower

theorem exact_formula :
    exactLevel = fun z ↦ (1 / 100 * (z.1 * z.1) - 99 / 50 * z.1) + z.2 + 26 / 5 := by
  funext z
  rw [exactLevel, highFeasibilityBarrier, feasibilityBarrier, cbfValue, car.lieG_first,
    car.first, lieF]
  unfold rel gap
  have hr := (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).const_sub car.vp
  erw [(hr.add ((hasFDerivAt_snd.sub_const car.l₀).const_mul (1 : ℝ))).fderiv]
  rw [show gains 1 1 1 = fun r ↦ 1 * r by rfl]
  norm_num [Model.lower, Model.system, Model.movingResistance, car, rel]
  ring

/-- At the initial speed the exact and normalized levels have distinct
input coefficients. The precise residual cannot be state-only. -/
theorem exact_input (x : ℝ × ℝ) :
    car.system.lieG exactLevel x 1 = x.1 / 50 - 99 / 50 := by
  rw [exact_formula, lieG]
  have hv := hasFDerivAt_fst (𝕜 := ℝ) (p := x)
  have hd := ((hv.mul hv).const_mul (1 / 100 : ℝ)).sub (hv.const_mul (99 / 50 : ℝ))
  erw [((hd.add hasFDerivAt_snd).add_const (26 / 5 : ℝ)).fderiv]
  norm_num [Model.system, car]
  ring

theorem exact_residual_depends (β : ℝ → ℝ) :
    ¬ ∀ u v, car.system.highFeasibilityResidual (gap car.l₀) (gains 1 1) 1 car.lower β
      (path 0) u = car.system.highFeasibilityResidual (gap car.l₀) (gains 1 1) 1 car.lower β
      (path 0) v := by
  intro h
  have he := DFunLike.congr_fun (highResidual_independent_iff.mp h) 1
  rw [← exactLevel, exact_input, car.lieG_first] at he
  norm_num [car, path] at he

/-- The initial data of the failing execution also admit a locally
safe maximal-braking solution, without a prescribed existence time. -/
theorem local_alternative :
    ∃ T > (0 : ℝ), ∃ y : ℝ → ℝ × ℝ, y 0 = path 0 ∧
      IsSolutionOn (car.system.closedLoop fun _ ↦ car.lower) y (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, 0 < (y t).1 ∧
        car.lower ∈ car.system.hocbfInputs (output car.l₀) (gains 1 1) 2 (t, y t) ∧
        (y t).1 ≤ 9 ∧ car.l₀ ≤ (y t).2 := by
  have hr : 0 ≤ car.reduced 1 1 (path 0) := by
    rw [margins.2.1, (levels 0).2.2.2.1]
    norm_num
  obtain ⟨T, ht, y, he, hy, h⟩ := car.local_braking 1 1 one_pos one_pos (held 0).1
    (intersection 0 (left_mem_Icc.mpr zero_le_one)) hr (speed 0) idGain
  refine ⟨T, ht, y, he, hy, fun t hₜ ↦ ?_⟩
  obtain ⟨hv, hu, _, hs, _, hd⟩ := h t hₜ
  rw [margins.2.2.2.2] at hs
  exact ⟨hv, hu.1, hs, hd⟩

/-- Test the exact Theorem 4.4 directly as well as its lower-bound version.
For this run the unnormalized exact level satisfies B' + 2 B > 0. -/
theorem available_exact :
    ∀ t ∈ Icc (0 : ℝ) 1,
      (car.system.hocbfInputs (output car.l₀) (gains 1 1) 2 (t, run 8 16 t)).Nonempty := by
  have hinit := (same_start.2.2.2 0 (left_mem_Icc.mpr zero_le_one)).1.high
  have hs : ContDiff ℝ 1 exactLevel := by rw [exact_formula]; fun_prop
  refine hocbfInputs_nonempty_on_of_highBarrier (car.corner 1 1) (solution 8 16)
    (fun _ _ ↦ mem_univ _) ⟨_, hinit⟩ hs (αf := fun s ↦ 2 * s)
    (fun _ hh ↦ mul_nonpos_of_nonneg_of_nonpos zero_le_two hh.le) ?_
  intro t ht
  let x := run 8 16 t
  have hv := hasFDerivAt_fst (𝕜 := ℝ) (p := x)
  have hd := ((hv.mul hv).const_mul (1 / 100 : ℝ)).sub (hv.const_mul (99 / 50 : ℝ))
  have he : car.system.closedLoop brake (t, x) = (-2, 1 - x.1) := by
    simp [closedLoop, Model.system, brake, car, rel]
    ring
  change 0 ≤ car.system.cbfValue exactLevel (fun s ↦ 2 * s) x (brake (t, x))
  rw [cbfValue, lieF, lieG, ContinuousLinearMap.comp_apply, ← map_add]
  change 0 ≤ fderiv ℝ exactLevel x (car.system.closedLoop brake (t, x)) + 2 * exactLevel x
  rw [he, exact_formula]
  erw [((hd.add hasFDerivAt_snd).add_const (26 / 5 : ℝ)).fderiv]
  simp [x, run]
  nlinarith [ht.2, sq_nonneg (t - 1)]

end

end ACCComparisonTests
