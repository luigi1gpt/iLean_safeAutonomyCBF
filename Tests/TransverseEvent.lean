module

import ILeanSafeAutonomyCBF.Learning.TransverseEvent
import ILeanSafeAutonomyCBF.Learning.Replay
import all Tests.Counterexamples.ParameterSearch
import all Tests.Counterexamples.ActivationScore
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A transverse first activation on the actual three-hold family of counterexample 106

Only parameters strictly inside the tested interval are used here. The first event
then lies strictly between the first two updates, away from the switch.
-/

open Set Filter SafeAutonomyCBF SafeAutonomyCBF.Learning
open ParameterSearchTests ActivationScoreTests
open scoped Topology

namespace TransverseEventTests

noncomputable section

variable {p t : ℝ}

private theorem nearby (hp : p ∈ Ioo (1 / 2 : ℝ) (3 / 4)) :
    ∀ᶠ q in 𝓝 p, q ∈ Icc (1 / 2 : ℝ) (3 / 4) :=
  (eventually_mem_set.mpr (Ioo_mem_nhds hp.1 hp.2)).mono fun _ h ↦ Ioo_subset_Icc_self h

private theorem window (hp : p ∈ Icc (1 / 2 : ℝ) (3 / 4)) :
    (B.observe p).window = Icc 0 3 := by
  rw [continuous_observer hp]
  ext s
  norm_num [Online.physical]

/-- To check joint continuity at the initial endpoint, also evaluate the
algebraic extension of the observed residual to the left of time zero.
The observation window itself still starts at zero. -/
private theorem extended (hp : p ∈ Icc (1 / 2 : ℝ) (3 / 4)) (ht : t < 1) :
    (B.observe p).residual t = -1 + p * (2 - t) := by
  by_cases hs : 0 ≤ t
  · exact first_segment hp ⟨hs, ht⟩
  have hi : O.τ.index t = 0 := by
    classical
    have h0 : t < O.τ.tick (0 + 1) := by simpa using ht
    have h : ∃ n, t < O.τ.tick (n + 1) := ⟨0, h0⟩
    rw [SampledData.Schedule.index, dite_eq_left h]
    exact Nat.eq_zero_of_le_zero (Nat.find_min' h h0)
  have he : t ≠ 3 := by linarith
  rw [continuous_observer hp]
  simp [Online.physical, he, Online.hold, SampledData.Schedule.hold, hi, row,
    path, ht.le]

private def R (p t : ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  p • (-ContinuousLinearMap.snd ℝ ℝ ℝ) + (2 - t) • ContinuousLinearMap.fst ℝ ℝ ℝ

private theorem strict (hp : p ∈ Ioo (1 / 2 : ℝ) (3 / 4)) (ht : t < 1) :
    HasStrictFDerivAt (fun z : ℝ × ℝ ↦ (B.observe z.1).residual z.2) (R p t) (p, t) := by
  have h₁ : HasStrictFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) (p, t) :=
    hasStrictFDerivAt_fst
  have h₂ : HasStrictFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) (p, t) :=
    hasStrictFDerivAt_snd
  have hf : HasStrictFDerivAt (fun z : ℝ × ℝ ↦ -1 + z.1 * (2 - z.2)) (R p t) (p, t) :=
    (h₁.mul (h₂.const_sub 2)).const_add (-1)
  apply hf.congr_of_eventuallyEq
  filter_upwards [(continuousAt_fst (p := (p, t))).eventually (nearby hp),
    (continuousAt_snd (p := (p, t))).eventually (gt_mem_nhds ht)] with z hz hs
  exact (extended hz hs).symm

theorem transverse (hp : p ∈ Ioo (1 / 2 : ℝ) (3 / 4)) :
    Observation.Transverse B.observe p (2 - 1 / p) (R p (2 - 1 / p)) := by
  have hc := Ioo_subset_Icc_self hp
  have hf := physical_first hc
  have hpos : 0 < p := by linarith [hp.1]
  have ht := (event_bounds hc).2
  have ha : 0 < 2 - 1 / p := sub_pos.mpr ((div_lt_iff₀ hpos).mpr (by linarith [hp.1]))
  refine ⟨hf.1.2, ?_, strict hp ht, ?_, ?_⟩
  · filter_upwards [(continuousAt_fst (p := (p, 2 - 1 / p))).eventually (nearby hp),
      (continuousAt_snd (p := (p, 2 - 1 / p))).eventually
        (Ioo_mem_nhds ha ht)] with z hz hs
    rw [window hz]
    exact ⟨hs.1.le, hs.2.le.trans (by norm_num)⟩
  · simp [R, hpos.ne']
  · refine Observation.EarlierFree.of_compact_prefix (a := 0) hf ?_ ?_ ?_
    · filter_upwards [nearby hp] with q hq
      rw [window hq]
      exact Icc_subset_Ici_self
    · rw [window hc]
      exact fun s hs ↦ ⟨hs.1, (hs.2.trans ht).le.trans (by norm_num)⟩
    · exact fun s hs ↦ (strict hp (hs.2.trans ht)).continuousAt

private theorem margin (hp : p ∈ Ioo (1 / 2 : ℝ) (3 / 4)) (ht : t < 1) :
    HasFDerivAt (fun z : ℝ × ℝ ↦ (B.observe z.1).margin z.2)
      (-ContinuousLinearMap.snd ℝ ℝ ℝ) (p, t) := by
  have hm : HasFDerivAt (fun z : ℝ × ℝ ↦ 2 - z.2) (-ContinuousLinearMap.snd ℝ ℝ ℝ) (p, t) :=
    hasFDerivAt_snd.const_sub 2
  apply hm.congr_of_eventuallyEq
  filter_upwards [(continuousAt_fst (p := (p, t))).eventually (nearby hp),
    (continuousAt_snd (p := (p, t))).eventually (gt_mem_nhds ht)] with z hz hs
  rw [continuous_observer hz]
  change (path z.1).x z.2 = 2 - z.2
  exact ite_eq_left hs.le

private theorem ratio (p : ℝ) :
    -(R p (2 - 1 / p) (1, 0) / R p (2 - 1 / p) (0, 1)) = 1 / p ^ 2 := by
  simp [R, div_eq_mul_inv, sq]

/-- The implicit branch agrees locally with the first hit of the actual experiment. -/
theorem hit_derivative (hp : p ∈ Ioo (1 / 2 : ℝ) (3 / 4)) :
    HasDerivAt (fun q ↦ 2 - 1 / q) (1 / p ^ 2) p := by
  obtain ⟨τ, _, hd, ht⟩ := (transverse hp).first_branch
  rw [ratio] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [nearby hp, ht] with q hq hτ
  exact (physical_first hq).unique hτ

/-- Compute the derivative through the implicit event, then use score uniqueness
to transport it to the explicit score function on this neighborhood. -/
theorem score_derivative (hp : p ∈ Ioo (1 / 2 : ℝ) (3 / 4)) :
    HasDerivAt (fun q ↦ 1 / q) (-(1 / p ^ 2)) p := by
  obtain ⟨D, hd, hs⟩ := (transverse hp).score_branch
    (margin hp (event_bounds (Ioo_subset_Icc_self hp)).2)
  rw [ratio] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [nearby hp, hs] with q hq hD
  exact (physical_verified hq).2.2.unique hD

end

end TransverseEventTests
