module

import ILeanSafeAutonomyCBF.Learning.SearchPriority
import all Tests.Offline
import all Tests.Counterexamples.ParameterSearch
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Two retries with measured, nonzero slopes

A two-point success set gives a successful box-only retry. Counterexample
83 uses the three-hold physical problem and rejects the second failure.
-/

open Set SafeAutonomyCBF.Learning

namespace SearchRetryTests

noncomputable section

/-- Keep the actual first-activation scores of the offline regression,
but admit only the two successful parameter values in this test. -/
def model : Offline ℝ := { OfflineTests.A with success := fun p ↦ p = 1 ∨ p = 2 }

def classifier (p : ℝ) : ℝ := 3 / 2 - p

def decrease : ℝ →L[ℝ] ℝ := -ContinuousLinearMap.id ℝ ℝ

def L : Search ℝ :=
  ⟨classifier, id, Icc (-1) 1, 1, zero_lt_one, fun _ _ ↦ some decrease⟩

theorem seed : model.Verified (1, 1) := by
  refine ⟨by norm_num [model, OfflineTests.A], Or.inl rfl, ?_⟩
  change (OfflineTests.A.observe 1).Score 1
  simpa only [show ((1 : ℝ) - 2) ^ 2 = 1 by norm_num] using OfflineTests.measured 1

theorem new_best : Offline.Best model.Verified (2, 0) := by
  refine ⟨⟨OfflineTests.retained.1.1, Or.inr rfl, OfflineTests.retained.1.2.2⟩, ?_⟩
  exact fun y hy ↦ (sq_nonneg (y.1 - 2)).trans_eq ((OfflineTests.measured y.1).unique hy.2.2)

theorem measured : L.UsesSecants model (fun _ : Unit ↦ 1) (fun _ ↦ 1) 1 (1, 1) := by
  have hs : Secant model (1, 1) 1 1 (-1) := by
    refine ⟨one_ne_zero, 0, ?_, by norm_num⟩
    norm_num
    exact new_best.1
  exact ⟨⟨(), -1, hs⟩, fun _ ↦ .inl hs⟩

theorem live : decrease ≠ 0 := by
  intro h
  have he : (-1 : ℝ) = 0 := DFunLike.congr_fun h 1
  norm_num at he

/-- The guided constraint cuts the upper endpoint of the box to one half. -/
theorem directions (v : ℝ) :
    v ∈ guidedDirections L.H L.β L.box 1 ↔ v ∈ Icc (-1 : ℝ) (1 / 2) := by
  have hd := (hasFDerivAt_id (𝕜 := ℝ) (1 : ℝ)).const_sub (3 / 2)
  change (v ∈ Icc (-1 : ℝ) 1 ∧ DifferentiableAt ℝ classifier 1 ∧
    0 ≤ fderiv ℝ classifier 1 v + classifier 1) ↔ _
  rw [and_iff_right (show DifferentiableAt ℝ classifier 1 from hd.differentiableAt)]
  unfold classifier
  erw [hd.fderiv]
  change (v ∈ Icc (-1 : ℝ) 1 ∧ 0 ≤ -v + (3 / 2 - 1)) ↔ _
  exact ⟨fun h ↦ ⟨h.1.1, by linarith [h.2]⟩,
    fun h ↦ ⟨⟨h.1, by linarith [h.2]⟩, by linarith [h.2]⟩⟩

theorem guided : MinimizesSlope (guidedDirections L.H L.β L.box 1) decrease (1 / 2) := by
  refine ⟨(directions _).mpr (by norm_num), isMinOn_iff.mpr ?_⟩
  exact fun v hv ↦ neg_le_neg ((directions v).mp hv).2

theorem box : MinimizesSlope L.box decrease 1 :=
  ⟨⟨by norm_num, le_rfl⟩, isMinOn_iff.mpr fun _ hv ↦ neg_le_neg hv.2⟩

/-- These LPs have distinct, uniquely determined directions. -/
theorem distinct (v w : ℝ)
    (hv : MinimizesSlope (guidedDirections L.H L.β L.box 1) decrease v)
    (hw : MinimizesSlope L.box decrease w) : v = 1 / 2 ∧ w = 1 ∧ v ≠ w := by
  have hv' : v = 1 / 2 := le_antisymm ((directions v).mp hv.1).2
    (neg_le_neg_iff.mp (isMinOn_iff.mp hv.2 _ guided.1))
  have hw' : w = 1 := le_antisymm hw.1.2 (neg_le_neg_iff.mp (isMinOn_iff.mp hw.2 _ box.1))
  exact ⟨hv', hw', by linarith⟩

theorem rejected : (3 / 2 : ℝ) ∈ model.domain ∧ ¬ model.success (3 / 2) ∧
    classifier (3 / 2) = 0 ∧ classifier 2 < 0 := by
  norm_num [model, OfflineTests.A, classifier]

theorem retry : L.CheckedProposal model 1 1 2 := by
  refine .retry (g := decrease) (v := 1 / 2) (w := 1) rfl guided ?_ box ?_
  · rw [show (1 : ℝ) + L.step • (1 / 2 : ℝ) = 3 / 2 by norm_num [L]]
    exact fun hs ↦ rejected.2.1 hs.2
  · norm_num [L]

/-- The box retry reaches the verified minimum despite its negative classifier value. -/
theorem success :
    L.StrictRun model (fun _ : Unit ↦ 1) (fun _ _ _ ↦ 1) 1 (1, 1) (2, 0) :=
  .update (y := (2, 0)) measured rfl live retry ⟨new_best.1, zero_le_one⟩ (.done _)

theorem checked : model.Verified (2, 0) ∧ (0 : ℝ) < 1 ∧ L.Run model 1 (1, 1) (2, 0) :=
  ⟨(success.verified seed).1, zero_lt_one, success.toRun⟩

namespace Physical

open ParameterSearchTests

theorem measured : (search 1 zero_lt_one).UsesSecants A
    (fun _ : Unit ↦ 1) (fun _ ↦ 1 / 4) 1 (1 / 2, 2) := by
  have hs : Secant A (1 / 2, 2) 1 (1 / 4) (ParameterSearchTests.slope 1) := by
    simpa [ParameterSearchTests.slope] using secant
  exact ⟨⟨(), -4, secant⟩, fun _ ↦ .inl hs⟩

theorem live : ParameterSearchTests.slope ≠ 0 := by
  intro h
  have he := DFunLike.congr_fun h 1
  norm_num [ParameterSearchTests.slope] at he

theorem retry : (search 1 zero_lt_one).CheckedProposal A 1 (1 / 2) 1 := by
  refine .retry (g := ParameterSearchTests.slope) (v := 1 / 2) (w := 1 / 2)
    rfl guided_min ?_ box_min ?_
  · rw [show (1 / 2 : ℝ) + (search 1 zero_lt_one).step • (1 / 2 : ℝ) = 1 by norm_num [search]]
    exact fun h ↦ bad le_rfl h.2
  · norm_num [search]

/-- The prefix score improves from 2 to 1, but the retry has no complete SP1 replay. -/
theorem failed : A.Verified (1 / 2, 2) ∧ (A.observe 1).Score 1 ∧ ¬ O.Feasible 1 ∧
    (search 1 zero_lt_one).StrictRun A (fun _ : Unit ↦ 1) (fun _ _ _ ↦ 1 / 4)
      1 (1 / 2, 2) (1 / 2, 2) :=
  ⟨ParameterSearchTests.seed, score_one (.inr rfl), impossible le_rfl,
    .stop (p := 1) measured rfl live retry (.failed (domain zero_lt_one) (bad le_rfl))⟩

theorem rejected_after_retry :
    ¬ (∃ d, Search.Improves A (1 / 2, 2) (1, d)) ∧
    (search 1 zero_lt_one).Run A 1 (1 / 2, 2) (1 / 2, 2) :=
  ⟨Search.rejection_iff.mp (.failed (domain zero_lt_one) (bad le_rfl)), failed.2.2.2.toRun⟩

/-- Two genuine labelled pairs, the seed and the failed fallback in one trace. -/
theorem algorithm :
    (search 1 zero_lt_one).AlgorithmOne A (fun _ : Unit ↦ 1) (fun _ _ _ ↦ 1 / 4)
      (fun _ : Fin 1 ↦ 1 / 2) (fun _ ↦ 2) (fun _ : Fin 1 ↦ 3 / 4) (fun _ ↦ 1)
      1 (1 / 2, 2) (1 / 2, 2) := by
  exact ⟨⟨Nat.one_pos, fun _ ↦ ⟨perfect_fit_fails.2.1, perfect_fit_fails.2.2.1⟩⟩,
    ⟨Nat.one_pos, fun _ ↦
      ⟨Offline.label_positive_iff.mpr ⟨improved.1, improved.2.1⟩,
        Offline.label_negative_iff.mpr ⟨domain zero_lt_one, bad le_rfl⟩⟩⟩,
    failed.1, failed.2.2.2⟩

end Physical

end

end SearchRetryTests
