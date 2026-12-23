module

import all Tests.Counterexamples.StateLabels
import all Tests.FeedbackPlant
import all Tests.ShiftedPlant
import ILeanSafeAutonomyCBF.Learning.FeedbackReplay
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 113. Translating the physical QP and preserving all score signs

The cubic preserves every classification but changes the relative weight
of the drift and the unit gain in the new hard constraint. All intervals
below use the source coordinate x, with target coordinate y = x + 2.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.Learning SafeAutonomyCBF.ControlAffineSystem
open StateLabelsCounterexample (O point row cost)
open FeedbackPlant (C)
open scoped ContDiff

namespace TranslatedScore

noncomputable section

theorem exact_target (t : ℝ) : C'.Exact {y | (O'.problem () (t, y)).IsFeasible} := by
  ext y
  obtain ⟨x, rfl⟩ : ∃ x : ℝ, y = x + 2 := ⟨y - 2, (sub_add_cancel _ _).symm⟩
  change x + 2 ∈ C'.accepted ↔ (O'.problem () (t, x + 2)).IsFeasible
  rw [accepted, translation.problem]
  exact Set.ext_iff.mp (FeedbackPlant.exact_base t) x

theorem source_iff (t x : ℝ) :
    (O.augmented () C (t, x)).IsFeasible ↔ 2 ≤ x := by
  rw [C, FeedbackPlant.threshold_iff]
  norm_num

/-- The maximum learned residual is attained at u = 1. -/
def G (z : ℝ) := z ^ 3 - 3 * z ^ 2 + z - 1

theorem target_iff (t x : ℝ) :
    (O'.augmented () C' (t, x + 2)).IsFeasible ↔ 1 ≤ x ∧ 0 ≤ G (x - 1) := by
  rw [Online.augmented_isFeasible_iff]
  constructor
  · rintro ⟨u, hu, hp⟩
    have hb := hp ()
    have hl := (hu.2 ()).2
    have h : u ≤ 1 := hu.1.2
    rw [physical, row] at hb
    rw [target_row, show x + 2 - 3 = x - 1 by ring, φ] at hl
    refine ⟨by linarith, ?_⟩
    unfold G
    linarith [mul_nonneg (sq_nonneg (x - 1)) (sub_nonneg.mpr h)]
  · rintro ⟨hx, hg⟩
    have hu : (1 : ℝ) ∈ O'.S.inputs := ⟨zero_le_one, le_rfl⟩
    refine ⟨1, ⟨hu, fun _ ↦ ⟨hu, ?_⟩⟩, fun _ ↦ ?_⟩
    · rw [target_row, show x + 2 - 3 = x - 1 by ring, φ]
      unfold G at hg
      linarith
    · rw [physical, row]
      linarith

theorem negative {z : ℝ} (hz : z ≤ 2) : G z < 0 := by
  unfold G
  linarith [mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hz), sq_nonneg (2 * z - 1)]

theorem strict : StrictMonoOn G (Ici 2) := by
  intro x hx y hy hxy
  have h : 0 < x ^ 2 + x * y + y ^ 2 - 3 * (x + y) + 1 := by
    linarith [sq_nonneg (x - 2), sq_nonneg (y - 2),
      mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy), mem_Ici.mp hx, mem_Ici.mp hy]
  unfold G
  linarith [mul_pos (sub_pos.mpr hxy) h]

/-- A unique real root with an explicit rational enclosure. -/
theorem root : ∃ r ∈ Ioo (5 / 2 : ℝ) 3, G r = 0 ∧ ∀ z, G z = 0 → z = r := by
  have hc : Continuous G := by unfold G; fun_prop
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc (by norm_num : (5 : ℝ) / 2 ≤ 3)
    hc.continuousOn (show (0 : ℝ) ∈ Icc (G (5 / 2)) (G 3) by norm_num [G])
  refine ⟨r, ⟨?_, ?_⟩, he, fun z hz ↦ ?_⟩
  · exact hr.1.lt_of_ne (by rintro rfl; norm_num [G] at he)
  · exact hr.2.lt_of_ne (by rintro rfl; norm_num [G] at he)
  · have h : 2 ≤ z := le_of_not_gt fun h ↦ (negative h.le).ne hz
    exact strict.injOn h (show 2 ≤ r by linarith [hr.1]) (hz.trans he.symm)

theorem target_cutoff {r : ℝ} (hr : G r = 0) (t x : ℝ) :
    (O'.augmented () C' (t, x + 2)).IsFeasible ↔ r + 1 ≤ x := by
  have h : 2 ≤ r := le_of_not_gt fun h ↦ (negative h.le).ne hr
  rw [target_iff]
  constructor
  · rintro ⟨_, hg⟩
    have hx : 2 ≤ x - 1 := le_of_not_gt fun hx ↦ (negative hx.le).not_ge hg
    have hh := (strict.le_iff_le h hx).mp (hr.le.trans hg)
    linarith
  · intro hx
    exact ⟨by linarith, hr.ge.trans (strict.monotoneOn h
      (show 2 ≤ x - 1 by linarith) (by linarith))⟩

theorem failure_interval {r : ℝ} (hr : G r = 0) (t x : ℝ) :
    ((O.augmented () C (t, x)).IsFeasible ∧
      ¬ (O'.augmented () C' (t, x + 2)).IsFeasible) ↔ x ∈ Ico 2 (r + 1) := by
  rw [source_iff, target_cutoff hr, not_le, mem_Ico]

theorem slopes :
    HasDerivAt (C.H ()) 1 2 ∧ HasDerivAt (C'.H ()) 4 4 := by
  refine ⟨(hasDerivAt_id' _).sub_const 1, ?_⟩
  convert target_slope 4 using 1
  norm_num

theorem rows (u : ℝ) :
    O.S.autonomousValue (C.H ()) (C.gain ()) (C.order ()) 2 u = u - 1 ∧
    O'.S.autonomousValue (C'.H ()) (C'.gain ()) (C'.order ()) 4 u = 4 * u - 6 := by
  rw [C, FeedbackPlant.learned, target_row, φ]
  constructor <;> ring

theorem reversal (t : ℝ) :
    (O.problem () (t, 2)).IsFeasible ∧ (O'.problem () (t, 4)).IsFeasible ∧
    (O.augmented () C (t, 2)).IsFeasible ∧ ¬ (O'.augmented () C' (t, 4)).IsFeasible := by
  rw [show (4 : ℝ) = 2 + 2 by norm_num, translation.problem, point, source_iff, target_iff]
  norm_num [G]

theorem labels :
    O.feedbackLabel () 1 (some C) 2 1 1 ∧ O'.feedbackLabel () 1 (some C') 4 (-1) 1 :=
  ⟨Online.feedbackLabel_one_iff.mpr ⟨rfl, .inl ⟨rfl, (reversal _).2.2.1⟩⟩,
    Online.feedbackLabel_one_iff.mpr ⟨rfl, .inr ⟨rfl, (reversal _).2.2.2⟩⟩⟩

theorem checked :
    Feedback.Checked (fun x ↦ 0 ≤ x) (fun M : StateClassifier ℝ Unit ↦ M.H ())
      (O.feedbackLabel () 1) (some C) 2 1 1 ∧
    Feedback.Checked (fun y ↦ 0 ≤ y - 2) (fun M : StateClassifier ℝ Unit ↦ M.H ())
      (O'.feedbackLabel () 1) (some C') 4 (-1) 1 := by
  refine ⟨⟨Feedback.admitted_some.mpr ?_, .inl rfl, Nat.zero_lt_one, labels.1⟩,
    ⟨Feedback.admitted_some.mpr ?_, .inr rfl, Nat.zero_lt_one, labels.2⟩⟩
  · norm_num [C, FeedbackPlant.threshold]
  · norm_num [C', φ]

/-- The physical QPs agree everywhere. The learned scores classify both
physical QPs exactly and pass both screens at the witness, yet the
augmented QP verdicts are opposite. -/
theorem counterexample113 :
    O.Translation O' () 2 ∧ ContDiff ℝ ∞ φ ∧ StrictMono φ ∧
    C.Regular O.S ∧ C'.Regular O'.S ∧
    (∀ x, C'.H () (x + 2) = φ (C.H () x)) ∧
    (∀ x, x + 2 ∈ C'.accepted ↔ x ∈ C.accepted) ∧
    (∀ t, C.Exact {x | (O.problem () (t, x)).IsFeasible}) ∧
    (∀ t, C'.Exact {y | (O'.problem () (t, y)).IsFeasible}) ∧
    (O.augmented () C (O.τ.tick 0, 2)).IsFeasible ∧
    ¬ (O'.augmented () C' (O'.τ.tick 0, 4)).IsFeasible ∧
    Feedback.Checked (fun x ↦ 0 ≤ x) (fun M : StateClassifier ℝ Unit ↦ M.H ())
      (O.feedbackLabel () 1) (some C) 2 1 1 ∧
    Feedback.Checked (fun y ↦ 0 ≤ y - 2) (fun M : StateClassifier ℝ Unit ↦ M.H ())
      (O'.feedbackLabel () 1) (some C') 4 (-1) 1 :=
  ⟨translation, smooth, increasing, regular.1, regular.2, transformed, accepted,
    FeedbackPlant.exact_base, exact_target, (reversal _).2.2.1, (reversal _).2.2.2, checked⟩

/-- At x = 4 the source learned row is redundant. -/
theorem source_four (t : ℝ) (z : ℝ × ℝ) :
    (O.augmented () C (t, 4)).Feasible z ↔ (O.problem () (t, 4)).Feasible z := by
  rw [Online.augmented_feasible_iff]
  refine and_iff_left_of_imp fun h ↦ ?_
  have hu := (Online.feasible_iff.mp h).1
  refine ⟨hu, fun _ ↦ ⟨hu, ?_⟩⟩
  rw [C, FeedbackPlant.learned]
  linarith [show 0 ≤ z.1 from hu.1]

/-- At y = 6 the target learned residual is 28u - 26. -/
theorem target_six (t : ℝ) (z : ℝ × ℝ) :
    (O'.augmented () C' (t, 6)).Feasible z ↔
      (O.augmented () C (t, 4)).Feasible z ∧ 13 / 14 ≤ z.1 := by
  rw [Online.augmented_feasible_iff, show (6 : ℝ) = 4 + 2 by norm_num,
    translation.problem, source_four]
  refine and_congr_right fun h ↦ ?_
  have hu := (Online.feasible_iff.mp h).1
  constructor
  · intro hz
    have hl := (hz.2 ()).2
    rw [target_row, φ] at hl
    linarith
  · intro hz
    refine ⟨hu, fun _ ↦ ⟨hu, ?_⟩⟩
    rw [target_row, φ]
    linarith

private theorem feasible_four (t u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    (O.augmented () C (t, 4)).Feasible (u, 0) := by
  rw [source_four, Online.feasible_iff]
  refine ⟨hu, fun _ ↦ ?_, ?_⟩
  · rw [row]
    change 0 ≤ -2 + 4 + u
    linarith [hu.1]
  · have hd : HasDerivAt O.V (2 * 4) 4 := by
      simpa using! (hasDerivAt_id' (4 : ℝ)).pow 2
    change fderiv ℝ O.V 4 (-2) + fderiv ℝ O.V 4 u + 1 / 2 * 4 ^ 2 ≤ 0
    rw [hd.hasFDerivAt.fderiv]
    simp
    linarith [hu.2]

theorem distinct_decisions (t : ℝ) :
    (O.augmented () C (t, 4)).IsFeasible ∧
    (O'.augmented () C' (t, 6)).IsFeasible ∧
    (O.augmented () C (t, 4)).Feasible (0, 0) ∧
    ¬ (O'.augmented () C' (t, 6)).Feasible (0, 0) := by
  have hs := feasible_four t 0 ⟨le_rfl, zero_le_one⟩
  refine ⟨⟨_, hs⟩, ⟨(1, 0), ?_⟩, hs, ?_⟩
  · rw [target_six]
    exact ⟨feasible_four t 1 ⟨zero_le_one, le_rfl⟩, by norm_num⟩
  · rw [target_six]
    norm_num

/-- Both minima are attained, with costs 0 and 169/196. -/
theorem optimal_costs (t : ℝ) :
    (O.augmented () C (t, 4)).IsOptimal (0, 0) ∧
    (O'.augmented () C' (t, 6)).IsOptimal (13 / 14, 0) ∧
    (O.augmented () C (t, 4)).cost (0, 0) = 0 ∧
    (O'.augmented () C' (t, 6)).cost (13 / 14, 0) = 169 / 196 := by
  have he (z : ℝ × ℝ) : (O'.augmented () C' (t, 6)).cost z = z.1 ^ 2 + z.2 ^ 2 := by
    rw [Online.augmented_cost, show (6 : ℝ) = 4 + 2 by norm_num, translation.problem, cost]
  refine ⟨⟨(distinct_decisions t).2.2.1, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro z _
    rw [Online.augmented_cost, Online.augmented_cost, cost, cost]
    simpa using add_nonneg (sq_nonneg z.1) (sq_nonneg z.2)
  · rw [target_six]
    exact ⟨feasible_four t _ (by norm_num), le_rfl⟩
  · intro z hz
    rw [he, he]
    have hu := ((target_six t z).mp hz).2
    change (13 / 14 : ℝ) ^ 2 + 0 ^ 2 ≤ _
    nlinarith [sq_nonneg z.2]
  · rw [Online.augmented_cost, cost]
    norm_num
  · rw [he]
    norm_num

end
end TranslatedScore
