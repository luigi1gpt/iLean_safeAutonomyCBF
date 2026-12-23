module

import all Tests.Counterexamples.StateLabels
import ILeanSafeAutonomyCBF.Learning.AugmentedQP
import ILeanSafeAutonomyCBF.Learning.FeedbackTraining
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The original and augmented one-call labels for counterexample 112

Reuse the scalar plant of counterexample 89. The model trained on the
original one-call labels becomes a hard row in the following round.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.Learning SafeAutonomyCBF.ControlAffineSystem
  StateLabelsCounterexample

namespace FeedbackPlant

noncomputable section

def threshold (a : ℝ) : StateClassifier ℝ Unit :=
  ⟨fun _ x ↦ x - a, fun _ ↦ 1, fun _ _ ↦ id⟩

def C := threshold 1

theorem base_iff (x : ℝ) : (O.problem () (O.τ.tick 0, x)).IsFeasible ↔ 1 ≤ x :=
  point _ _

theorem learned (a x u : ℝ) :
    O.S.autonomousValue ((threshold a).H ()) ((threshold a).gain ())
      ((threshold a).order ()) x u = -2 + u + (x - a) := by
  change O.S.autonomousValue (fun y ↦ y - a) (fun _ ↦ id) 1 x u = _
  rw [autonomousValue, Nat.sub_self, Finset.sum_range_zero, add_zero]
  change fderiv ℝ (fun y ↦ y - a) x (-2) + fderiv ℝ (fun y ↦ y - a) x u + (x - a) = _
  rw [((hasDerivAt_id' x).sub_const a).hasFDerivAt.fderiv]
  simp

theorem threshold_iff (a t x : ℝ) :
    (O.augmented () (threshold a) (t, x)).IsFeasible ↔ max 1 (a + 1) ≤ x := by
  rw [Online.augmented_isFeasible_iff, max_le_iff]
  constructor
  · rintro ⟨u, hu, hp⟩
    have hf := hp ()
    have hl := (hu.2 ()).2
    rw [row] at hf
    rw [learned] at hl
    have h : u ≤ 1 := hu.1.2
    constructor <;> linarith
  · rintro ⟨hx, ha⟩
    have hu : (1 : ℝ) ∈ O.S.inputs := ⟨zero_le_one, le_rfl⟩
    refine ⟨1, ⟨hu, fun _ ↦ ⟨hu, ?_⟩⟩, fun _ ↦ ?_⟩
    · rw [learned]
      linarith
    · rw [row]
      linarith

theorem aug_iff (x : ℝ) :
    (O.augmented () C (O.τ.tick 0, x)).IsFeasible ↔ 2 ≤ x := by
  rw [C, threshold_iff]
  norm_num

theorem base_optimum (t x : ℝ) :
    (O.problem () (t, x)).HasOptimum ↔ 1 ≤ x := by
  rw [Online.hasOptimum_iff isCompact_Icc (continuous_id.pow 2), ← Online.isFeasible_iff]
  exact point _ _

theorem threshold_optimum (a t x : ℝ) :
    (O.augmented () (threshold a) (t, x)).HasOptimum ↔ max 1 (a + 1) ≤ x := by
  rw [Online.augmented_hasOptimum_iff isCompact_Icc (continuous_id.pow 2),
    ← Online.augmented_isFeasible_iff]
  exact threshold_iff _ _ _

theorem exact_base (t : ℝ) : C.Exact {x | (O.problem () (t, x)).IsFeasible} := by
  ext x
  change (∀ _ : Unit, 0 ≤ x - 1) ↔ (O.problem () (t, x)).IsFeasible
  simp only [point, sub_nonneg, forall_const]

theorem exact_labels : FitsStates id (C.H ()) (O.HasQPPath () 1) univ := by
  intro x _
  change 0 ≤ x - 1 ↔ _
  rw [sub_nonneg, first]

theorem screen_iff (a x : ℝ) :
    Feedback.Admitted (fun y ↦ 0 ≤ y) (fun M : StateClassifier ℝ Unit ↦ M.H ())
      (some (threshold a)) x ↔ max 0 a ≤ x := by
  rw [Feedback.admitted_some, max_le_iff]
  exact and_congr_right' sub_nonneg

/-- On starts passing both screens and the original QP, a new hard row
loses exactly this interval. Including its lower endpoint is essential. -/
theorem failed_iff (a t x : ℝ) :
    ((O.problem () (t, x)).IsFeasible ∧
      Feedback.Admitted (fun y ↦ 0 ≤ y) (fun M : StateClassifier ℝ Unit ↦ M.H ())
        (some (threshold a)) x ∧
      ¬ (O.augmented () (threshold a) (t, x)).IsFeasible) ↔
    x ∈ Ico (max 1 a) (a + 1) := by
  rw [point, screen_iff, threshold_iff, mem_Ico, max_le_iff, max_le_iff, max_le_iff]
  constructor
  · rintro ⟨hx, ⟨_, ha⟩, hn⟩
    exact ⟨⟨hx, ha⟩, lt_of_not_ge fun h ↦ hn ⟨hx, h⟩⟩
  · rintro ⟨⟨hx, ha⟩, hh⟩
    exact ⟨hx, ⟨zero_le_one.trans hx, ha⟩, fun h ↦ hh.not_ge h.2⟩

theorem gap_iff (x : ℝ) :
    ((O.problem () (O.τ.tick 0, x)).IsFeasible ∧
      Feedback.Admitted (fun y ↦ 0 ≤ y) (fun M : StateClassifier ℝ Unit ↦ M.H ())
        (some C) x ∧
      ¬ (O.augmented () C (O.τ.tick 0, x)).IsFeasible) ↔ x ∈ Ico (1 : ℝ) 2 := by
  rw [C, failed_iff]
  norm_num

theorem witness :
    (O.problem () (O.τ.tick 0, 3 / 2)).IsFeasible ∧
    Feedback.Admitted (fun y ↦ 0 ≤ y) (fun M : StateClassifier ℝ Unit ↦ M.H ())
      (some C) (3 / 2) ∧
    ¬ (O.augmented () C (O.τ.tick 0, 3 / 2)).IsFeasible :=
  (gap_iff _).mpr (by norm_num)

/-- No loss among the originally feasible screened starts exactly when
the learned row is no stronger than the physical row. -/
theorem no_loss_iff (a t : ℝ) :
    (∀ x, (O.problem () (t, x)).IsFeasible →
      Feedback.Admitted (fun y ↦ 0 ≤ y) (fun M : StateClassifier ℝ Unit ↦ M.H ())
        (some (threshold a)) x →
      (O.augmented () (threshold a) (t, x)).IsFeasible) ↔ a ≤ 0 := by
  constructor
  · intro h
    by_contra! ha
    obtain ⟨hb, hs, hn⟩ := (failed_iff a t (max 1 a)).mpr
      ⟨le_rfl, max_lt (by linarith) (by linarith)⟩
    exact hn (h _ hb hs)
  · intro ha x hx _
    rw [threshold_iff, max_eq_left (by linarith : a + 1 ≤ 1)]
    exact (point _ _).mp hx

/-- Dropping the original-QP check changes the comparison. At every
threshold even strict passage of the two screens can lead to failure. -/
theorem strict_gap (a t : ℝ) :
    ∃ x, 0 < x ∧ 0 < (threshold a).H () x ∧
      ¬ (O.augmented () (threshold a) (t, x)).IsFeasible := by
  refine ⟨max 0 a + 1 / 2, ?_, ?_, ?_⟩
  · linarith [le_max_left (0 : ℝ) a]
  · change 0 < max 0 a + 1 / 2 - a
    linarith [le_max_right (0 : ℝ) a]
  · rw [threshold_iff, max_le_iff]
    intro h
    rcases le_total a 0 with ha | ha
    · rw [max_eq_left ha] at h
      linarith [h.1]
    · rw [max_eq_right ha] at h
      linarith [h.2]

/-- The fixed model can be kept while tightening its deployment screen. -/
theorem margin_iff (x : ℝ) :
    (O.augmented () C (O.τ.tick 0, x)).IsFeasible ↔ 1 ≤ C.H () x := by
  rw [aug_iff]
  change 2 ≤ x ↔ 1 ≤ x - 1
  constructor <;> intro <;> linarith

/-- A deployment margin does not change the row in the QP. This is the
sharp margin for every threshold, without assuming baseline feasibility. -/
theorem safe_margin_iff (a t m : ℝ) :
    (∀ x, 0 ≤ x → m ≤ (threshold a).H () x →
      (O.augmented () (threshold a) (t, x)).IsFeasible) ↔ max (1 - a) 1 ≤ m := by
  rw [max_le_iff]
  constructor
  · intro h
    have hb := (threshold_iff a t (max 0 (a + m))).mp
      (h _ (le_max_left _ _) (by
        change m ≤ max 0 (a + m) - a
        linarith [le_max_right (0 : ℝ) (a + m)]))
    rw [max_le_iff] at hb
    rcases le_total 0 (a + m) with hp | hp
    · rw [max_eq_right hp] at hb
      constructor <;> linarith [hb.1, hb.2]
    · rw [max_eq_left hp] at hb
      exact (not_lt_of_ge hb.1 zero_lt_one).elim
  · rintro ⟨h₁, h₂⟩ x _ hx
    change m ≤ x - a at hx
    rw [threshold_iff, max_le_iff]
    constructor <;> linarith

end
end FeedbackPlant
