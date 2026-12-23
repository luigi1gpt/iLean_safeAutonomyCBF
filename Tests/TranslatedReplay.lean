module

import all Tests.Generalization
import all Tests.Counterexamples.Generalization
import ILeanSafeAutonomyCBF.Learning.TranslatedReplay
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Moving the wall, drift reference and learned threshold together

In relative coordinates the drift is 2 − p and the actuator range is
[0,1]. The physical row is p − 2 + u ≥ 0, the learned row p − 4 + u ≥ 0.
At p = 4 the zero command solves both problems. After a full hold the
physical optimum still exists, but every input violates the learned row.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.Learning SafeAutonomyCBF.ControlAffineSystem
open GeneralizationCounterexamples

namespace TranslatedReplay

noncomputable section

def plant (d : ℝ) := scene d (2 + d)

def model (d : ℝ) : StateClassifier State Unit :=
  ⟨fun _ x ↦ x.1 - (d + 3), fun _ ↦ 1, fun _ _ v ↦ 2 * v⟩

theorem same_score (d : ℝ) (x : State) :
    (model d).H () (x + (d, 0)) = (model 0).H () x := by
  change x.1 + d - (d + 3) = x.1 - (0 + 3)
  ring

theorem acceptance (d : ℝ) : (model 0).SameAcceptance (model d) (d, 0) :=
  StateClassifier.sameAcceptance_of_sign fun x _ ↦ by rw [same_score]

theorem same_screen (d : ℝ) (x : State) :
    Feedback.Admitted (fun y ↦ 0 ≤ barrier d y) (fun M : StateClassifier State Unit ↦ M.H ())
      (some (model d)) (x + (d, 0)) ↔
    Feedback.Admitted (fun y ↦ 0 ≤ barrier 0 y) (fun M : StateClassifier State Unit ↦ M.H ())
      (some (model 0)) x := by
  rw [Feedback.admitted_some, Feedback.admitted_some, same_score]
  apply and_congr_left'
  simp only [barrier, Prod.fst_add]
  constructor <;> intro h <;> linarith

theorem learned (d : ℝ) (x : State) (u : ℝ) :
    (plant d).S.autonomousValue ((model d).H ()) ((model d).gain ())
      ((model d).order ()) x u = x.1 - d - 4 + u := by
  change (plant d).S.autonomousValue (fun y ↦ y.1 - (d + 3)) (fun _ v ↦ 2 * v) 1 x u = _
  rw [autonomousValue, Nat.sub_self, Finset.sum_range_zero, add_zero]
  have hd : fderiv ℝ (fun y : State ↦ y.1 - (d + 3)) x = ContinuousLinearMap.fst ℝ ℝ ℝ :=
    (hasFDerivAt_fst.sub_const (d + 3)).fderiv
  change fderiv ℝ (fun y : State ↦ y.1 - (d + 3)) x ((2 + d, 0) - x) +
    fderiv ℝ (fun y : State ↦ y.1 - (d + 3)) x (u, 0) + 2 * (x.1 - (d + 3)) = _
  rw [hd]
  simp
  ring

theorem joint_iff (d : ℝ) (x : State) (u : ℝ) :
    u ∈ (model d).jointInputs (plant d).S x ↔ u ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ x.1 - d - 4 + u := by
  rw [← learned]
  exact ⟨fun hu ↦ ⟨hu.1, (hu.2 ()).2⟩, fun hu ↦ ⟨hu.1, fun _ ↦ ⟨hu.1, hu.2⟩⟩⟩

theorem same_inputs (d : ℝ) (x : State) (u : ℝ) :
    u ∈ (model d).jointInputs (plant d).S (x + (d, 0)) ↔
      u ∈ (model 0).jointInputs (plant 0).S x := by
  simp [joint_iff]

theorem physical (d : ℝ) : (plant 0).Translation (plant d) () (d, 0) := by
  simpa only [plant, add_zero] using GeneralizationChecks.shift d 2

theorem trained (d : ℝ) :
    (plant 0).FeedbackTranslation (plant d) () (d, 0) (some (model 0)) (some (model d)) :=
  (physical d).feedback_some fun _ x z _ ↦ same_inputs d x z.1

def trial : Trial State ℝ :=
  ⟨fun t ↦ (2 + 2 * Real.exp (-t), 0), fun _ ↦ (0, 0)⟩

theorem tick (i : ℕ) : (plant 0).τ.tick i = i := by
  change 0 + (i : ℝ) * 1 = i
  simp

theorem start : trial.x ((plant 0).τ.tick 0) = (4, 0) := by
  norm_num [tick, trial]

theorem held (i : ℕ) :
    IsSolutionOn ((plant 0).S.closedLoop fun _ ↦ (trial.z i).1) trial.x
      (Icc ((plant 0).τ.tick i) ((plant 0).τ.tick (i + 1))) := by
  intro t _
  have hp := (((hasDerivAt_id' t).neg.exp.const_mul 2).const_add 2)
  convert (hp.prodMk (hasDerivAt_const t (0 : ℝ))).hasDerivWithinAt using 1
  · rfl
  · ext <;> simp [closedLoop, plant, scene, trial]

theorem optimum (t : ℝ) :
    ((plant 0).problem () (t, trial.x t)).IsOptimal (0, 0) := by
  refine ⟨Online.feasible_iff.mpr ⟨⟨le_rfl, zero_le_one⟩, ?_, ?_⟩, ?_⟩
  · rintro ⟨⟩
    rw [plant, row]
    dsimp [trial]
    linarith [Real.exp_pos (-t)]
  · simp [plant, scene, clfValue, lieF, lieG]
  · intro z _
    change ‖(0 : ℝ)‖ ^ 2 + 1 * 0 ^ 2 ≤ ‖z.1‖ ^ 2 + 1 * z.2 ^ 2
    simpa using add_nonneg (sq_nonneg ‖z.1‖) (sq_nonneg z.2)

theorem baseline (n : ℕ) : (plant 0).Window () none (4, 0) trial n :=
  ⟨start, fun _ _ ↦ optimum _, fun i _ ↦ held i⟩

theorem first_hold : (plant 0).Window () (some (model 0)) (4, 0) trial 1 := by
  apply (baseline 1).retained_iff.mpr
  intro i hi
  obtain rfl : i = 0 := by omega
  rw [start, joint_iff]
  norm_num [trial]

theorem failure :
    ¬ ((plant 0).augmented () (model 0)
      ((plant 0).τ.tick 1, trial.x ((plant 0).τ.tick 1))).IsFeasible := by
  rw [Online.augmented_isFeasible_iff, tick]
  rintro ⟨u, hu, _⟩
  obtain ⟨hub, hr⟩ := (joint_iff _ _ _).mp hu
  have he := one_div_lt_one_div_of_lt zero_lt_two Real.exp_one_gt_two
  rw [one_div] at he
  simp only [trial, Nat.cast_one, Real.exp_neg] at hr
  linarith [hub.2]

def pick (_ : ℕ) (_ : State) : ℝ := 0

theorem failed_replay :
    (plant 0).ReplayLabel () 3 (some (model 0)) (4, 0) (Online.useInput pick) (-1) 2 :=
  ⟨1, by decide, rfl, trial, ⟨first_hold, fun _ _ ↦ rfl⟩, .inr ⟨rfl, failure⟩⟩

/-- The zero CLF permits zero slack at every feasible command. -/
private theorem zero_slack {old : Option (StateClassifier State Unit)}
    {y : ℝ × State} {z : ℝ × ℝ}
    (h : ((plant 0).feedbackProblem () old y).Feasible z) :
    0 ≤ z.1 ∧ ((plant 0).feedbackProblem () old y).Feasible (z.1, 0) := by
  have hb (hf : ((plant 0).problem () y).Feasible z) :
      0 ≤ z.1 ∧ ((plant 0).problem () y).Feasible (z.1, 0) := by
    obtain ⟨hu, hr, _⟩ := Online.feasible_iff.mp hf
    exact ⟨hu.1, Online.feasible_iff.mpr
      ⟨hu, hr, by simp [plant, scene, clfValue, lieF, lieG]⟩⟩
  cases old with
  | none => exact hb h
  | some C =>
    obtain ⟨hf, hj⟩ := Online.augmented_feasible_iff.mp
      (show ((plant 0).augmented () C y).Feasible z from h)
    exact ⟨(hb hf).1, Online.augmented_feasible_iff.mpr ⟨(hb hf).2, hj⟩⟩

private theorem cost (old : Option (StateClassifier State Unit)) (y : ℝ × State) (z : ℝ × ℝ) :
    ((plant 0).feedbackProblem () old y).cost z = z.1 ^ 2 + z.2 ^ 2 := by
  cases old <;> change ‖z.1‖ ^ 2 + 1 * z.2 ^ 2 = _ <;> rw [Real.norm_eq_abs, sq_abs, one_mul]

/-- Nonnegative commands and quadratic cost remove all input ambiguity. -/
theorem unique_inputs (old : Option (StateClassifier State Unit)) :
    (plant 0).UniqueReplayInputs () 3 old (4, 0) Online.anyInput := by
  intro i _ r _ y z w hz _ hw _
  obtain ⟨hz0, hf⟩ := zero_slack hz.1
  obtain ⟨hw0, hg⟩ := zero_slack hw.1
  have a := hz.2 _ hg
  have b := hw.2 _ hf
  simp only [cost, zero_pow (by decide : 2 ≠ 0), add_zero] at a b
  exact le_antisymm ((sq_le_sq₀ hz0 hw0).mp (le_trans (le_add_of_nonneg_right (sq_nonneg _)) a))
    ((sq_le_sq₀ hw0 hz0).mp (le_trans (le_add_of_nonneg_right (sq_nonneg _)) b))

theorem target : ((4, 0) : State) + (2, 0) = (6, 0) := by
  ext <;> norm_num

theorem translated_windows :
    (plant 2).Window () none (6, 0) (trial.translate (2, 0)) 3 ∧
    (plant 2).Window () (some (model 2)) (6, 0) (trial.translate (2, 0)) 1 := by
  rw [← target]
  exact ⟨((physical 2).feedback_none.window_iff _ _ _).mpr (baseline 3),
    ((trained 2).window_iff _ _ _).mpr first_hold⟩

theorem translated_policy :
    (plant 2).ReplayLabel () 3 (some (model 2)) (6, 0) (Online.useInput pick) (-1) 2 := by
  rw [← target]
  exact ((trained 2).useInput_iff (pick := pick) (pick' := pick)
    (fun _ _ ↦ rfl) _ _ _ _).mpr failed_replay

/-- Even without selecting a policy the sign and call count are forced,
both before and after inserting the learned constraint. -/
theorem translated_labels (ℓ : ℤ) (q : ℕ) :
    ((plant 2).feedbackLabel () 3 none (6, 0) ℓ q ↔ ℓ = 1 ∧ q = 3) ∧
    ((plant 2).feedbackLabel () 3 (some (model 2)) (6, 0) ℓ q ↔ ℓ = -1 ∧ q = 2) := by
  rw [← target, (physical 2).feedback_none.feedbackLabel_iff, (trained 2).feedbackLabel_iff]
  have hp := (baseline 3).label (by decide)
  have hn := failed_replay.feedbackLabel
  refine ⟨⟨fun h ↦ Online.feedbackLabel_unique (unique_inputs _) h hp, ?_⟩,
    ⟨fun h ↦ Online.feedbackLabel_unique (unique_inputs _) h hn, ?_⟩⟩
  · rintro ⟨rfl, rfl⟩
    exact hp
  · rintro ⟨rfl, rfl⟩
    exact hn

theorem translated_checked :
    Feedback.Checked (fun y ↦ 0 ≤ barrier 2 y) (fun M : StateClassifier State Unit ↦ M.H ())
      ((plant 2).feedbackLabel () 3) (some (model 2)) (6, 0) (-1) 2 := by
  rw [← target]
  apply ((trained 2).checked_iff (same_screen 2) _ _ _ _).mpr
  exact ⟨Feedback.admitted_some.mpr (by norm_num [barrier, model]), .inr rfl, by decide,
    failed_replay.feedbackLabel⟩

end
end TranslatedReplay
