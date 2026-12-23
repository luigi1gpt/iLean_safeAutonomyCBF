module

import ILeanSafeAutonomyCBF
import all IntegralDemo.ParameterSearch
import all IntegralDemo.RegularDepth
import all IntegralDemo.FeedbackRounds
import all IntegralDemo.StoppingRate

/-! # Translate real feedback replays on the downstream drift plant

The plant x' = -2 + u is invariant under a shift of the origin. Translate
the physical wall, the fitted separator and the deterministic input rule
together. The depth is sixty calls, with a period of 1/120 second.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.Learning SafeAutonomyCBF.ControlAffineSystem
open IntegralDemo.ParameterSearch IntegralDemo.RegularDepth IntegralDemo.FeedbackRounds

namespace IntegralDemo.TranslatedReplay

noncomputable section

def moved (d : ℝ) : Online ℝ ℝ ℝ Unit :=
  { drift with initial := drift.initial + d, b := fun _ y ↦ y.2 - d }

theorem row_eq (d t x u : ℝ) :
    (moved d).value 1 () (t, x + d) u = drift.value 1 () (t, x) u := by
  change fderiv ℝ (fun p : ℝ × ℝ ↦ p.2 - d) (t, x + d) (1, -2) +
    powerGain 1 1 (x + d - d) + fderiv ℝ (fun z : ℝ ↦ z - d) (x + d) u =
    fderiv ℝ Prod.snd (t, x) (1, -2) + powerGain 1 1 x + fderiv ℝ (fun z : ℝ ↦ z) x u
  rw [((hasFDerivAt_snd (𝕜 := ℝ) (p := (t, x + d))).sub_const d).fderiv,
    (hasFDerivAt_sub_const (𝕜 := ℝ) (x := x + d) d).fderiv,
    add_sub_cancel_right, hasFDerivAt_snd.fderiv, fderiv_fun_id]

theorem shift (d : ℝ) : drift.Translation (moved d) 1 d where
  clock := rfl
  field _ _ := rfl
  problem t x := by
    unfold Online.problem BarrierQP.problem
    congr 1
    · ext u
      simp only [mem_jointInputs, mem_hocbfRow_iff]
      refine and_congr_right fun _ ↦ forall_congr' ?_
      rintro ⟨⟩
      change 0 ≤ (moved d).value 1 () (t, x + d) u ↔ 0 ≤ drift.value 1 () (t, x) u
      rw [row_eq]
    · funext u
      rw [relaxedCLFRow_residual, relaxedCLFRow_residual]
      simp [moved, drift, full, O, clfValue, lieF, lieG]

def model (j : Bool) : Option Model := if j then some C else none

def relocated (d : ℝ) (j : Bool) : Option Model :=
  if j then some (separator (1 + d)) else none

theorem learned_shift (d x u : ℝ) :
    u ∈ (separator (1 + d)).jointInputs (moved d).S (x + d) ↔ u ∈ C.jointInputs drift.S x := by
  unfold StateClassifier.jointInputs
  simp only [mem_ofPred_eq]
  refine and_congr_right fun _ ↦ forall_congr' ?_
  rintro ⟨⟩
  rw [(separator _).inputs_eq_bookInputs (moved d).S () Nat.one_pos 0,
    mem_bookInputs_iff, learned_iff]
  change _ ∧ 0 ≤ (moved d).S.bookValue ((fun z : ℝ ↦ z - (1 + d)) ∘ Prod.snd)
    (fun _ ↦ id) 1 (0, x + d) u ↔ _
  rw [bookValue_one_autonomous, cbfValue, lieF, lieG,
    (hasFDerivAt_sub_const (𝕜 := ℝ) (x := x + d) (1 + d)).fderiv]
  change _ ∧ 0 ≤ -2 + u + (x + d - (1 + d)) ↔ _
  rw [add_sub_add_right_eq_sub]
  rfl

theorem screen (d : ℝ) : C.SameAcceptance (separator (1 + d)) d := by
  apply StateClassifier.sameAcceptance_of_sign
  intro x _
  change 0 ≤ x + d - (1 + d) ↔ 0 ≤ x - 1
  rw [add_sub_add_right_eq_sub]

theorem transfer (d : ℝ) (j : Bool) :
    drift.FeedbackTranslation (moved d) 1 d (model j) (relocated d j) := by
  cases j
  · exact (shift d).feedback_none
  · exact (shift d).feedback_some (C := C) (C' := separator (1 + d))
      (fun _ x z _ ↦ learned_shift d x z.1)

/-- At these two boundaries the corresponding QP forces input one. -/
def boundary (j : Bool) : ℝ := if j then 2 else 1

def route (j : Bool) : Trial ℝ ℝ := ⟨fun t ↦ boundary j - t, fun _ ↦ (1, 0)⟩

theorem first_optimal (j : Bool) (t : ℝ) :
    (drift.feedbackProblem 1 (model j) (t, boundary j)).IsOptimal (1, 0) := by
  have h : (drift.problem 1 (t, boundary j)).Feasible (1, 0) := by
    refine Online.feasible_iff.mpr ⟨⟨zero_le_one, le_rfl⟩, fun _ ↦ ?_, ?_⟩
    · rw [physical_row (by cases j <;> norm_num [boundary])]
      cases j <;> norm_num [boundary]
    · simp [drift, full, O, clfValue, lieF, lieG]
  constructor
  · cases j
    · exact h
    · exact Online.augmented_feasible_iff.mpr ⟨h, ⟨zero_le_one, le_rfl⟩,
        fun _ ↦ (learned_iff 1 2).mpr (by norm_num)⟩
  · intro z hz
    have hu : 1 ≤ z.1 := by
      cases j
      · change (drift.problem 1 (t, 1)).Feasible z at hz
        have hr := (Online.feasible_iff.mp hz).2.1 ()
        rw [physical_row zero_le_one] at hr
        linarith
      · change (drift.augmented 1 C (t, 2)).Feasible z at hz
        have hr := (learned_iff z.1 2).mp ((Online.augmented_feasible_iff.mp hz).2.2 ())
        linarith [hr.2]
    have hcost : ‖(1 : ℝ)‖ ^ 2 + 1 * 0 ^ 2 ≤ ‖z.1‖ ^ 2 + 1 * z.2 ^ 2 := by
      rw [norm_one, Real.norm_of_nonneg (zero_le_one.trans hu)]
      nlinarith [sq_nonneg z.2]
    cases j <;> exact hcost

theorem first_window (j : Bool) :
    drift.Window 1 (model j) (boundary j) (route j) 1 := by
  have h0 : drift.τ.tick 0 = 0 := by norm_num [drift, SampledData.Schedule.periodic]
  refine ⟨by simp [h0, route], ?_, ?_⟩
  · intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    simpa only [h0, route, sub_zero] using first_optimal j 0
  · intro i _ t _
    change HasDerivWithinAt (fun s ↦ boundary j - s) ((-2 : ℝ) + 1) _ t
    rw [show (-2 : ℝ) + 1 = -1 by norm_num]
    exact ((hasDerivAt_id' t).const_sub _).hasDerivWithinAt

theorem second_failure (j : Bool) :
    ¬ (drift.feedbackProblem 1 (model j)
      (drift.τ.tick 1, (route j).x (drift.τ.tick 1))).IsFeasible := by
  have ht : drift.τ.tick 1 = 1 / 120 := by norm_num [drift, SampledData.Schedule.periodic]
  rw [ht]
  cases j
  · change ¬ (drift.problem 1 (1 / 120, 1 - 1 / 120)).IsFeasible
    rw [original_iff (by norm_num)]
    norm_num
  · change ¬ (drift.augmented 1 C (1 / 120, 2 - 1 / 120)).IsFeasible
    rw [augmented_iff (by norm_num)]
    norm_num

/-- Select the smallest permitted input at feasible states in shifted coordinates. -/
def pick (d : ℝ) (j : Bool) (_ : ℕ) (y : ℝ) : ℝ :=
  max 0 (boundary j + 1 - (y - d))

theorem compatible (d : ℝ) (j : Bool) (i : ℕ) (x : ℝ) :
    pick d j i (x + d) = pick 0 j i x := by simp [pick]

theorem source (j : Bool) :
    drift.ReplayLabel 1 60 (model j) (boundary j) (Online.useInput (pick 0 j)) (-1) 2 := by
  refine ⟨1, by decide, rfl, route j, ⟨first_window j, ?_⟩, .inr ⟨rfl, second_failure j⟩⟩
  intro i hi
  obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
  rw [(first_window j).start]
  cases j <;> norm_num [Online.useInput, pick, boundary, route]

/-- Every recorded prefix, including all optimality and endpoint checks. -/
theorem hold (d : ℝ) (j : Bool) :
    (moved d).Window 1 (relocated d j) (boundary j + d) ((route j).translate d) 1 :=
  ((transfer d j).window_iff _ _ _).mpr (first_window j)

/-- A selected target replay must also yield the source verdict and call count. -/
theorem selected_iff (d : ℝ) (j : Bool) (ℓ : ℤ) (q : ℕ) :
    (moved d).ReplayLabel 1 60 (relocated d j) (boundary j + d)
      (Online.useInput (pick d j)) ℓ q ↔ ℓ = -1 ∧ q = 2 := by
  rw [(transfer d j).useInput_iff (compatible d j)]
  constructor
  · intro h
    exact h.unique (source j) (Online.uniqueReplayInputs_useInput _)
  · rintro ⟨rfl, rfl⟩
    exact source j

theorem labels (d : ℝ) (j : Bool) (n : ℕ) (x : ℝ) (ℓ : ℤ) (q : ℕ) :
    (moved d).feedbackLabel 1 n (relocated d j) (x + d) ℓ q ↔
      drift.feedbackLabel 1 n (model j) x ℓ q :=
  (transfer d j).feedbackLabel_iff n x ℓ q

/-- With a shift of five the two initial states are six and seven. Both
have a first optimal command of one and an infeasible second call. -/
theorem concrete :
    (moved 5).feedbackLabel 1 60 none 6 (-1) 2 ∧
    (moved 5).feedbackLabel 1 60 (some (separator 6)) 7 (-1) 2 ∧
    (moved 5).feedbackLabel 1 60 none 8 1 60 := by
  have hn (j : Bool) := ((selected_iff 5 j (-1) 2).mpr ⟨rfl, rfl⟩).feedbackLabel
  refine ⟨?_, ?_, ?_⟩
  · have h := hn false
    norm_num [boundary, relocated] at h
    exact h
  · have h := hn true
    norm_num [boundary, relocated] at h
    exact h
  · have h := (labels 5 false 60 3 1 60).mpr StoppingRate.passed
    norm_num [relocated] at h
    exact h

open Feedback

def shiftedP (d : ℝ) : Protocol ℕ ℝ Model :=
  (moved d).feedbackProtocol 1 1 (fun y ↦ d ≤ y) partitionIDs fit (1 / 3) (by norm_num)

theorem admitted (d : ℝ) (j : Bool) (x : ℝ) :
    Admitted (shiftedP d).safe (shiftedP d).score (relocated d j) (x + d) ↔
      Admitted P.safe P.score (model j) x := by
  cases j
  · change Admitted _ _ none _ ↔ Admitted _ _ none _
    rw [admitted_none, admitted_none]
    change d ≤ x + d ↔ 0 ≤ x
    simp
  · change Admitted _ _ (some (separator (1 + d))) _ ↔ Admitted _ _ (some C) _
    rw [admitted_some, admitted_some]
    change d ≤ x + d ∧ 0 ≤ x + d - (1 + d) ↔ 0 ≤ x ∧ 0 ≤ x - 1
    simp [add_sub_add_right_eq_sub]

theorem recorded (d : ℝ) (j : Bool) (b : Batch ℕ ℝ) :
    (shiftedP d).Recorded (relocated d j) (b.translate d) ↔ P.Recorded (model j) b :=
  (transfer d j).recorded_iff (n := 1) rfl rfl (admitted d j) b

/-- Check the learner separately. The two training observations translate
to d and 2+d, hence fitting again returns the separator at 1+d. -/
theorem refit (d : ℝ) :
    (shiftedP d).fit ((first.translate d).observations {0, 1}) (separator (1 + d)) := by
  change fit _ _
  refine ⟨0, 1, 0 + d, 2 + d, ?_, ?_, by linarith, ?_⟩
  · simp [Batch.translate, Batch.observations, first]
  · simp [Batch.translate, Batch.observations, first]
  · congr 1
    ring

/-- The original two batches, including the draw rejected by the second screen. -/
theorem shifted_run (d : ℝ) :
    (shiftedP d).Run (fun n ↦ if n = 0 then none else some (separator (1 + d)))
      (fun n ↦ (data n).translate d) 1 := by
  have h0 : (shiftedP d).Round none (first.translate d) (some (separator (1 + d))) := by
    refine ⟨(recorded d false first).mpr baseline, replace.nonempty, fun _ ↦
      ⟨{0, 1}, {2}, separator (1 + d), ?_, ?_, refit d, rfl⟩⟩
    · change first.Split _ _
      norm_num [Batch.Split, first, Finset.subset_iff]
    · change partitionIDs first _ _
      unfold partitionIDs
      decide
  have h1 : (shiftedP d).Round (some (separator (1 + d))) (second.translate d)
      (some (separator (1 + d))) :=
    ⟨(recorded d true second).mpr screened, ⟨4, by simp [Batch.translate, second]⟩,
      fun hn ↦ (hn rates.2.2.2).elim⟩
  exact Protocol.run_one_iff.mpr ⟨rfl, h0, rates.2.1, h1, rates.2.2.2⟩

end
end IntegralDemo.TranslatedReplay
