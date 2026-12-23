module

import ILeanSafeAutonomyCBF
import all IntegralDemo.RegularDepth
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Two actual one-call feedback rounds on the downstream drift plant

For x' = -2 + u with 0 ≤ u ≤ 1, the unit-gain physical row accepts x ≥ 1.
Fitting the midpoint of a negative and a positive observation recovers
that threshold. Its own unit-gain row raises the QP threshold to 2.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open SafeAutonomyCBF.Learning SafeAutonomyCBF.Learning.Feedback
open IntegralDemo.RegularDepth

namespace IntegralDemo.FeedbackRounds

noncomputable section

abbrev Model := StateClassifier ℝ Unit

def separator (d : ℝ) : Model := ⟨fun _ x ↦ x - d, fun _ ↦ 1, fun _ _ ↦ id⟩

def C := separator 1

theorem physical_row {x : ℝ} (hx : 0 ≤ x) (u t : ℝ) :
    drift.value 1 () (t, x) u = -2 + x + u := by
  change fderiv ℝ Prod.snd (t, x) (1, -2) + powerGain 1 1 x +
    fderiv ℝ (fun z : ℝ ↦ z) x u = _
  rw [powerGain_of_nonneg hx, Real.rpow_one, one_mul, hasFDerivAt_snd.fderiv, fderiv_fun_id]
  rfl

theorem original_iff {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    (drift.problem 1 (t, x)).IsFeasible ↔ 1 ≤ x := by
  rw [Online.isFeasible_iff]
  constructor
  · rintro ⟨u, hu, hr⟩
    have h := hr ()
    rw [physical_row hx] at h
    linarith [show u ≤ 1 from hu.2]
  · intro h
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, fun _ ↦ ?_⟩
    rw [physical_row hx]
    linarith

theorem learned_iff (u x : ℝ) :
    u ∈ C.inputs drift.S () x ↔ u ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ -2 + u + (x - 1) := by
  rw [C.inputs_eq_bookInputs drift.S () Nat.one_pos 0, mem_bookInputs_iff]
  change _ ∧ 0 ≤ drift.S.bookValue ((fun z : ℝ ↦ z - 1) ∘ Prod.snd)
    (fun _ ↦ id) 1 (0, x) u ↔ _
  rw [bookValue_one_autonomous, cbfValue, lieF, lieG,
    (hasFDerivAt_sub_const (𝕜 := ℝ) (x := x) 1).fderiv]
  rfl

theorem augmented_iff {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    (drift.augmented 1 C (t, x)).IsFeasible ↔ 2 ≤ x := by
  rw [Online.augmented_isFeasible_iff]
  constructor
  · rintro ⟨u, hu, _⟩
    obtain ⟨hb, hl⟩ := (learned_iff u x).mp (hu.2 ())
    linarith [hb.2]
  · intro h
    refine ⟨1, ⟨⟨zero_le_one, le_rfl⟩, fun _ ↦
      (learned_iff 1 x).mpr ⟨⟨zero_le_one, le_rfl⟩, by linarith⟩⟩, fun _ ↦ ?_⟩
    rw [physical_row hx]
    linarith

def first : Batch ℕ ℝ where
  pool := {0, 1, 2}
  rows := {0, 1, 2}
  state i := if i = 0 then 0 else if i = 1 then 2 else 3
  sign i := if i = 0 then -1 else 1
  queries _ := 1

/-- A fresh draw at zero is discarded. Its placeholders are never read as a label. -/
def second : Batch ℕ ℝ where
  pool := {3, 4, 5}
  rows := {4, 5}
  state i := first.state (i - 3)
  sign i := if i = 3 then 0 else 1
  queries i := if i = 3 then 0 else 1

/-- A fixed partition by draw ID, independent of labels. No sampling law is assumed. -/
def partitionIDs (b : Batch ℕ ℝ) (train test : Finset ℕ) : Prop :=
  train = b.rows.filter (fun i ↦ i % 3 ≠ 2) ∧ test = b.rows.filter (fun i ↦ i % 3 = 2)

/-- Only the training observations enter the midpoint rule. -/
def fit (d : Finset (ℕ × ℝ × ℤ)) (F : Model) : Prop :=
  ∃ i j a b, (i, a, -1) ∈ d ∧ (j, b, 1) ∈ d ∧ a < b ∧ F = separator ((a + b) / 2)

def P : Protocol ℕ ℝ Model :=
  drift.feedbackProtocol 1 1 (fun x ↦ 0 ≤ x) partitionIDs fit (1 / 3) (by norm_num)

theorem fitted (F : Model) : P.fit (first.observations {0, 1}) F ↔ F = C := by
  change fit _ F ↔ _
  constructor
  · rintro ⟨i, j, a, b, hn, hp, _, rfl⟩
    norm_num [Batch.observations, first] at hn hp
    obtain ⟨_, rfl⟩ := hn
    obtain ⟨_, rfl⟩ := hp
    norm_num [C]
  · rintro rfl
    refine ⟨0, 1, 0, 2, ?_⟩
    norm_num [Batch.observations, first, C]

theorem rates : first.HasRate (1 / 3) ∧ ¬ first.Stops P.ε ∧
    second.HasRate 0 ∧ second.Stops P.ε := by
  change first.HasRate (1 / 3) ∧ ¬ first.Stops (1 / 3) ∧
    second.HasRate 0 ∧ second.Stops (1 / 3)
  norm_num [Batch.HasRate, Batch.stops_iff, Batch.failures, Batch.calls, first, second,
    Finset.filter_insert, Finset.filter_singleton]
  apply Finset.eq_empty_of_forall_notMem
  intro i hi
  have h := (Finset.mem_filter.mp hi).2
  split at h <;> norm_num at h

theorem baseline : P.Recorded none first := by
  refine ⟨fun _ hi _ ↦ hi, ?_⟩
  intro i hi
  have hx : 0 ≤ first.state i := by
    norm_num [first] at hi
    rcases hi with rfl | rfl | rfl <;> norm_num [first]
  refine ⟨hi, admitted_none.mpr hx, ?_, Nat.zero_lt_one, ?_⟩
  · by_cases h : i = 0 <;> simp [first, h]
  · change drift.feedbackLabel 1 1 none (first.state i) (first.sign i) 1
    rw [Online.feedbackLabel_one_iff]
    change 1 = (1 : ℕ) ∧ ((first.sign i = 1 ∧
      (drift.problem 1 (drift.τ.tick 0, first.state i)).IsFeasible) ∨
      (first.sign i = -1 ∧ ¬ (drift.problem 1 (drift.τ.tick 0, first.state i)).IsFeasible))
    rw [original_iff hx]
    norm_num [first] at hi
    rcases hi with rfl | rfl | rfl <;> norm_num [first]

theorem replace : P.Round none first (some C) := by
  refine ⟨baseline, ⟨0, by simp [first]⟩, fun _ ↦
    ⟨{0, 1}, {2}, C, ?_, ?_, (fitted C).mpr rfl, rfl⟩⟩
  · norm_num [Batch.Split, first, Finset.subset_iff]
  · change partitionIDs _ _ _
    unfold partitionIDs
    decide

theorem accuracy :
    first.HasAccuracy {0, 1} (C.H ()) 1 ∧ first.HasAccuracy {2} (C.H ()) 1 := by
  norm_num [Batch.HasAccuracy, Batch.correct, first, C, separator,
    Finset.subset_iff, Finset.filter_insert, Finset.filter_singleton]

theorem screen_iff (x : ℝ) : Admitted P.safe P.score (some C) x ↔ 1 ≤ x := by
  rw [admitted_some]
  change 0 ≤ x ∧ 0 ≤ x - 1 ↔ _
  rw [sub_nonneg, and_iff_right_of_imp (zero_le_one.trans ·)]

theorem screened : P.Recorded (some C) second := by
  constructor
  · intro i hi ha
    rw [screen_iff] at ha
    norm_num [second] at hi
    rcases hi with rfl | rfl | rfl <;> norm_num [second, first] at *
  · intro i hi
    have hx : 2 ≤ second.state i := by
      norm_num [second] at hi
      rcases hi with rfl | rfl <;> norm_num [second, first]
    have he : second.sign i = 1 ∧ second.queries i = 1 := by
      norm_num [second] at hi
      rcases hi with rfl | rfl <;> norm_num [second]
    rw [he.1, he.2]
    refine ⟨?_, (screen_iff _).mpr (by linarith), .inl rfl, Nat.zero_lt_one, ?_⟩
    · exact Finset.mem_insert_of_mem hi
    · change drift.feedbackLabel 1 1 (some C) (second.state i) 1 1
      exact Online.feedbackLabel_one_iff.mpr ⟨rfl, .inl ⟨rfl,
        (augmented_iff (zero_le_two.trans hx) (drift.τ.tick 0)).mpr hx⟩⟩

def model : ℕ → Option Model
  | 0 => none
  | _ + 1 => some C

def data : ℕ → Batch ℕ ℝ
  | 0 => first
  | _ + 1 => second

theorem run : P.Run model data 1 := by
  exact Protocol.run_one_iff.mpr ⟨rfl, replace, rates.2.1,
    ⟨screened, ⟨4, by simp [data, second]⟩, fun hn ↦ (hn rates.2.2.2).elim⟩, rates.2.2.2⟩

example (n : ℕ) : P.Run model data n ↔ n = 1 :=
  ⟨fun h ↦ h.unique_index run, fun h ↦ h.symm ▸ run⟩

theorem fresh : Disjoint first.pool second.pool ∧ 3 ∈ second.pool ∧
    second.state 3 = 0 ∧ 3 ∉ second.rows ∧ second.calls = 2 := by
  norm_num [first, second, Batch.calls]

/-- The stop certifies the actual augmented decisions only on retained draws. -/
theorem retained :
    ∀ i ∈ second.pool, Admitted P.safe P.score (some C) (second.state i) →
      (drift.feedbackProblem 1 (some C) (drift.τ.tick 0, second.state i)).IsFeasible := by
  have he : P.ε * second.rows.card ≤ 1 := by
    change (1 / 3 : ℝ) * second.rows.card ≤ 1
    norm_num [second]
  exact (Online.stops_one_iff (O := drift) (θ := 1) rfl screened
    ⟨4, by simp [second]⟩ he).mp rates.2.2.2

/-- The midpoint fits the original threshold exactly. This unseen state
passes both screens and the baseline QP, but fails its augmented call. -/
theorem unseen :
    (∀ i ∈ first.pool, first.state i ≠ 3 / 2) ∧
    (∀ i ∈ second.pool, second.state i ≠ 3 / 2) ∧
    Admitted P.safe P.score (some C) (3 / 2) ∧
    (drift.problem 1 (drift.τ.tick 0, 3 / 2)).IsFeasible ∧
    ¬ (drift.augmented 1 C (drift.τ.tick 0, 3 / 2)).IsFeasible ∧
    drift.feedbackLabel 1 1 (some C) (3 / 2) (-1) 1 := by
  have hf : ¬ (drift.augmented 1 C (drift.τ.tick 0, 3 / 2)).IsFeasible := by
    rw [augmented_iff (by norm_num)]
    norm_num
  refine ⟨?_, ?_, (screen_iff _).mpr (by norm_num),
    (original_iff (by norm_num) _).mpr (by norm_num), hf,
    Online.feedbackLabel_one_iff.mpr ⟨rfl, .inr ⟨rfl, hf⟩⟩⟩ <;>
    norm_num [first, second]

/-- Every run with these batches must replace the model by this separator. -/
theorem replacement_forced {m : ℕ → Option Model} (h : P.Run m data 1) : m 1 = some C := by
  obtain ⟨train, test, F, _, hp, hf, hm⟩ := h.fit_at Nat.zero_lt_one
  change partitionIDs first train test at hp
  have he : train = {0, 1} := hp.1.trans (by decide)
  rw [he] at hf
  exact hm.trans (congrArg some ((fitted F).mp hf))

/-- Even exact classification of the original QP over the entire safe half-line
does not certify feasibility of the QP that uses the classifier as a new hard row. -/
theorem exact_original : FitsStates id (C.H ())
    (fun x ↦ (drift.problem 1 (drift.τ.tick 0, x)).IsFeasible) (Ici 0) := by
  intro x hx
  exact sub_nonneg.trans (original_iff (x := x) hx _).symm

end
end IntegralDemo.FeedbackRounds
