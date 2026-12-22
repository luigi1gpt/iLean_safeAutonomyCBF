module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

/-!
# Feedback training (§5.2.4, Figure 5.5)

The absence of a surface selects the original solver. A subsequent call
uses a single replacement model. Draw identifiers preserve multiplicity.
The oracle must certify both the label and the actual number of QP calls,
including a final infeasible call. An incomplete batch cannot be used.
Neither the selection law nor the learner is specified by the figure.
-/

@[expose] public noncomputable section

namespace SafeAutonomyCBF.Learning.Feedback

variable {I X M : Type*}

/-- The two initial screens for one unsafe set. Zero scores pass. -/
def Admitted (safe : X → Prop) (score : M → X → ℝ) (old : Option M) (x : X) : Prop :=
  safe x ∧ ∀ H, old = some H → 0 ≤ score H x

@[simp] theorem admitted_none {safe : X → Prop} {score : M → X → ℝ} {x : X} :
    Admitted safe score none x ↔ safe x := by
  simp [Admitted]

@[simp] theorem admitted_some {safe : X → Prop} {score : M → X → ℝ} {H : M} {x : X} :
    Admitted safe score (some H) x ↔ safe x ∧ 0 ≤ score H x := by
  simp [Admitted]

/-- The same model governs the screen and the label. In particular,
a discarded draw has no negative label by default. -/
def Checked (safe : X → Prop) (score : M → X → ℝ)
    (label : Option M → X → ℤ → ℕ → Prop) (old : Option M) (x : X) (ℓ : ℤ) (q : ℕ) : Prop :=
  Admitted safe score old x ∧ (ℓ = 1 ∨ ℓ = -1) ∧ 0 < q ∧ label old x ℓ q

/-- All attempted draws and the retained rows. Only retained identifiers
are used to read labels or count solver calls. -/
structure Batch (I X : Type*) where
  pool : Finset I
  rows : Finset I
  state : I → X
  sign : I → ℤ
  queries : I → ℕ

namespace Batch

variable (b : Batch I X)

/-- Infeasible starts, counted once each even for a multi-step replay. -/
def failures : Finset I := b.rows.filter fun i ↦ b.sign i = -1

/-- Denominator on p. 70, including all decisions before an early failure. -/
def calls : ℕ := ∑ i ∈ b.rows, b.queries i

/-- A rate requires a nonzero denominator. -/
def HasRate (r : ℝ) : Prop := 0 < b.calls ∧ (b.failures.card : ℝ) / b.calls = r

/-- The strict threshold is tested before splitting the labelled rows. -/
def Stops (ε : ℝ) : Prop := ∃ r, b.HasRate r ∧ r < ε

/-- Minimum separation checks on draw identifiers. They do not establish
independence, unbiased sampling or separation of duplicate feature values. -/
def Split (train test : Finset I) : Prop :=
  train.Nonempty ∧ test.Nonempty ∧ train ⊆ b.rows ∧ test ⊆ b.rows ∧ Disjoint train test

open Classical in
/-- Project to the training observations, hiding held-out labels. -/
def observations (s : Finset I) : Finset (I × X × ℤ) :=
  s.image fun i ↦ (i, b.state i, b.sign i)

/-- Correct predictions on specified identifiers, with boundary classified positive. -/
def correct (s : Finset I) (H : X → ℝ) : Finset I :=
  s.filter fun i ↦ (if 0 ≤ H (b.state i) then (1 : ℤ) else -1) = b.sign i

/-- Accuracy is measured per observation on a nonempty labelled set. -/
def HasAccuracy (s : Finset I) (H : X → ℝ) (a : ℝ) : Prop :=
  s ⊆ b.rows ∧ s.Nonempty ∧ ((b.correct s H).card : ℝ) / s.card = a

variable {b} {ε : ℝ}

/-- Division-free form of the strict test. -/
theorem stops_iff : b.Stops ε ↔ 0 < b.calls ∧ (b.failures.card : ℝ) < ε * b.calls := by
  constructor
  · rintro ⟨_, ⟨hq, rfl⟩, hr⟩
    exact ⟨hq, (div_lt_iff₀ (Nat.cast_pos.mpr hq)).mp hr⟩
  · rintro ⟨hq, hr⟩
    exact ⟨_, ⟨hq, rfl⟩, (div_lt_iff₀ (Nat.cast_pos.mpr hq)).mpr hr⟩

/-- For a threshold at most one failure per batch, stopping excludes
all failures in the retained batch. -/
theorem stops_iff_no_failures (hq : 0 < b.calls) (hε : 0 < ε) (h : ε * b.calls ≤ 1) :
    b.Stops ε ↔ b.failures = ∅ := by
  rw [stops_iff, and_iff_right hq, ← Finset.card_eq_zero]
  constructor
  · intro hl
    exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ
      (by exact_mod_cast hl.trans_le h : b.failures.card < 1))
  · intro he
    rw [he, Nat.cast_zero]
    exact mul_pos hε (Nat.cast_pos.mpr hq)

/-- Prediction accuracy improves weakly if no previously correct decision
is lost on exactly the same held-out rows with exactly the same labels. -/
theorem HasAccuracy.mono {s : Finset I} {H G : X → ℝ} {a c : ℝ}
    (ha : b.HasAccuracy s H a) (hc : b.HasAccuracy s G c)
    (h : b.correct s H ⊆ b.correct s G) : a ≤ c := by
  rw [← ha.2.2, ← hc.2.2, div_le_div_iff_of_pos_right
    (Nat.cast_pos.mpr (Finset.card_pos.mpr ha.2.1))]
  exact Nat.cast_le.mpr (Finset.card_le_card h)

end Batch

/-- Shrinkage of the predicted infeasible region on a fixed domain is
equivalent to retaining every accepted point there. -/
theorem shrink_iff {D : Set X} {H G : X → ℝ} :
    {x ∈ D | G x < 0} ⊆ {x ∈ D | H x < 0} ↔
      ∀ x ∈ D, 0 ≤ H x → 0 ≤ G x := by
  constructor
  · exact fun h x hx hp ↦ le_of_not_gt fun hn ↦ (h ⟨hx, hn⟩).2.not_ge hp
  · exact fun h x hx ↦ ⟨hx.1, lt_of_not_ge fun hp ↦ hx.2.not_ge (h x hx.1 hp)⟩

/-- External QP evidence, sampling criterion and classifier training relation.
The learner receives training observations only. -/
structure Protocol (I X M : Type*) where
  safe : X → Prop
  score : M → X → ℝ
  label : Option M → X → ℤ → ℕ → Prop
  unbiased : Batch I X → Finset I → Finset I → Prop
  fit : Finset (I × X × ℤ) → M → Prop
  ε : ℝ
  positive : 0 < ε

namespace Protocol

variable (P : Protocol I X M)

/-- Every and only admitted draw must be labelled. A solver that gives
no verdict on an admitted draw cannot be hidden by omitting the row. -/
structure Recorded (old : Option M) (b : Batch I X) : Prop where
  complete : ∀ i ∈ b.pool, Admitted P.safe P.score old (b.state i) → i ∈ b.rows
  valid : ∀ i ∈ b.rows, i ∈ b.pool ∧
    Checked P.safe P.score P.label old (b.state i) (b.sign i) (b.queries i)

/-- One nonempty batch. On termination no new surface is needed. Otherwise
the next model is the newly fitted one, with no intersection with the old. -/
structure Round (old : Option M) (b : Batch I X) (next : Option M) : Prop where
  recorded : P.Recorded old b
  nonempty : b.rows.Nonempty
  update : ¬ b.Stops P.ε → ∃ train test H, b.Split train test ∧
    P.unbiased b train test ∧ P.fit (b.observations train) H ∧ next = some H

/-- A finite trace stops for the first time after n replacements. Values
beyond n are unused, including the next model of the terminal round. -/
def Run (model : ℕ → Option M) (data : ℕ → Batch I X) (n : ℕ) : Prop :=
  model 0 = none ∧ (∀ i ≤ n, P.Round (model i) (data i) (model (i + 1))) ∧
    (∀ i < n, ¬ (data i).Stops P.ε) ∧ (data n).Stops P.ε

variable {P} {old next : Option M} {b : Batch I X}

/-- The retained set can be recovered from the original draws and the screens. -/
theorem Recorded.mem_iff (h : P.Recorded old b) {i : I} :
    i ∈ b.rows ↔ i ∈ b.pool ∧ Admitted P.safe P.score old (b.state i) :=
  ⟨fun hi ↦ ⟨(h.valid i hi).1, (h.valid i hi).2.1⟩, fun hi ↦ h.complete i hi.1 hi.2⟩

/-- Failures are counted per row while each retained row adds at least
one call to the denominator. -/
theorem Recorded.counts (h : P.Recorded old b) :
    b.failures.card ≤ b.rows.card ∧ b.rows.card ≤ b.calls := by
  refine ⟨Finset.card_filter_le _ _, ?_⟩
  calc
    b.rows.card = ∑ _i ∈ b.rows, 1 := by simp
    _ ≤ b.calls := Finset.sum_le_sum fun i hi ↦ (h.valid i hi).2.2.2.1

/-- Every complete nonempty round has a rate between zero and one. -/
theorem Round.rate (h : P.Round old b next) : ∃ r, b.HasRate r ∧ 0 ≤ r ∧ r ≤ 1 := by
  obtain ⟨hf, hq⟩ := h.recorded.counts
  have hc := (Finset.card_pos.mpr h.nonempty).trans_le hq
  exact ⟨_, ⟨hc, rfl⟩, div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    (div_le_one₀ (Nat.cast_pos.mpr hc)).mpr (Nat.cast_le.mpr (hf.trans hq))⟩

/-- A sufficient finite progress condition. Only rounds actually reached
need to be available. No convergence of the learner is assumed or inferred. -/
theorem terminates_of_decrease {model : ℕ → Option M} {data : ℕ → Batch I X}
    (start : model 0 = none)
    (step : ∀ n, (∀ i < n, ¬ (data i).Stops P.ε) →
      P.Round (model n) (data n) (model (n + 1)))
    (decrease : ∀ n, (∀ i ≤ n, ¬ (data i).Stops P.ε) → 0 < (data n).failures.card →
      (data (n + 1)).failures.card < (data n).failures.card) :
    ∃ n ≤ (data 0).failures.card, P.Run model data n := by
  classical
  have bound (n : ℕ) (hn : ∀ i < n, ¬ (data i).Stops P.ε) :
      (data n).failures.card + n ≤ (data 0).failures.card := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      have prev : ∀ i < n, ¬ (data i).Stops P.ε := fun i hi ↦ hn i (Nat.lt_succ_of_lt hi)
      have hf : 0 < (data n).failures.card := by
        by_contra! he
        obtain ⟨_, ⟨hq, _⟩, _⟩ := (step n prev).rate
        apply hn n (Nat.lt_succ_self _)
        rw [Batch.stops_iff, Nat.eq_zero_of_le_zero he, Nat.cast_zero]
        exact ⟨hq, mul_pos P.positive (Nat.cast_pos.mpr hq)⟩
      have hd := decrease n (fun i hi ↦ hn i (Nat.lt_succ_of_le hi)) hf
      specialize ih prev
      omega
  have existsStop : ∃ n, (data n).Stops P.ε := by
    by_contra h
    have := bound ((data 0).failures.card + 1) (fun i _ hi ↦ h ⟨i, hi⟩)
    omega
  have prior := fun i hi ↦ Nat.find_min existsStop (m := i) hi
  exact ⟨_, (Nat.le_add_left _ _).trans (bound _ prior), start,
    fun i hi ↦ step i (fun j hj ↦ prior j (hj.trans_le hi)), prior, Nat.find_spec existsStop⟩

end Protocol
end SafeAutonomyCBF.Learning.Feedback
