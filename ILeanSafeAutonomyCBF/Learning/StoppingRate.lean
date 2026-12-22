module

public import ILeanSafeAutonomyCBF.Learning.FeedbackReplay
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Calls, retained samples and the strict feedback stop (§5.2.4)

The book divides failing rows by calls. Each retained identifier is one
sample, even when two identifiers have the same state. The sample rate
below concerns just these retained rows, with no distributional claim.
-/

@[expose] public noncomputable section

namespace SafeAutonomyCBF.Learning.Feedback

variable {I X M : Type*}

namespace Batch

/-- Fraction of retained samples that failed. Empty batches have no rate. -/
def HasSampleRate (b : Batch I X) (f : ℝ) : Prop :=
  0 < b.rows.card ∧ (b.failures.card : ℝ) / b.rows.card = f

/-- Accounting assumptions for a common positive query depth. Success
uses every call. Failure includes the first infeasible decision. -/
structure AtDepth (b : Batch I X) (H : ℕ) : Prop where
  pos : 0 < H
  costs : ∀ i ∈ b.rows, 0 < b.queries i ∧ b.queries i ≤ H ∧
    (b.sign i ≠ -1 → b.queries i = H)

variable {b : Batch I X} {H : ℕ} {r f δ : ℝ}

/-- Both the original and augmented replay predicates supply the needed
accounting, including when several obstacle rows are checked together. -/
theorem atDepth_of_feedbackLabel {P E U J : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {O : Online P E U J} {θ : P} {old : Option (StateClassifier E J)} {b : Batch I E}
    (hH : 0 < H) (hr : ∀ i ∈ b.rows,
      O.feedbackLabel θ H old (b.state i) (b.sign i) (b.queries i)) :
    b.AtDepth H := by
  refine ⟨hH, fun i hi ↦ ?_⟩
  have h := hr i hi
  obtain ⟨hp, hu, he⟩ := Online.feedbackLabel_calls h
  refine ⟨hp, hu, fun hn ↦ he ?_⟩
  obtain ⟨_, _, _, _, _, _, _, (⟨hs, _⟩ | ⟨hs, _⟩)⟩ := h
  · exact hs
  · exact (hn hs).elim

private theorem AtDepth.upper (h : b.AtDepth H) (i : I) (hi : i ∈ b.rows) :
    b.queries i ≤ H := (h.costs i hi).2.1

private theorem AtDepth.lower (h : b.AtDepth H) (i : I) (hi : i ∈ b.rows) :
    H ≤ b.queries i + (if b.sign i = -1 then H - 1 else 0) := by
  obtain ⟨hp, _, he⟩ := h.costs i hi
  split
  · omega
  · next hn => simp [he hn]

private theorem total_extra (b : Batch I X) (H : ℕ) :
    (∑ i ∈ b.rows, (b.queries i + (if b.sign i = -1 then H - 1 else 0))) =
      b.calls + (H - 1) * b.failures.card := by
  rw [Finset.sum_add_distrib, ← Finset.sum_filter]
  simp [calls, failures, mul_comm]

/-- Sharp counts, written additively to avoid any truncated subtraction. -/
theorem AtDepth.call_bounds (h : b.AtDepth H) :
    H * b.rows.card ≤ b.calls + (H - 1) * b.failures.card ∧
    b.calls ≤ H * b.rows.card := by
  have lo := Finset.sum_le_sum h.lower
  have hi := Finset.sum_le_sum h.upper
  rw [total_extra] at lo
  simpa only [Finset.sum_const, smul_eq_mul, mul_comm b.rows.card, calls] using And.intro lo hi

/-- The fewest calls are used exactly when each failure occurs immediately. -/
theorem AtDepth.calls_min_iff (h : b.AtDepth H) :
    H * b.rows.card = b.calls + (H - 1) * b.failures.card ↔
      ∀ i ∈ b.failures, b.queries i = 1 := by
  have he := Finset.sum_eq_sum_iff_of_le h.lower
  rw [total_extra, Finset.sum_const, smul_eq_mul, mul_comm] at he
  rw [he]
  have hp := h.pos
  constructor
  · intro he i hi
    obtain ⟨hm, hs⟩ := Finset.mem_filter.mp hi
    have hh := he i hm
    rw [ite_eq_left hs] at hh
    omega
  · intro he i hi
    split
    · next hs =>
        rw [he i (Finset.mem_filter.mpr ⟨hi, hs⟩)]
        omega
    · next hs => simp [(h.costs i hi).2.2 hs]

/-- The largest count occurs exactly when no failure stops early. -/
theorem AtDepth.calls_max_iff (h : b.AtDepth H) :
    b.calls = H * b.rows.card ↔ ∀ i ∈ b.failures, b.queries i = H := by
  have he := Finset.sum_eq_sum_iff_of_le h.upper
  rw [Finset.sum_const, smul_eq_mul, mul_comm b.rows.card] at he
  rw [calls, he]
  exact ⟨fun hall i hi ↦ hall i (Finset.mem_filter.mp hi).1,
    fun hall i hi ↦ by
      by_cases hs : b.sign i = -1
      · exact hall i (Finset.mem_filter.mpr ⟨hi, hs⟩)
      · exact (h.costs i hi).2.2 hs⟩

/-- Equality of the denominators means exactly one call per retained row. -/
theorem AtDepth.calls_eq_rows_iff (h : b.AtDepth H) :
    b.calls = b.rows.card ↔ ∀ i ∈ b.rows, b.queries i = 1 := by
  have he := Finset.sum_eq_sum_iff_of_le
    (show ∀ i ∈ b.rows, 1 ≤ b.queries i from fun i hi ↦ (h.costs i hi).1)
  simpa [calls, eq_comm] using he

/-- The two rates agree exactly in the zero-failure or equal-denominator cases. -/
theorem rates_eq_iff (hr : b.HasRate r) (hf : b.HasSampleRate f) :
    r = f ↔ b.failures.card = 0 ∨ b.calls = b.rows.card := by
  rw [← hr.2, ← hf.2, div_eq_div_iff (Nat.cast_pos.mpr hr.1).ne'
    (Nat.cast_pos.mpr hf.1).ne', mul_eq_mul_left_iff, or_comm]
  rw [Nat.cast_eq_zero, Nat.cast_inj, eq_comm (a := b.rows.card)]

private theorem HasSampleRate.nonneg (hf : b.HasSampleRate f) : 0 ≤ f :=
  hf.2 ▸ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private theorem HasSampleRate.le_one (hf : b.HasSampleRate f) : f ≤ 1 := by
  rw [← hf.2, div_le_iff₀ (Nat.cast_pos.mpr hf.1), one_mul]
  exact_mod_cast Finset.card_filter_le b.rows (fun i ↦ b.sign i = -1)

private theorem HasSampleRate.empty (hf : b.HasSampleRate f) (hz : f = 0) :
    b.failures = ∅ := by
  have h := (div_eq_iff (Nat.cast_pos.mpr hf.1).ne').mp hf.2
  rw [hz, zero_mul] at h
  exact Finset.card_eq_zero.mp (by exact_mod_cast h)

private theorem balance (hr : b.HasRate r) (hf : b.HasSampleRate f) (H : ℕ) :
    H * r * (b.calls : ℝ) = f * ((H : ℝ) * b.rows.card) := by
  have hq := (div_eq_iff (Nat.cast_pos.mpr hr.1).ne').mp hr.2
  have hn := (div_eq_iff (Nat.cast_pos.mpr hf.1).ne').mp hf.2
  rw [mul_assoc, ← hq, hn]
  ring

private theorem AtDepth.den_pos (h : b.AtDepth H) (hr : b.HasRate r) :
    0 < 1 + ((H : ℝ) - 1) * r := by
  have hh : (1 : ℝ) ≤ H := by exact_mod_cast h.pos
  have hp : 0 ≤ r := hr.2 ▸ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sub_nonneg.mpr hh) hp)

private theorem AtDepth.scaled (h : b.AtDepth H) (hr : b.HasRate r) (f : ℝ) :
    f * (1 + ((H : ℝ) - 1) * r) * b.calls =
      f * (↑(b.calls + (H - 1) * b.failures.card) : ℝ) := by
  have hq := (div_eq_iff (Nat.cast_pos.mpr hr.1).ne').mp hr.2
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub h.pos, Nat.cast_one, hq]
  ring

/-- Sharp two-sided conversion, with the upper bound capped by one. -/
theorem AtDepth.rate_bounds (h : b.AtDepth H) (hr : b.HasRate r) (hf : b.HasSampleRate f) :
    (H : ℝ) * r / (1 + ((H : ℝ) - 1) * r) ≤ f ∧ f ≤ min 1 ((H : ℝ) * r) := by
  have hq : (0 : ℝ) < b.calls := Nat.cast_pos.mpr hr.1
  refine ⟨?_, le_min hf.le_one ?_⟩
  · rw [div_le_iff₀ (h.den_pos hr), ← mul_le_mul_iff_left₀ hq,
      balance hr hf, h.scaled hr]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h.call_bounds.1) hf.nonneg
  · rw [← mul_le_mul_iff_left₀ hq, balance hr hf]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h.call_bounds.2) hf.nonneg

/-- Equality in the lower bound means all negative rows failed at call one. -/
theorem AtDepth.lower_eq_iff (h : b.AtDepth H) (hr : b.HasRate r) (hf : b.HasSampleRate f) :
    (H : ℝ) * r / (1 + ((H : ℝ) - 1) * r) = f ↔ ∀ i ∈ b.failures, b.queries i = 1 := by
  have hq : (b.calls : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr.1).ne'
  rw [div_eq_iff (h.den_pos hr).ne', ← mul_left_inj' hq, balance hr hf, h.scaled hr,
    mul_eq_mul_left_iff]
  constructor
  · rintro (he | he)
    · exact h.calls_min_iff.mp (by exact_mod_cast he)
    · simp [hf.empty he]
  · intro he
    exact .inl (by exact_mod_cast h.calls_min_iff.mpr he)

/-- Equality before capping by one means every failure used the full budget. -/
theorem AtDepth.full_eq_iff (h : b.AtDepth H) (hr : b.HasRate r) (hf : b.HasSampleRate f) :
    f = (H : ℝ) * r ↔ ∀ i ∈ b.failures, b.queries i = H := by
  have hq : (b.calls : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr.1).ne'
  rw [← mul_left_inj' hq, balance hr hf, mul_eq_mul_left_iff]
  constructor
  · rintro (he | he)
    · exact h.calls_max_iff.mp (by exact_mod_cast he)
    · simp [hf.empty he]
  · intro he
    exact .inl (by exact_mod_cast h.calls_max_iff.mpr he)

/-- After capping, equality also occurs whenever every sample failed. -/
theorem AtDepth.upper_eq_iff (h : b.AtDepth H) (hr : b.HasRate r) (hf : b.HasSampleRate f) :
    f = min 1 ((H : ℝ) * r) ↔
      b.failures.card = b.rows.card ∨ ∀ i ∈ b.failures, b.queries i = H := by
  have eq : f = 1 ↔ b.failures.card = b.rows.card := by
    rw [← hf.2, div_eq_iff (Nat.cast_pos.mpr hf.1).ne', one_mul, Nat.cast_inj]
  have hu := (h.rate_bounds hr hf).2
  rw [← eq, ← h.full_eq_iff hr hf]
  constructor
  · intro he
    rcases le_total (1 : ℝ) (H * r) with hl | hl
    · exact .inl (he.trans (min_eq_left hl))
    · exact .inr (he.trans (min_eq_right hl))
  · rintro (he | he)
    · exact le_antisymm hu (min_le_left _ _ |>.trans_eq he.symm)
    · exact le_antisymm hu (min_le_right _ _ |>.trans_eq he.symm)

/-- A depth-adjusted strict threshold controls the retained-sample rate. -/
theorem AtDepth.sample_lt_of_stops (h : b.AtDepth H) (hf : b.HasSampleRate f)
    (hs : b.Stops (δ / (H : ℝ))) : f < δ := by
  obtain ⟨r, hr, ht⟩ := hs
  have hh : (0 : ℝ) < H := Nat.cast_pos.mpr h.pos
  exact (le_min_iff.mp (h.rate_bounds hr hf).2).2.trans_lt
    (by rw [mul_comm]; exact (lt_div_iff₀ hh).mp ht)

/-- If the actual counts are known, the sample target can be tested
exactly with the original strict comparison, even with varying depths. -/
theorem stops_rescaled_iff (hf : b.HasSampleRate f) (hq : 0 < b.calls) :
    b.Stops (δ * b.rows.card / b.calls) ↔ f < δ := by
  rw [stops_iff, and_iff_right hq, div_mul_cancel₀ _ (Nat.cast_pos.mpr hq).ne',
    ← hf.2, div_lt_iff₀ (Nat.cast_pos.mpr hf.1)]

/-- Counts by draw identifier, and rates on the retained part only. -/
structure Report where
  draws : ℕ
  rejected : ℕ
  retained : ℕ
  failed : ℕ
  queries : ℕ
  depth : ℕ
  perCall : ℝ
  perSample : ℝ

/-- Read the counts at a specified depth. No ratios are returned when a
denominator vanishes. For the meaning of the counts, check the protocol
and depth hypotheses of `Protocol.Recorded.report_spec`. -/
def report (b : Batch I X) (H : ℕ) : Option Report :=
  if 0 < H ∧ 0 < b.rows.card ∧ 0 < b.calls then
    some ⟨b.pool.card, b.pool.card - b.rows.card, b.rows.card, b.failures.card,
      b.calls, H, b.failures.card / (b.calls : ℝ), b.failures.card / (b.rows.card : ℝ)⟩
  else none

end Batch

namespace Protocol

variable {P : Protocol I X M} {old : Option M} {b : Batch I X} {H n : ℕ}
  {model : ℕ → Option M} {data : ℕ → Batch I X}

/-- In a complete batch the omitted identifiers are precisely the draws
rejected by the two screens. -/
theorem Recorded.rejected_iff [DecidableEq I] (h : P.Recorded old b) {i : I} :
    i ∈ b.pool \ b.rows ↔ i ∈ b.pool ∧ ¬ Admitted P.safe P.score old (b.state i) := by
  rw [Finset.mem_sdiff, h.mem_iff]
  tauto

/-- A complete, nonempty, uniform-depth batch has both rates, with all
draws accounted for. The reported rejected count counts actual omissions. -/
theorem Recorded.report_spec [DecidableEq I] (h : P.Recorded old b) (hn : b.rows.Nonempty)
    (hd : b.AtDepth H) :
    ∃ s, b.report H = some s ∧ s.draws = b.pool.card ∧
      s.rejected = (b.pool \ b.rows).card ∧ s.retained = b.rows.card ∧
      s.rejected + s.retained = s.draws ∧ s.failed = b.failures.card ∧
      s.queries = b.calls ∧ s.depth = H ∧ b.HasRate s.perCall ∧ b.HasSampleRate s.perSample := by
  have hp := Finset.card_pos.mpr hn
  have hq := hp.trans_le h.counts.2
  have hc := Finset.card_sdiff_add_card_eq_card
    (show b.rows ⊆ b.pool from fun i hi ↦ (h.valid i hi).1)
  rw [Batch.report, ite_eq_left ⟨hd.pos, hp, hq⟩]
  exact ⟨_, rfl, rfl, show b.pool.card - b.rows.card = _ by omega, rfl,
    show b.pool.card - b.rows.card + b.rows.card = b.pool.card by omega, rfl, rfl, rfl,
    ⟨hq, rfl⟩, ⟨hp, rfl⟩⟩

/-- The current model exists exactly after at least one replacement.
The unused successor of the terminal round gives no such evidence. -/
theorem Run.has_model_iff (h : P.Run model data n) :
    (∃ C, model n = some C) ↔ 0 < n := by
  cases n with
  | zero => simp [h.1]
  | succ k =>
    have hk := Nat.lt_succ_self k
    obtain ⟨_, _, C, _, _, _, hC⟩ := (h.2.1 k hk.le).update (h.2.2.1 k hk)
    exact iff_of_true ⟨C, hC⟩ (Nat.succ_pos k)

/-- A positive number of replacements and a suitably chosen threshold
certify both model availability and the terminal retained-sample target. -/
theorem Run.model_and_sample {δ : ℝ} (h : P.Run model data n) (hn : 0 < n)
    (hd : (data n).AtDepth H) (he : P.ε ≤ δ / (H : ℝ)) :
    (∃ C, model n = some C) ∧ ∃ f, (data n).HasSampleRate f ∧ f < δ := by
  obtain ⟨r, hr, ht⟩ := h.2.2.2
  have hf : (data n).HasSampleRate
      ((data n).failures.card / ((data n).rows.card : ℝ)) :=
    ⟨Finset.card_pos.mpr (h.2.1 n le_rfl).nonempty, rfl⟩
  exact ⟨h.has_model_iff.mpr hn, _, hf, hd.sample_lt_of_stops hf ⟨r, hr, ht.trans_le he⟩⟩

end Protocol

end SafeAutonomyCBF.Learning.Feedback
