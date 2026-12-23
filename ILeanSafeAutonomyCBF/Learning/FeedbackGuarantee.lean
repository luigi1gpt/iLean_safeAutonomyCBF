module

public import ILeanSafeAutonomyCBF.Learning.StoppingRate

set_option linter.style.header false

/-!
# What the first feedback stop certifies (Figure 5.5)

A replacement is fitted only to training observations. At depth one
every retained identifier incurs exactly one decision. A sufficiently
small strict threshold controls the retained states. Generalization
requires another argument linking the pool to unseen states.
-/

@[expose] public section

namespace SafeAutonomyCBF.Learning.Feedback.Protocol

variable {I X M : Type*} {P : Protocol I X M} {model : ℕ → Option M}
  {data : ℕ → Batch I X} {m n : ℕ}

/-- Two recorded rounds, exactly one replacement, and the first stop at index one. -/
theorem run_one_iff :
    P.Run model data 1 ↔ model 0 = none ∧
      P.Round (model 0) (data 0) (model 1) ∧ ¬ (data 0).Stops P.ε ∧
      P.Round (model 1) (data 1) (model 2) ∧ (data 1).Stops P.ε := by
  constructor
  · rintro ⟨h, hr, hn, hs⟩
    exact ⟨h, hr 0 zero_le_one, hn 0 Nat.zero_lt_one, hr 1 le_rfl, hs⟩
  · rintro ⟨h, h0, hn, h1, hs⟩
    refine ⟨h, ?_, ?_, hs⟩
    · intro i hi
      obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.mp hi
      · exact h0
      · exact h1
    · intro i hi
      obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
      exact hn

/-- The same trace cannot have two different first stopping indices. -/
theorem Run.unique_index (h : P.Run model data m) (h' : P.Run model data n) : m = n := by
  rcases lt_trichotomy m n with lt | eq | gt
  · exact (h'.2.2.1 m lt h.2.2.2).elim
  · exact eq
  · exact (h.2.2.1 n gt h'.2.2.2).elim

/-- Recover the actual split and fitted replacement at every preterminal step.
The terminal batch does not have to produce another model. -/
theorem Run.fit_at (h : P.Run model data n) (hm : m < n) :
    ∃ train test H, (data m).Split train test ∧ P.unbiased (data m) train test ∧
      P.fit ((data m).observations train) H ∧ model (m + 1) = some H :=
  (h.2.1 m hm.le).update (h.2.2.1 m hm)

end SafeAutonomyCBF.Learning.Feedback.Protocol

namespace SafeAutonomyCBF.Learning.Online

open Feedback

variable {I P E U J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  {O : Online P E U J} {θ : P} {old : Option (StateClassifier E J)}
  {Q : Protocol I E (StateClassifier E J)} {b : Batch I E}
  (hl : Q.label = O.feedbackLabel θ 1) (hr : Q.Recorded old b)

include hl hr

/-- Screening changes the denominator. A discarded draw contributes no call. -/
theorem recorded_one_calls : b.calls = b.rows.card := by
  have hlabel (i) (hi : i ∈ b.rows) :
      O.feedbackLabel θ 1 old (b.state i) (b.sign i) (b.queries i) :=
    hl ▸ (hr.valid i hi).2.2.2.2
  exact (Batch.atDepth_of_feedbackLabel Nat.zero_lt_one hlabel).calls_eq_rows_iff.mpr
    fun i hi ↦ (feedbackLabel_one_iff.mp (hlabel i hi)).1

/-- Failure is an admitted draw with an infeasible QP for this very model. -/
theorem recorded_one_failure_iff (i : I) :
    i ∈ b.failures ↔ i ∈ b.pool ∧ Admitted Q.safe Q.score old (b.state i) ∧
      ¬ (O.feedbackProblem θ old (O.τ.tick 0, b.state i)).IsFeasible := by
  rw [Batch.failures, Finset.mem_filter, ← and_assoc, ← hr.mem_iff]
  apply and_congr_right
  intro hi
  have hh : O.feedbackLabel θ 1 old (b.state i) (b.sign i) (b.queries i) :=
    hl ▸ (hr.valid i hi).2.2.2.2
  rcases (feedbackLabel_one_iff.mp hh).2 with ⟨hs, hf⟩ | ⟨hs, hf⟩
  · rw [hs]
    exact iff_of_false (by decide) (not_not.mpr hf)
  · exact iff_of_true hs hf

/-- The strict cutoff excludes every failure when the budget is at most one.
The conclusion tests only admitted draws, with the model in this round. -/
theorem stops_one_iff (hn : b.rows.Nonempty) (he : Q.ε * b.rows.card ≤ 1) :
    b.Stops Q.ε ↔ ∀ i ∈ b.pool, Admitted Q.safe Q.score old (b.state i) →
      (O.feedbackProblem θ old (O.τ.tick 0, b.state i)).IsFeasible := by
  have eq := recorded_one_calls hl hr
  rw [Batch.stops_iff_no_failures (eq.symm ▸ Finset.card_pos.mpr hn) Q.positive (by rwa [eq])]
  constructor
  · intro h i hi ha
    by_contra hf
    have hm := (recorded_one_failure_iff hl hr i).mpr ⟨hi, ha, hf⟩
    simp [h] at hm
  · intro h
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨hp, ha, hf⟩ := (recorded_one_failure_iff hl hr i).mp hi
    exact hf (h i hp ha)

/-- Exhaustive sampling of a target among the admitted draws transfers a
small-threshold stop to every target state. No distribution is assumed. -/
theorem feasible_of_stopped_pool (hn : b.rows.Nonempty) (he : Q.ε * b.rows.card ≤ 1)
    (hs : b.Stops Q.ε) {D : Set E}
    (hc : ∀ x ∈ D, ∃ i ∈ b.pool, b.state i = x ∧ Admitted Q.safe Q.score old x) :
    ∀ x ∈ D, (O.feedbackProblem θ old (O.τ.tick 0, x)).IsFeasible := by
  intro x hx
  obtain ⟨i, hi, rfl, ha⟩ := hc x hx
  exact (stops_one_iff hl hr hn he).mp hs i hi ha

end SafeAutonomyCBF.Learning.Online
