module

public import ILeanSafeAutonomyCBF.EventDriven.Trigger
public import ILeanSafeAutonomyCBF.SampledData.IntervalSafety

set_option linter.style.header false

/-!
# From individual events to time coverage

S may depend on the hold, e.g. derivatives taken on either side of a
switch. Only the physical conclusion Q is independent of that choice.
No data on later segments enter the finite prefix argument.
-/

@[expose] public section

open Set SafeAutonomyCBF.SampledData

namespace SafeAutonomyCBF.EventDriven

variable {τ : Schedule} {S : ℕ → ℝ → Prop} {Q : ℝ → Prop} {I : Set ℝ} {N : ℕ}

/-- Propagate a hold-dependent predicate up to the end of piece N. -/
theorem through_piece (init : S 0 (τ.tick 0))
    (step : ∀ i ≤ N, S i (τ.tick i) → ∀ t ∈ Icc (τ.tick i) (τ.tick (i + 1)), S i t)
    (join : ∀ i < N, S i (τ.tick (i + 1)) → S (i + 1) (τ.tick (i + 1))) :
    ∀ t ∈ Icc (τ.tick N) (τ.tick (N + 1)), S N t := by
  induction N with
  | zero => exact step 0 le_rfl init
  | succ n ih =>
    apply step _ le_rfl
    apply join n n.lt_succ_self
    exact ih (fun i hi ↦ step i (hi.trans n.le_succ))
      (fun i hi ↦ join i (hi.trans n.lt_succ_self)) _ ⟨(τ.strict n.lt_succ_self).le, le_rfl⟩

/-- The last endpoint belongs to the old piece. It requires no new solution. -/
theorem through_prefix (init : S 0 (τ.tick 0))
    (step : ∀ i ≤ N, S i (τ.tick i) → ∀ t ∈ Icc (τ.tick i) (τ.tick (i + 1)), S i t)
    (join : ∀ i < N, S i (τ.tick (i + 1)) → S (i + 1) (τ.tick (i + 1)))
    (read : ∀ i ≤ N, ∀ t ∈ Icc (τ.tick i) (τ.tick (i + 1)), S i t → Q t) :
    ∀ t ∈ Icc (τ.tick 0) (τ.tick (N + 1)), Q t := by
  intro t ht
  obtain ⟨i, hi, hit⟩ := τ.cover_prefix N ht
  exact read i hi t hit (through_piece (τ := τ) (S := S) (N := i) init
    (fun j hj ↦ step j (hj.trans hi)) (fun j hj ↦ join j (hj.trans_le hi)) t hit)

/-- Apply the finite induction only as far as the requested time. -/
theorem through_cover (init : S 0 (τ.tick 0))
    (step : ∀ i, S i (τ.tick i) → ∀ t ∈ Icc (τ.tick i) (τ.tick (i + 1)), S i t)
    (join : ∀ i, S i (τ.tick (i + 1)) → S (i + 1) (τ.tick (i + 1)))
    (read : ∀ i, ∀ t ∈ Icc (τ.tick i) (τ.tick (i + 1)), S i t → Q t)
    (cov : τ.Covers I) : ∀ t ∈ I, Q t := by
  intro t ht
  obtain ⟨i, hit⟩ := cov t ht
  exact read i t hit (through_piece (τ := τ) (S := S) (N := i) init
    (fun j _ ↦ step j) (fun j _ ↦ join j) t hit)

/-- A finite sequence of events may end with a permanent hold. It needs a
solution on the remaining ray, but no extra event, finite or infinite. -/
theorem through_tail {a b : ℝ} (pre : ∀ t ∈ Icc a b, Q t)
    (tail : ∀ t ∈ Ici b, Q t) : ∀ t ∈ Ici a, Q t := by
  intro t ht
  exact (le_total t b).elim (fun h ↦ pre t ⟨ht, h⟩) (fun h ↦ tail t h)

end SafeAutonomyCBF.EventDriven
