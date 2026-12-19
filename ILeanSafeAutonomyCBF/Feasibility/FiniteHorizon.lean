module

public import ILeanSafeAutonomyCBF.Feasibility.Recursive
public import ILeanSafeAutonomyCBF.SampledData.Schedule

set_option linter.style.header false

/-! # Definition 4.1 on a finite sampling horizon

A scheduled decision is needed for the next interval only if that interval
meets the execution horizon in a positive-length hold. The state at the final
time can still be evaluated. Neither a terminal QP nor terminal state safety
follows from this successor property alone.
-/

@[expose] public section

open Set

namespace SafeAutonomyCBF.SampledData.Schedule

variable {Z : Type*} (τ : Schedule) {T : ℝ} {i : ℕ}

/-- The current tick and the next decision both lie in the half-open horizon. -/
def HasNextSolve (T : ℝ) (i : ℕ) : Prop :=
  0 ≤ τ.tick i ∧ τ.tick (i + 1) < T

/-- The next input interval may be cut short by the end of the horizon. -/
theorem hasNextSolve_iff_nonempty (hi : 0 ≤ τ.tick i) :
    τ.HasNextSolve T i ↔ (Ico (τ.tick (i + 1)) (min (τ.tick (i + 2)) T)).Nonempty := by
  rw [HasNextSolve, and_iff_right hi, nonempty_Ico, lt_min_iff]
  exact (and_iff_right (τ.strict (Nat.lt_succ_self (i + 1)))).symm

/-- A horizon ending at tick n uses decisions 0 through n-1, if any. -/
theorem hasNextSolve_tick_iff (h₀ : 0 ≤ τ.tick 0) (i n : ℕ) :
    τ.HasNextSolve (τ.tick n) i ↔ i + 1 < n := by
  rw [HasNextSolve, and_iff_right (h₀.trans (τ.strict.monotone (Nat.zero_le i))),
    τ.strict.lt_iff_lt]

/-- At each relevant sample keep both the existence of an allowed transition
and feasibility at every allowed successor. The rule may depend on the index. -/
def IsFeasibilityConstraintUntil (T : ℝ) (X : Set Z) (F : Z → Prop)
    (step : ℕ → Z → Z → Prop) (B : Z → ℝ) : Prop :=
  ∀ i, τ.HasNextSolve T i → IsFeasibilityConstraintOn X F (step i) B

variable {X : Set Z} {F : Z → Prop} {step : ℕ → Z → Z → Prop} {B : Z → ℝ}

/-- Equivalent use of the original definition on index-state pairs.
The domain restricts the current index, not the set of successor states. -/
theorem isFeasibilityConstraintUntil_iff_clock :
    τ.IsFeasibilityConstraintUntil T X F step B ↔
      IsFeasibilityConstraintOn {p : ℕ × Z | τ.HasNextSolve T p.1 ∧ p.2 ∈ X}
        (fun p ↦ F p.2) (fun p q ↦ q.1 = p.1 + 1 ∧ step p.1 p.2 q.2)
        (fun p ↦ B p.2) := by
  constructor
  · rintro h ⟨i, x⟩ ⟨hi, hx⟩ hf hb
    obtain ⟨⟨z, hz⟩, hall⟩ := h i hi x hx hf hb
    exact ⟨⟨(i + 1, z), rfl, hz⟩, fun q hq ↦ hall q.2 hq.2⟩
  · intro h i hi x hx hf hb
    obtain ⟨⟨q, _, hq⟩, hall⟩ := h (i, x) ⟨hi, hx⟩ hf hb
    exact ⟨⟨q.2, hq⟩, fun z hz ↦ hall (i + 1, z) ⟨rfl, hz⟩⟩

/-- With a fixed relation the original property is required exactly when
some next solve is scheduled inside the horizon. -/
theorem isFeasibilityConstraintUntil_const_iff {R : Z → Z → Prop} :
    τ.IsFeasibilityConstraintUntil T X F (fun _ ↦ R) B ↔
      ((∃ i, τ.HasNextSolve T i) → IsFeasibilityConstraintOn X F R B) := by
  constructor
  · rintro h ⟨i, hi⟩
    exact h i hi
  · exact fun h i hi ↦ h ⟨i, hi⟩

variable {τ}

/-- Iterate on a supplied execution only up to decisions strictly before T.
No transition or feasibility assumption is needed at the terminal tick. -/
theorem IsFeasibilityConstraintUntil.along
    (h : τ.IsFeasibilityConstraintUntil T X F step B) (h₀ : 0 ≤ τ.tick 0)
    (hstep : ∀ i, τ.HasNextSolve T i → ∀ x ∈ X, F x → 0 ≤ B x →
      ∀ z, step i x z → z ∈ X ∧ 0 ≤ B z)
    {y : ℕ → Z} (hchain : ∀ i, τ.HasNextSolve T i → step i (y i) (y (i + 1)))
    (hx : y 0 ∈ X) (hf : F (y 0)) (hb : 0 ≤ B (y 0)) (n : ℕ) (hn : τ.tick n < T) :
    y n ∈ X ∧ F (y n) ∧ 0 ≤ B (y n) := by
  induction n with
  | zero => exact ⟨hx, hf, hb⟩
  | succ n ih =>
    have hi : τ.HasNextSolve T n := ⟨h₀.trans (τ.strict.monotone (Nat.zero_le n)), hn⟩
    obtain ⟨hx', hf', hb'⟩ := ih ((τ.strict n.lt_succ_self).trans hn)
    have hz := hchain n hi
    obtain ⟨hX, hB⟩ := hstep n hi _ hx' hf' hb' _ hz
    exact ⟨hX, (h n hi _ hx' hf' hb').2 _ hz, hB⟩

end SafeAutonomyCBF.SampledData.Schedule
