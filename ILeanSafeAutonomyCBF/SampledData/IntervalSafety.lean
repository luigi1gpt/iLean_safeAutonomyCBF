module

public import ILeanSafeAutonomyCBF.SampledData.Schedule
public import ILeanSafeAutonomyCBF.Invariance.Interval

set_option linter.style.header false

/-! # Safety of concatenated sample intervals

The state agrees with both traces at a switch. Their derivatives may differ.
A finite prefix needs no assumptions on later solutions or on the limit of the clock. -/

public section

open Set Filter

namespace SafeAutonomyCBF.SampledData

variable {E U : Type*} {τ : Schedule} {x : ℕ → ℝ → E} {n : ℕ} {t : ℝ} {C : Set E}

/-- A finite prefix covers its final sample, even for a bounded increasing clock. -/
theorem Schedule.cover_prefix (τ : Schedule) (N : ℕ)
    (ht : t ∈ Icc (τ.tick 0) (τ.tick (N + 1))) :
    ∃ i ≤ N, t ∈ Icc (τ.tick i) (τ.tick (i + 1)) := by
  induction N with
  | zero => exact ⟨0, le_rfl, ht⟩
  | succ N ih =>
    rcases le_total t (τ.tick (N + 1)) with h | h
    · obtain ⟨i, hi, hit⟩ := ih ⟨ht.1, h⟩
      exact ⟨i, hi.trans N.le_succ, hit⟩
    · exact ⟨N + 1, le_rfl, h, ht.2⟩

private theorem stitch_piece
    (hj : x n (τ.tick (n + 1)) = x (n + 1) (τ.tick (n + 1)))
    (ht : t ∈ Icc (τ.tick n) (τ.tick (n + 1))) : τ.stitch x t = x n t := by
  unfold Schedule.stitch
  rcases ht.2.eq_or_lt with he | hl
  · subst t
    rw [τ.index_eq (n := n + 1) ⟨le_rfl, τ.strict (n + 1).lt_succ_self⟩]
    exact hj.symm
  · rw [τ.index_eq (n := n) ⟨ht.1, hl⟩]

private theorem safe_piece
    (h₀ : x 0 (τ.tick 0) ∈ C)
    (hj : ∀ i < n, x i (τ.tick (i + 1)) = x (i + 1) (τ.tick (i + 1)))
    (hs : ∀ i ≤ n, x i (τ.tick i) ∈ C →
      ∀ s ∈ Icc (τ.tick i) (τ.tick (i + 1)), x i s ∈ C) :
    ∀ s ∈ Icc (τ.tick n) (τ.tick (n + 1)), x n s ∈ C := by
  induction n with
  | zero => exact hs 0 le_rfl h₀
  | succ n ih =>
    apply hs (n + 1) le_rfl
    rw [← hj n n.lt_succ_self]
    exact ih (fun i hi ↦ hj i (hi.trans n.lt_succ_self))
      (fun i hi ↦ hs i (hi.trans n.le_succ)) _ ⟨(τ.strict n.lt_succ_self).le, le_rfl⟩

/-- Only the first N+1 pieces need safety certificates. The value at the last
tick is read from the next trace via its initial value, without requiring a next ODE. -/
theorem safe_prefix {N : ℕ} (h₀ : x 0 (τ.tick 0) ∈ C)
    (hj : ∀ i ≤ N, x i (τ.tick (i + 1)) = x (i + 1) (τ.tick (i + 1)))
    (hs : ∀ i ≤ N, x i (τ.tick i) ∈ C →
      ∀ s ∈ Icc (τ.tick i) (τ.tick (i + 1)), x i s ∈ C) :
    ∀ s ∈ Icc (τ.tick 0) (τ.tick (N + 1)), τ.stitch x s ∈ C := by
  intro s ht
  obtain ⟨i, hi, hit⟩ := τ.cover_prefix N ht
  rw [stitch_piece (hj i hi) hit]
  exact safe_piece h₀ (fun j hj' ↦ hj j (hj'.le.trans hi))
    (fun j hj' ↦ hs j (hj'.trans hi)) s hit

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : ℕ → ℝ × E → E} {I : Set ℝ}

namespace IsExecution

/-- The stitched state agrees with the segment even at its right endpoint. -/
theorem stitch_eq (hx : IsExecution τ F x) (ht : t ∈ Icc (τ.tick n) (τ.tick (n + 1))) :
    τ.stitch x t = x n t :=
  stitch_piece (hx.join n) ht

/-- Each closed segment retains its own field, including one-sided derivatives. -/
theorem solution_stitch (hx : IsExecution τ F x) (n : ℕ) :
    IsSolutionOn (F n) (τ.stitch x) (Icc (τ.tick n) (τ.tick (n + 1))) := by
  intro t ht
  rw [hx.stitch_eq ht]
  exact (hx.solution n t ht).congr (fun _ hs ↦ hx.stitch_eq hs) (hx.stitch_eq ht)

/-- Matching endpoints give a continuous state even when commands jump. -/
theorem continuousOn_prefix (hx : IsExecution τ F x) (N : ℕ) :
    ContinuousOn (τ.stitch x) (Icc (τ.tick 0) (τ.tick (N + 1))) := by
  have piece (n : ℕ) : ContinuousOn (τ.stitch x) (Icc (τ.tick n) (τ.tick (n + 1))) :=
    fun s hs ↦ (hx.solution_stitch n s hs).continuousWithinAt
  induction N with
  | zero => exact piece 0
  | succ n ih =>
    rw [← Icc_union_Icc_eq_Icc (τ.strict.monotone (Nat.zero_le (n + 1)))
      (τ.strict (n + 1).lt_succ_self).le]
    exact ih.union_of_isClosed (piece (n + 1)) isClosed_Icc isClosed_Icc

/-- Every time on the ray has a neighbourhood within a finite prefix. -/
theorem continuousOn_of_tendsto (hx : IsExecution τ F x) (hτ : Tendsto τ.tick atTop atTop) :
    ContinuousOn (τ.stitch x) (Ici (τ.tick 0)) := by
  intro s hs
  have ht := τ.mem_active hτ hs
  apply (hx.continuousOn_prefix (τ.index s) s ⟨hs, ht.2.le⟩).mono_of_mem_nhdsWithin
  rw [← Ici_inter_Iic]
  exact inter_mem_nhdsWithin _ (Iic_mem_nhds ht.2)

/-- On any covered time set, splice the certificates along the actual pieces. -/
theorem safe_of_step (hx : IsExecution τ F x) (hcov : τ.Covers I)
    (h₀ : x 0 (τ.tick 0) ∈ C)
    (hs : ∀ i, x i (τ.tick i) ∈ C → ∀ s ∈ Icc (τ.tick i) (τ.tick (i + 1)), x i s ∈ C) :
    ∀ s ∈ I, τ.stitch x s ∈ C := by
  intro s ht
  obtain ⟨i, hi⟩ := hcov s ht
  rw [hx.stitch_eq hi]
  exact safe_piece h₀ (fun j _ ↦ hx.join j) (fun j _ ↦ hs j) s hi

/-- Invariance for each interval supplies the required single-trajectory step. -/
theorem safe_of_invariant (hx : IsExecution τ F x) (hcov : τ.Covers I)
    (h₀ : x 0 (τ.tick 0) ∈ C)
    (hinv : ∀ i, IsForwardInvariantOn (F i) C (τ.tick i) (τ.tick (i + 1))) :
    ∀ s ∈ I, τ.stitch x s ∈ C :=
  hx.safe_of_step hcov h₀ fun i ↦ hinv i (x i) (hx.solution i)

/-- A divergent clock identifies global safety with safety on all closed pieces. -/
theorem safe_iff_of_tendsto (hx : IsExecution τ F x) (C : Set E)
    (hτ : Tendsto τ.tick atTop atTop) :
    (∀ t ≥ τ.tick 0, τ.stitch x t ∈ C) ↔
      ∀ i, ∀ t ∈ Icc (τ.tick i) (τ.tick (i + 1)), x i t ∈ C := by
  constructor
  · intro hs i t ht
    rw [← hx.stitch_eq ht]
    exact hs t ((τ.strict.monotone (Nat.zero_le i)).trans ht.1)
  · intro hs t ht
    obtain ⟨i, hi⟩ := τ.covers_of_tendsto hτ t ht
    rw [hx.stitch_eq hi]
    exact hs i t hi

end IsExecution

variable [NormedAddCommGroup U] [NormedSpace ℝ U]
  {S : ControlAffineSystem E U} {u : ℕ → U}

/-- On the half-open input interval the stitched state uses the actual hold signal. -/
theorem IsHeldExecution.solution_hold (hx : IsHeldExecution τ S u x) (n : ℕ) :
    IsSolutionOn (S.closedLoop (fun p ↦ τ.hold u p.1)) (τ.stitch x)
      (Ico (τ.tick n) (τ.tick (n + 1))) := by
  intro t ht
  have hd := (hx.execution.solution_stitch n).mono Ico_subset_Icc_self t ht
  simpa only [ControlAffineSystem.closedLoop, τ.hold_eq u ht] using hd

/-- Construct one joined execution by repeatedly selecting a decision and
an actual solution on the current clock interval. Only the projected input
is held. The operating domain must contain the successor at each step.
Coverage beyond a finite accumulation time is a separate question. -/
theorem exists_heldExecution_of_step {D : Type*} {X : Set E} {z : E}
    (τ : Schedule) (S : ControlAffineSystem E U) (force : D → U)
    (select : ℕ → E → D → Prop) (hz : z ∈ X)
    (step : ∀ n, ∀ y ∈ X, ∃ d r, select n y d ∧ force d ∈ S.inputs ∧
      r (τ.tick n) = y ∧ IsSolutionOn (S.closedLoop fun _ ↦ force d) r
        (Icc (τ.tick n) (τ.tick (n + 1))) ∧ r (τ.tick (n + 1)) ∈ X) :
    ∃ (d : ℕ → D) (r : ℕ → ℝ → E), r 0 (τ.tick 0) = z ∧
      IsHeldExecution τ S (fun n ↦ force (d n)) r ∧
      ∀ n, r n (τ.tick n) ∈ X ∧ select n (r n (τ.tick n)) (d n) := by
  choose dec path h using fun n (y : X) ↦ step n y y.property
  let next (n : ℕ) (y : X) : X := ⟨path n y (τ.tick (n + 1)), (h n y).2.2.2.2⟩
  let states (n : ℕ) : X := Nat.rec (motive := fun _ ↦ X) ⟨z, hz⟩ next n
  have start (n) := (h n (states n)).2.2.1
  refine ⟨fun n ↦ dec n (states n), fun n ↦ path n (states n), start 0,
    ⟨fun n ↦ (h n (states n)).2.1, fun n ↦ (h n (states n)).2.2.2.1,
      fun n ↦ (start (n + 1)).symm⟩, fun n ↦ ?_⟩
  dsimp only
  rw [start n]
  exact ⟨(states n).property, (h n (states n)).1⟩

end SafeAutonomyCBF.SampledData
