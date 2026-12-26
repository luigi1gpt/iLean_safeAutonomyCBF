module

public import ILeanSafeAutonomyCBF.Synthesis.AdaptiveFeasibility

set_option linter.style.header false

/-! # Retargeting sampled PACBF programs (Remark 6.3)

The target changes the optimizer, even when the hard rows stay fixed.
Compare every optimal successor, or exhibit a common domain for both
targets. No requirement is imposed on the optimizer at the last node.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.PACBF.Program

variable {X Y : Type*} {n : ℕ} (Q R : ℕ → Y → Program X n)
  (step : ℕ → Y → Choice X n → Y → Prop)

/-- Attainment and executability of every minimizer, including ties. -/
def CanAdvance (k : ℕ) (y : Y) : Prop :=
  (∃ z, (Q k y).IsOptimal z) ∧
    ∀ z, (Q k y).IsOptimal z → ∃ y', step k y z y'

/-- All outcomes, without filtering infeasible successors. -/
def Next (k : ℕ) (y : Y) : Set Y :=
  {y' | ∃ z, (Q k y).IsOptimal z ∧ step k y z y'}

/-- Either target may be chosen afresh at each node, including the terminal
feasibility check. Both programs use the same physical transition relation. -/
def Switching : ℕ → ℕ → Y → Prop
  | 0, k, y => (Q k y).IsFeasible ∧ (R k y).IsFeasible
  | N + 1, k, y => CanAdvance Q step k y ∧ CanAdvance R step k y ∧
      ∀ y' ∈ Next Q step k y ∪ Next R step k y, Switching N (k + 1) y'

variable {Q R step} {K : ℕ → Set Y} {N k T : ℕ} {y : Y}

/-- Inclusion alone would count empty optimal or execution sets as success. -/
theorem recursive_succ_iff_next :
    Recursive Q step (N + 1) k y ↔ CanAdvance Q step k y ∧
      Next Q step k y ⊆ {y' | Recursive Q step N (k + 1) y'} := by
  rw [Recursive]
  constructor
  · rintro ⟨opt, run⟩
    refine ⟨⟨opt, fun w hw ↦ (run w hw).1⟩, ?_⟩
    rintro y' ⟨w, hw, hs⟩
    exact (run w hw).2 y' hs
  · rintro ⟨⟨opt, run⟩, hs⟩
    exact ⟨opt, fun w hw ↦ ⟨run w hw, fun _ hy ↦ hs ⟨w, hw, hy⟩⟩⟩

/-- A common continuation domain allows different optimal successors. Only
the terminal node needs an extra feasibility implication. -/
theorem InvariantThrough.retarget (h : InvariantThrough Q step K T)
    (terminal : ∀ x ∈ K T, (Q T x).IsFeasible → (R T x).IsFeasible)
    (advance : ∀ i < T, ∀ x ∈ K i, CanAdvance R step i x)
    (stay : ∀ i < T, ∀ x ∈ K i, Next R step i x ⊆ K (i + 1)) :
    InvariantThrough R step K T := by
  refine ⟨?_, fun i hi x hx ↦ (advance i hi x hx).1,
    fun i hi x hx ↦ (advance i hi x hx).2,
    fun i hi x hx w hw _ hstep ↦ stay i hi x hx ⟨w, hw, hstep⟩⟩
  intro i hi x hx
  apply (R i x).isFeasible_iff.mp
  rcases lt_or_eq_of_le hi with hi | rfl
  · obtain ⟨w, hw⟩ := (advance i hi x hx).1
    exact ⟨w, hw.1⟩
  · exact terminal x hx ((Q i x).isFeasible_iff.mpr (h.hard i le_rfl x hx))

/-- Coverage runs from the new target to the reference target. -/
theorem Recursive.of_next_subset (h : Recursive Q step N k y)
    (terminal : ∀ i x, (Q i x).IsFeasible → (R i x).IsFeasible)
    (advance : ∀ i x, CanAdvance Q step i x → CanAdvance R step i x)
    (included : ∀ i x, CanAdvance Q step i x → Next R step i x ⊆ Next Q step i x) :
    Recursive R step N k y := by
  induction N generalizing k y with
  | zero => exact terminal k y h
  | succ N ih =>
    obtain ⟨can, hs⟩ := recursive_succ_iff_next.mp h
    exact recursive_succ_iff_next.mpr ⟨advance k y can,
      fun _ hy ↦ ih (hs (included k y can hy))⟩

/-- If feasibility forces a single applied command, changing the cost and
soft rows preserves every optimal transition, provided the new optimum
is attained. The applied command must contain all inputs affecting the step. -/
theorem Recursive.retarget_of_forced (h : Recursive Q step N k y)
    (soft : ℕ → Y → X → Fin n → ℝ) (cost : ℕ → Y → Choice X n → ℝ)
    (forced : ∀ i x, CanAdvance Q step i x → ∀ v w,
      (Q i x).Feasible v → (Q i x).Feasible w → v.1 = w.1)
    (depends : ∀ i x (v w : Choice X n), v.1 = w.1 → ∀ x', step i x v x' → step i x w x')
    (attain : ∀ i x, CanAdvance Q step i x →
      ∃ z, ({ Q i x with soft := soft i x, cost := cost i x }).IsOptimal z) :
    Recursive (fun i x ↦ { Q i x with soft := soft i x, cost := cost i x }) step N k y := by
  let P := fun i x ↦ { Q i x with soft := soft i x, cost := cost i x }
  have same (i x) (can : CanAdvance Q step i x) (v w : Choice X n)
      (hv : (Q i x).IsOptimal v) (hw : (P i x).IsOptimal w) : v.1 = w.1 :=
    forced i x can v (w.1, w.2.1, (Q i x).soft w.1) hv.1
      ⟨hw.1.1, hw.1.2.1, hw.1.2.2.1, fun _ ↦ le_rfl⟩
  apply h.of_next_subset (fun i x ↦ ((Q i x).retarget_iff _ _).mpr)
  · intro i x can
    obtain ⟨v, hv⟩ := can.1
    obtain ⟨x', hs⟩ := can.2 v hv
    exact ⟨attain i x can, fun w hw ↦ ⟨x', depends i x v w (same i x can v w hv hw) x' hs⟩⟩
  · rintro i x can x' ⟨w, hw, hs⟩
    obtain ⟨v, hv⟩ := can.1
    exact ⟨v, hv, depends i x w v (same i x can v w hv hw).symm x' hs⟩

/-- A common domain is necessary and sufficient for recursive feasibility
under arbitrary switching, even if different targets give different states. -/
theorem switching_iff_exists_common :
    Switching Q R step N k y ↔ ∃ K : ℕ → Set Y, y ∈ K k ∧
      InvariantThrough Q step K (k + N) ∧ InvariantThrough R step K (k + N) := by
  constructor
  · intro h
    let T := k + N
    let C := fun j ↦ {x | Switching Q R step (T - j) j x}
    have both (i : ℕ) (hi : i < T) (x : Y) (hx : x ∈ C i) :
        CanAdvance Q step i x ∧ CanAdvance R step i x ∧
          ∀ x' ∈ Next Q step i x ∪ Next R step i x, x' ∈ C (i + 1) := by
      change Switching Q R step (T - i) i x at hx
      rw [show T - i = T - (i + 1) + 1 by omega, Switching] at hx
      exact hx
    have hard (i : ℕ) (hi : i ≤ T) (x : Y) (hx : x ∈ C i) :
        (Q i x).HardWitness ∧ (R i x).HardWitness := by
      rw [← isFeasible_iff, ← isFeasible_iff]
      rcases lt_or_eq_of_le hi with hi | hi
      · obtain ⟨⟨⟨v, hv⟩, _⟩, ⟨⟨w, hw⟩, _⟩, _⟩ := both i hi x hx
        exact ⟨⟨v, hv.1⟩, ⟨w, hw.1⟩⟩
      · change Switching Q R step (T - i) i x at hx
        rw [show T - i = 0 by omega, Switching] at hx
        exact hx
    refine ⟨C, ?_, ?_, ?_⟩
    · change Switching Q R step (k + N - k) k y
      simpa using h
    · exact ⟨fun i hi x hx ↦ (hard i hi x hx).1, fun i hi x hx ↦ (both i hi x hx).1.1,
        fun i hi x hx ↦ (both i hi x hx).1.2,
        fun i hi x hx w hw x' hs ↦ (both i hi x hx).2.2 x' (.inl ⟨w, hw, hs⟩)⟩
    · exact ⟨fun i hi x hx ↦ (hard i hi x hx).2, fun i hi x hx ↦ (both i hi x hx).2.1.1,
        fun i hi x hx ↦ (both i hi x hx).2.1.2,
        fun i hi x hx w hw x' hs ↦ (both i hi x hx).2.2 x' (.inr ⟨w, hw, hs⟩)⟩
  · rintro ⟨C, hy, hq, hr⟩
    induction N generalizing k y with
    | zero =>
      exact ⟨(Q k y).isFeasible_iff.mpr (hq.hard k le_rfl y hy),
        (R k y).isFeasible_iff.mpr (hr.hard k le_rfl y hy)⟩
    | succ N ih =>
      have hk : k < k + (N + 1) := by omega
      rw [Switching]
      refine ⟨⟨hq.opt k hk y hy, hq.run k hk y hy⟩, ⟨hr.opt k hk y hy, hr.run k hk y hy⟩, ?_⟩
      intro x hx
      apply ih (k := k + 1)
      · rcases hx with ⟨w, hw, hs⟩ | ⟨w, hw, hs⟩
        · exact hq.closed k hk y hy w hw x hs
        · exact hr.closed k hk y hy w hw x hs
      · rwa [show k + 1 + N = k + (N + 1) by omega]
      · rwa [show k + 1 + N = k + (N + 1) by omega]

/-- In particular one may keep either fixed target throughout. -/
theorem Switching.recursive_both (h : Switching Q R step N k y) :
    Recursive Q step N k y ∧ Recursive R step N k y := by
  obtain ⟨C, hy, hq, hr⟩ := switching_iff_exists_common.mp h
  exact ⟨(recursive_iff_exists_invariant Q step).mpr ⟨C, hy, hq⟩,
    (recursive_iff_exists_invariant R step).mpr ⟨C, hy, hr⟩⟩

end SafeAutonomyCBF.PACBF.Program
