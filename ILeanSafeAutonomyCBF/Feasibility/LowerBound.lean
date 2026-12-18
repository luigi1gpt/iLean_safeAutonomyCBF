module

public import ILeanSafeAutonomyCBF.Feasibility.HighOrder

set_option linter.style.header false

/-! # Smooth lower bounds across changes of sign in (4.18)–(4.21)

A witness for the original row may depend on the state. Only the scalar
lower bound is differentiated, along the solution driven by the actual
control. No selection of maximizers is needed.
-/

public section

open Set

namespace SafeAutonomyCBF.ControlAffineSystem

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- A pointwise lower bound on the attainable row value. The witness must
respect the original input set. Smoothness is only needed for propagation. -/
structure HasFeasibilityLowerBound (S : ControlAffineSystem E U) (b : E → ℝ)
    (α : ℝ → ℝ) (X : Set E) (L : E → ℝ) (σ : ℝ) : Prop where
  nonneg : 0 ≤ σ
  witness : ∀ z ∈ X, ∃ u ∈ S.inputs, σ * L z ≤ S.cbfValue b α z u

variable {S : ControlAffineSystem E U} {b L : E → ℝ} {α β : ℝ → ℝ}
  {X : Set E} {σ : ℝ} {lo : U} {x : E}
  {k : ℝ × E → U} {y : ℝ → E} {a d : ℝ} {γ : ℕ → ℝ → ℝ} {n : ℕ}

/-- Any fixed legal reference suffices if it dominates the proposed bound. -/
theorem HasFeasibilityLowerBound.of_input (hu : lo ∈ S.inputs) (hσ : 0 ≤ σ)
    (hL : ∀ z ∈ X, σ * L z ≤ S.feasibilityBarrier b α lo z) :
    S.HasFeasibilityLowerBound b α X L σ :=
  ⟨hσ, fun z hz ↦ ⟨lo, hu, hL z hz⟩⟩

/-- With a uniform maximizer the old scaled inequality is also necessary. -/
theorem IsFeasibilityCorner.lowerBound_iff (hc : S.IsFeasibilityCorner b X lo) :
    S.HasFeasibilityLowerBound b α X L σ ↔
      0 ≤ σ ∧ ∀ z ∈ X, σ * L z ≤ S.feasibilityBarrier b α lo z := by
  constructor
  · intro h
    refine ⟨h.nonneg, fun z hz ↦ ?_⟩
    obtain ⟨u, hu, hrow⟩ := h.witness z hz
    exact hrow.trans (add_le_add_left (add_le_add_right (hc.2 z hz u hu) _) _)
  · exact fun h ↦ .of_input hc.1 h.1 h.2

/-- Zero scaling already assumes feasibility everywhere on the domain. -/
theorem HasFeasibilityLowerBound.zero_iff :
    S.HasFeasibilityLowerBound b α X L 0 ↔ ∀ z ∈ X, (S.safeInputs b α z).Nonempty := by
  constructor
  · intro h z hz
    obtain ⟨u, hu, hrow⟩ := h.witness z hz
    rw [zero_mul] at hrow
    exact ⟨u, hu, hrow⟩
  · intro h
    refine ⟨le_rfl, fun z hz ↦ ?_⟩
    obtain ⟨u, hu, hrow⟩ := h z hz
    exact ⟨u, hu, by rw [zero_mul]; exact hrow⟩

/-- On a nonempty compact input set one may work directly with the exact
margin, even at a nonsmooth switch of maximizing inputs. -/
theorem HasFeasibilityLowerBound.compact_iff (hc : IsCompact S.inputs)
    (hne : S.inputs.Nonempty) :
    S.HasFeasibilityLowerBound b α X L σ ↔
      0 ≤ σ ∧ ∀ z ∈ X, σ * L z ≤ (S.cbfRow b α z).margin S.inputs := by
  have eq (z : E) (u : U) : (S.cbfRow b α z).slack u = S.cbfValue b α z u := by
    simp only [AffineConstraint.slack, cbfRow, neg_apply,
      sub_neg_eq_add, cbfValue, add_right_comm]
  simp only [AffineConstraint.le_margin_iff _ hc hne, eq]
  exact ⟨fun h ↦ ⟨h.nonneg, h.witness⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- The same certificate tests the actual recursive last row at every time. -/
theorem HasFeasibilityLowerBound.high_iff (t : ℝ) :
    S.HasFeasibilityLowerBound (S.autonomousPsi b γ n) (γ n) X L σ ↔
      0 ≤ σ ∧ ∀ z ∈ X, ∃ u ∈ S.inputs,
        σ * L z ≤ S.hocbfValue (b ∘ Prod.snd) γ (n + 1) (t, z) u := by
  simp only [hocbfValue_eq_cbfValue_last]
  exact ⟨fun h ↦ ⟨h.nonneg, h.witness⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- At a nonnegative level a legal witness satisfies the original row. -/
theorem HasFeasibilityLowerBound.feasible (h : S.HasFeasibilityLowerBound b α X L σ)
    (hx : x ∈ X) (hl : 0 ≤ L x) : (S.safeInputs b α x).Nonempty := by
  obtain ⟨u, hu, hrow⟩ := h.witness x hx
  exact ⟨u, hu, (mul_nonneg h.nonneg hl).trans hrow⟩

/-- Local form. Ambient differentiability at the visited states suffices.
The auxiliary row need only rule out decrease at negative levels. -/
theorem HasFeasibilityLowerBound.along_of_differentiable
    (h : S.HasFeasibilityLowerBound b α X L σ)
    (hy : IsSolutionOn (S.closedLoop k) y (Icc a d)) (hX : ∀ t ∈ Icc a d, y t ∈ X)
    (hi : 0 ≤ L (y a)) (hd : ∀ t ∈ Icc a d, DifferentiableAt ℝ L (y t))
    (hn : ∀ r : ℝ, r < 0 → β r ≤ 0)
    (hr : ∀ t ∈ Icc a d, L (y t) < 0 → 0 ≤ S.cbfValue L β (y t) (k (t, y t))) :
    ∀ t ∈ Icc a d, 0 ≤ L (y t) ∧ (S.safeInputs b α (y t)).Nonempty := by
  have hl : ∀ t ∈ Icc a d, 0 ≤ L (y t) := by
    refine nonneg_of_deriv_nonneg_of_neg_on (y := L ∘ y) hi
      (fun t ht ↦ hasDerivWithinAt_output hy ht (hd t ht)) ?_
    intro t ht hneg
    exact (hr t ht hneg).trans (add_le_of_nonpos_right (hn _ hneg))
  exact fun t ht ↦ ⟨hl t ht, h.feasible (hX t ht) (hl t ht)⟩

/-- Smooth comparison on the actual solution preserves pointwise feasibility.
This says nothing about which witness is applied by the controller. -/
theorem HasFeasibilityLowerBound.along (h : S.HasFeasibilityLowerBound b α X L σ)
    (hy : IsSolutionOn (S.closedLoop k) y (Icc a d)) (hX : ∀ t ∈ Icc a d, y t ∈ X)
    (hi : 0 ≤ L (y a)) (hs : ContDiff ℝ 1 L) (hn : ∀ r : ℝ, r < 0 → β r ≤ 0)
    (hr : ∀ t ∈ Icc a d, 0 ≤ S.cbfValue L β (y t) (k (t, y t))) :
    ∀ t ∈ Icc a d, 0 ≤ L (y t) ∧ (S.safeInputs b α (y t)).Nonempty :=
  h.along_of_differentiable hy hX hi (fun t _ ↦ hs.differentiable one_ne_zero (y t))
    hn (fun t ht _ ↦ hr t ht)

/-- Autonomous last-row version for any positive order, including one. -/
theorem HasFeasibilityLowerBound.high_along
    (h : S.HasFeasibilityLowerBound (S.autonomousPsi b γ n) (γ n) X L σ)
    (hy : IsSolutionOn (S.closedLoop k) y (Icc a d)) (hX : ∀ t ∈ Icc a d, y t ∈ X)
    (hi : 0 ≤ L (y a)) (hs : ContDiff ℝ 1 L) (hn : ∀ r : ℝ, r < 0 → β r ≤ 0)
    (hr : ∀ t ∈ Icc a d, 0 ≤ S.cbfValue L β (y t) (k (t, y t))) :
    ∀ t ∈ Icc a d, 0 ≤ L (y t) ∧
      (S.hocbfInputs (b ∘ Prod.snd) γ (n + 1) (t, y t)).Nonempty := by
  intro t ht
  rw [hocbfInputs_eq_safeInputs_last]
  exact h.along hy hX hi hs hn hr t ht

end SafeAutonomyCBF.ControlAffineSystem
