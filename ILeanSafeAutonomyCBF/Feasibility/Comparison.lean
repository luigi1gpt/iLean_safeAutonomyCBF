module

public import ILeanSafeAutonomyCBF.Feasibility.HighOrderControl

set_option linter.style.header false

/-! # Conservative auxiliary levels for high-order feasibility

In Example 4.4 the normalized auxiliary level L is not the exact maximum
of the last row H. At a fixed maximizing input lo it satisfies σ L ≤ H(lo).
The residual is taken after normalization. No derivative of the difference
between the exact and conservative levels is assumed.
-/

public section

open Set

namespace SafeAutonomyCBF.ControlAffineSystem

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  {S : ControlAffineSystem E U} {b L φ : E → ℝ} {α : ℕ → ℝ → ℝ} {n : ℕ}
  {lo : U} {σ : ℝ} {X : Set E} {x : E} {αu : ℝ → ℝ}
  {a d : ℝ} {k : ℝ × E → U} {y : ℝ → E}

/-- A scaled lower bound suffices in the along-solution part of Theorem 4.4.
The initial condition is imposed on the lower bound itself. -/
theorem hocbfInputs_nonempty_on_of_lower_bound
    (hc : S.IsFeasibilityCorner (S.autonomousPsi b α n) X lo)
    (hσ : 0 ≤ σ) (hb : ∀ z ∈ X, σ * L z ≤ S.highFeasibilityBarrier b α n lo z)
    (hy : IsSolutionOn (S.closedLoop k) y (Icc a d)) (hX : ∀ t ∈ Icc a d, y t ∈ X)
    (hi : 0 ≤ L (y a)) (hs : ContDiff ℝ 1 L)
    {β : ℝ → ℝ} (hn : ∀ r : ℝ, r < 0 → β r ≤ 0)
    (hr : ∀ t ∈ Icc a d, 0 ≤ S.cbfValue L β (y t) (k (t, y t))) :
    ∀ t ∈ Icc a d, (S.hocbfInputs (b ∘ Prod.snd) α (n + 1) (t, y t)).Nonempty := by
  intro t ht
  have hl : 0 ≤ L (y t) := hy.safe_of_cbf hs hn hi hr t ht
  exact (hc.high_iff (hX t ht) t).mpr ((mul_nonneg hσ hl).trans (hb _ (hX t ht)))

/-- The normalized residual identity and the scaled lower bound play
different roles. The candidate need only be nondecreasing at the corner. -/
structure HighFeasibilityComparison (S : ControlAffineSystem E U)
    (b : E → ℝ) (α : ℕ → ℝ → ℝ) (n : ℕ) (lo : U) (X : Set E)
    (L φ : E → ℝ) (σ : ℝ) : Prop where
  corner : S.IsFeasibilityCorner (S.autonomousPsi b α n) X lo
  pos : 0 < σ
  lower : ∀ z ∈ X, σ * L z ≤ S.highFeasibilityBarrier b α n lo z
  row : ∀ z ∈ X, ∀ u, S.cbfValue L (fun s ↦ σ * s) z u =
    S.cbfValue (S.autonomousPsi b α n) (α n) z u + φ z
  rate : ∀ z ∈ X, 0 ≤ S.lieF φ z + S.lieG φ z lo

namespace HighFeasibilityComparison

variable (h : S.HighFeasibilityComparison b α n lo X L φ σ)
include h

/-- At a state with nonnegative maximum and candidate, one can actually
select the maximizing control. Positivity of L is not required here. -/
theorem corner_mem (hx : x ∈ X) (hi : 0 ≤ S.highFeasibilityBarrier b α n lo x)
    (hp : 0 ≤ φ x) (hu : ClassKOn αu (Ici 0)) (t : ℝ) :
    lo ∈ S.hocbfInputs (b ∘ Prod.snd) α (n + 1) (t, x) ∩ S.safeInputs φ αu x ∧
      lo ∈ S.safeInputs L (fun s ↦ σ * s) x := by
  have hg : 0 ≤ αu (φ x) :=
    hu.zero ▸ hu.increasing.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hp) hp
  refine ⟨⟨⟨h.corner.1, ?_⟩, h.corner.1, add_nonneg (h.rate x hx) hg⟩, h.corner.1, ?_⟩
  · rw [hocbfValue_eq_cbfValue_last]
    exact hi
  · rw [h.row x hx]
    exact add_nonneg hi hp

/-- Under the speed-like condition the exact margin still decides
joint feasibility. The maximizing input itself is a common witness. -/
theorem common_iff (hx : x ∈ X) (hp : 0 ≤ φ x) (hu : ClassKOn αu (Ici 0)) (t : ℝ) :
    0 ≤ S.highFeasibilityBarrier b α n lo x ↔
      ∃ u ∈ S.hocbfInputs (b ∘ Prod.snd) α (n + 1) (t, x) ∩ S.safeInputs φ αu x,
        u ∈ S.safeInputs L (fun s ↦ σ * s) x := by
  constructor
  · exact fun hi ↦ ⟨lo, h.corner_mem hx hi hp hu t⟩
  · rintro ⟨u, hu', _⟩
    exact (h.corner.high_iff hx t).mp ⟨u, hu'.1⟩

/-- When the selected input enforces both hard rows, the normalized
auxiliary row follows. No exact-residual assumption on the maximum. -/
theorem preserve (hy : IsSolutionOn (S.closedLoop k) y (Icc a d))
    (hX : ∀ t ∈ Icc a d, y t ∈ X) (hi : 0 ≤ L (y a)) (hp : 0 ≤ φ (y a))
    (hs : ContDiff ℝ 1 L) (hd : ContDiff ℝ 1 φ)
    (hn : ∀ r : ℝ, r < 0 → αu r ≤ 0)
    (hr : ∀ t ∈ Icc a d, k (t, y t) ∈ S.hocbfInputs (b ∘ Prod.snd) α (n + 1) (t, y t) ∩
      S.safeInputs φ αu (y t)) :
    ∀ t ∈ Icc a d, 0 ≤ φ (y t) ∧ 0 ≤ L (y t) ∧
      k (t, y t) ∈ S.safeInputs L (fun s ↦ σ * s) (y t) := by
  have he := hy.safe_of_cbf hd hn hp (fun t ht ↦ (hr t ht).2.2)
  have hf (t) (ht : t ∈ Icc a d) :
      0 ≤ S.cbfValue L (fun s ↦ σ * s) (y t) (k (t, y t)) := by
    rw [h.row _ (hX t ht), ← hocbfValue_eq_cbfValue_last _ _ _ _ t]
    exact add_nonneg (hr t ht).1.2 (he t ht)
  have hl := hy.safe_of_cbf hs
    (fun _ hn ↦ mul_nonpos_of_nonneg_of_nonpos h.pos.le hn.le) hi hf
  exact fun t ht ↦ ⟨he t ht, hl t ht, (hr t ht).1.1, hf t ht⟩

/-- At the maximizing input L' = H(lo) - σ L + φ ≥ 0 once φ ≥ 0.
This constructs all three rows on a given corner solution. -/
theorem corner_solution (hy : IsSolutionOn (S.closedLoop fun _ ↦ lo) y (Icc a d))
    (hX : ∀ t ∈ Icc a d, y t ∈ X) (hi : 0 ≤ L (y a)) (hp : 0 ≤ φ (y a))
    (hs : ∀ z ∈ X, DifferentiableAt ℝ L z) (hd : ∀ z ∈ X, DifferentiableAt ℝ φ z)
    (hu : ClassKOn αu (Ici 0)) :
    ∀ t ∈ Icc a d, 0 ≤ φ (y t) ∧ 0 ≤ L (y t) ∧
      lo ∈ S.hocbfInputs (b ∘ Prod.snd) α (n + 1) (t, y t) ∩ S.safeInputs φ αu (y t) ∧
      lo ∈ S.safeInputs L (fun s ↦ σ * s) (y t) := by
  have hφ : ∀ t ∈ Icc a d, 0 ≤ φ (y t) :=
    nonneg_of_deriv_nonneg_of_neg_on (y := φ ∘ y) hp
      (fun t ht ↦ hasDerivWithinAt_output hy ht (hd _ (hX t ht)))
      (fun t ht _ ↦ h.rate _ (hX t ht))
  have hL : ∀ t ∈ Icc a d, 0 ≤ L (y t) := by
    refine nonneg_of_deriv_nonneg_of_neg_on (y := L ∘ y) hi
      (fun t ht ↦ hasDerivWithinAt_output hy ht (hs _ (hX t ht))) ?_
    intro t ht _
    have hr := h.row _ (hX t ht) lo
    rw [cbfValue] at hr
    exact le_of_add_le_add_right (hr.trans_ge
      (by rw [zero_add]; exact (h.lower _ (hX t ht)).trans (le_add_of_nonneg_right (hφ t ht))))
  intro t ht
  have hh := (mul_nonneg h.pos.le (hL t ht)).trans (h.lower _ (hX t ht))
  exact ⟨hφ t ht, hL t ht, h.corner_mem (hX t ht) hh (hφ t ht) hu t⟩

end HighFeasibilityComparison

end SafeAutonomyCBF.ControlAffineSystem
