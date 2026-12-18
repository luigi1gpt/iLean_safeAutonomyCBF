module

public import ILeanSafeAutonomyCBF.CBF.HalfOpen
public import ILeanSafeAutonomyCBF.Feasibility.HighOrderControl

set_option linter.style.header false

/-! # Feasibility from row values and from one-sided execution

For (4.14) and (4.26) the comparison proof needs only numerical rows.
Any fixed admissible reference input with a nonnegative initial margin
works. In contrast, a maximizing corner transfers pointwise feasibility
to a scalar margin before the endpoint, with no comparison hypothesis.
-/

public section

open Set

namespace SafeAutonomyCBF.ControlAffineSystem

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  {S : ControlAffineSystem E U} {b φ : E → ℝ} {α : ℕ → ℝ → ℝ} {n : ℕ}
  {β αf αu : ℝ → ℝ} {X : Set E} {lo : U} {a d γ : ℝ} {k : ℝ × E → U} {y : ℝ → E}

/-- A legal witness may vary with time. Only the margin at the fixed
corner needs a left limit. No domain membership at the switch is used. -/
theorem IsFeasibilityCorner.endpoint_of_nonempty_Ico
    (hc : S.IsFeasibilityCorner b X lo) (had : a < d)
    (hX : ∀ t ∈ Ico a d, y t ∈ X)
    (hl : ContinuousWithinAt (S.feasibilityBarrier b β lo ∘ y) (Ico a d) d)
    (hm : ∀ t ∈ Ico a d, (S.safeInputs b β (y t)).Nonempty) :
    0 ≤ S.feasibilityBarrier b β lo (y d) ∧ lo ∈ S.safeInputs b β (y d) := by
  have hd := nonneg_endpoint_of_Ico had hl
    (fun t ht ↦ (hc.feasible_iff (hX t ht)).mp (hm t ht))
  exact ⟨hd, hc.1, hd⟩

/-- Positive-order version of the left-limit argument. The terminal
input is exhibited, independently of which control is applied next. -/
theorem IsFeasibilityCorner.high_endpoint_of_nonempty_Ico
    (hc : S.IsFeasibilityCorner (S.autonomousPsi b α n) X lo) (had : a < d)
    (hX : ∀ t ∈ Ico a d, y t ∈ X)
    (hl : ContinuousWithinAt (S.highFeasibilityBarrier b α n lo ∘ y) (Ico a d) d)
    (hm : ∀ t ∈ Ico a d, (S.hocbfInputs (b ∘ Prod.snd) α (n + 1) (t, y t)).Nonempty) :
    0 ≤ S.highFeasibilityBarrier b α n lo (y d) ∧
      lo ∈ S.hocbfInputs (b ∘ Prod.snd) α (n + 1) (d, y d) := by
  simp only [hocbfInputs_eq_safeInputs_last] at hm ⊢
  exact hc.endpoint_of_nonempty_Ico had hX hl hm

/-- Numerical rows need no membership premise on the control driving
the ODE. Comparison recovers a specified admissible witness on [a,d]. -/
theorem barrier_of_values_Ico (hlo : lo ∈ S.inputs)
    (hy : IsSolutionOn (S.closedLoop k) y (Ico a d))
    (hl : ContinuousWithinAt y (Ico a d) d)
    (hi : 0 ≤ S.feasibilityBarrier b β lo (y a))
    (hs : ContDiff ℝ 1 (S.feasibilityBarrier b β lo))
    (hn : ∀ r : ℝ, r < 0 → αf r ≤ 0)
    (hh : ∀ t ∈ Ico a d, 0 ≤ S.cbfValue b β (y t) (k (t, y t)))
    (hr : ∀ t ∈ Ico a d, 0 ≤ S.feasibilityResidual b β lo αf (y t) (k (t, y t))) :
    ∀ t ∈ Icc a d, 0 ≤ S.feasibilityBarrier b β lo (y t) ∧ lo ∈ S.safeInputs b β (y t) := by
  intro t ht
  have hv := hy.safe_of_cbf_Ico hl hs hn hi
    (fun s h ↦ cbfValue_feasibilityBarrier_nonneg (hh s h) (hr s h)) t ht
  exact ⟨hv, hlo, hv⟩

/-- Apply (4.26) along the solution, using only values of the two
rows before the switch. No derivative or input at d is required. -/
theorem highBarrier_of_values_Ico (hlo : lo ∈ S.inputs)
    (hy : IsSolutionOn (S.closedLoop k) y (Ico a d))
    (hl : ContinuousWithinAt y (Ico a d) d)
    (hi : 0 ≤ S.highFeasibilityBarrier b α n lo (y a))
    (hs : ContDiff ℝ 1 (S.highFeasibilityBarrier b α n lo))
    (hn : ∀ r : ℝ, r < 0 → αf r ≤ 0)
    (hh : ∀ t ∈ Ico a d, 0 ≤ S.hocbfValue (b ∘ Prod.snd) α (n + 1) (t, y t) (k (t, y t)))
    (hr : ∀ t ∈ Ico a d, 0 ≤ S.highFeasibilityResidual b α n lo αf (y t) (k (t, y t))) :
    ∀ t ∈ Icc a d, 0 ≤ S.highFeasibilityBarrier b α n lo (y t) ∧
      lo ∈ S.hocbfInputs (b ∘ Prod.snd) α (n + 1) (t, y t) := by
  simp only [hocbfInputs_eq_safeInputs_last, hocbfValue_eq_cbfValue_last] at hh ⊢
  exact barrier_of_values_Ico hlo hy hl hi hs hn hh hr

/-- Closed-interval version of the numerical high-order result. The
solution supplies the left limit whenever the interval is nonempty. -/
theorem highBarrier_of_values (hlo : lo ∈ S.inputs)
    (hy : IsSolutionOn (S.closedLoop k) y (Icc a d))
    (hi : 0 ≤ S.highFeasibilityBarrier b α n lo (y a))
    (hs : ContDiff ℝ 1 (S.highFeasibilityBarrier b α n lo))
    (hn : ∀ r : ℝ, r < 0 → αf r ≤ 0)
    (hh : ∀ t ∈ Icc a d, 0 ≤ S.hocbfValue (b ∘ Prod.snd) α (n + 1) (t, y t) (k (t, y t)))
    (hr : ∀ t ∈ Icc a d, 0 ≤ S.highFeasibilityResidual b α n lo αf (y t) (k (t, y t))) :
    ∀ t ∈ Icc a d, 0 ≤ S.highFeasibilityBarrier b α n lo (y t) ∧
      lo ∈ S.hocbfInputs (b ∘ Prod.snd) α (n + 1) (t, y t) := by
  intro t ht
  have hd := hy d (right_mem_Icc.mpr (ht.1.trans ht.2))
  exact highBarrier_of_values_Ico hlo (hy.mono Ico_subset_Icc_self)
    (hd.continuousWithinAt.mono Ico_subset_Icc_self) hi hs hn
    (fun s h ↦ hh s (Ico_subset_Icc_self h)) (fun s h ↦ hr s (Ico_subset_Icc_self h)) t ht

/-- First compare the candidate, then use it as the residual for
comparison of the margin. Only the residual identity on this path is used. -/
theorem preserve_of_values_Ico (hlo : lo ∈ S.inputs)
    (hy : IsSolutionOn (S.closedLoop k) y (Ico a d))
    (hl : ContinuousWithinAt y (Ico a d) d)
    (hr : ∀ t ∈ Ico a d, φ (y t) = S.feasibilityResidual b β lo αf (y t) (k (t, y t)))
    (hi : 0 ≤ S.feasibilityBarrier b β lo (y a)) (hp : 0 ≤ φ (y a))
    (hs : ContDiff ℝ 1 (S.feasibilityBarrier b β lo)) (hd : ContDiff ℝ 1 φ)
    (hn : ∀ r : ℝ, r < 0 → αf r ≤ 0) (hu : ∀ r : ℝ, r < 0 → αu r ≤ 0)
    (hh : ∀ t ∈ Ico a d, 0 ≤ S.cbfValue b β (y t) (k (t, y t)))
    (hpRow : ∀ t ∈ Ico a d, 0 ≤ S.cbfValue φ αu (y t) (k (t, y t))) :
    ∀ t ∈ Icc a d, 0 ≤ φ (y t) ∧ 0 ≤ S.feasibilityBarrier b β lo (y t) ∧
      lo ∈ S.safeInputs b β (y t) := by
  have hφ := hy.safe_of_cbf_Ico hl hd hu hp hpRow
  have hB := barrier_of_values_Ico hlo hy hl hi hs hn hh (fun t ht ↦
    (hr t ht) ▸ hφ t (Ico_subset_Icc_self ht))
  exact fun t ht ↦ ⟨hφ t ht, hB t ht⟩

/-- State-only branch for positive order. Both candidate and margin
extend to the switch, and the fixed witness passes the original row. -/
theorem CandidateConditions.high_preserve_of_values_Ico
    (h : S.CandidateConditions (S.autonomousPsi b α n) (α n) lo αf X φ γ)
    (hlo : lo ∈ S.inputs)
    (hy : IsSolutionOn (S.closedLoop k) y (Ico a d))
    (hl : ContinuousWithinAt y (Ico a d) d) (hX : ∀ t ∈ Ico a d, y t ∈ X)
    (hi : 0 ≤ S.highFeasibilityBarrier b α n lo (y a)) (hp : 0 ≤ φ (y a))
    (hs : ContDiff ℝ 1 (S.highFeasibilityBarrier b α n lo)) (hd : ContDiff ℝ 1 φ)
    (hn : ∀ r : ℝ, r < 0 → αf r ≤ 0) (hu : ∀ r : ℝ, r < 0 → αu r ≤ 0)
    (hh : ∀ t ∈ Ico a d, 0 ≤ S.hocbfValue (b ∘ Prod.snd) α (n + 1) (t, y t) (k (t, y t)))
    (hpRow : ∀ t ∈ Ico a d, 0 ≤ S.cbfValue φ αu (y t) (k (t, y t))) :
    ∀ t ∈ Icc a d, 0 ≤ φ (y t) ∧ 0 ≤ S.highFeasibilityBarrier b α n lo (y t) ∧
      lo ∈ S.hocbfInputs (b ∘ Prod.snd) α (n + 1) (t, y t) := by
  simp only [hocbfInputs_eq_safeInputs_last, hocbfValue_eq_cbfValue_last] at hh ⊢
  exact preserve_of_values_Ico hlo hy hl (fun t ht ↦ h.residual _ (hX t ht) _)
    hi hp hs hd hn hu hh hpRow

end SafeAutonomyCBF.ControlAffineSystem
