module

public import ILeanSafeAutonomyCBF.Feasibility.HighOrder
public import ILeanSafeAutonomyCBF.Feasibility.Candidate
public import ILeanSafeAutonomyCBF.HOCBF.AlongSolution
public import ILeanSafeAutonomyCBF.HOCBF.OutputSafety

set_option linter.style.header false

/-! # Corrected versions of Theorems 4.4 and 4.5

Separate existence of a hard-row witness, enforcement by a given feedback,
and invariance of the earlier levels. Every result uses order n + 1.
-/

public section

open Set

namespace SafeAutonomyCBF.ControlAffineSystem

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

variable {S : ControlAffineSystem E U} {b φ : E → ℝ} {α : ℕ → ℝ → ℝ}
  {αf αu : ℝ → ℝ} {n : ℕ} {X : Set E} {x : E} {lo u : U} {a t : ℝ}
variable {d γ : ℝ} {k : ℝ × E → U} {y : ℝ → E}

/-- Theorem 4.4 for a given solution. Only the auxiliary row (4.25)
is required of the controller. The conclusion concerns existence. -/
theorem hocbfInputs_nonempty_on_of_highBarrier
    (hc : S.IsFeasibilityCorner (S.autonomousPsi b α n) X lo)
    (hy : IsSolutionOn (S.closedLoop k) y (Icc a d)) (hX : ∀ t ∈ Icc a d, y t ∈ X)
    (hi : (S.hocbfInputs (b ∘ Prod.snd) α (n + 1) (a, y a)).Nonempty)
    (hs : ContDiff ℝ 1 (S.highFeasibilityBarrier b α n lo))
    (hn : ∀ r : ℝ, r < 0 → αf r ≤ 0)
    (hr : ∀ t ∈ Icc a d,
      0 ≤ S.cbfValue (S.highFeasibilityBarrier b α n lo) αf (y t) (k (t, y t))) :
    ∀ t ∈ Icc a d, (S.hocbfInputs (b ∘ Prod.snd) α (n + 1) (t, y t)).Nonempty := by
  simp only [hocbfInputs_eq_safeInputs_last] at hi ⊢
  exact safeInputs_nonempty_on_of_feasibilityBarrier hc hy hX hi hs hn hr

/-- Direct branch of (4.26). A common control keeps the feasibility
level nonnegative, even when the level has no relative degree. -/
theorem highBarrier_on_of_residual
    (hc : S.IsFeasibilityCorner (S.autonomousPsi b α n) X lo)
    (hy : IsSolutionOn (S.closedLoop k) y (Icc a d)) (hX : ∀ t ∈ Icc a d, y t ∈ X)
    (hi : (S.hocbfInputs (b ∘ Prod.snd) α (n + 1) (a, y a)).Nonempty)
    (hs : ContDiff ℝ 1 (S.highFeasibilityBarrier b α n lo))
    (hn : ∀ r : ℝ, r < 0 → αf r ≤ 0)
    (hh : ∀ t ∈ Icc a d, k (t, y t) ∈ S.hocbfInputs (b ∘ Prod.snd) α (n + 1) (t, y t))
    (hr : ∀ t ∈ Icc a d, 0 ≤ S.highFeasibilityResidual b α n lo αf (y t) (k (t, y t))) :
    ∀ t ∈ Icc a d, 0 ≤ S.highFeasibilityBarrier b α n lo (y t) := by
  have hf := hocbfInputs_nonempty_on_of_highBarrier hc hy hX hi hs hn
    (fun t ht ↦ by
      rw [← hocbfValue_add_highResidual (t := t)]
      exact add_nonneg (hh t ht).2 (hr t ht))
  exact fun t ht ↦ (hc.high_iff (hX t ht) t).mp (hf t ht)

/-- Convert the alignment in Theorem 4.5 to the coefficient of the
actual last level. This uses the structural chain, not an assumed supremum. -/
theorem highCandidate_of_parallel (hc : S.HasHOCBFChain (b ∘ Prod.snd) α (n + 1) a)
    (hr : ∀ x ∈ X, ∀ u, φ x = S.highFeasibilityResidual b α n lo αf x u)
    (hd : S.HasRelativeDegreeOn φ X 1) (hf : ∀ x ∈ X, 0 ≤ S.lieF φ x)
    (hγ : 0 < γ) (hg : ∀ x ∈ X, S.lieG φ x = γ • S.lieG (S.iteratedLieF b n) x)
    (hz : (0 : U) ∈ S.inputs) :
    S.CandidateConditions (S.autonomousPsi b α n) (α n) lo αf X φ γ := by
  refine ⟨hr, hd, hf, hγ, ?_, hz⟩
  intro x hx
  rw [hc.lieG_last]
  exact hg x hx

/-- The static conclusion of Theorem 4.5. A single physical input passes
the HOCBF, the candidate and the auxiliary feasibility row. -/
theorem CandidateConditions.high_common_input
    (h : S.CandidateConditions (S.autonomousPsi b α n) (α n) lo αf X φ γ)
    (hc : S.IsFeasibilityCorner (S.autonomousPsi b α n) X lo) (hx : x ∈ X)
    (hi : 0 ≤ S.highFeasibilityBarrier b α n lo x) (hp : 0 ≤ φ x)
    (hu : ClassKOn αu (Ici 0)) (t : ℝ) :
    ∃ u ∈ S.hocbfInputs (b ∘ Prod.snd) α (n + 1) (t, x) ∩ S.safeInputs φ αu x,
      u ∈ S.safeInputs (S.highFeasibilityBarrier b α n lo) αf x := by
  rw [hocbfInputs_eq_safeInputs_last]
  exact h.common_input hc hx hi hp hu

/-- Corrected universal reading of Theorem 4.5: the actual controller
enforces both the original high-order row and the candidate inequality. -/
theorem CandidateConditions.high_preserve
    (h : S.CandidateConditions (S.autonomousPsi b α n) (α n) lo αf X φ γ)
    (hc : S.IsFeasibilityCorner (S.autonomousPsi b α n) X lo)
    (hy : IsSolutionOn (S.closedLoop k) y (Icc a d)) (hX : ∀ t ∈ Icc a d, y t ∈ X)
    (hi : (S.hocbfInputs (b ∘ Prod.snd) α (n + 1) (a, y a)).Nonempty)
    (hp : 0 ≤ φ (y a)) (hs : ContDiff ℝ 1 (S.highFeasibilityBarrier b α n lo))
    (hd : ContDiff ℝ 1 φ)
    (hn : ∀ r : ℝ, r < 0 → αf r ≤ 0) (hu : ∀ r : ℝ, r < 0 → αu r ≤ 0)
    (hsel : ∀ t ∈ Icc a d, k (t, y t) ∈ S.hocbfInputs (b ∘ Prod.snd) α (n + 1) (t, y t) ∩
      S.safeInputs φ αu (y t)) :
    ∀ t ∈ Icc a d, 0 ≤ φ (y t) ∧ 0 ≤ S.highFeasibilityBarrier b α n lo (y t) := by
  simp only [hocbfInputs_eq_safeInputs_last] at hi hsel
  exact h.preserve hc hy hX hi hp hs hd hn hu hsel

/-- A constructive form of Theorem 4.5. No hard row is assumed along
the path. The initial levels and the corner dynamics suffice. -/
theorem CandidateConditions.high_corner_solution
    (h : S.CandidateConditions (S.autonomousPsi b α n) (α n) lo αf X φ γ)
    (hc : S.IsFeasibilityCorner (S.autonomousPsi b α n) X lo)
    (hy : IsSolutionOn (S.closedLoop fun _ ↦ lo) y (Icc a d))
    (hX : ∀ t ∈ Icc a d, y t ∈ X)
    (hi : 0 ≤ S.highFeasibilityBarrier b α n lo (y a)) (hp : 0 ≤ φ (y a))
    (hs : ∀ x ∈ X, DifferentiableAt ℝ (S.highFeasibilityBarrier b α n lo) x)
    (hn : ∀ r : ℝ, r < 0 → αf r ≤ 0) (hu : ClassKOn αu (Ici 0)) :
    ∀ t ∈ Icc a d, 0 ≤ φ (y t) ∧
      lo ∈ S.hocbfInputs (b ∘ Prod.snd) α (n + 1) (t, y t) ∩ S.safeInputs φ αu (y t) ∧
      lo ∈ S.safeInputs (S.highFeasibilityBarrier b α n lo) αf (y t) := by
  simp only [hocbfInputs_eq_safeInputs_last]
  exact h.corner_solution hc hy hX hi hp hs hn hu

/-- Preserve the entire high-order intersection and extract physical
safety for an actually enforced row, without assuming a feasible row
at all other states of the high-order region. -/
theorem HasHOCBFChain.region_and_output_on
    {c : ℝ × E → ℝ} (h : S.HasHOCBFChain c α (n + 1) a)
    (hy : IsSolutionOn (S.closedLoop k) y (Icc a d))
    (hi : y a ∈ S.hocbfRegion c α (n + 1) a)
    (hs : ∀ i < n + 1, ∀ r < (0 : ℝ), α i r ≤ 0)
    (hr : ∀ t ∈ Icc a d, k (t, y t) ∈ S.hocbfInputs c α (n + 1) (t, y t)) :
    ∀ t ∈ Icc a d, y t ∈ S.hocbfRegion c α (n + 1) t ∧ 0 ≤ c (t, y t) := by
  have hm := hocbf_mem_on_of_sign hy hi (fun i hi t ht ↦ h.regular i hi t ht.1 _)
    (fun i hi t ht ↦ h.lower i hi t ht.1 _) hs hr
  exact fun t ht ↦ ⟨hm t ht, hocbf_nonneg_of_mem (Nat.succ_pos n) (hm t ht)⟩

end SafeAutonomyCBF.ControlAffineSystem
