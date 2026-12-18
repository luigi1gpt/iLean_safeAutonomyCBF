module

public import ILeanSafeAutonomyCBF.Feasibility.Invariant
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-!
# Common witnesses and a constructive version of Theorem 4.3

Positive parallel rows give a common witness, not a guarantee for any
choice in the second half-space. A fixed extremizer also gives an actual
controller. Its trajectory must exist on the specified time interval.
-/

public section

open Set

namespace SafeAutonomyCBF.ControlAffineSystem

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

variable {S : ControlAffineSystem E U} {b ψ : E → ℝ} {α αf αu : ℝ → ℝ}
  {lo u : U} {X : Set E} {x : E}

/-- The half-space argument of Theorem 4.3, without a box assumption.
If zero fails the first row, every feasible witness contributes a positive
control term and hence passes the second row as well. -/
theorem safeInputs_inter_of_parallel (hi : (S.safeInputs b α x).Nonempty)
    (hz : (0 : U) ∈ S.safeInputs ψ αu x)
    {γ : ℝ} (hγ : 0 < γ) (hg : S.lieG ψ x = γ • S.lieG b x) :
    (S.safeInputs b α x ∩ S.safeInputs ψ αu x).Nonempty := by
  by_cases h : 0 ≤ S.cbfValue b α x 0
  · exact ⟨0, ⟨hz.1, h⟩, hz⟩
  obtain ⟨u, hu, hk⟩ := hi
  refine ⟨u, ⟨hu, hk⟩, hu, ?_⟩
  have h₀ := hz.2
  simp only [cbfValue, map_zero, add_zero] at h h₀ hk
  have hp : 0 < S.lieG b x u := by linarith
  rw [cbfValue, hg, smul_apply, smul_eq_mul]
  linarith [mul_pos hγ hp]

/-- Concrete state-only hypotheses for (4.14) and (4.16). The gain for
the candidate is used separately. No implicit transfer of relative degree. -/
structure CandidateConditions (S : ControlAffineSystem E U) (b : E → ℝ)
    (α : ℝ → ℝ) (lo : U) (αf : ℝ → ℝ) (X : Set E) (ψ : E → ℝ) (γ : ℝ) : Prop where
  residual : ∀ x ∈ X, ∀ u, ψ x = S.feasibilityResidual b α lo αf x u
  degree : S.HasRelativeDegreeOn ψ X 1
  drift : ∀ x ∈ X, 0 ≤ S.lieF ψ x
  pos : 0 < γ
  parallel : ∀ x ∈ X, S.lieG ψ x = γ • S.lieG b x
  zero : (0 : U) ∈ S.inputs

variable {γ : ℝ}

/-- A degree-one candidate satisfying the conditions of Theorem 4.3. -/
theorem CandidateConditions.candidate (h : S.CandidateConditions b α lo αf X ψ γ) :
    S.IsCandidateOn b α lo αf X (fun x _ ↦ ψ x) :=
  ⟨h.residual, Or.inr ⟨ψ, rfl, h.degree⟩⟩

private theorem gain_nonneg (hu : ClassKOn αu (Ici 0)) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ αu r :=
  hu.zero ▸ hu.increasing.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hr) hr

/-- Static part of Theorem 4.3. The two level conditions are independent.
The same input witnesses K, U_s, the input bounds and K_F. -/
theorem CandidateConditions.common_input (h : S.CandidateConditions b α lo αf X ψ γ)
    (hc : S.IsFeasibilityCorner b X lo) (hx : x ∈ X)
    (hf : 0 ≤ S.feasibilityBarrier b α lo x) (hp : 0 ≤ ψ x)
    (hu : ClassKOn αu (Ici 0)) :
    ∃ u ∈ S.safeInputs b α x ∩ S.safeInputs ψ αu x,
      u ∈ S.safeInputs (S.feasibilityBarrier b α lo) αf x := by
  have hz : (0 : U) ∈ S.safeInputs ψ αu x := by
    refine ⟨h.zero, ?_⟩
    rw [cbfValue, map_zero, add_zero]
    exact add_nonneg (h.drift x hx) (gain_nonneg hu hp)
  obtain ⟨u, hk, hs⟩ := safeInputs_inter_of_parallel
    ((hc.feasible_iff hx).mpr hf) hz h.pos (h.parallel x hx)
  exact ⟨u, ⟨hk, hs⟩, hk.1, cbfValue_feasibilityBarrier_nonneg hk.2
    ((h.residual x hx u) ▸ hp)⟩

variable {a c : ℝ} {k : ℝ × E → U} {y : ℝ → E}

/-- For a selected controller enforcing both K and U_s, preserve the
candidate and feasibility levels on a given closed solution interval. -/
theorem CandidateConditions.preserve (h : S.CandidateConditions b α lo αf X ψ γ)
    (hc : S.IsFeasibilityCorner b X lo)
    (hy : IsSolutionOn (S.closedLoop k) y (Icc a c))
    (hX : ∀ t ∈ Icc a c, y t ∈ X)
    (hi : (S.safeInputs b α (y a)).Nonempty) (hp : 0 ≤ ψ (y a))
    (hs : ContDiff ℝ 1 (S.feasibilityBarrier b α lo)) (hd : ContDiff ℝ 1 ψ)
    (hn : ∀ r : ℝ, r < 0 → αf r ≤ 0) (hu : ∀ r : ℝ, r < 0 → αu r ≤ 0)
    (hsel : ∀ t ∈ Icc a c, k (t, y t) ∈ S.safeInputs b α (y t) ∩ S.safeInputs ψ αu (y t)) :
    ∀ t ∈ Icc a c, 0 ≤ ψ (y t) ∧ 0 ≤ S.feasibilityBarrier b α lo (y t) := by
  have he := hy.safe_of_cbf hd hu hp (fun t ht ↦ (hsel t ht).2.2)
  have hr := feasible_on_of_residual hc hy hX hi hs hn
    (fun t ht ↦ (hsel t ht).1.2) (fun t ht ↦ by
      rw [← h.residual _ (hX t ht)]; exact he t ht)
  exact fun t ht ↦ ⟨he t ht, hr t ht⟩

/-- If w' ≥ w whenever w is negative, the integrating factor exp(−t)
reduces the claim to the interval comparison lemma. -/
private theorem nonneg_of_rate {w v : ℝ → ℝ} (ha : 0 ≤ w a)
    (hd : ∀ t ∈ Icc a c, HasDerivWithinAt w (v t) (Icc a c) t)
    (hr : ∀ t ∈ Icc a c, w t < 0 → w t ≤ v t) :
    ∀ t ∈ Icc a c, 0 ≤ w t := by
  let f := fun t ↦ Real.exp (-t) * w t
  let d := fun t ↦ Real.exp (-t) * (-1) * w t + Real.exp (-t) * v t
  have hf (t) (ht : t ∈ Icc a c) : HasDerivWithinAt f (d t) (Icc a c) t := by
    simpa only [f, d, mul_comm, Pi.mul_def, Pi.neg_apply] using
      (((hasDerivAt_id' t).neg.exp).hasDerivWithinAt.mul (hd t ht))
  have hn (t) (ht : t ∈ Icc a c) (h : f t < 0) : 0 ≤ d t := by
    have ht' := hr t ht (neg_of_mul_neg_right h (Real.exp_pos _).le)
    dsimp only [d]
    linarith [mul_le_mul_of_nonneg_left ht' (Real.exp_pos (-t)).le]
  have hw := nonneg_of_deriv_nonneg_of_neg_on (y := f)
    (mul_nonneg (Real.exp_pos _).le ha) hf hn
  exact fun t ht ↦ nonneg_of_mul_nonneg_right (hw t ht) (Real.exp_pos _)

/-- Constructive version of Theorem 4.3. The fixed corner is a common
controller on a solution staying in X. We do not assume the safety row
along this path. At the corner, b_F' + αf(b_F) = b_F + ψ. -/
theorem CandidateConditions.corner_solution (h : S.CandidateConditions b α lo αf X ψ γ)
    (hc : S.IsFeasibilityCorner b X lo)
    (hy : IsSolutionOn (S.closedLoop fun _ ↦ lo) y (Icc a c))
    (hX : ∀ t ∈ Icc a c, y t ∈ X)
    (hi : 0 ≤ S.feasibilityBarrier b α lo (y a)) (hp : 0 ≤ ψ (y a))
    (hs : ∀ x ∈ X, DifferentiableAt ℝ (S.feasibilityBarrier b α lo) x)
    (hn : ∀ r : ℝ, r < 0 → αf r ≤ 0) (hu : ClassKOn αu (Ici 0)) :
    ∀ t ∈ Icc a c, 0 ≤ ψ (y t) ∧
      lo ∈ S.safeInputs b α (y t) ∩ S.safeInputs ψ αu (y t) ∧
      lo ∈ S.safeInputs (S.feasibilityBarrier b α lo) αf (y t) := by
  have hrate (t) (ht : t ∈ Icc a c) : 0 ≤ S.lieF ψ (y t) + S.lieG ψ (y t) lo := by
    have hg := hc.2 _ (hX t ht) 0 h.zero
    rw [map_zero] at hg
    rw [h.parallel _ (hX t ht), smul_apply, smul_eq_mul]
    exact add_nonneg (h.drift _ (hX t ht)) (mul_nonneg h.pos.le hg)
  have hψ : ∀ t ∈ Icc a c, 0 ≤ ψ (y t) :=
    nonneg_of_deriv_nonneg_of_neg_on (y := ψ ∘ y) hp
      (fun t ht ↦ hasDerivWithinAt_output hy ht (h.degree.smooth 0 (by decide) _ (hX t ht)))
      (fun t ht _ ↦ hrate t ht)
  let F := S.feasibilityBarrier b α lo
  have hF : ∀ t ∈ Icc a c, 0 ≤ F (y t) := by
    refine nonneg_of_rate (w := F ∘ y) hi
      (fun t ht ↦ hasDerivWithinAt_output hy ht (hs _ (hX t ht))) ?_
    intro t ht hneg
    have hr := hψ t ht
    rw [h.residual _ (hX t ht) lo, feasibilityResidual, sub_nonneg] at hr
    exact hr.trans (add_le_of_nonpos_right (hn _ hneg))
  intro t ht
  refine ⟨hψ t ht, ⟨⟨hc.1, hF t ht⟩, hc.1, add_nonneg (hrate t ht)
    (gain_nonneg hu (hψ t ht))⟩, hc.1, ?_⟩
  exact cbfValue_feasibilityBarrier_nonneg (hF t ht) (by
    rw [← h.residual _ (hX t ht)]; exact hψ t ht)

end SafeAutonomyCBF.ControlAffineSystem
