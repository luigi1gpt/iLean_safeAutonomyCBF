module

public import ILeanSafeAutonomyCBF.CBF.Interval
public import ILeanSafeAutonomyCBF.SampledData.IntervalSafety

set_option linter.style.header false

/-! # Safety from an actual barrier inequality under a zero-order hold

Only the left endpoint is assumed safe when checking a segment. A bound on
the loss of the barrier row is a separate hypothesis, not a consequence of
feasibility at the sample. The sign assumption concerns negative values of b. -/

public section

open Set

namespace SafeAutonomyCBF

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {S : ControlAffineSystem E U}
  {b : E → ℝ} {α : ℝ → ℝ}

namespace SampledData.IsHeldExecution

variable {τ : Schedule} {u : ℕ → U} {x : ℕ → ℝ → E} {I : Set ℝ}

/-- Enforce the row on each closed piece using that piece's own input at both ends. -/
theorem safe_of_cbf (hx : IsHeldExecution τ S u x) (hcov : τ.Covers I)
    (hb : ContDiff ℝ 1 b) (hα : ∀ r : ℝ, r < 0 → α r ≤ 0)
    (h₀ : x 0 (τ.tick 0) ∈ safeSet b)
    (hrow : ∀ n, x n (τ.tick n) ∈ safeSet b →
      ∀ t ∈ Icc (τ.tick n) (τ.tick (n + 1)), 0 ≤ S.cbfValue b α (x n t) (u n)) :
    ∀ t ∈ I, τ.stitch x t ∈ safeSet b :=
  hx.execution.safe_of_step hcov h₀ fun n hn ↦
    (hx.execution.solution n).safe_of_cbf hb hα hn (hrow n hn)

/-- A per-step reserve compensates a proven bound on the drop of the actual row.
The bound must hold before safety is inferred, even at a potentially unsafe state. -/
theorem safe_of_margin (hx : IsHeldExecution τ S u x) (hcov : τ.Covers I)
    (hb : ContDiff ℝ 1 b) (hα : ∀ r : ℝ, r < 0 → α r ≤ 0)
    (h₀ : x 0 (τ.tick 0) ∈ safeSet b) {L : ℕ → ℝ} (hL : ∀ n, 0 ≤ L n)
    (hmargin : ∀ n, x n (τ.tick n) ∈ safeSet b →
      L n * (τ.tick (n + 1) - τ.tick n) ≤ S.cbfValue b α (x n (τ.tick n)) (u n))
    (hdrop : ∀ n, x n (τ.tick n) ∈ safeSet b → ∀ t ∈ Icc (τ.tick n) (τ.tick (n + 1)),
      S.cbfValue b α (x n (τ.tick n)) (u n) - L n * (t - τ.tick n) ≤
        S.cbfValue b α (x n t) (u n)) :
    ∀ t ∈ I, τ.stitch x t ∈ safeSet b := by
  refine hx.safe_of_cbf hcov hb hα h₀ ?_
  intro n hn t ht
  have hm := (mul_le_mul_of_nonneg_left (sub_le_sub ht.2 (le_refl (τ.tick n))) (hL n)).trans
    (hmargin n hn)
  exact (sub_nonneg.mpr hm).trans (hdrop n hn t ht)

end SampledData.IsHeldExecution

end SafeAutonomyCBF
