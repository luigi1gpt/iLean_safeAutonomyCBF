module

import ILeanSafeAutonomyCBF.HOCBF.InitialGains
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Counterexample 57: pointwise initial gains need not admit a common slope

For x' = −1 and b(t, x) = x, every positive state admits a linear class K gain
making ψ₁ strictly positive. No fixed slope makes ψ₁ nonnegative at all such
states. This concerns the two initial levels only, without an HOBF certificate.
-/

open Set SafeAutonomyCBF

namespace InitialGainCounterexample

noncomputable section

def field (_ : ℝ × ℝ) : ℝ := -1

def b : ℝ × ℝ → ℝ := Prod.snd

def gains (k : ℝ) (_ : ℕ) (r : ℝ) : ℝ := k * r

theorem derivative (p : ℝ × ℝ) : totalDerivative field b p = -1 := by
  unfold totalDerivative b
  rw [fderiv_snd]
  rfl

theorem first (k t x : ℝ) : hobfPsi field b (gains k) 1 (t, x) = k * x - 1 := by
  change totalDerivative field b (t, x) + k * x = _
  rw [derivative, add_comm, sub_eq_add_neg]

/-- A positive lower bound on the initial output permits a common slope 2 / ε. -/
theorem uniform_away_from_zero (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < 2 / ε ∧ ClassKOn (gains (2 / ε) 0) (Ici 0) ∧
      ∀ x ≥ ε, 0 < hobfPsi field b (gains (2 / ε)) 1 (t, x) := by
  have hk := div_pos zero_lt_two hε
  refine ⟨hk, classKOn_linearGain hk _, ?_⟩
  intro x hx
  rw [first]
  have h := mul_le_mul_of_nonneg_left hx hk.le
  rw [div_mul_cancel₀ _ hε.ne'] at h
  linarith

theorem pointwise (t x : ℝ) (hx : 0 < x) :
    ∃ k > 0, ClassKOn (gains k 0) (Ici 0) ∧ 0 < hobfPsi field b (gains k) 1 (t, x) := by
  obtain ⟨hk, hK, h⟩ := uniform_away_from_zero t hx
  exact ⟨2 / x, hk, hK, h x le_rfl⟩

/-- The violating state is strictly inside the original positive half-line. -/
theorem bad_state (t : ℝ) {k : ℝ} (hk : 0 < k) :
    0 < 1 / (2 * k) ∧ hobfPsi field b (gains k) 1 (t, 1 / (2 * k)) = -(1 / 2 : ℝ) ∧
      1 / (2 * k) ∉ hobfIntersection field b (gains k) 2 t := by
  have hv : hobfPsi field b (gains k) 1 (t, 1 / (2 * k)) = -(1 / 2 : ℝ) := by
    rw [first]
    field_simp
    norm_num
  refine ⟨one_div_pos.mpr (mul_pos zero_lt_two hk), hv, ?_⟩
  intro h
  have h₁ := mem_hobfIntersection_iff.mp h 1 (by decide)
  rw [hv] at h₁
  norm_num at h₁

theorem no_uniform (t : ℝ) :
    ¬ ∃ k > 0, ∀ x > 0, 0 ≤ hobfPsi field b (gains k) 1 (t, x) := by
  rintro ⟨k, hk, h⟩
  obtain ⟨hx, hv, _⟩ := bad_state t hk
  have h₁ := h _ hx
  rw [hv] at h₁
  norm_num at h₁

/-- Even a fixed nonlinear class K gain fails at some arbitrarily small positive state. -/
theorem small_state (t : ℝ) {α : ℕ → ℝ → ℝ} (hα : ClassKOn (α 0) (Ici 0))
    {ε : ℝ} (hε : 0 < ε) : ∃ x ∈ Ioo 0 ε, hobfPsi field b α 1 (t, x) < 0 := by
  obtain ⟨_, hL⟩ := hα.lipschitz
  obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.mp
    (hL.continuousOn 0 le_rfl) 1 zero_lt_one
  obtain ⟨x, hx, hx'⟩ := exists_between (lt_min hδ hε)
  obtain ⟨hxδ, hxε⟩ := lt_min_iff.mp hx'
  have hd : dist x 0 < δ := by rwa [Real.dist_eq, sub_zero, abs_of_pos hx]
  have hr := h (show x ∈ Ici 0 from hx.le) hd
  rw [Real.dist_eq, hα.zero, sub_zero] at hr
  refine ⟨x, ⟨hx, hxε⟩, ?_⟩
  change totalDerivative field b (t, x) + α 0 x < 0
  rw [derivative]
  linarith [(abs_lt.mp hr).2]

/-- Counterexample 57. The order of the state and slope quantifiers matters. -/
theorem counterexample (t : ℝ) :
    (∀ x > 0, ∃ k > 0, ClassKOn (gains k 0) (Ici 0) ∧
      0 < hobfPsi field b (gains k) 1 (t, x)) ∧
    ¬ (∃ k > 0, ∀ x > 0, 0 ≤ hobfPsi field b (gains k) 1 (t, x)) :=
  ⟨pointwise t, no_uniform t⟩

end

end InitialGainCounterexample
