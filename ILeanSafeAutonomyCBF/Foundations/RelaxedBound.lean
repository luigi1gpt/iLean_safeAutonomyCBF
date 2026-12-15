module

public import ILeanSafeAutonomyCBF.Foundations.ExponentialBound
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option linter.style.header false

/-! # Scalar differential inequalities with a relaxed right-hand side

The finite-interval estimate can restart at any point, so convergence with a
vanishing residual needs no global uniform bound or regularity of the residual.
-/

public section

open Set Filter Topology

namespace SafeAutonomyCBF

/-- Comparison with a constant forcing term, using one-sided derivatives at
the endpoints. The equilibrium shift D/c need not be positive. -/
theorem relaxed_bound_of_deriv {v v' : ℝ → ℝ} {a t c D : ℝ} (hc : 0 < c)
    (hd : ∀ s ∈ Icc a t, HasDerivWithinAt v (v' s) (Icc a t) s)
    (hle : ∀ s ∈ Icc a t, v' s + c * v s ≤ D) (ht : a ≤ t) :
    v t ≤ Real.exp (-c * (t - a)) * v a + D / c * (1 - Real.exp (-c * (t - a))) := by
  let w := fun s ↦ Real.exp (c * (s - a)) * (v s - D / c)
  let w' := fun s ↦ Real.exp (c * (s - a)) * (v' s + c * (v s - D / c))
  have hw (s : ℝ) (hs : s ∈ Icc a t) : HasDerivWithinAt w (w' s) (Icc a t) s := by
    have he := (((hasDerivAt_id' s).sub_const a).const_mul c).exp
    simpa only [w, w', Pi.mul_def, mul_one, mul_add, mul_assoc, add_comm]
      using he.hasDerivWithinAt.mul ((hd s hs).sub_const (D / c))
  have hanti : AntitoneOn w (Icc a t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := w') (convex_Icc a t)
      (fun s hs ↦ (hw s hs).continuousWithinAt)
      (fun s hs ↦ (hw s (interior_subset hs)).mono interior_subset) ?_
    intro s hs
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    rw [mul_sub, mul_div_cancel₀ _ hc.ne', ← add_sub_assoc, sub_nonpos]
    exact hle s (interior_subset hs)
  have h : v t - D / c ≤ Real.exp (-c * (t - a)) * (v a - D / c) := by
    rw [neg_mul, Real.exp_neg, inv_mul_eq_div, le_div_iff₀' (Real.exp_pos _)]
    simpa [w] using hanti (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  rw [sub_le_iff_le_add, mul_sub, sub_add_eq_add_sub, add_sub_assoc, mul_comm _ (D / c)] at h
  rwa [mul_sub (D / c), mul_one]

/-- Restart the comparison on a tail where δ is small. Neither nonnegativity
nor continuity of δ is required. -/
theorem tendsto_zero_of_relaxed_deriv {v v' δ : ℝ → ℝ} {a c : ℝ} (hc : 0 < c)
    (hd : ∀ s ≥ a, HasDerivWithinAt v (v' s) (Ici a) s)
    (hle : ∀ s ≥ a, v' s + c * v s ≤ δ s)
    (hn : ∀ s ≥ a, 0 ≤ v s) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun b hb ↦ (eventually_ge_atTop a).mono
    (fun s hs ↦ hb.trans_le (hn s hs)), ?_⟩
  intro b hb
  obtain ⟨r, hr⟩ := eventually_atTop.1 ((eventually_ge_atTop a).and
    (hδ.eventually_le_const (mul_pos (half_pos hb) hc)))
  have ht : Tendsto (fun t : ℝ ↦ t - r) atTop atTop :=
    tendsto_atTop.2 fun y ↦ (eventually_ge_atTop (y + r)).mono fun _ h ↦
      le_sub_iff_add_le.mpr h
  have he := Real.tendsto_exp_atBot.comp (ht.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))
  have hlim : Tendsto (fun t ↦ Real.exp (-c * (t - r)) * v r +
      b / 2 * (1 - Real.exp (-c * (t - r)))) atTop (𝓝 (b / 2)) := by
    simpa only [Function.comp_def, zero_mul, sub_zero, mul_one, zero_add]
      using (he.mul_const (v r)).add ((he.const_sub 1).const_mul (b / 2))
  refine ((eventually_ge_atTop r).and (hlim.eventually_lt_const (half_lt_self hb))).mono ?_
  rintro t ⟨hrt, hlt⟩
  have hsub : Icc r t ⊆ Ici a := fun _ hs ↦ (hr _ hs.1).1
  have h := relaxed_bound_of_deriv (v := v) (v' := v') hc
    (fun s hs ↦ (hd s (hsub hs)).mono hsub)
    (fun s hs ↦ (hle s (hsub hs)).trans (hr s hs.1).2) hrt
  rw [mul_div_cancel_right₀ _ hc.ne'] at h
  exact h.trans_lt hlt

end SafeAutonomyCBF
