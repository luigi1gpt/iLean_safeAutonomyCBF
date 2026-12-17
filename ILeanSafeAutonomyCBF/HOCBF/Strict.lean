module

public import ILeanSafeAutonomyCBF.HOCBF.HOBF
public import ILeanSafeAutonomyCBF.Foundations.RelaxedBound
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-!
# Strict initial levels for Theorem 3.1

At a first contact all lower levels are still nonnegative. Up to that time the
top inequality is available on the intersection, and only nonnegative arguments
of the gains are needed. The exponential lower bound rules out contact.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- All the defining levels are positive. This need not be the topological
interior of the nonnegative intersection. No constraint is imposed on ψₘ. -/
def hobfStrictIntersection (F : ℝ × E → E) (b : ℝ × E → ℝ) (α : ℕ → ℝ → ℝ)
    (m : ℕ) (t : ℝ) : Set E := {z | ∀ i < m, 0 < hobfPsi F b α i (t, z)}

variable {F : ℝ × E → E} {b : ℝ × E → ℝ} {α : ℕ → ℝ → ℝ}
  {m i : ℕ} {a t u : ℝ} {x : ℝ → E}

/-- Strict membership implies the initial condition in Theorem 3.1. -/
theorem hobfStrictIntersection_subset :
    hobfStrictIntersection F b α m t ⊆ hobfIntersection F b α m t :=
  fun _ hz j hj ↦ (hz j hj).le

private theorem gain_slope {g : ℝ → ℝ} {D : Set ℝ} (hg : ClassKOn g D) (h0 : 0 ∈ D) :
    ∃ L : ℝ, 0 < L ∧ ∀ r ∈ D, 0 ≤ r → g r ≤ L * r := by
  obtain ⟨K, hK⟩ := hg.lipschitz
  refine ⟨(K : ℝ) + 1, add_pos_of_nonneg_of_pos K.coe_nonneg zero_lt_one, ?_⟩
  intro r hr hr0
  have h := hK.dist_le_mul r hr 0 h0
  rw [Real.dist_eq, hg.zero, sub_zero, Real.dist_eq, sub_zero, abs_of_nonneg hr0] at h
  exact (le_abs_self _).trans (h.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hr0))

private theorem lower_bound {v v' : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hd : ∀ r ∈ Icc t u, HasDerivWithinAt v (v' r) (Icc t u) r)
    (hle : ∀ r ∈ Icc t u, 0 ≤ v' r + L * v r) (htu : t ≤ u) :
    Real.exp (-L * (u - t)) * v t ≤ v u := by
  have h := relaxed_bound_of_deriv (v := fun r ↦ -v r) (v' := fun r ↦ -v' r)
    (D := 0) hL (fun r hr ↦ (hd r hr).neg)
    (fun r hr ↦ by rw [mul_neg, ← neg_add, neg_nonpos]; exact hle r hr) htu
  simpa only [zero_div, zero_mul, add_zero, mul_neg, neg_le_neg_iff] using h

namespace IsHOBFWith

private theorem gain_bound (h : IsHOBFWith F b α m a) (hi : i < m) :
    ∃ L : ℝ, 0 < L ∧ ∀ r ≥ a, ∀ z, 0 ≤ hobfPsi F b α i (r, z) →
      α i (hobfPsi F b α i (r, z)) ≤ L * hobfPsi F b α i (r, z) := by
  rcases h.gain i hi with ⟨_, hk, _, hcap⟩ | ⟨hk, _⟩
  · obtain ⟨L, hL, hg⟩ := gain_slope hk.2 (left_mem_Ico.mpr hk.1)
    exact ⟨L, hL, fun r hr z hz ↦ hg _ ⟨hz, hcap r hr z⟩ hz⟩
  · obtain ⟨L, hL, hg⟩ := gain_slope hk le_rfl
    exact ⟨L, hL, fun _ _ _ hz ↦ hg _ hz hz⟩

private theorem lower_on_prefix (h : IsHOBFWith F b α m a) (hat : a ≤ t)
    (hx : IsSolutionOn F x (Icc t u)) (hi : i < m) {L : ℝ} (hL : 0 < L)
    {s : ℝ} (hs : s ∈ Icc t u)
    (hmem : ∀ r ∈ Icc t s, x r ∈ hobfIntersection F b α m r)
    (hbound : ∀ r ∈ Icc t s, α i (hobfPsi F b α i (r, x r)) ≤
      L * hobfPsi F b α i (r, x r)) :
    Real.exp (-L * (s - t)) * hobfPsi F b α i (t, x t) ≤ hobfPsi F b α i (s, x s) := by
  have hx' := hx.mono (show Icc t s ⊆ Icc t u from Icc_subset_Icc le_rfl hs.2)
  refine lower_bound (v := fun r ↦ hobfPsi F b α i (r, x r))
    (v' := fun r ↦ hobfPsi F b α (i + 1) (r, x r) - α i (hobfPsi F b α i (r, x r)))
    hL (fun r hr ↦ h.hasDerivWithinAt hx' hi hr (hat.trans hr.1)) ?_ hs.1
  intro r hr
  have hn : 0 ≤ hobfPsi F b α (i + 1) (r, x r) := by
    by_cases hj : i + 1 < m
    · exact hmem r hr _ hj
    · rw [show i + 1 = m by omega]
      exact h.top r (hat.trans hr.1) _ (hmem r hr)
  linarith only [hn, hbound r hr]

/-- A solution starting strictly inside every defining inequality stays strict
on its segment. No assumption is made on the gains at negative arguments. -/
theorem strict_on (h : IsHOBFWith F b α m a) (hat : a ≤ t)
    (hx : IsSolutionOn F x (Icc t u)) (ht : x t ∈ hobfStrictIntersection F b α m t) :
    ∀ s ∈ Icc t u, x s ∈ hobfStrictIntersection F b α m s := by
  let y := fun j r ↦ hobfPsi F b α j (r, x r)
  have hc (j : ℕ) (hj : j < m) : ContinuousOn (y j) (Icc t u) :=
    fun r hr ↦ (h.hasDerivWithinAt hx hj hr (hat.trans hr.1)).continuousWithinAt
  let B := ⋃ j : Fin m, {r ∈ Icc t u | y j.val r ≤ 0}
  have hclosed : IsClosed B := isClosed_iUnion_of_finite fun j : Fin m ↦
    isClosed_Icc.isClosed_le (hc j.val j.isLt) continuousOn_const
  have hsub : B ⊆ Icc t u := iUnion_subset fun _ _ hr ↦ hr.1
  intro s hs j hj
  by_contra! hbad
  have hsB : s ∈ B := mem_iUnion.mpr ⟨⟨j, hj⟩, hs, hbad⟩
  obtain ⟨r, hrB, hfirst⟩ :=
    (isCompact_Icc.of_isClosed_subset hclosed hsub).exists_isLeast ⟨s, hsB⟩
  obtain ⟨k, hr, hk⟩ := mem_iUnion.mp hrB
  -- Even at r a negative value would entail an earlier zero.
  have hmem : ∀ q ∈ Icc t r, x q ∈ hobfIntersection F b α m q := by
    intro q hq l hl
    change 0 ≤ y l q
    by_contra! hneg
    have hqu := hq.2.trans hr.2
    obtain ⟨c, hcx, hcy⟩ := intermediate_value_Icc' hq.1
      ((hc l hl).mono (Icc_subset_Icc le_rfl hqu))
      (show (0 : ℝ) ∈ Icc (y l q) (y l t) from ⟨hneg.le, (ht l hl).le⟩)
    have hcB : c ∈ B := mem_iUnion.mpr
      ⟨⟨l, hl⟩, ⟨hcx.1, hcx.2.trans hqu⟩, hcy.le⟩
    have he := le_antisymm hcx.2 (hq.2.trans (hfirst hcB))
    exact hneg.ne (he ▸ hcy)
  obtain ⟨L, hL, hg⟩ := h.gain_bound k.isLt
  have hb := h.lower_on_prefix hat hx k.isLt hL hr hmem
    (fun q hq ↦ hg q (hat.trans hq.1) _ (hmem q hq _ k.isLt))
  exact (mul_pos (Real.exp_pos _) (ht k.val k.isLt)).not_ge (hb.trans hk)

/-- Quantitative version with a caller-supplied slope bound, e.g. the exact
coefficient of a linear gain. -/
theorem exp_lower_on (h : IsHOBFWith F b α m a) (hat : a ≤ t)
    (hx : IsSolutionOn F x (Icc t u)) (ht : x t ∈ hobfStrictIntersection F b α m t)
    (hi : i < m) {L : ℝ} (hL : 0 < L)
    (hbound : ∀ s ∈ Icc t u, α i (hobfPsi F b α i (s, x s)) ≤
      L * hobfPsi F b α i (s, x s)) :
    ∀ s ∈ Icc t u, Real.exp (-L * (s - t)) * hobfPsi F b α i (t, x t) ≤
      hobfPsi F b α i (s, x s) := by
  intro s hs
  have hsub : Icc t s ⊆ Icc t u := Icc_subset_Icc le_rfl hs.2
  exact h.lower_on_prefix hat hx hi hL hs
    (fun q hq ↦ hobfStrictIntersection_subset (h.strict_on hat hx ht q (hsub hq)))
    (fun q hq ↦ hbound q (hsub hq))

/-- The class K hypothesis supplies a positive slope bound on each level. -/
theorem exists_exp_lower_on (h : IsHOBFWith F b α m a) (hat : a ≤ t)
    (hx : IsSolutionOn F x (Icc t u)) (ht : x t ∈ hobfStrictIntersection F b α m t)
    (hi : i < m) :
    ∃ L : ℝ, 0 < L ∧ ∀ s ∈ Icc t u, Real.exp (-L * (s - t)) * hobfPsi F b α i (t, x t) ≤
      hobfPsi F b α i (s, x s) := by
  obtain ⟨L, hL, hg⟩ := h.gain_bound hi
  exact ⟨L, hL, h.exp_lower_on hat hx ht hi hL
    (fun s hs ↦ hg s (hat.trans hs.1) _ (h.strict_on hat hx ht s hs i hi).le)⟩

/-- Ray form for given solutions. This does not assert forward completeness. -/
theorem strictInvariant (h : IsHOBFWith F b α m a) :
    IsTimeVaryingInvariantFrom F (hobfStrictIntersection F b α m) a := by
  intro x hx ha s hs
  exact h.strict_on le_rfl (IsSolutionOn.mono (T := Ici a) hx Icc_subset_Ici_self)
    ha s (right_mem_Icc.mpr hs)

end IsHOBFWith

end SafeAutonomyCBF
