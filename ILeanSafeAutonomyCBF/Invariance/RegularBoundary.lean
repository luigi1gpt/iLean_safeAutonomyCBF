module

public import ILeanSafeAutonomyCBF.Invariance.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Invariance of a regular superlevel set

A non-strict boundary condition suffices. Near a boundary time a, tilt the given
solution by ε(t-a)v. For small positive ε the tilt makes the boundary derivative
strictly positive on a common short interval. Send ε to zero and use continuous
induction. No condition on the vector field outside the safe set other than local
Lipschitz regularity is needed.
-/

open Filter Set Topology
open scoped NNReal

namespace SafeAutonomyCBF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : ℝ × E → E} {x : ℝ → E} {b : E → ℝ}

private def tilt (x : ℝ → E) (a : ℝ) (v : E) (ε t : ℝ) : E :=
  x t + (ε * (t - a)) • v

/-- A tilt dominates the change of the vector field between x and the tilted point. -/
private theorem tilt_pos {v : E} {ε a t : ℝ} {L : ℝ≥0} {s : Set (ℝ × E)}
    (hL : LipschitzOnWith L F s) (hx : (t, x t) ∈ s)
    (hy : (t, tilt x a v ε t) ∈ s) (he : 0 < ε)
    (D : E →L[ℝ] ℝ) (hD : ‖D‖ * L * |t - a| * ‖v‖ < D v)
    (hin : 0 ≤ D (F (t, tilt x a v ε t))) :
    0 < D (F (t, x t) + ε • v) := by
  let y := tilt x a v ε t
  have hdist : dist (t, x t) (t, y) = ε * |t - a| * ‖v‖ := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    change dist (x t) (x t + (ε * (t - a)) • v) = _
    rw [dist_self_add_right, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos he]
  have herr : D (F (t, y) - F (t, x t)) < ε * D v := by
    calc
      _ ≤ ‖D (F (t, y) - F (t, x t))‖ := le_abs_self _
      _ ≤ ‖D‖ * ‖F (t, y) - F (t, x t)‖ := D.le_opNorm _
      _ ≤ ‖D‖ * (L * dist (t, y) (t, x t)) := by
        rw [← dist_eq_norm]
        exact mul_le_mul_of_nonneg_left (hL.dist_le_mul _ hy _ hx) (norm_nonneg _)
      _ = ε * (‖D‖ * L * |t - a| * ‖v‖) := by rw [dist_comm, hdist]; ring
      _ < _ := mul_lt_mul_of_pos_left hD he
  rw [map_sub] at herr
  rw [map_add, map_smul, smul_eq_mul]
  change 0 ≤ D (F (t, y)) at hin
  linarith

/-- The time interval on which the strict inequality holds is uniform in small ε. -/
private theorem eventually_tilt_pos (hF : LocallyLipschitz F) (hb : ContDiff ℝ 1 b)
    (hin : ∀ t ≥ 0, ∀ z, b z = 0 → 0 ≤ fderiv ℝ b z (F (t, z)))
    (hx : IsSolution F x) {a : ℝ} (ha : 0 ≤ a) {v : E} (hv : 0 < fderiv ℝ b (x a) v) :
    ∀ᶠ p in 𝓝[≥] a ×ˢ 𝓝[>] (0 : ℝ),
      let y := tilt x a v p.2 p.1
      b y = 0 → 0 < fderiv ℝ b y (F (p.1, x p.1) + p.2 • v) := by
  obtain ⟨L, s, hs, hL⟩ := hF (a, x a)
  let l := 𝓝[≥] a ×ˢ 𝓝[>] (0 : ℝ)
  have ht : Tendsto Prod.fst l (𝓝 a) := tendsto_fst.mono_right nhdsWithin_le_nhds
  have he : Tendsto Prod.snd l (𝓝 0) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have hxt : Tendsto (fun p : ℝ × ℝ ↦ x p.1) l (𝓝 (x a)) :=
    ((hx a ha).continuousWithinAt.mono (Ici_subset_Ici.mpr ha)).tendsto.comp tendsto_fst
  let Y (p : ℝ × ℝ) := tilt x a v p.2 p.1
  have hy : Tendsto Y l (𝓝 (x a)) := by
    simpa [Y, tilt] using
      hxt.add ((he.mul (ht.sub_const a)).smul (tendsto_const_nhds (x := v)))
  have hd : Tendsto (fun p ↦ fderiv ℝ b (Y p)) l (𝓝 (fderiv ℝ b (x a))) :=
    ((hb.continuous_fderiv one_ne_zero).tendsto _).comp hy
  have hv' : Tendsto (fun p ↦ fderiv ℝ b (Y p) v) l (𝓝 (fderiv ℝ b (x a) v)) :=
    ((continuous_eval_const v).tendsto _).comp hd
  have hsmall : ∀ᶠ p in l,
      ‖fderiv ℝ b (Y p)‖ * L * |p.1 - a| * ‖v‖ < fderiv ℝ b (Y p) v :=
    (((hd.norm.mul_const (L : ℝ)).mul (ht.sub_const a).abs).mul_const ‖v‖).eventually_lt
      hv' (by simpa using hv)
  have htime : ∀ᶠ p in l, a ≤ p.1 := tendsto_fst.eventually self_mem_nhdsWithin
  have hepos : ∀ᶠ p in l, 0 < p.2 := tendsto_snd.eventually self_mem_nhdsWithin
  filter_upwards [(ht.prodMk_nhds hxt) hs, (ht.prodMk_nhds hy) hs, hsmall, htime, hepos]
    with p h₁ h₂ hD hat hε
  intro y hz
  exact tilt_pos hL h₁ h₂ hε _ hD (hin _ (ha.trans hat) _ hz)

private theorem tilt_safe (hb : ContDiff ℝ 1 b) (hx : IsSolution F x)
    {a d ε : ℝ} {v : E} (ha : 0 ≤ a) (hstart : 0 ≤ b (x a))
    (hpos : ∀ t ∈ Ico a d, b (tilt x a v ε t) = 0 →
      0 < fderiv ℝ b (tilt x a v ε t) (F (t, x t) + ε • v)) :
    ∀ ⦃t⦄, t ∈ Icc a d → 0 ≤ b (tilt x a v ε t) := by
  let y := tilt x a v ε
  let B' (t : ℝ) := fderiv ℝ b (y t) (F (t, x t) + ε • v)
  have hderiv (t : ℝ) (ht : a ≤ t) :
      HasDerivWithinAt (b ∘ y) (B' t) (Ici 0) t := by
    have hshift : HasDerivAt (fun s ↦ (ε * (s - a)) • v) (ε • v) t := by
      simpa using (((hasDerivAt_id' t).sub_const a).const_mul ε).smul_const v
    have hy : HasDerivWithinAt y (F (t, x t) + ε • v) (Ici 0) t :=
      (hx t (ha.trans ht)).add hshift.hasDerivWithinAt
    exact ((hb.differentiable one_ne_zero) (y t)).hasFDerivAt.comp_hasDerivWithinAt t hy
  refine image_le_of_deriv_right_lt_deriv_boundary'
    (f := fun _ ↦ 0) (f' := fun _ ↦ 0) (B := b ∘ y) (B' := B')
    continuousOn_const (fun t _ ↦ (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt)
    ?_ ?_ ?_ ?_
  · simpa [y, tilt] using hstart
  · exact fun t ht ↦ (hderiv t ht.1).continuousWithinAt.mono (fun _ hu ↦ ha.trans hu.1)
  · exact fun t ht ↦ (hderiv t ht.1).mono (Ici_subset_Ici.mpr (ha.trans ht.1))
  · exact fun t ht hz ↦ hpos t ht hz.symm

/-- A safe solution stays safe for a right neighborhood of a boundary time. -/
private theorem safe_near_boundary (hF : LocallyLipschitz F) (hb : ContDiff ℝ 1 b)
    (hin : ∀ t ≥ 0, ∀ z, b z = 0 → 0 ≤ fderiv ℝ b z (F (t, z)))
    (hx : IsSolution F x) {a : ℝ} (ha : 0 ≤ a) (hz : b (x a) = 0)
    {v : E} (hv : 0 < fderiv ℝ b (x a) v) :
    ∀ᶠ t in 𝓝[>] a, 0 ≤ b (x t) := by
  obtain ⟨P, hP, Q, hQ, h⟩ := eventually_prod_iff.mp (eventually_tilt_pos hF hb hin hx ha hv)
  obtain ⟨d, had, hd⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hP
  filter_upwards [Ioc_mem_nhdsGT had] with t ht
  have hlim : Tendsto (fun ε ↦ b (tilt x a v ε t)) (𝓝[>] 0) (𝓝 (b (x t))) := by
    have hc : Continuous (fun ε ↦ b (tilt x a v ε t)) :=
      hb.continuous.comp (continuous_const.add
        ((continuous_id'.mul continuous_const).smul continuous_const))
    simpa [tilt] using hc.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  apply ge_of_tendsto hlim
  filter_upwards [hQ] with ε hε
  exact tilt_safe hb hx ha hz.ge (fun s hs ↦ h (hd (Ico_subset_Icc_self hs)) hε)
    (Ioc_subset_Icc_self ht)

/-- Inward or tangent velocities on a regular zero level imply forward invariance. -/
public theorem forwardInvariant_of_boundary (hF : LocallyLipschitz F) (hb : ContDiff ℝ 1 b)
    (hreg : ∀ z, b z = 0 → ∃ v, 0 < fderiv ℝ b z v)
    (hin : ∀ t ≥ 0, ∀ z, b z = 0 → 0 ≤ fderiv ℝ b z (F (t, z))) :
    IsForwardInvariant F (safeSet b) := by
  intro x hx hstart T hT
  have hc : ContinuousOn (b ∘ x) (Ici 0) :=
    hb.continuous.comp_continuousOn fun t ht ↦ (hx t ht).continuousWithinAt
  let s := (b ∘ x) ⁻¹' Ici 0
  have hclosed : IsClosed (s ∩ Icc 0 T) := by
    rw [inter_comm]
    exact (hc.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  suffices h : Icc 0 T ⊆ s from h (right_mem_Icc.mpr hT)
  apply hclosed.Icc_subset_of_forall_mem_nhdsWithin hstart
  rintro a ⟨hs, ha, -⟩
  change 0 ≤ b (x a) at hs
  rcases hs.eq_or_lt with hz | hpos
  · obtain ⟨v, hv⟩ := hreg (x a) hz.symm
    exact safe_near_boundary hF hb hin hx ha hz.symm hv
  · have hca := (hc a ha).mono (show Ioi a ⊆ Ici 0 from fun _ ht ↦ ha.trans (le_of_lt ht))
    exact hca.tendsto (Ici_mem_nhds hpos)

end SafeAutonomyCBF
