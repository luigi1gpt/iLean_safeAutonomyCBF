module

public import ILeanSafeAutonomyCBF.Learning.Activation
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.Deriv.Prod

set_option linter.style.header false

/-! # First scores at transverse interior events (§5.1)

The implicit function theorem gives a zero only near the reference hit.
A separate condition excludes zeros on earlier portions of the observation
window. All derivatives below are taken at the reference parameter.
-/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace SafeAutonomyCBF.Learning.Observation

/-- Uniform exclusion of earlier hits up to any fixed cutoff before the event.
The allowed parameter neighborhood can shrink as the cutoff approaches the hit. -/
def EarlierFree (o : ℝ → Observation) (p t : ℝ) : Prop :=
  ∀ b < t, ∀ᶠ q in 𝓝 p, ∀ s ∈ (o q).window, s ≤ b → (o q).residual s ≠ 0

/-- Transversality in time, together with the window and first-hit obligations.
The two derivative coordinates are the parameter and physical time, in that order. -/
structure Transverse (o : ℝ → Observation) (p t : ℝ) (R' : ℝ × ℝ →L[ℝ] ℝ) : Prop where
  zero : (o p).residual t = 0
  interior : ∀ᶠ z : ℝ × ℝ in 𝓝 (p, t), z.2 ∈ (o z.1).window
  strict : HasStrictFDerivAt (fun z : ℝ × ℝ ↦ (o z.1).residual z.2) R' (p, t)
  cross : R' (0, 1) ≠ 0
  earlier : EarlierFree o p t

variable {o : ℝ → Observation} {p t : ℝ} {R' M' : ℝ × ℝ →L[ℝ] ℝ}

/-- Joint continuity along the earlier prefix of the reference experiment
excludes earlier hits uniformly on each compact subinterval. -/
theorem EarlierFree.of_compact_prefix {a : ℝ} (h : (o p).First t)
    (hstart : ∀ᶠ q in 𝓝 p, (o q).window ⊆ Ici a) (hprefix : Ico a t ⊆ (o p).window)
    (hc : ∀ s ∈ Ico a t, ContinuousAt (fun z : ℝ × ℝ ↦ (o z.1).residual z.2) (p, s)) :
    EarlierFree o p t := by
  intro b hb
  have hn : ∀ᶠ q in 𝓝 p, ∀ s ∈ Icc a b, (o q).residual s ≠ 0 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s hs
    have ht : s ∈ Ico a t := ⟨hs.1, hs.2.trans_lt hb⟩
    exact (hc s ht).eventually_ne (fun he ↦ ht.2.not_ge (h.2 ⟨hprefix ht, he⟩))
  filter_upwards [hstart, hn] with q hq hne
  exact fun s hs hsb ↦ hne s ⟨hq hs, hsb⟩

private theorem scalar_invertible {f : ℝ →L[ℝ] ℝ} (hf : f 1 ≠ 0) : f.IsInvertible := by
  let g := (f 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := g)
  · ext
    simp [g, hf]
  · ext
    simp [g, hf]

private theorem inverse_apply_div {f : ℝ →L[ℝ] ℝ} (hf : f 1 ≠ 0)
    (x : ℝ) : f.inverse x = x / f 1 := by
  apply (scalar_invertible hf).inverse_apply_eq.mpr
  have he := f.map_smul (x / f 1) (1 : ℝ)
  rw [smul_eq_mul, mul_one, smul_eq_mul, div_mul_cancel₀ _ hf] at he
  exact he.symm

/-- The implicit root has derivative minus the ratio of the parameter and
time partials. Local uniqueness and earlier exclusion make this the first hit. -/
theorem Transverse.first_branch (h : Transverse o p t R') :
    ∃ τ : ℝ → ℝ, τ p = t ∧ HasDerivAt τ (-(R' (1, 0) / R' (0, 1))) p ∧
      ∀ᶠ q in 𝓝 p, (o q).First (τ q) := by
  let L := R' ∘L ContinuousLinearMap.inr ℝ ℝ ℝ
  have hn : L 1 ≠ 0 := h.cross
  have hi := scalar_invertible hn
  let τ := h.strict.implicitFunctionOfProdDomain hi
  have he : ∀ᶠ z : ℝ × ℝ in 𝓝 (p, t), (o z.1).residual z.2 = 0 ↔ τ z.1 = z.2 := by
    rw [← h.zero]
    exact h.strict.eventually_apply_eq_iff_implicitFunctionOfProdDomain hi
  have ht : Tendsto τ (𝓝 p) (𝓝 t) := h.strict.tendsto_implicitFunctionOfProdDomain hi
  refine ⟨τ, he.self_of_nhds.mp h.zero, ?_, ?_⟩
  · have hd := (h.strict.hasStrictFDerivAt_implicitFunctionOfProdDomain hi).hasFDerivAt.hasDerivAt
    change HasDerivAt τ (-(L.inverse (R' (1, 0)))) p at hd
    rwa [inverse_apply_div hn] at hd
  obtain ⟨U, hU, V, hV, huv⟩ := mem_nhds_prod_iff.mp he
  obtain ⟨b, c, ⟨hb, hc⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  have ht' := tendsto_id.prodMk_nhds ht
  filter_upwards [hU, h.earlier b hb, ht.eventually (gt_mem_nhds hc),
    ht'.eventually (h.interior.and he)] with q hq hearly hlt hlocal
  refine ⟨⟨hlocal.1, hlocal.2.mpr rfl⟩, ?_⟩
  intro s hs
  by_contra! hst
  have hbs : b < s := lt_of_not_ge (fun hsb ↦ hearly s hs.1 hsb hs.2)
  have hmem : (q, s) ∈ U ×ˢ V := ⟨hq, hsub ⟨hbs, hst.trans hlt⟩⟩
  exact hst.ne' ((huv hmem).mp hs.2)

/-- The observed margin on the first-hit branch has the indicated total
derivative. Its values realize the score graph on a neighborhood. -/
theorem Transverse.score_branch (h : Transverse o p t R')
    (hm : HasFDerivAt (fun z : ℝ × ℝ ↦ (o z.1).margin z.2) M' (p, t)) :
    ∃ D : ℝ → ℝ, HasDerivAt D (M' (1, -(R' (1, 0) / R' (0, 1)))) p ∧
      ∀ᶠ q in 𝓝 p, (o q).Score (D q) := by
  obtain ⟨τ, he, hd, hfirst⟩ := h.first_branch
  refine ⟨fun q ↦ (o q).margin (τ q), ?_, hfirst.mono fun q hq ↦ ⟨τ q, hq, rfl⟩⟩
  exact hm.comp_hasDerivAt_of_eq p ((hasDerivAt_id' p).prodMk hd) (by simp [he])

end SafeAutonomyCBF.Learning.Observation
