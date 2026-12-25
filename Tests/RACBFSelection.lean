module

import all Tests.Counterexamples.Unattained
import Examples.RACBFSecondOrder
import ILeanSafeAutonomyCBF
import Mathlib.Tactic.Linarith

/-! # Remark 6.4: physical input projection and attainment

A first-order family isolates the effect of the two gains. Reusing the
plant of counterexample 38 shows that (6.30) can hold with supremum zero
and without a single joint decision. This does not refute safety for an
actually selected feedback.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.RACBF
open Examples.SingleIntegrator (integrator id_classKOn)

namespace Tests.RACBFSelection

noncomputable section

abbrev A := integrator

def data (k : ℝ) : Data ℝ ℝ := ⟨1, id, id, fun _ ↦ id, fun _ r ↦ k * r⟩

private theorem chain_one {E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {P : ControlAffineSystem E U}
    {b : E → ℝ} (hd : P.HasRelativeDegreeOn b univ 1) (hs : ContDiff ℝ 1 b)
    {γ : ℕ → ℝ → ℝ} (hg : ∀ i, ClassKOn (γ i) (Ici 0) ∧ Differentiable ℝ (γ i)) :
    P.HasHOCBFChain (b ∘ Prod.snd) γ 1 0 := by
  refine ⟨hasTimeRelativeDegreeOn_autonomous_iff.mpr (hd.mono (subset_univ _)
    ((nonempty_Ici.prod univ_nonempty).image _)), fun _ _ _ ↦ (hs.comp contDiff_snd).contDiffAt,
    fun i _ ↦ Or.inr ⟨(hg i).1, (hg i).2.differentiableOn⟩, ?_, ?_, fun _ _ _ ↦ rfl⟩
  · intro i hi t _ z
    obtain rfl : i = 0 := by omega
    exact ((hs.comp contDiff_snd).differentiable one_ne_zero).differentiableAt
  · intro i hi
    omega

theorem degree : A.HasRelativeDegreeOn id univ 1 := by
  apply hasRelativeDegreeOn_one_iff.mpr
  refine ⟨univ_nonempty, fun _ _ ↦ differentiableAt_id, ?_⟩
  intro z _ he
  have h : A.lieG id z 1 = 0 := DFunLike.congr_fun he 1
  simp [lieG, A, integrator, fderiv_id] at h

theorem aux_row (k t r ν : ℝ) :
    A.hocbfValue ((data k).r ∘ Prod.snd) (data k).β 1 (t, r) ν = ν + k * r := by
  change A.hocbfValue (id ∘ Prod.snd) (data k).β 1 (t, r) ν = _
  rw [hocbfValue_one_eq_bookValue _ _ (differentiableAt_id.comp _ differentiableAt_snd),
    bookValue_one_autonomous]
  simp [data, cbfValue, lieF, lieG, A, integrator, fderiv_id]

theorem aux_certificate {k : ℝ} (hk : 0 < k) :
    A.IsHOCBFWith ((data k).r ∘ Prod.snd) (data k).β 1 0 := by
  apply isHOCBFWith_of_inputs (chain_one degree contDiff_id (fun _ ↦
    ⟨classKOn_linearGain hk _, differentiable_id.const_mul k⟩))
  intro t _ r _
  refine ⟨-(k * r), mem_univ _, ?_⟩
  erw [aux_row k t r, neg_add_cancel]

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
  (S : ControlAffineSystem ℝ U)

def gap (y : ℝ × ℝ) := y.1 - y.2

theorem main_degree : (joint S A).HasRelativeDegreeOn gap univ 1 := by
  apply hasRelativeDegreeOn_one_iff.mpr
  refine ⟨univ_nonempty, fun _ _ ↦ differentiableAt_fst.sub differentiableAt_snd, ?_⟩
  intro z _ he
  have h : (joint S A).lieG gap z (0, 1) = 0 := DFunLike.congr_fun he (0, 1)
  unfold lieG gap at h
  erw [((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).sub hasFDerivAt_snd).fderiv] at h
  change S.g z.1 0 - 1 = 0 at h
  simp at h

theorem row (k t : ℝ) (y : ℝ × ℝ) (u : U) (ν : ℝ) :
    value S A (data k) t y (u, ν) = S.cbfValue id id y.1 u - (ν + y.2) := by
  have dg : DifferentiableAt ℝ (gap ∘ Prod.snd) (t, y) :=
    differentiableAt_snd.fst.sub differentiableAt_snd.snd
  change (joint S A).hocbfValue (gap ∘ Prod.snd) (data k).α 1 (t, y) (u, ν) = _
  rw [hocbfValue_one_eq_bookValue _ _ dg, bookValue_one_autonomous]
  unfold cbfValue lieF lieG gap
  erw [((hasFDerivAt_fst (𝕜 := ℝ) (p := y)).sub hasFDerivAt_snd).fderiv]
  simp only [joint, augment, zero_apply, map_zero, add_zero, fderiv_id, A, integrator, data,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, id_eq]
  change S.f y.1 - 0 + (S.g y.1 u - ν) + (y.1 - y.2) =
    S.f y.1 + S.g y.1 u + y.1 - (ν + y.2)
  ring

theorem main_chain (k : ℝ) :
    (joint S A).HasHOCBFChain (data k).margin (data k).α 1 0 :=
  chain_one (main_degree S) (contDiff_fst.sub contDiff_snd)
    (fun _ ↦ ⟨id_classKOn _, differentiable_id⟩)

theorem scalar_certificate {k : ℝ} (hk : 0 < k) : IsRACBFWith A A (data k) 0 := by
  refine ⟨degree, aux_certificate hk, main_chain A k, ?_, ?_⟩
  · intro i hi
    change i + 1 < 1 at hi
    omega
  · intro t _ y _
    apply sup_nonneg_of_mem (w := (-y.1 + y.2 - k * y.2, -(k * y.2)))
    refine ⟨⟨mem_univ _, mem_univ _, ?_⟩, ?_⟩
    · change 0 ≤ A.hocbfValue _ _ 1 _ _
      rw [aux_row, neg_add_cancel]
    · rw [row, Examples.SingleIntegrator.value]
      linarith

theorem scalar_projection {k : ℝ} (hk : 0 < k) (x r u : ℝ) :
    (∃ ν, (u, ν) ∈ inputs A A (data k) 0 (x, r)) ↔ 0 ≤ u + x + (k - 1) * r := by
  rw [(scalar_certificate hk).exists_aux_iff le_rfl rfl,
    and_iff_right (show u ∈ A.inputs from mem_univ u),
    combined, row, Examples.SingleIntegrator.value]
  change 0 ≤ u + x - (0 + r) + A.hocbfValue _ _ 1 (0, r) 0 ↔ _
  rw [aux_row]
  constructor <;> intro h <;> linarith

/-- x = 2, r = 1 is a strict start. Relative to u ≥ -2, the auxiliary
gain can enlarge, preserve or shrink the projected input set. -/
theorem three_gains :
    (2, 1) ∈ safe A A (data 2) 0 ∧
    (∀ u, (∃ ν, (u, ν) ∈ inputs A A (data 2) 0 (2, 1)) ↔ -3 ≤ u) ∧
    (∀ u, (∃ ν, (u, ν) ∈ inputs A A (data 1) 0 (2, 1)) ↔ -2 ≤ u) ∧
    (∀ u, (∃ ν, (u, ν) ∈ inputs A A (data (1 / 2)) 0 (2, 1)) ↔ -(3 / 2) ≤ u) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor <;> intro i hi <;> change i < 1 at hi <;> obtain rfl : i = 0 := by omega
    · change (0 : ℝ) ≤ 2 - 1
      norm_num
    · exact zero_le_one
  all_goals
    intro u
    rw [scalar_projection (by norm_num)]
    constructor <;> intro h <;> linarith

open Unattained (sys cbf_sup cbf_neg cbf_value output_row)

theorem sup_zero (t : ℝ) (y : ℝ × ℝ) :
    (⨆ w : decisions sys A (data 1) t y.2, (value sys A (data 1) t y w : EReal)) = 0 := by
  refine le_antisymm (iSup_le fun w ↦ EReal.coe_nonpos.mpr ?_) ?_
  · rcases w with ⟨⟨u, ν⟩, hu, _, hν⟩
    change 0 ≤ A.hocbfValue _ _ 1 (t, y.2) ν at hν
    rw [aux_row, one_mul] at hν
    rw [row]
    exact (sub_nonpos.mpr ((cbf_neg y.1 hu).le.trans hν))
  · refine (cbf_sup y.1).ge.trans (iSup_le fun u ↦ ?_)
    have hw : (u.val, -y.2) ∈ decisions sys A (data 1) t y.2 := by
      refine ⟨u.property, mem_univ _, ?_⟩
      change 0 ≤ A.hocbfValue _ _ 1 _ _
      rw [aux_row, one_mul, neg_add_cancel]
    apply le_iSup_of_le (⟨_, hw⟩ : decisions sys A (data 1) t y.2)
    simp only [row, neg_add_cancel, sub_zero, le_refl]

/-- Transfer the nonattainment mechanism of counterexample 38 to (6.30). -/
theorem unattained :
    IsRACBFWith sys A (data 1) 0 ∧ ∀ t y, inputs sys A (data 1) t y = ∅ := by
  refine ⟨⟨hasRelativeDegreeOn_one_iff.mpr ⟨univ_nonempty,
    fun _ _ ↦ differentiableAt_id, fun x _ ↦ output_row x⟩, aux_certificate zero_lt_one,
    main_chain sys 1, ?_, fun t _ y _ ↦ (sup_zero t y).ge⟩, ?_⟩
  · intro i hi
    change i + 1 < 1 at hi
    omega
  intro t y
  apply eq_empty_of_forall_notMem
  rintro ⟨u, ν⟩ ⟨⟨hu, _, hν⟩, hrow⟩
  change 0 ≤ A.hocbfValue _ _ 1 (t, y.2) ν at hν
  rw [aux_row, one_mul] at hν
  rw [row] at hrow
  exact (cbf_neg y.1 hu).not_ge (hν.trans (sub_nonneg.mp hrow))

open Examples.RACBFSecondOrder in
theorem free_max (t : ℝ) (ht : 0 ≤ t) (y : Examples.RACBFSecondOrder.State)
    (hy : y ∈ region Examples.RACBFSecondOrder.S Examples.RACBFSecondOrder.A D t) :
    ∃ w ∈ inputs Examples.RACBFSecondOrder.S Examples.RACBFSecondOrder.A D t y,
      IsMaxOn (value Examples.RACBFSecondOrder.S Examples.RACBFSecondOrder.A D t y)
        (decisions Examples.RACBFSecondOrder.S Examples.RACBFSecondOrder.A D t y.2) w ∧
      Examples.RACBFSecondOrder.A.hocbfValue (D.r ∘ Prod.snd) D.β D.m (t, y.2) w.2 = 0 :=
  certificate.exists_isMaxOn_free ht hy isCompact_Icc rfl

end

end Tests.RACBFSelection
