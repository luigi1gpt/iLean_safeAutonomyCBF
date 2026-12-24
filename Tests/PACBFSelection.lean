module

import ILeanSafeAutonomyCBF.Adaptive.PACBF
import Examples.SingleIntegrator
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.Compact

/-! # The unattained supremum of Counterexamples 28 and 38 in Definition 6.1

Use the same closed input set as in Tests/Counterexamples/Unattained,
but remove the drift. With b(x) = x and x' = -u₁ the supremum is r x
for *every* last weight r. The inert auxiliary component has input zero.
-/

open Set Filter Topology SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open SafeAutonomyCBF.PACBF

namespace PACBFSelection

noncomputable section

abbrev Decision := (ℝ × ℝ) × ℝ

def S : ControlAffineSystem ℝ (ℝ × ℝ) where
  f := fun _ ↦ 0
  g := fun _ ↦ -ContinuousLinearMap.fst ℝ ℝ ℝ
  inputs := {u | 0 ≤ u.1 ∧ 0 ≤ u.2 ∧ 1 ≤ u.1 * u.2}
  closed_inputs := (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_const (continuous_fst.mul continuous_snd)))
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def A : ControlAffineSystem ℝ ℝ where
  f := fun _ ↦ 0
  g := fun _ ↦ 0
  inputs := {0}
  closed_inputs := isClosed_singleton
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def D : Data ℝ ℝ where
  m := 1
  b := id
  p _ _ := 0
  α _ := id
  β _ _ := id

theorem pair (t z : ℝ) {s : ℝ} (hs : 0 < s) :
    ((s, 1 / s), 0) ∈ decisions S A D t z := by
  refine ⟨⟨hs.le, (one_div_pos.mpr hs).le, (mul_one_div_cancel hs.ne').ge⟩, rfl, ?_⟩
  intro i hi
  change i + 1 < 1 at hi
  omega

theorem first_pos {t z : ℝ} {w : Decision} (h : w ∈ decisions S A D t z) :
    0 < w.1.1 := by
  refine lt_of_le_of_ne h.1.1 ?_
  intro hz
  have hp : 1 ≤ w.1.1 * w.1.2 := h.1.2.2
  rw [← hz, zero_mul] at hp
  exact zero_lt_one.not_ge hp

theorem domain (t z : ℝ) :
    IsClosed (decisions S A D t z) ∧ ¬ IsCompact (decisions S A D t z) := by
  have he : decisions S A D t z = S.inputs ×ˢ A.inputs := by
    ext w
    refine ⟨fun hw ↦ ⟨hw.1, hw.2.1⟩, fun hw ↦ ⟨hw.1, hw.2, ?_⟩⟩
    intro i hi
    change i + 1 < 1 at hi
    omega
  refine ⟨he.symm ▸ S.closed_inputs.prod A.closed_inputs, ?_⟩
  intro hc
  obtain ⟨w, hw, hmin⟩ := hc.exists_isMinOn ⟨_, pair t z zero_lt_one⟩
    (show ContinuousOn (fun v : Decision ↦ v.1.1) _ from continuous_fst.fst.continuousOn)
  exact (half_lt_self (first_pos hw)).not_ge (hmin (pair t z (half_pos (first_pos hw))))

theorem row (y : ℝ × ℝ) (r : ℝ) (w : Decision) :
    value S A D y r w = -w.1.1 + r * y.1 := by
  change (joint S A).lieF Prod.fst y + (joint S A).lieG Prod.fst y w + r * y.1 = _
  simp [lieF, lieG, fderiv_fst, joint, augment, S, A]

theorem continuous_row (y : ℝ × ℝ) (r : ℝ) : Continuous (value S A D y r) := by
  rw [funext (row y r)]
  exact continuous_fst.fst.neg.add continuous_const

theorem expansion : printed S A D (fun _ ↦ 0) = value S A D := by
  funext y r w
  rw [row]
  simp [printed, leadingDrift, leadingInput, D, iteratedLieF, lieF, lieG, S, psi, fderiv_id]

/-- No optimizer exists. The sequence of admissible decisions approaches
the value r x as s tends to zero from the right. -/
theorem sup (t : ℝ) (y : ℝ × ℝ) (r : ℝ) :
    (⨆ w : decisions S A D t y.2, (value S A D y r w : EReal)) = (r * y.1 : ℝ) := by
  apply le_antisymm
  · refine iSup_le fun w ↦ EReal.coe_le_coe_iff.mpr ?_
    rw [row]
    exact add_le_of_nonpos_left (neg_nonpos.mpr (first_pos w.property).le)
  · have hs : Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hl : Tendsto (fun s : ℝ ↦ ((-s + r * y.1 : ℝ) : EReal))
        (𝓝[>] 0) (𝓝 ((r * y.1 : ℝ) : EReal)) := by
      rw [EReal.tendsto_coe]
      simpa only [neg_zero, zero_add] using hs.neg.add_const (r * y.1)
    apply le_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin] with s hs'
    refine le_iSup_of_le (⟨_, pair t y.2 hs'⟩ : decisions S A D t y.2) ?_
    rw [row]

theorem unattained (t : ℝ) (y : ℝ × ℝ) (r : ℝ) (w : decisions S A D t y.2) :
    (value S A D y r w : EReal) <
      ⨆ v : decisions S A D t y.2, (value S A D y r v : EReal) := by
  rw [sup, row, EReal.coe_lt_coe_iff]
  exact add_lt_of_neg_left _ (neg_lt_zero.mpr (first_pos w.property))

theorem certificate : IsPACBFWith S A D (value S A D) 0 := by
  constructor
  · apply hasRelativeDegreeOn_one_iff.mpr
    refine ⟨univ_nonempty, fun _ _ ↦ differentiableAt_id, ?_⟩
    intro x _ h
    have hx := DFunLike.congr_fun h (1, 1)
    simp [lieG, D, S, fderiv_id] at hx
  · intro i hi
    change i + 1 < 1 at hi
    omega
  · exact fun _ _ ↦ Examples.SingleIntegrator.id_classKOn _
  · intro i hi
    change i + 1 < 1 at hi
    omega
  · intro t _ y hy r hr
    rw [sup]
    exact EReal.coe_nonneg.mpr (mul_nonneg hr (hy 0 Nat.one_pos))

theorem selection_iff (t : ℝ) (y : ℝ × ℝ) (r : ℝ) :
    (inputs S A D (value S A D) t y r).Nonempty ↔ 0 < r * y.1 := by
  constructor
  · rintro ⟨w, hw, hr⟩
    rw [row, add_comm, ← sub_eq_add_neg, sub_nonneg] at hr
    exact (first_pos hw).trans_le hr
  · intro h
    refine ⟨_, pair t y.2 h, ?_⟩
    rw [row]
    exact (neg_add_cancel _).ge

/-- Even at a safe start, and with the actual and printed rows identical,
the certificate in (6.12) does not supply a decision in (6.14). -/
theorem boundary (t r : ℝ) :
    IsPACBFWith S A D (printed S A D (fun _ ↦ 0)) 0 ∧
    (0, 0) ∈ safe S A D t ∧
    (⨆ w : decisions S A D t 0, (value S A D (0, 0) r w : EReal)) = 0 ∧
    inputs S A D (value S A D) t (0, 0) r = ∅ := by
  rw [expansion]
  refine ⟨certificate, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro j hj
    change j < 1 at hj
    obtain rfl : j = 0 := by omega
    exact le_rfl
  · intro j hj
    change j + 1 < 1 at hj
    omega
  · simpa using sup t (0, 0) r
  · rw [← not_nonempty_iff_eq_empty, selection_iff]
    simp

end

end PACBFSelection
