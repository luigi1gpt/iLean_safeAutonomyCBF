module

import ILeanSafeAutonomyCBF
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.NormNum

/-! # A restricted CBF with relative degree one everywhere

For x′ = v + u, v′ = 0 and |u| ≤ 1, the row for b(x,v) = x has
maximum v + 1 on the boundary. The input u = 1 works throughout
the safe part of v ≥ −1. At (0,−2) no class K gain can help.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

namespace IntegralDemo.Restricted

noncomputable section

abbrev State := ℝ × ℝ

def S : ControlAffineSystem State ℝ where
  f z := (z.2, 0)
  g _ := ContinuousLinearMap.inl ℝ ℝ ℝ
  inputs := Icc (-1) 1
  closed_inputs := isClosed_Icc
  drift_lip := (LipschitzWith.prod_snd.prodMk (LipschitzWith.const _)).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def b : State → ℝ := Prod.fst
def domain : Set State := {z | -1 ≤ z.2}

theorem degree : S.HasRelativeDegreeOn b univ 1 := by
  refine hasRelativeDegreeOn_one_iff.mpr ⟨univ_nonempty, fun _ _ ↦ differentiableAt_fst, ?_⟩
  intro z _ h
  have he : S.lieG b z 1 = 0 := DFunLike.congr_fun h 1
  simp [lieG, b, fderiv_fst, S] at he

theorem row (α : ℝ → ℝ) (z : State) (u : ℝ) :
    S.cbfValue b α z u = z.2 + u + α z.1 := by
  rw [cbfValue, lieF, lieG, b, fderiv_fst]
  rfl

private theorem legal : (1 : ℝ) ∈ S.inputs :=
  ⟨neg_one_lt_zero.le.trans zero_le_one, le_rfl⟩

theorem boundary_max {α : ℝ → ℝ} (hα : α 0 = 0) (v : ℝ) :
    S.cbfValue b α (0, v) 1 = v + 1 ∧
    ∀ u ∈ S.inputs, S.cbfValue b α (0, v) u ≤ v + 1 := by
  constructor
  · simp [row, hα]
  · intro u hu
    simpa [row, hα] using hu.2

theorem witness (z : State) (hz : z ∈ domain) (hb : 0 ≤ b z) :
    (1 : ℝ) ∈ S.safeInputs b id z := by
  refine ⟨legal, ?_⟩
  rw [row]
  exact add_nonneg (neg_le_iff_add_nonneg.mp hz) hb

theorem certificate : S.IsCBFWithOn b id domain := by
  refine IsCBFWithOn.of_witness contDiff_fst ?_ (fun z _ _ ↦ degree.leading z (mem_univ z))
    (fun z hz hb ↦ ⟨1, witness z hz hb⟩)
  exact Or.inr ⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩, strictMono_id.strictMonoOn _, rfl⟩

/-- The velocity threshold is sharp among domains containing every
position at each selected velocity, even when the gain can vary. -/
theorem velocity_iff (V : Set ℝ) :
    (∃ α, S.IsCBFWithOn b α {z | z.2 ∈ V}) ↔ V ⊆ Ici (-1) := by
  constructor
  · rintro ⟨_, h⟩ v hv
    have hv' := h.boundary_bound (x := (0, v)) hv rfl
      (boundary_max (α := fun _ ↦ 0) rfl v).2
    exact neg_le_iff_add_nonneg.mpr hv'
  · exact fun h ↦ ⟨id, certificate.mono fun _ hz ↦ h hz⟩

theorem no_global : ¬ S.IsCBF b := by
  apply not_isCBF_of_boundary_bound (x := (0, -2)) (c := -1) rfl neg_one_lt_zero
  intro u hu
  have h := (boundary_max (α := fun _ ↦ 0) rfl (-2)).2 u hu
  norm_num at h
  exact h

end

end IntegralDemo.Restricted
