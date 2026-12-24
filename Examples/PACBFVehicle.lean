module

public import Examples.ACCTable
public import Examples.PACBFCruise
public import ILeanSafeAutonomyCBF.Adaptive.PACBF
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# PACBF for the force-driven ACC plant in Section 6.2.3

Use the smooth extension of (4.2) with the parameters of Table 4.1.
The literal drag law is recovered at positive speed. To model (6.23)
separately from the plant, leave the static force unrestricted. A
Definition 6.1 certificate here does not certify a tightened force box.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.PACBF
open Examples.ACCResistance (table Model)
open Examples.ACC (gap rel)

namespace Examples.PACBFVehicle

@[expose] public noncomputable section

/-- State ((speed, distance), first penalty). -/
abbrev State := (ℝ × ℝ) × ℝ

def S : ControlAffineSystem (ℝ × ℝ) ℝ :=
  { table.system with inputs := univ, closed_inputs := isClosed_univ }

/-- The single auxiliary integrator has no hard input bound beyond (6.11). -/
def A : ControlAffineSystem ℝ ℝ where
  f _ := 0
  g _ := ContinuousLinearMap.id ℝ ℝ
  inputs := univ
  closed_inputs := isClosed_univ
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def D : Data (ℝ × ℝ) ℝ where
  m := 2
  b := gap table.l₀
  p _ := id
  α _ := id
  β _ _ := id

theorem dynamics {x : ℝ × ℝ} (hv : 0 < x.1) (u : ℝ) :
    S.f x + S.g x u = (table.acceleration x.1 u, rel table.vp x) :=
  table.dynamics hv u

theorem degree : S.HasRelativeDegreeOn D.b univ D.m := by
  have h := table.degree
  refine ⟨h.nonempty, h.pos, ?_, ?_, h.leading⟩
  · intro j hj
    change j < 2 at hj
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact h.smooth 0 (by decide)
    · exact h.smooth 1 (by decide)
  · intro j hj
    change j + 1 < 2 at hj
    obtain rfl : j = 0 := by omega
    exact h.lower 0 (by decide)

theorem aux_degree : A.HasRelativeDegreeOn id univ 1 := by
  apply hasRelativeDegreeOn_one_iff.mpr
  refine ⟨univ_nonempty, fun _ _ ↦ differentiableAt_id, ?_⟩
  intro z _ h
  have hz := DFunLike.congr_fun h 1
  simp [lieG, A, fderiv_id] at hz

theorem aux_row_eq (t p ν : ℝ) :
    A.hocbfValue (id ∘ Prod.snd) (fun _ ↦ id) 1 (t, p) ν = ν + p := by
  rw [hocbfValue, hocbfPsi_autonomous]
  change A.lieF id p + p + A.lieG id p ν = _
  simp [lieF, lieG, A, fderiv_id, add_comm]

theorem aux_iff (t p ν : ℝ) :
    ν ∈ A.hocbfInputs (id ∘ Prod.snd) (fun _ ↦ id) 1 (t, p) ↔ 0 ≤ ν + p := by
  rw [mem_hocbfInputs_iff, aux_row_eq]
  exact and_iff_right (mem_univ _)

theorem decisions_iff (t p : ℝ) (w : ℝ × ℝ) :
    w ∈ decisions S A D t p ↔ 0 ≤ w.2 + p := by
  constructor
  · intro h
    exact (aux_iff t p w.2).mp (h.2.2 0 (by decide))
  · intro hν
    refine ⟨mem_univ _, mem_univ _, ?_⟩
    intro j hj
    change j + 1 < 2 at hj
    obtain rfl : j = 0 := by omega
    exact (aux_iff t p w.2).mpr hν

private theorem id_gain : ClassKOn id (Ici 0) :=
  ⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩, strictMono_id.strictMonoOn _, rfl⟩

theorem aux_certificate : A.IsHOCBFWith (id ∘ Prod.snd) (fun _ ↦ id) 1 0 := by
  apply isHOCBFWith_of_inputs _ (fun t _ p _ ↦ ⟨-p, (aux_iff t p _).mpr (by simp)⟩)
  refine ⟨?_, fun _ _ _ ↦ contDiff_snd.contDiffAt, ?_, ?_, ?_, fun _ _ _ ↦ rfl⟩
  · apply hasTimeRelativeDegreeOn_autonomous_iff.mpr
    exact aux_degree.mono (subset_univ _) ((nonempty_Ici.prod univ_nonempty).image _)
  · exact fun _ _ ↦ Or.inr ⟨id_gain, differentiable_id.differentiableOn⟩
  · intro j hj _ _ _
    obtain rfl : j = 0 := by omega
    exact differentiableAt_snd
  · intro j hj
    omega

theorem first : psi S A D 1 = fun y ↦ rel table.vp y.1 + y.2 * gap table.l₀ y.1 := by
  funext y
  change (joint S A).lieF (fun a ↦ a.1.2 - table.l₀) y + y.2 * gap table.l₀ y.1 = _
  rw [lieF, fderiv_sub_const]
  erw [(hasFDerivAt_fst (𝕜 := ℝ) (p := y)).snd.fderiv]
  simp [joint, augment, S, Model.system]

theorem regular : Regular S A D := by
  constructor
  · intro j hj
    change j < 2 at hj
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact differentiable_fst.snd.sub_const _
    · rw [first]
      exact (differentiable_fst.fst.const_sub _).add
        (differentiable_snd.mul (differentiable_fst.snd.sub_const _))
  · intro j hj y
    change j + 1 < 2 at hj
    obtain rfl : j = 0 := by omega
    change (joint S A).lieG (fun a ↦ a.1.2 - table.l₀) y = 0
    rw [lieG, fderiv_sub_const]
    erw [(hasFDerivAt_fst (𝕜 := ℝ) (p := y)).snd.fderiv]
    apply ContinuousLinearMap.ext
    intro w
    simp [joint, augment, S, Model.system]

theorem signs : Signs D :=
  ⟨fun _ _ _ hx ↦ hx.le, fun _ _ _ _ _ hx ↦ hx.le⟩

theorem drift (y : State) :
    (joint S A).lieF (psi S A D 1) y =
      table.movingResistance y.1.1 / table.mass + y.2 * rel table.vp y.1 := by
  have h := hasFDerivAt_fst (𝕜 := ℝ) (p := y)
  rw [first, lieF]
  unfold rel gap
  erw [((h.fst.const_sub table.vp).add (hasFDerivAt_snd.mul (h.snd.sub_const table.l₀))).fderiv]
  simp [joint, augment, S, Model.system, A, neg_div, rel, add_comm]

theorem row (y : State) (w : ℝ × ℝ) :
    (joint S A).lieG (psi S A D 1) y w = -(w.1 / table.mass) + w.2 * gap table.l₀ y.1 := by
  have h := hasFDerivAt_fst (𝕜 := ℝ) (p := y)
  rw [first, lieG]
  unfold rel gap
  erw [((h.fst.const_sub table.vp).add (hasFDerivAt_snd.mul (h.snd.sub_const table.l₀))).fderiv]
  simp [joint, augment, S, Model.system, A, div_eq_mul_inv, mul_comm]

theorem smooth_value (y : State) (r : ℝ) (w : ℝ × ℝ) :
    value S A D y r w = (table.movingResistance y.1.1 - w.1) / table.mass +
      (y.2 + r) * rel table.vp y.1 + (w.2 + r * y.2) * gap table.l₀ y.1 := by
  change (joint S A).lieF (psi S A D 1) y + (joint S A).lieG (psi S A D 1) y w +
    r * psi S A D 1 y = _
  rw [drift, row, first]
  ring

theorem exact_value (y : State) (r : ℝ) (w : ℝ × ℝ) (hv : 0 < y.1.1) :
    value S A D y r w = -table.acceleration y.1.1 w.1 +
      (y.2 + r) * rel table.vp y.1 + (w.2 + r * y.2) * gap table.l₀ y.1 := by
  rw [smooth_value, table.moving_eq hv, Model.acceleration, ← neg_div, neg_sub]

/-- The earlier acceleration-based formula with acceleration obtained from force. -/
theorem cruise_value (y : State) (r : ℝ) (w : ℝ × ℝ) (hv : 0 < y.1.1) :
    value S A D y r w = Examples.ACC.PACBF.row table.vp table.l₀ y.1 y.2 w.2 r
      (table.acceleration y.1.1 w.1) := by
  rw [exact_value _ _ _ hv, Examples.ACC.PACBF.row, Examples.ACC.PACBF.level]
  ring

/-- Holding p₁ constant reproduces the actual HOCBF row from (4.5). -/
theorem frozen_eq (y : State) (t r u : ℝ) (hv : 0 < y.1.1) :
    value S A D y r (u, 0) = table.system.hocbfValue (Examples.ACC.output table.l₀)
      (Examples.ACCResistance.gains y.2 r) 2 (t, y.1) u := by
  rw [exact_value _ _ _ hv, (table.values y.2 r t hv u).1, Model.cap, Model.acceleration]
  dsimp only
  ring

theorem safe_iff (y : State) (t : ℝ) :
    y ∈ safe S A D t ↔ 0 ≤ gap table.l₀ y.1 ∧
      0 ≤ rel table.vp y.1 + y.2 * gap table.l₀ y.1 ∧ 0 ≤ y.2 := by
  constructor
  · intro h
    have hp := h.1 1 (by decide)
    rw [first] at hp
    exact ⟨h.1 0 (by decide), hp, h.2 0 (by decide) 0 (by decide)⟩
  · rintro ⟨hx, hp, hz⟩
    constructor
    · intro j hj
      change j < 2 at hj
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · exact hx
      · rw [first]
        exact hp
    · intro j hj i hi
      change j + 1 < 2 at hj
      change i < 2 - (j + 1) at hi
      obtain rfl : i = 0 := by omega
      exact hz

/-- The experiment starts at 20 m/s. Table 4.1 supplies the physical
parameters, but its initial speed of 6 m/s is not reused. -/
theorem initial : (((20, 100), 1 / 10) : State) ∈ safe S A D 0 := by
  rw [safe_iff]
  norm_num [gap, rel, table]

theorem leading_drift (y : State) :
    leadingDrift S A D y = table.movingResistance y.1.1 / table.mass := by
  simp only [leadingDrift, D, Nat.reduceSub, Finset.sum_range_one, Nat.reduceAdd]
  change table.system.lieF (table.system.lieF (gap table.l₀)) y.1 +
    A.lieF id y.2 * _ = _
  rw [table.lieF_gap]
  unfold rel
  simp [lieF, fderiv_const_sub, fderiv_fst, Model.system, A, neg_div]

theorem leading_input (y : State) (w : ℝ × ℝ) :
    leadingInput S A D y w = -(w.1 / table.mass) + w.2 * gap table.l₀ y.1 := by
  simp only [leadingInput, D, Nat.reduceSub, Finset.sum_range_one, Nat.reduceAdd]
  change table.system.lieG (table.system.lieF (gap table.l₀)) y.1 w.1 +
    A.lieG id y.2 w.2 * gap table.l₀ y.1 = _
  rw [table.lieF_gap, table.lieG_rel]
  simp [lieG, A, fderiv_id]

def O (y : State) := y.2 * rel table.vp y.1

theorem remainder_eq : remainder S A D = O := by
  funext y
  change (joint S A).lieF (psi S A D 1) y - leadingDrift S A D y = _
  rw [drift, leading_drift, add_sub_cancel_left]
  rfl

theorem expansion : printed S A D O = value S A D := by
  funext y r
  apply funext
  apply (printed_eq_value_iff O y r).mpr
  exact ⟨congrFun remainder_eq.symm y, fun w ↦ (leading_input y w).trans (row y w).symm⟩

/-- An equality witness for the unbounded physical input of S. -/
theorem witness (t : ℝ) (y : State) (r : ℝ) :
    ∃ u, (u, -y.2) ∈ PACBF.inputs S A D (value S A D) t y r ∧
      value S A D y r (u, -y.2) = 0 := by
  let a := (y.2 + r) * rel table.vp y.1 + (-y.2 + r * y.2) * gap table.l₀ y.1
  let u := table.movingResistance y.1.1 + a * table.mass
  have he : value S A D y r (u, -y.2) = 0 := by
    rw [smooth_value]
    dsimp only [u]
    rw [sub_add_cancel_left, neg_div, mul_div_cancel_right₀ a table.mass_pos.ne']
    unfold a
    ring
  exact ⟨u, ⟨(decisions_iff _ _ _).mpr (by simp), he.ge⟩, he⟩

theorem certificate : IsPACBFWith S A D (value S A D) 0 := by
  refine ⟨degree, ?_, fun _ _ ↦ id_gain, ?_, ?_⟩
  · intro j hj
    change j + 1 < 2 at hj
    obtain rfl : j = 0 := by omega
    exact aux_certificate
  · intro j hj
    exact contDiff_id.contDiffOn
  · intro t _ y _ r _
    obtain ⟨_, h, _⟩ := witness t y r
    exact sup_nonneg_of_mem h

theorem printed_certificate : IsBookPACBFWith S A D O 0 := by
  rw [IsBookPACBFWith, expansion]
  exact certificate

theorem existential_certificate : IsPACBF S A (gap table.l₀) (fun _ ↦ id) 2 0 :=
  ⟨D.α, D.β, certificate⟩

end

end Examples.PACBFVehicle
