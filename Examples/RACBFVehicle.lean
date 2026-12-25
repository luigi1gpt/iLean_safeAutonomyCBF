module

public import Examples.PACBFVehicle
public import Examples.DoubleIntegrator
public import ILeanSafeAutonomyCBF.Adaptive.RACBF
public import ILeanSafeAutonomyCBF.Adaptive.RelaxationGap
import ILeanSafeAutonomyCBF.HOCBF.InitialGains
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Definition 6.2 for the nominal ACC model in §6.3.3

Subtract one metre from both outputs to impose the reserve in Remark 6.6.
The relative output remains the physical gap minus r. The static input
spaces are unrestricted here. The road-dependent force box is imposed
separately in the sampled control problem.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.RACBF
open Examples.ACCResistance (table Model gains)
open Examples.ACC (gap rel)
open Examples.DoubleIntegrator

namespace Examples.RACBFVehicle

@[expose] public noncomputable section

abbrev S := PACBFVehicle.S
abbrev A := integrator
abbrev State := (ℝ × ℝ) × (ℝ × ℝ)

def D : Data (ℝ × ℝ) (ℝ × ℝ) where
  m := 2
  b x := gap table.l₀ x - 1
  r z := z.1 - 1
  α := gains (1 / 10) 1
  β := gains (1 / 10) 1

section

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  {P : ControlAffineSystem E U} {c : E → ℝ}

private theorem shift (h : P.HasRelativeDegreeOn c univ 2) :
    P.HasRelativeDegreeOn (fun z ↦ c z - 1) univ 2 := by
  have hf : P.lieF (fun z ↦ c z - 1) = P.lieF c := by
    funext z
    rw [lieF, fderiv_sub_const]
    rfl
  refine ⟨univ_nonempty, by decide, ?_, ?_, ?_⟩
  · intro i hi z hz
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact (h.smooth 0 (by decide) z hz).sub_const 1
    · change DifferentiableAt ℝ (P.lieF (fun z ↦ c z - 1)) z
      rw [hf]
      exact h.smooth 1 (by decide) z hz
  · intro i hi z hz
    obtain rfl : i = 0 := by omega
    change P.lieG (fun z ↦ c z - 1) z = 0
    rw [lieG, fderiv_sub_const]
    exact h.lower 0 (by decide) z hz
  · intro z hz
    change P.lieG (P.lieF (fun z ↦ c z - 1)) z ≠ 0
    rw [hf]
    exact h.leading z hz

private theorem chain (h : P.HasRelativeDegreeOn c univ 2) (hc : ContDiff ℝ 2 c) :
    P.HasHOCBFChain (c ∘ Prod.snd) (gains (1 / 10) 1) 2 0 := by
  have hb (x : E) : DifferentiableAt ℝ c x := h.smooth 0 (by decide) x (mem_univ _)
  have hf (x : E) : DifferentiableAt ℝ (P.lieF c) x := h.smooth 1 (by decide) x (mem_univ _)
  refine ⟨?_, fun _ _ _ ↦ (hc.comp contDiff_snd).contDiffAt, ?_, ?_, ?_, ?_⟩
  · exact hasTimeRelativeDegreeOn_autonomous_iff.mpr
      (h.mono (subset_univ _) ((nonempty_Ici.prod univ_nonempty).image _))
  · intro i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact Or.inr ⟨classKOn_linearGain (by norm_num : (0 : ℝ) < 1 / 10) _,
        (differentiable_id.const_mul (1 / 10)).differentiableOn⟩
    · exact Or.inr ⟨classKOn_linearGain (by norm_num : (0 : ℝ) < 1) _,
        (differentiable_id.const_mul 1).differentiableOn⟩
  · intro i hi t _ x
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact (hb x).comp (f := Prod.snd) (g := c) (t, x) differentiableAt_snd
    · rw [hocbfPsi_autonomous]
      exact ((hf x).add ((hb x).const_mul (1 / 10))).comp (t, x) differentiableAt_snd
  · intro i hi t _ x
    obtain rfl : i = 0 := by omega
    exact h.lower 0 (by decide) x (mem_univ _)
  · intro t _ x
    rw [show 2 - 1 = (1 : ℕ) by decide, hocbfPsi_autonomous, iteratedTotalF_autonomous]
    change P.lieG (fun z ↦ P.lieF c z + 1 / 10 * c z) x = P.lieG (P.lieF c) x
    apply ContinuousLinearMap.ext
    intro u
    have hg : fderiv ℝ c x (P.g x u) = 0 := DFunLike.congr_fun
      (h.lower 0 (by decide) x (mem_univ _)) u
    rw [lieG]
    erw [((hf x).hasFDerivAt.add ((hb x).hasFDerivAt.const_mul (1 / 10))).fderiv]
    simp only [lieG, ContinuousLinearMap.comp_apply, add_apply, smul_apply, smul_eq_mul, hg,
      mul_zero, add_zero]

end

theorem degree : S.HasRelativeDegreeOn D.b univ D.m :=
  shift (P := S) (c := gap table.l₀) PACBFVehicle.degree

theorem aux_degree : A.HasRelativeDegreeOn D.r univ 2 :=
  shift position_degree

private theorem auxF : A.lieF D.r = Prod.snd := by
  funext z
  change A.lieF (fun z ↦ z.1 - 1) z = _
  rw [lieF, fderiv_sub_const, fderiv_fst]
  rfl

theorem aux_value (t : ℝ) (z : ℝ × ℝ) (ν : ℝ) :
    A.hocbfValue (D.r ∘ Prod.snd) D.β D.m (t, z) ν =
      Gap.aux (1 / 10) 1 1 z.1 z.2 ν := by
  refine (linear_penalty_values aux_degree (mem_univ z)
    (fun i ↦ if i = 0 then 1 / 10 else 1) t ν).1.trans ?_
  rw [iteratedLieF_succ, iteratedLieF_succ, iteratedLieF_zero, auxF]
  simp [A, lieF_velocity, lieG_velocity, D, Gap.aux]
  ring

theorem aux_certificate : A.IsHOCBFWith (D.r ∘ Prod.snd) D.β D.m 0 := by
  apply isHOCBFWith_of_inputs (chain aux_degree (contDiff_fst.sub contDiff_const))
  intro t _ z _
  refine ⟨-((1 / 10 + 1) * z.2 + 1 / 10 * (z.1 - 1)), mem_univ _, ?_⟩
  erw [aux_value]
  exact le_of_eq (by unfold Gap.aux; ring)

private def margin (y : State) : ℝ := D.b y.1 - D.r y.2

private def speed (y : State) : ℝ := rel table.vp y.1 - y.2.2

private theorem marginF : (joint S A).lieF margin = speed := by
  funext y
  have h := (((hasFDerivAt_fst (𝕜 := ℝ) (p := y)).snd.sub_const table.l₀).sub_const 1).sub
    (hasFDerivAt_snd.fst.sub_const 1)
  rw [lieF]
  erw [h.fderiv]
  simp [joint, augment, S, PACBFVehicle.S, Model.system, A, integrator, speed]

private theorem marginG (y : State) : (joint S A).lieG margin y = 0 := by
  have h := (((hasFDerivAt_fst (𝕜 := ℝ) (p := y)).snd.sub_const table.l₀).sub_const 1).sub
    (hasFDerivAt_snd.fst.sub_const 1)
  rw [lieG]
  erw [h.fderiv]
  apply ContinuousLinearMap.ext
  intro w
  simp [joint, augment, S, PACBFVehicle.S, Model.system, A, integrator]

private theorem speedF (y : State) :
    (joint S A).lieF speed y = table.movingResistance y.1.1 / table.mass := by
  have h := ((hasFDerivAt_fst (𝕜 := ℝ) (p := y)).fst.const_sub table.vp).sub hasFDerivAt_snd.snd
  rw [lieF]
  erw [h.fderiv]
  simp [joint, augment, S, PACBFVehicle.S, Model.system, A, integrator, neg_div]

private theorem speedG (y : State) (w : ℝ × ℝ) :
    (joint S A).lieG speed y w = -(w.1 / table.mass) - w.2 := by
  have h := ((hasFDerivAt_fst (𝕜 := ℝ) (p := y)).fst.const_sub table.vp).sub hasFDerivAt_snd.snd
  rw [lieG]
  erw [h.fderiv]
  simp [joint, augment, S, PACBFVehicle.S, Model.system, A, integrator, div_eq_mul_inv, mul_comm]

private theorem main_degree : (joint S A).HasRelativeDegreeOn margin univ 2 := by
  refine ⟨univ_nonempty, by decide, ?_, ?_, ?_⟩
  · intro i hi y _
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact ((differentiableAt_fst.snd.sub_const table.l₀).sub_const 1).sub
        (differentiableAt_snd.fst.sub_const 1)
    · change DifferentiableAt ℝ ((joint S A).lieF margin) y
      rw [marginF]
      exact (differentiableAt_fst.fst.const_sub table.vp).sub differentiableAt_snd.snd
  · intro i hi y _
    obtain rfl : i = 0 := by omega
    exact marginG y
  · intro y _
    change (joint S A).lieG ((joint S A).lieF margin) y ≠ 0
    rw [marginF]
    intro h
    have hz := speedG y (0, 1)
    norm_num [h] at hz

theorem main_chain : (joint S A).HasHOCBFChain D.margin D.α D.m 0 := by
  apply chain main_degree
  unfold margin D gap
  fun_prop

private theorem smooth_value (t : ℝ) (y : State) (w : ℝ × ℝ) :
    value S A D t y w = (table.movingResistance y.1.1 - w.1) / table.mass - w.2 +
      (1 / 10 + 1) * (rel table.vp y.1 - y.2.2) + 1 / 10 * (gap table.l₀ y.1 - y.2.1) := by
  refine (linear_penalty_values main_degree (mem_univ y)
    (fun i ↦ if i = 0 then 1 / 10 else 1) t w).1.trans ?_
  rw [iteratedLieF_succ, iteratedLieF_succ, iteratedLieF_zero, marginF, speedF, speedG]
  simp only [margin, D, speed, ite_true, ite_false, Nat.one_ne_zero]
  ring

theorem main_value (t : ℝ) (x : ℝ × ℝ) (r q u ν : ℝ) (hv : 0 < x.1) :
    value S A D t (x, r, q) (u, ν) =
      Gap.main (1 / 10) 1 0 0 (gap table.l₀ x) (rel table.vp x) r q
        (table.acceleration x.1 u) ν := by
  rw [smooth_value]
  simp only [table.moving_eq hv, Gap.main, Model.acceleration]
  ring

theorem inputs_iff (t : ℝ) (x : ℝ × ℝ) (r q u ν : ℝ) (hv : 0 < x.1) :
    (u, ν) ∈ inputs S A D t (x, r, q) ↔
      0 ≤ Gap.main (1 / 10) 1 0 0 (gap table.l₀ x) (rel table.vp x) r q
        (table.acceleration x.1 u) ν ∧ 0 ≤ Gap.aux (1 / 10) 1 1 r q ν := by
  change (u ∈ S.inputs ∧ ν ∈ auxInputs A D t (r, q)) ∧
    0 ≤ value S A D t (x, r, q) (u, ν) ↔ _
  rw [and_iff_right (show u ∈ S.inputs from mem_univ _), auxInputs, mem_hocbfInputs_iff,
    aux_value, and_iff_right (show ν ∈ A.inputs from mem_univ _), main_value t x r q u ν hv,
    and_comm]

theorem safe_iff (t : ℝ) (x : ℝ × ℝ) (r q : ℝ) :
    (x, r, q) ∈ safe S A D t ↔ r ≤ gap table.l₀ x ∧
      0 ≤ Gap.level (1 / 10) 0 (gap table.l₀ x) (rel table.vp x) r q ∧
      1 ≤ r ∧ 0 ≤ q + 1 / 10 * (r - 1) := by
  change ((x, r, q) ∈ (joint S A).hocbfRegion (margin ∘ Prod.snd) (gains (1 / 10) 1) 2 t ∧
    (r, q) ∈ A.hocbfRegion (D.r ∘ Prod.snd) (gains (1 / 10) 1) 2 t) ↔ _
  rw [gains, mem_linear_penalty_region_iff, mem_linear_penalty_region_iff, marginF, auxF]
  simp only [and_assoc, margin, speed, D, Gap.level, sub_zero, sub_sub_sub_cancel_right,
    sub_nonneg, ite_true]

/-- Definition 6.2 for the smooth plant *before* intersecting its commands
with a time-varying input box. Both terminal rows can be made zero. -/
theorem certificate : IsRACBFWith S A D 0 := by
  refine ⟨degree, aux_certificate, main_chain, ?_, ?_⟩
  · intro i hi
    change i + 1 < 2 at hi
    obtain rfl : i = 0 := by omega
    exact (contDiff_const.mul contDiff_id).contDiffOn
  intro t _ y _
  let ν := -((1 / 10 + 1) * y.2.2 + 1 / 10 * (y.2.1 - 1))
  let a := -ν + (1 / 10 + 1) * (rel table.vp y.1 - y.2.2) + 1 / 10 * (gap table.l₀ y.1 - y.2.1)
  let u := table.movingResistance y.1.1 + a * table.mass
  apply sup_nonneg_of_mem (w := (u, ν))
  refine ⟨⟨mem_univ _, mem_univ _, ?_⟩, ?_⟩
  · rw [aux_value]
    exact le_of_eq (by dsimp only [Gap.aux, ν]; ring)
  · rw [smooth_value]
    dsimp only [u]
    rw [sub_add_cancel_left, neg_div, mul_div_cancel_right₀ a table.mass_pos.ne']
    exact le_of_eq (by unfold a; ring)

end
end Examples.RACBFVehicle
