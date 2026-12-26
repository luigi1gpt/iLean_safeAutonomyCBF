module

import Examples.DoubleIntegrator
import ILeanSafeAutonomyCBF.Feasibility.SecondOrder
import ILeanSafeAutonomyCBF.HOCBF.InitialGains
import ILeanSafeAutonomyCBF.Synthesis.AdaptiveComparison
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Two double integrators with common gains 4z

The RACBF certificate holds on the nominal plant with unrestricted
static inputs. Intersect with the frozen physical box only in the QP.
At the comparison point both first levels are strictly positive.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.RACBF
open Examples.DoubleIntegrator

namespace Tests.RACBFBoundary

noncomputable section

abbrev State := (ℝ × ℝ) × (ℝ × ℝ)
abbrev S := integrator

def D : Data (ℝ × ℝ) (ℝ × ℝ) :=
  ⟨2, Prod.fst, Prod.fst, fun _ z ↦ 4 * z, fun _ z ↦ 4 * z⟩

def R (box : PACBF.TimedBox ℝ Unit) : Design (ℝ × ℝ) (ℝ × ℝ) ℝ Unit D where
  plant := S
  aux := S
  bounds := box
  error z := z.2 + (z.1 - 1 / 2)
  rate := 1
  rate_pos := zero_lt_one
  C s := s ^ 2
  weight := 1
  weight_pos := zero_lt_one

private theorem chain {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {P : ControlAffineSystem E U} {c : E → ℝ}
    (h : P.HasRelativeDegreeOn c univ 2) (hc : ContDiff ℝ 2 c) :
    P.HasHOCBFChain (c ∘ Prod.snd) (fun _ z ↦ 4 * z) 2 0 := by
  have hb (x : E) : DifferentiableAt ℝ c x := h.smooth 0 (by decide) _ (mem_univ _)
  have hf (x : E) : DifferentiableAt ℝ (P.lieF c) x := h.smooth 1 (by decide) _ (mem_univ _)
  refine ⟨?_, fun _ _ _ ↦ (hc.comp contDiff_snd).contDiffAt, ?_, ?_, ?_, ?_⟩
  · exact hasTimeRelativeDegreeOn_autonomous_iff.mpr
      (h.mono (subset_univ _) ((nonempty_Ici.prod univ_nonempty).image _))
  · exact fun _ _ ↦ Or.inr ⟨classKOn_linearGain (by norm_num : (0 : ℝ) < 4) _,
      (differentiable_id.const_mul 4).differentiableOn⟩
  · intro i hi t _ x
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact (hb x).comp (f := Prod.snd) (g := c) (t, x) differentiableAt_snd
    · rw [hocbfPsi_autonomous]
      exact ((hf x).add ((hb x).const_mul 4)).comp (t, x) differentiableAt_snd
  · intro i hi t _ x
    obtain rfl : i = 0 := by omega
    exact h.lower 0 (by decide) x (mem_univ _)
  · intro t _ x
    rw [show 2 - 1 = (1 : ℕ) by decide, hocbfPsi_autonomous, iteratedTotalF_autonomous]
    change P.lieG (fun z ↦ P.lieF c z + 4 * c z) x = P.lieG (P.lieF c) x
    apply ContinuousLinearMap.ext
    intro u
    have hg : fderiv ℝ c x (P.g x u) = 0 := DFunLike.congr_fun
      (h.lower 0 (by decide) x (mem_univ _)) u
    rw [lieG]
    erw [((hf x).hasFDerivAt.add ((hb x).hasFDerivAt.const_mul 4)).fderiv]
    simp only [lieG, ContinuousLinearMap.comp_apply, add_apply, smul_apply, smul_eq_mul, hg,
      mul_zero, add_zero]

private def gap (y : State) := y.1.1 - y.2.1
private def speed (y : State) := y.1.2 - y.2.2

private theorem gapF : (joint S S).lieF gap = speed := by
  funext y
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := y)).fst.sub hasFDerivAt_snd.fst
  rw [lieF]
  erw [h.fderiv]
  simp [joint, augment, S, integrator, speed]

private theorem gapG (y : State) : (joint S S).lieG gap y = 0 := by
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := y)).fst.sub hasFDerivAt_snd.fst
  rw [lieG]
  erw [h.fderiv]
  apply ContinuousLinearMap.ext
  intro w
  simp [joint, augment, S, integrator]

private theorem speedF (y : State) : (joint S S).lieF speed y = 0 := by
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := y)).snd.sub hasFDerivAt_snd.snd
  rw [lieF]
  erw [h.fderiv]
  simp [joint, augment, S, integrator]

private theorem speedG (y : State) (w : ℝ × ℝ) : (joint S S).lieG speed y w = w.1 - w.2 := by
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := y)).snd.sub hasFDerivAt_snd.snd
  rw [lieG]
  erw [h.fderiv]
  simp [joint, augment, S, integrator]

private theorem gap_degree : (joint S S).HasRelativeDegreeOn gap univ 2 := by
  refine ⟨univ_nonempty, by decide, ?_, ?_, ?_⟩
  · intro i hi y _
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact differentiableAt_fst.fst.sub differentiableAt_snd.fst
    · change DifferentiableAt ℝ ((joint S S).lieF gap) y
      rw [gapF]
      exact differentiableAt_fst.snd.sub differentiableAt_snd.snd
  · intro i hi y _
    obtain rfl : i = 0 := by omega
    exact gapG y
  · intro y _
    change (joint S S).lieG ((joint S S).lieF gap) y ≠ 0
    rw [gapF]
    intro h
    have hz := speedG y (1, 0)
    norm_num [h] at hz

theorem aux_value (t : ℝ) (z : ℝ × ℝ) (ν : ℝ) :
    S.hocbfValue (D.r ∘ Prod.snd) D.β D.m (t, z) ν = ν + 8 * z.2 + 16 * z.1 := by
  refine (linear_penalty_values position_degree (mem_univ z) (fun _ ↦ 4) t ν).1.trans ?_
  rw [iteratedLieF_succ, iteratedLieF_succ, iteratedLieF_zero, lieF_position, lieF_velocity,
    lieG_velocity]
  simp
  ring

theorem main_value (t : ℝ) (y : State) (w : ℝ × ℝ) :
    value S S D t y w = w.1 - w.2 + 8 * (y.1.2 - y.2.2) + 16 * (y.1.1 - y.2.1) := by
  refine (linear_penalty_values gap_degree (mem_univ y) (fun _ ↦ 4) t w).1.trans ?_
  rw [iteratedLieF_succ, iteratedLieF_succ, iteratedLieF_zero, gapF, speedF, speedG]
  unfold gap speed
  ring

theorem certificate : IsRACBFWith S S D 0 := by
  refine ⟨position_degree, ?_, chain gap_degree (contDiff_fst.fst.sub contDiff_snd.fst),
    fun _ _ ↦ (contDiff_const.mul contDiff_id).contDiffOn, ?_⟩
  · apply isHOCBFWith_of_inputs (chain position_degree contDiff_fst)
    intro t _ z _
    refine ⟨-8 * z.2 - 16 * z.1, mem_univ _, ?_⟩
    erw [aux_value t z]
    exact le_of_eq (by ring)
  · intro t _ y _
    let w : ℝ × ℝ := (-8 * y.1.2 - 16 * y.1.1, -8 * y.2.2 - 16 * y.2.1)
    apply sup_nonneg_of_mem (w := w)
    refine ⟨⟨mem_univ _, mem_univ _, ?_⟩, ?_⟩
    · rw [aux_value]
      exact le_of_eq (by dsimp [w]; ring)
    · rw [main_value]
      exact le_of_eq (by dsimp [w]; ring)

def start : State := ((1, -2), (1/2, -1))

theorem levels :
    psi S S D 0 (0, start) = 1 / 2 ∧ psi S S D 1 (0, start) = 1 ∧
    S.hocbfPsi (D.r ∘ Prod.snd) D.β 0 (0, start.2) = 1 / 2 ∧
    S.hocbfPsi (D.r ∘ Prod.snd) D.β 1 (0, start.2) = 1 := by
  have h₁ : psi S S D 1 (0, start) = speed start + 4 * gap start := by
    change (joint S S).hocbfPsi (gap ∘ Prod.snd) D.α 1 (0, start) = _
    rw [hocbfPsi_autonomous]
    change (joint S S).lieF gap start + 4 * gap start = _
    rw [gapF]
  have h₂ : S.hocbfPsi (D.r ∘ Prod.snd) D.β 1 (0, start.2) = start.2.2 + 4 * start.2.1 := by
    rw [hocbfPsi_autonomous]
    change integrator.lieF Prod.fst start.2 + 4 * start.2.1 = _
    rw [lieF_position]
  rw [h₁, h₂]
  change 1 - 1 / 2 = (1 / 2 : ℝ) ∧ _ ∧ (1 / 2 : ℝ) = 1 / 2 ∧ _
  norm_num [speed, gap, start]

theorem initial : start ∈ safe S S D 0 := by
  obtain ⟨ha, hb, hc, hd⟩ := levels
  constructor
  · intro i hi
    change i < 2 at hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact le_trans (by norm_num) ha.ge
    · exact le_trans zero_le_one hb.ge
  · intro i hi
    change i < 2 at hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact le_trans (by norm_num) hc.ge
    · exact le_trans zero_le_one hd.ge

theorem rows (u ν : ℝ) :
    value S S D 0 start (u, ν) = u - ν ∧
    S.hocbfValue (D.r ∘ Prod.snd) D.β D.m (0, start.2) ν = ν := by
  rw [main_value, aux_value]
  dsimp [start]
  constructor <;> ring

theorem eliminated (t : ℝ) (y : State) (u : ℝ) :
    combined S S D t y u = u + 8 * y.1.2 + 16 * y.1.1 := by
  rw [combined, main_value, aux_value]
  dsimp
  ring

theorem projection (box : PACBF.TimedBox ℝ Unit)
    (hb : ∀ u : ℝ, u ∈ (box.atTime 0).inputs ↔ u ∈ Icc (-4 : ℝ) 4) :
    AdaptiveComparison.relaxationCommands ((R box).point 0 ((1, -2), (1/2, -1))) = Icc 0 4 := by
  ext u
  refine ((R box).command_iff 0 start certificate le_rfl rfl u).trans ?_
  change (u ∈ (univ : Set ℝ) ∩ (box.atTime 0).inputs ∧ 0 ≤ combined S S D 0 start u) ↔ _
  rw [univ_inter, hb, eliminated, mem_Icc, mem_Icc]
  norm_num [start]
  constructor
  · exact fun h ↦ ⟨h.2, h.1.2⟩
  · exact fun h ↦ ⟨⟨le_trans (by norm_num) h.1, h.2⟩, h.1⟩

/-- Equations (6.31) and (6.32) with target 1/2, k₁ = 1, rate 1. -/
theorem tracking (box : PACBF.TimedBox ℝ Unit) (ν : ℝ) :
    (R box).error start.2 = -1 ∧
    S.lieF (R box).error start.2 + S.lieG (R box).error start.2 ν = ν - 1 := by
  refine ⟨by norm_num [R, start], ?_⟩
  have he := (hasFDerivAt_snd (𝕜 := ℝ) (p := start.2)).add
    (hasFDerivAt_fst.sub_const (1 / 2 : ℝ))
  rw [lieF, lieG]
  erw [he.fderiv]
  simp [S, integrator, start, sub_eq_add_neg, add_comm]

theorem soft (box : PACBF.TimedBox ℝ Unit) (u ν : ℝ) :
    ((R box).point 0 start).residual (u, ν) = 3 - 2 * ν := by
  have hd : DifferentiableAt ℝ (R box).error start.2 :=
    differentiableAt_snd.add (differentiableAt_fst.sub_const _)
  refine (PACBF.trackingCLF_value S hd 1 ν).trans ?_
  rw [(tracking box ν).1, (tracking box ν).2]
  ring

theorem feasible_iff (box : PACBF.TimedBox ℝ Unit) (u ν δ : ℝ) :
    ((R box).point 0 start).Feasible ((u, ν), δ) ↔
      u ∈ (box.atTime 0).inputs ∧ 0 ≤ ν ∧ ν ≤ u ∧ 3 - 2 * ν ≤ δ := by
  change (((u, ν) ∈ inputs S S D 0 start ∧ u ∈ (box.atTime 0).inputs) ∧
    ((R box).point 0 start).residual (u, ν) ≤ δ) ↔ _
  rw [soft, RACBF.inputs, mem_ofPred_eq, decisions, mem_prod, auxInputs, mem_hocbfInputs_iff,
    (rows u ν).1, (rows u ν).2, sub_nonneg]
  simp [S, integrator, and_assoc, and_comm, and_left_comm]

theorem feasible (box : PACBF.TimedBox ℝ Unit)
    (hb : ∀ u : ℝ, u ∈ (box.atTime 0).inputs ↔ u ∈ Icc (-4 : ℝ) 4) :
    ((R box).point 0 start).Feasible ((0, 0), 3) := by
  rw [feasible_iff, hb]
  norm_num

end

end Tests.RACBFBoundary
