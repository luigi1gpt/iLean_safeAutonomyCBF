module

import ILeanSafeAutonomyCBF
import Examples.SingleIntegrator
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A certified barrier still needs an interval solution

The control system is x' = u, y' = 2 (1 + y)² (u + 2), with -2 ≤ u ≤ 0.
The barrier b(x,y) = x satisfies Definition 2.3 with these same bounds, but
the CBF row forces finite escape in y before or at the fixed horizon.
Only feasibility is compared. The product norm plays no role in this result.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem Examples.SingleIntegrator

namespace FiniteEscapeCounterexample

noncomputable section

abbrev State := ℝ × ℝ

def box := InputBox.scalar (-2) 0

def system : ControlAffineSystem State ℝ where
  f z := (0, 4 * (1 + z.2) ^ 2)
  g z := (ContinuousLinearMap.id ℝ ℝ).smulRight ((1, 2 * (1 + z.2) ^ 2) : State)
  inputs := box.inputs
  closed_inputs := box.isClosed_inputs
  drift_lip := by
    have h : ContDiff ℝ 1 (fun z : State ↦ ((0, 4 * (1 + z.2) ^ 2) : State)) :=
      contDiff_const.prodMk (contDiff_const.mul ((contDiff_const.add contDiff_snd).pow 2))
    exact h.locallyLipschitz
  gain_lip := by
    have h : ContDiff ℝ 1 (fun z : State ↦ ((1, 2 * (1 + z.2) ^ 2) : State)) :=
      contDiff_const.prodMk (contDiff_const.mul ((contDiff_const.add contDiff_snd).pow 2))
    let L := ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ State (ContinuousLinearMap.id ℝ ℝ)
    exact (L.contDiff.comp h).locallyLipschitz

def P : OCP State ℝ Unit where
  sys := system
  box := box
  inputs_eq := rfl
  T := 1 / 2
  T_pos := by norm_num
  initial := (1, 0)
  target := 0
  running := id
  increasing := strictMono_id.strictMonoOn _
  weight := 1
  weight_nonneg := zero_le_one
  b := Prod.fst
  smooth := contDiff_fst

def D : P.CBFData where
  α := id
  classK := Or.inr (id_classKOn _)
  ε := 1
  ε_pos := zero_lt_one
  form :=
    let fst := ContinuousLinearMap.fst ℝ ℝ ℝ
    let snd := ContinuousLinearMap.snd ℝ ℝ ℝ
    fst.smulRight fst + snd.smulRight snd
  pos := by
    intro e he
    change 0 < e.1 * e.1 + e.2 * e.2
    by_cases h : e.1 = 0
    · have h' : e.2 ≠ 0 := fun h₂ ↦ he (Prod.ext h h₂)
      exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr h')
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h) (mul_self_nonneg _)

private theorem field_eq (z : State) (u : ℝ) :
    P.sys.f z + P.sys.g z u = (u, 2 * (1 + z.2) ^ 2 * (u + 2)) := by
  ext <;> simp [P, system]
  ring

private theorem row (z : State) (u : ℝ) : P.sys.cbfValue P.b D.α z u = u + z.1 := by
  change (fderiv ℝ (@Prod.fst ℝ ℝ) z) (system.f z) +
    (fderiv ℝ (@Prod.fst ℝ ℝ) z) (system.g z u) + z.1 = _
  rw [(hasFDerivAt_fst (𝕜 := ℝ) (p := z)).fderiv]
  simp [system]

/-- At every safe state u = 0 satisfies the barrier row, and L_g b is nonzero. -/
theorem certificate : P.sys.IsCBFWith P.b D.α := by
  refine ⟨P.smooth, D.classK, ?_, ?_⟩
  · intro z hz
    have hu : (0 : ℝ) ∈ P.sys.inputs := by
      change (0 : ℝ) ∈ box.inputs
      norm_num [box]
    refine le_iSup_of_le (⟨0, hu⟩ : P.sys.inputs) (EReal.coe_nonneg.mpr ?_)
    change 0 ≤ P.sys.cbfValue P.b D.α z 0
    rw [row, zero_add]
    exact hz
  · intro z _ h
    have h1 := DFunLike.congr_fun h 1
    change fderiv ℝ (@Prod.fst ℝ ℝ) z (system.g z 1) = 0 at h1
    rw [(hasFDerivAt_fst (𝕜 := ℝ) (p := z)).fderiv] at h1
    simp [system] at h1

/-- The original problem admits the safe path (1 − 2t, 0) driven by u = -2. -/
theorem feasible : P.IsFeasible := by
  refine ⟨fun t ↦ (1 - 2 * t, 0), fun _ ↦ -2, ⟨?_, ?_, ?_⟩, ?_⟩
  · change ((1 - 2 * 0, 0) : State) = (1, 0)
    norm_num
  · intro t _
    unfold closedLoop
    dsimp only
    rw [field_eq]
    have hd := (((hasDerivAt_id' t).const_mul 2).const_sub 1).prodMk
      (hasDerivAt_const t (0 : ℝ))
    simpa using hd.hasDerivWithinAt (s := Icc 0 P.T)
  · intro t _
    change (-2 : ℝ) ∈ box.inputs
    norm_num [box]
  · intro t ht
    have ht' : t ≤ 1 / 2 := ht.2
    change 0 ≤ 1 - 2 * t
    linarith

private theorem escape {z : ℝ → State} {u δ : ℝ → ℝ} (h : D.Feasible z u δ) : False := by
  have hfield (t : ℝ) (ht : t ∈ Icc 0 P.T) :
      HasDerivWithinAt z (u t, 2 * (1 + (z t).2) ^ 2 * (u t + 2)) (Icc 0 P.T) t := by
    rw [← field_eq]
    exact h.solution t ht
  have dx (t : ℝ) (ht : t ∈ Icc 0 P.T) :
      HasDerivWithinAt (fun s ↦ (z s).1) (u t) (Icc 0 P.T) t :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := z t)).comp_hasDerivWithinAt t (hfield t ht)
  have dy (t : ℝ) (ht : t ∈ Icc 0 P.T) :
      HasDerivWithinAt (fun s ↦ (z s).2) (2 * (1 + (z t).2) ^ 2 * (u t + 2)) (Icc 0 P.T) t :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := z t)).comp_hasDerivWithinAt t (hfield t ht)
  have x₀ : (z 0).1 = 1 := by rw [h.start]; rfl
  have y₀ : (z 0).2 = 0 := by rw [h.start]; rfl
  -- The box gives x' ≤ 0, so the CBF row forces u ≥ -x ≥ -1 at all times.
  have hx := nonneg_of_deriv_nonneg_of_neg (y := fun s ↦ 1 - (z s).1)
    (dy := fun s ↦ -u s) (T := P.T) (by simp [x₀])
    (fun s hs ↦ (dx s hs).const_sub 1) (fun s hs _ ↦ neg_nonneg.mpr ((h.inputs s hs) ()).2)
  have hu (t : ℝ) (ht : t ∈ Icc 0 P.T) : -1 ≤ u t := by
    have hr := h.barrier t ht
    rw [row] at hr
    linarith [hx t ht]
  have hy := nonneg_of_deriv_nonneg_of_neg (T := P.T) (le_of_eq y₀.symm) dy
    (fun s hs _ ↦ mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (by linarith [hu s hs]))
  have hpos (t : ℝ) (ht : t ∈ Icc 0 P.T) : 0 < 1 + (z t).2 :=
    add_pos_of_pos_of_nonneg zero_lt_one (hy t ht)
  -- The reciprocal is strictly positive but its derivative is at most -2.
  have hrecip (t : ℝ) (ht : t ∈ Icc 0 P.T) :
      HasDerivWithinAt (fun s ↦ (1 + (z s).2)⁻¹) (-(2 * (u t + 2))) (Icc 0 P.T) t := by
    have hd := ((dy t ht).const_add 1).inv (hpos t ht).ne'
    have heq : -(2 * (1 + (z t).2) ^ 2 * (u t + 2)) / (1 + (z t).2) ^ 2 =
        -(2 * (u t + 2)) := by
      rw [div_eq_iff (sq_pos_of_pos (hpos t ht)).ne']
      ring
    rw [← heq]
    exact hd
  have hbound := nonneg_of_deriv_nonneg_of_neg
    (y := fun t ↦ 1 - 2 * t - (1 + (z t).2)⁻¹) (T := P.T)
    (dy := fun t ↦ -(2 * 1) - -(2 * (u t + 2))) (by simp [y₀])
    (fun t ht ↦ (((hasDerivWithinAt_id t _).const_mul 2).const_sub 1).sub (hrecip t ht))
    (fun t ht _ ↦ by linarith [hu t ht])
  have ht : P.T ∈ Icc 0 P.T := right_mem_Icc.mpr P.T_pos.le
  have hT : P.T = 1 / 2 := rfl
  linarith [hbound P.T ht, inv_pos.mpr (hpos P.T ht)]

/-- The original problem is feasible and the barrier is certified on the same
input box. No solution satisfying the CBF inequality exists on the whole interval. -/
theorem certified_ocp_not_ocp_cbf :
    P.IsFeasible ∧ P.sys.IsCBFWith P.b D.α ∧ ¬ D.IsFeasible := by
  refine ⟨feasible, certificate, ?_⟩
  rintro ⟨z, u, δ, h⟩
  exact escape h

end

end FiniteEscapeCounterexample
