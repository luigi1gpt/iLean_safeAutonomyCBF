module

public import Examples.PACBFActivationGain
public import ILeanSafeAutonomyCBF.Adaptive.PACBF
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Order-two PACBF for the sampled activation example

The control coefficient is strictly positive. At x = 0 the auxiliary input
drops out of the last row. The entire lower intersection requires v ≥ 0
there, which makes u = 1 sufficient without an auxiliary correction.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.PACBF

namespace Examples.PACBFActivation

@[expose] public noncomputable section

abbrev State := (ℝ × ℝ) × ℝ

def act (v : ℝ) := 1 + (1 + v / 2) ^ 2

def S : ControlAffineSystem (ℝ × ℝ) ℝ where
  f z := (z.2, -2)
  g z := act z.2 • ContinuousLinearMap.inr ℝ ℝ ℝ
  inputs := Icc 0 1
  closed_inputs := isClosed_Icc
  drift_lip := (LipschitzWith.prod_snd.prodMk (LipschitzWith.const _)).locallyLipschitz
  gain_lip := by
    apply ContDiff.locallyLipschitz (𝕂 := ℝ)
    simp only [act, div_eq_mul_inv]
    fun_prop

def A : ControlAffineSystem ℝ ℝ where
  f _ := 0
  g _ := ContinuousLinearMap.id ℝ ℝ
  inputs := univ
  closed_inputs := isClosed_univ
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def D : Data (ℝ × ℝ) ℝ where
  m := 2
  b := Prod.fst
  p _ := id
  α j := if j = 0 then gain else id
  β _ _ x := x / 2

theorem lieF_position : S.lieF Prod.fst = Prod.snd := by
  funext z
  rw [lieF, fderiv_fst]
  rfl

theorem lieG_velocity (z : ℝ × ℝ) (u : ℝ) : S.lieG Prod.snd z u = act z.2 * u := by
  rw [lieG, fderiv_snd]
  rfl

theorem degree : S.HasRelativeDegreeOn Prod.fst univ 2 := by
  refine ⟨univ_nonempty, by decide, ?_, ?_, ?_⟩
  · intro i hi z _
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact differentiableAt_fst
    · change DifferentiableAt ℝ (S.lieF Prod.fst) z
      rw [lieF_position]
      exact differentiableAt_snd
  · intro i hi z _
    obtain rfl : i = 0 := by omega
    change S.lieG Prod.fst z = 0
    rw [lieG, fderiv_fst]
    apply ContinuousLinearMap.ext
    intro u
    simp [S]
  · intro z _
    change S.lieG (S.lieF Prod.fst) z ≠ 0
    rw [lieF_position]
    intro h
    have hz := DFunLike.congr_fun h 1
    rw [lieG_velocity, mul_one, zero_apply] at hz
    exact (show 0 < act z.2 by unfold act; positivity).ne hz.symm

theorem aux_degree : A.HasRelativeDegreeOn id univ 1 := by
  apply hasRelativeDegreeOn_one_iff.mpr
  refine ⟨univ_nonempty, fun _ _ ↦ differentiableAt_id, ?_⟩
  intro z _ h
  have hz := DFunLike.congr_fun h 1
  simp [lieG, A, fderiv_id] at hz

theorem aux_row_eq (t p ν : ℝ) :
    A.hocbfValue (id ∘ Prod.snd) (fun _ x ↦ x / 2) 1 (t, p) ν = ν + p / 2 := by
  rw [hocbfValue, hocbfPsi_autonomous]
  change A.lieF id p + p / 2 + A.lieG id p ν = _
  simp [lieF, lieG, A, fderiv_id, add_comm]

theorem aux_iff (t p ν : ℝ) :
    ν ∈ A.hocbfInputs (id ∘ Prod.snd) (fun _ x ↦ x / 2) 1 (t, p) ↔ 0 ≤ ν + p / 2 := by
  rw [mem_hocbfInputs_iff, aux_row_eq]
  exact and_iff_right (mem_univ _)

theorem decisions_iff (t p : ℝ) (w : ℝ × ℝ) :
    w ∈ decisions S A D t p ↔ w.1 ∈ Icc 0 1 ∧ 0 ≤ w.2 + p / 2 := by
  constructor
  · intro h
    exact ⟨h.1, (aux_iff t p w.2).mp (h.2.2 0 (by decide))⟩
  · rintro ⟨hu, hν⟩
    refine ⟨hu, mem_univ _, ?_⟩
    intro j hj
    change j + 1 < 2 at hj
    obtain rfl : j = 0 := by omega
    exact (aux_iff t p w.2).mpr hν

theorem aux_certificate :
    A.IsHOCBFWith (id ∘ Prod.snd) (fun _ x ↦ x / 2) 1 0 := by
  apply isHOCBFWith_of_inputs _ (fun t _ z _ ↦ ⟨-(z / 2), (aux_iff t z _).mpr (by simp)⟩)
  refine ⟨?_, fun _ _ _ ↦ contDiff_snd.contDiffAt, ?_, ?_, ?_, fun _ _ _ ↦ rfl⟩
  · apply hasTimeRelativeDegreeOn_autonomous_iff.mpr
    exact aux_degree.mono (subset_univ _) ((nonempty_Ici.prod univ_nonempty).image _)
  · intro j _
    exact Or.inr ⟨half_classK, (differentiable_id.div_const _).differentiableOn⟩
  · intro j hj _ _ _
    obtain rfl : j = 0 := by omega
    exact differentiableAt_snd
  · intro j hj
    omega

theorem first : psi S A D 1 = fun y ↦ y.1.2 + y.2 * gain y.1.1 := by
  funext y
  change (joint S A).lieF (fun a ↦ a.1.1) y + y.2 * gain y.1.1 = _
  rw [lieF]
  erw [(hasFDerivAt_fst (𝕜 := ℝ) (p := y)).fst.fderiv]
  simp [joint, augment, S]

theorem regular : Regular S A D := by
  constructor
  · intro j hj
    change j < 2 at hj
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact differentiable_fst.fst
    · rw [first]
      have hg := gain_smooth.differentiable one_ne_zero
      exact differentiable_fst.snd.add (differentiable_snd.mul (hg.comp differentiable_fst.fst))
  · intro j hj y
    change j + 1 < 2 at hj
    obtain rfl : j = 0 := by omega
    change (joint S A).lieG (fun a ↦ a.1.1) y = 0
    rw [lieG]
    erw [(hasFDerivAt_fst (𝕜 := ℝ) (p := y)).fst.fderiv]
    apply ContinuousLinearMap.ext
    intro w
    simp [joint, augment, S]

theorem signs : Signs D := by
  constructor
  · intro j _ x hx
    by_cases h : j = 0
    · simpa [D, h] using gain_nonpos hx
    · simpa [D, h] using hx.le
  · intro j _ i _ x hx
    exact div_nonpos_of_nonpos_of_nonneg hx.le (by norm_num : (0 : ℝ) ≤ 2)

theorem drift (y : State) :
    (joint S A).lieF (psi S A D 1) y = -2 + y.2 * slope y.1.1 * y.1.2 := by
  have h := hasFDerivAt_fst (𝕜 := ℝ) (p := y)
  have hg := (gain_deriv y.1.1).comp_hasFDerivAt y h.fst
  rw [first, lieF]
  erw [(h.snd.add (hasFDerivAt_snd.mul hg)).fderiv]
  simp [joint, augment, S, A]
  ring

theorem row (y : State) (w : ℝ × ℝ) :
    (joint S A).lieG (psi S A D 1) y w = act y.1.2 * w.1 + w.2 * gain y.1.1 := by
  have h := hasFDerivAt_fst (𝕜 := ℝ) (p := y)
  have hg := (gain_deriv y.1.1).comp_hasFDerivAt y h.fst
  rw [first, lieG]
  erw [(h.snd.add (hasFDerivAt_snd.mul hg)).fderiv]
  simp [joint, augment, S, A, mul_comm]

theorem exact_value (y : State) (r : ℝ) (w : ℝ × ℝ) :
    value S A D y r w = -2 + act y.1.2 * w.1 + w.2 * gain y.1.1 +
      y.2 * slope y.1.1 * y.1.2 + r * (y.1.2 + y.2 * gain y.1.1) := by
  change (joint S A).lieF (psi S A D 1) y + (joint S A).lieG (psi S A D 1) y w +
    r * psi S A D 1 y = _
  rw [drift, row, first]
  ring

theorem leading_drift (y : State) : leadingDrift S A D y = -2 := by
  simp only [leadingDrift, D, Nat.reduceSub, Finset.sum_range_one, Nat.reduceAdd]
  change S.lieF (S.lieF Prod.fst) y.1 + A.lieF id y.2 * _ = _
  rw [lieF_position]
  simp [lieF, S, A, fderiv_snd]

theorem leading_input (y : State) (w : ℝ × ℝ) :
    leadingInput S A D y w = act y.1.2 * w.1 + w.2 * gain y.1.1 := by
  simp only [leadingInput, D, Nat.reduceSub, Finset.sum_range_one, Nat.reduceAdd]
  change S.lieG (S.lieF Prod.fst) y.1 w.1 + A.lieG id y.2 w.2 * gain y.1.1 = _
  rw [lieF_position, lieG_velocity]
  simp [lieG, A, fderiv_id]

def O (y : State) := y.2 * slope y.1.1 * y.1.2

theorem remainder_eq : remainder S A D = O := by
  funext y
  change (joint S A).lieF (psi S A D 1) y - leadingDrift S A D y = _
  rw [drift, leading_drift]
  unfold O
  ring

theorem expansion : printed S A D O = value S A D := by
  funext y r
  apply funext
  apply (printed_eq_value_iff O y r).mpr
  exact ⟨congrFun remainder_eq.symm y, fun w ↦ (leading_input y w).trans (row y w).symm⟩

theorem safe_iff (y : State) (t : ℝ) :
    y ∈ safe S A D t ↔ 0 ≤ y.1.1 ∧ 0 ≤ y.1.2 + y.2 * gain y.1.1 ∧ 0 ≤ y.2 := by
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

/-- A joint witness exists on the full lower intersection even when p is negative.
At a zero of the first gain, use the sign of v supplied by the lower level. -/
theorem witness (t : ℝ) (y : State) (hy : y ∈ region S A D) (r : ℝ) (hr : 0 ≤ r) :
    ∃ ν, (1, ν) ∈ PACBF.inputs S A D (value S A D) t y r := by
  have hx : 0 ≤ y.1.1 := hy 0 (by decide)
  have hv := hy 1 (by decide)
  rw [first] at hv
  rcases hx.eq_or_lt with h | h
  · refine ⟨-(y.2 / 2), (decisions_iff _ _ _).mpr ⟨right_mem_Icc.mpr zero_le_one, by simp⟩, ?_⟩
    rw [exact_value]
    norm_num [← h, gain, slope, act] at hv ⊢
    nlinarith [mul_nonneg hr hv, sq_nonneg y.1.2]
  · let a := (2 - act y.1.2 - y.2 * slope y.1.1 * y.1.2) / gain y.1.1
    let ν := max (-(y.2 / 2)) a
    have hl : -(y.2 / 2) ≤ ν := le_max_left _ _
    have hu : a ≤ ν := le_max_right _ _
    have hm := (div_le_iff₀ (gain_pos h)).mp hu
    refine ⟨ν, (decisions_iff _ _ _).mpr ⟨right_mem_Icc.mpr zero_le_one, ?_⟩, ?_⟩
    · change 0 ≤ ν + y.2 / 2
      linarith
    · rw [exact_value]
      dsimp only
      linarith [mul_nonneg hr hv]

theorem certificate : IsPACBFWith S A D (value S A D) 0 := by
  refine ⟨degree, ?_, ?_, ?_, ?_⟩
  · intro j hj
    change j + 1 < 2 at hj
    obtain rfl : j = 0 := by omega
    exact aux_certificate
  · intro j hj
    change j < 2 at hj
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact gain_classK
    · exact ⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩, strictMono_id.strictMonoOn _, rfl⟩
  · intro j hj
    change j + 1 < 2 at hj
    obtain rfl : j = 0 := by omega
    exact gain_smooth.contDiffOn
  · intro t _ y hy r hr
    obtain ⟨ν, hν⟩ := witness t y hy r hr
    exact sup_nonneg_of_mem hν

theorem printed_certificate : IsBookPACBFWith S A D O 0 := by
  rw [IsBookPACBFWith, expansion]
  exact certificate

theorem existential_certificate : IsPACBF S A Prod.fst (fun _ ↦ id) 2 0 :=
  ⟨D.α, D.β, certificate⟩

/-- Exact state during a unit hold of u = 0 and ν = −1/2. -/
def path (t : ℝ) : State := ((1 - t ^ 2, -2 * t), 1 - t / 2)

theorem initial : path 0 ∈ safe S A D 0 := by
  rw [safe_iff]
  norm_num [path, gain]

theorem held_solution :
    IsSolutionOn ((joint S A).closedLoop (fun _ ↦ (0, -1 / 2))) path (Icc 0 1) := by
  intro t _
  have ht := hasDerivAt_id' t
  have hx := (ht.pow 2).const_sub 1
  have hv := ht.const_mul (-2)
  have hp := (ht.div_const 2).const_sub 1
  convert! ((hx.prodMk hv).prodMk hp).hasDerivWithinAt using 1
  norm_num [path, closedLoop, joint, augment, S, A, Pi.pow_apply]

theorem held_safe : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (path t).1.1 ∧ 0 ≤ (path t).2 := by
  rintro t ⟨ht, ht'⟩
  dsimp [path]
  exact ⟨by nlinarith, by linarith⟩

/-- The physical plant admits an input that holds the original safe position forever. -/
theorem constant_solution : IsSolution (S.closedLoop (fun _ ↦ 1))
    (fun _ ↦ ((1, 0) : ℝ × ℝ)) := by
  intro t _
  convert! (hasDerivAt_const t ((1, 0) : ℝ × ℝ)).hasDerivWithinAt using 1
  norm_num [closedLoop, S, act]

end

end Examples.PACBFActivation
