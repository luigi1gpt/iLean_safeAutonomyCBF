module

import ILeanSafeAutonomyCBF
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A second-order certificate on the joint safe domain

Take x' = v, v' = u ∈ [0,1] and p' = ν. The witness (0,p²) works for
every terminal weight on the joint safe domain. An excluded state rules
out the certificate on the full main region with these same gains.
A different input (1,1) drives a genuine joint solution from the boundary.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.PACBF

namespace IntegralDemo.PACBFSafeDomain

noncomputable section

abbrev State := (ℝ × ℝ) × ℝ

def S : ControlAffineSystem (ℝ × ℝ) ℝ where
  f z := (z.2, 0)
  g _ := ContinuousLinearMap.inr ℝ ℝ ℝ
  inputs := Icc 0 1
  closed_inputs := isClosed_Icc
  drift_lip := (LipschitzWith.prod_snd.prodMk (LipschitzWith.const _)).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def A : ControlAffineSystem ℝ ℝ where
  f _ := 0
  g _ := ContinuousLinearMap.id ℝ ℝ
  inputs := univ
  closed_inputs := isClosed_univ
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def D : Data (ℝ × ℝ) ℝ := ⟨2, Prod.fst, fun _ ↦ id, fun _ ↦ id, fun _ _ ↦ id⟩

private theorem gain : ClassKOn id (Ici 0) :=
  ⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩, strictMono_id.strictMonoOn _, rfl⟩

private theorem degree : S.HasRelativeDegreeOn Prod.fst univ 2 := by
  have h : S.lieF Prod.fst = Prod.snd := by
    funext z
    rw [lieF, fderiv_fst]
    rfl
  refine ⟨univ_nonempty, by decide, ?_, ?_, ?_⟩
  · intro i hi z _
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact differentiableAt_fst
    · change DifferentiableAt ℝ (S.lieF Prod.fst) z
      rw [h]
      exact differentiableAt_snd
  · intro i hi z _
    obtain rfl : i = 0 := by omega
    change S.lieG Prod.fst z = 0
    rw [lieG, fderiv_fst]
    rfl
  · intro z _
    change S.lieG (S.lieF Prod.fst) z ≠ 0
    rw [h, lieG, fderiv_snd]
    exact fun he ↦ one_ne_zero (DFunLike.congr_fun he 1)

private theorem aux_input (t p ν : ℝ) (h : 0 ≤ ν + p) :
    ν ∈ A.hocbfInputs (id ∘ Prod.snd) (fun _ ↦ id) 1 (t, p) := by
  rw [hocbfInputs_one_autonomous]
  exact ⟨mem_univ _, by simpa [cbfValue, lieF, lieG, A, fderiv_id] using h⟩

private theorem auxiliary :
    A.IsHOCBFWith (id ∘ Prod.snd) (fun _ ↦ id) 1 0 := by
  have hd : A.HasRelativeDegreeOn id univ 1 := by
    apply hasRelativeDegreeOn_one_iff.mpr
    refine ⟨univ_nonempty, fun _ _ ↦ differentiableAt_id, ?_⟩
    intro z _ h
    have hz := DFunLike.congr_fun h 1
    simp [lieG, A, fderiv_id] at hz
  apply isHOCBFWith_of_inputs _ (fun t _ z _ ↦ ⟨_, aux_input t z (-z) (by simp)⟩)
  refine ⟨?_, fun _ _ _ ↦ contDiff_snd.contDiffAt, ?_, ?_, ?_, fun _ _ _ ↦ rfl⟩
  · apply hasTimeRelativeDegreeOn_autonomous_iff.mpr
    exact hd.mono (subset_univ _) ((nonempty_Ici.prod univ_nonempty).image _)
  · exact fun _ _ ↦ Or.inr ⟨gain, differentiable_id.differentiableOn⟩
  · intro j hj _ _ _
    obtain rfl : j = 0 := by omega
    exact differentiableAt_snd
  · intro j hj
    omega

theorem first : psi S A D 1 = fun y ↦ y.1.2 + y.2 * y.1.1 := by
  funext y
  change (joint S A).lieF (fun z ↦ z.1.1) y + y.2 * y.1.1 = _
  rw [lieF]
  erw [(hasFDerivAt_fst (𝕜 := ℝ) (p := y)).fst.fderiv]
  simp [joint, augment, S]

theorem row (y : State) (r : ℝ) (w : ℝ × ℝ) :
    value S A D y r w =
      w.1 + y.2 * y.1.2 + w.2 * y.1.1 + r * (y.1.2 + y.2 * y.1.1) := by
  change (joint S A).lieF (psi S A D 1) y + (joint S A).lieG (psi S A D 1) y w +
    r * psi S A D 1 y = _
  have h := hasFDerivAt_fst (𝕜 := ℝ) (p := y)
  rw [first, lieF, lieG]
  erw [(h.snd.add (hasFDerivAt_snd.mul h.fst)).fderiv]
  simp [joint, augment, S, A]
  ring

private theorem regular : Regular S A D := by
  constructor
  · intro j hj
    change j < 2 at hj
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact differentiable_fst.fst
    · rw [first]
      exact differentiable_fst.snd.add (differentiable_snd.mul differentiable_fst.fst)
  · intro j hj y
    change j + 1 < 2 at hj
    obtain rfl : j = 0 := by omega
    change (joint S A).lieG (fun a ↦ a.1.1) y = 0
    rw [lieG]
    erw [(hasFDerivAt_fst (𝕜 := ℝ) (p := y)).fst.fderiv]
    apply ContinuousLinearMap.ext
    intro _
    rfl

private theorem signs : Signs D :=
  ⟨fun _ _ _ h ↦ h.le, fun _ _ _ _ _ h ↦ h.le⟩

private theorem allowed (t p u ν : ℝ) (hu : u ∈ Icc 0 1) (hν : 0 ≤ ν + p) :
    (u, ν) ∈ decisions S A D t p := by
  refine ⟨hu, mem_univ _, ?_⟩
  intro j hj
  change j + 1 < 2 at hj
  obtain rfl : j = 0 := by omega
  exact aux_input t p ν hν

/-- The row reduces to (p + r)(v + px). There is no division by x. -/
theorem witness (t : ℝ) (y : State) (hy : y ∈ safe S A D t) (r : ℝ) (hr : 0 ≤ r) :
    (0, y.2 ^ 2) ∈ PACBF.inputs S A D (value S A D) t y r := by
  have hp : 0 ≤ y.2 := hy.2 0 (by decide) 0 (by decide)
  have hh := hy.1 1 (by decide)
  rw [first] at hh
  refine ⟨allowed t _ _ _ ⟨le_rfl, zero_le_one⟩ (add_nonneg (sq_nonneg _) hp), ?_⟩
  rw [row]
  convert mul_nonneg (add_nonneg hp hr) hh using 1
  ring

theorem certificate : IsPACBFOnSafeWith S A D (value S A D) 0 := by
  refine ⟨degree, ?_, fun _ _ ↦ gain, fun _ _ ↦ contDiffOn_id,
    fun t _ y hy r hr ↦ sup_nonneg_of_mem (witness t y hy r hr)⟩
  intro j hj
  change j + 1 < 2 at hj
  obtain rfl : j = 0 := by omega
  exact auxiliary

/-- The larger main region requires a failing test at (0,1,−2) with r=0. -/
theorem no_full_certificate : ¬IsPACBFWith S A D (value S A D) 0 := by
  let y : State := ((0, 1), -2)
  have hy : y ∈ region S A D := by
    intro j hj
    change j < 2 at hj
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact le_rfl
    · rw [first]
      norm_num [y]
  have hp : y.2 ∉ auxRegion A D 0 := by
    intro h
    have hneg : (0 : ℝ) ≤ -2 := h 0 (by decide) 0 (by decide)
    norm_num at hneg
  intro h
  have hb : (0 : EReal) ≤ ((-1 : ℝ) : EReal) := by
    refine (certificate.full_iff.mp h 0 le_rfl y hy hp 0 le_rfl).trans (iSup_le fun w ↦ ?_)
    apply EReal.coe_le_coe_iff.mpr
    rw [row]
    have hu : w.val.1 ≤ 1 := w.property.1.2
    simp only [y, mul_one, mul_zero, add_zero]
    linarith
  exact (by norm_num : ¬ (0 : ℝ) ≤ -1) (EReal.coe_nonneg.mp hb)

def k (_ : ℝ × State) : ℝ × ℝ := (1, 1)

def path (t : ℝ) : State := ((t ^ 2 / 2, t), t)

theorem solution : IsSolution ((joint S A).closedLoop k) path := by
  intro t _
  have ht := hasDerivAt_id' t
  have hx : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
    convert (ht.fun_pow 2).div_const 2 using 1
    ring
  have h := (hx.prodMk ht).prodMk ht
  unfold path
  simpa [closedLoop, joint, augment, S, A, k] using
    h.hasDerivWithinAt (s := Ici (0 : ℝ))

theorem initial : path 0 ∈ safe S A D 0 := by
  constructor
  · intro j hj
    change j < 2 at hj
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · change (0 : ℝ) ≤ 0 ^ 2 / 2
      norm_num
    · rw [first]
      norm_num [path]
  · intro j hj i hi
    change j + 1 < 2 at hj
    change i < 2 - (j + 1) at hi
    obtain rfl : i = 0 := by omega
    exact le_rfl (a := (0 : ℝ))

theorem executes (t : ℝ) (ht : 0 ≤ t) :
    k (t, path t) ∈ PACBF.inputs S A D (value S A D) t (path t) 0 := by
  refine ⟨allowed t t 1 1 ⟨zero_le_one, le_rfl⟩ (add_nonneg zero_le_one ht), ?_⟩
  rw [row, zero_mul, add_zero]
  exact add_nonneg (add_nonneg zero_le_one (mul_nonneg ht ht))
    (mul_nonneg zero_le_one (div_nonneg (sq_nonneg _) (by norm_num)))

theorem joint_safety (T : ℝ) : ∀ t ∈ Icc 0 T, path t ∈ safe S A D t :=
  certificate.mem_on (k := k) (r := fun _ ↦ 0) regular signs
    (IsSolutionOn.mono (T := Ici 0) solution Icc_subset_Ici_self) initial
    (fun _ _ ↦ le_rfl) (fun t ht ↦ executes t ht.1)

/-- Retain the physical solution and the nonnegative dynamic penalty. -/
theorem projected (T : ℝ) :
    IsSolutionOn (S.closedLoop (liftedInput (ContinuousLinearMap.id ℝ ℝ) 0 k path))
      (fun t ↦ (path t).1) (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, 0 ≤ (path t).1.1 ∧ 0 ≤ (path t).2 := by
  have h := certificate.project_on (k := k) (r := fun _ ↦ 0) regular signs
    (IsSolutionOn.mono (T := Ici 0) (T' := Icc 0 T) solution Icc_subset_Ici_self)
    initial (fun _ _ ↦ le_rfl) (fun t ht ↦ executes t ht.1)
  exact ⟨h.1, fun t ht ↦ ⟨(h.2 t ht).1, (h.2 t ht).2 0 (by decide)⟩⟩

end

end IntegralDemo.PACBFSafeDomain
