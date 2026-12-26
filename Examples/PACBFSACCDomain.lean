module

public import Examples.PACBFAdaptivity
public import Examples.SingleIntegrator
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Example 6.2 on the two domains of Definition 6.1

Use the actual acceleration box in (6.1)–(6.3), an unrestricted auxiliary
integrator and identity gains. The last parameter r is left free, with r = 1
recovering (6.15). The main intersection alone imposes no sign on p.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.PACBF
open Examples.ACC (sys gap rel)
open Examples.ACC.PACBF (level row accepts equation_6_15)
open Examples.SingleIntegrator (integrator id_classKOn)

namespace Examples.PACBFSACCDomain

@[expose] public noncomputable section

abbrev State := (ℝ × ℝ) × ℝ

def D (δ : ℝ) : Data (ℝ × ℝ) ℝ where
  m := 2
  b := gap δ
  p _ := id
  α _ := id
  β _ _ := id

theorem aux_iff (t p ν : ℝ) :
    ν ∈ integrator.hocbfInputs (id ∘ Prod.snd) (fun _ ↦ id) 1 (t, p) ↔ 0 ≤ ν + p := by
  rw [hocbfInputs_one_autonomous]
  change (ν ∈ integrator.inputs ∧ 0 ≤ integrator.cbfValue id id p ν) ↔ _
  rw [Examples.SingleIntegrator.value]
  exact and_iff_right (mem_univ _)

theorem aux_certificate :
    integrator.IsHOCBFWith (id ∘ Prod.snd) (fun _ ↦ id) 1 0 := by
  have hd : integrator.HasRelativeDegreeOn id univ 1 := by
    apply hasRelativeDegreeOn_one_iff.mpr
    refine ⟨univ_nonempty, fun _ _ ↦ differentiableAt_id, ?_⟩
    intro p _ h
    have he := DFunLike.congr_fun h 1
    simp [lieG, integrator, fderiv_id] at he
  apply isHOCBFWith_of_inputs _ (fun t _ p _ ↦ ⟨-p, (aux_iff t p _).mpr (by simp)⟩)
  refine ⟨?_, fun _ _ _ ↦ contDiff_snd.contDiffAt, ?_, ?_, ?_, fun _ _ _ ↦ rfl⟩
  · apply hasTimeRelativeDegreeOn_autonomous_iff.mpr
    exact hd.mono (subset_univ _) ((nonempty_Ici.prod univ_nonempty).image _)
  · exact fun _ _ ↦ Or.inr ⟨id_classKOn _, differentiable_id.differentiableOn⟩
  · intro j hj _ _ _
    obtain rfl : j = 0 := by omega
    exact differentiableAt_snd
  · intro j hj
    omega

variable (vp lo hi δ : ℝ)

theorem decisions_iff (t p : ℝ) (w : ℝ × ℝ) :
    w ∈ decisions (sys vp lo hi) integrator (D δ) t p ↔
      w.1 ∈ Icc lo hi ∧ 0 ≤ w.2 + p := by
  constructor
  · intro h
    exact ⟨h.1, (aux_iff t p w.2).mp (h.2.2 0 (by simp [D]))⟩
  · rintro ⟨hu, hν⟩
    refine ⟨hu, mem_univ _, ?_⟩
    intro j hj
    change j + 1 < 2 at hj
    obtain rfl : j = 0 := by omega
    exact (aux_iff t p w.2).mpr hν

theorem first :
    psi (sys vp lo hi) integrator (D δ) 1 = fun y ↦ level vp δ y.1 y.2 := by
  funext y
  change (joint (sys vp lo hi) integrator).lieF (fun a ↦ a.1.2 - δ) y +
    y.2 * gap δ y.1 = _
  rw [lieF, fderiv_sub_const]
  erw [(hasFDerivAt_fst (𝕜 := ℝ) (p := y)).snd.fderiv]
  simp [joint, augment, sys, level, rel]

theorem regular : Regular (sys vp lo hi) integrator (D δ) := by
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
    change (joint (sys vp lo hi) integrator).lieG (fun a ↦ a.1.2 - δ) y = 0
    rw [lieG, fderiv_sub_const]
    erw [(hasFDerivAt_fst (𝕜 := ℝ) (p := y)).snd.fderiv]
    apply ContinuousLinearMap.ext
    intro w
    simp [joint, augment, sys]

theorem signs : Signs (D δ) :=
  ⟨fun _ _ _ hx ↦ hx.le, fun _ _ _ _ _ hx ↦ hx.le⟩

theorem region_iff (y : State) :
    y ∈ region (sys vp lo hi) integrator (D δ) ↔
      0 ≤ gap δ y.1 ∧ 0 ≤ level vp δ y.1 y.2 := by
  constructor
  · intro h
    exact ⟨h 0 (by simp [D]), by simpa only [first] using h 1 (by simp [D])⟩
  · rintro ⟨hb, hh⟩ j hj
    change j < 2 at hj
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact hb
    · rw [first]
      exact hh

theorem safe_iff (t : ℝ) (y : State) :
    y ∈ safe (sys vp lo hi) integrator (D δ) t ↔
      0 ≤ gap δ y.1 ∧ 0 ≤ level vp δ y.1 y.2 ∧ 0 ≤ y.2 := by
  rw [safe, mem_ofPred_eq, region_iff, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ h 0 (by simp [D]) 0 (by simp [D]), ?_⟩
  intro hp j hj i hi'
  change j + 1 < 2 at hj
  change i < 2 - (j + 1) at hi'
  obtain rfl : i = 0 := by omega
  exact hp

theorem drift (y : State) :
    (joint (sys vp lo hi) integrator).lieF (psi (sys vp lo hi) integrator (D δ) 1) y =
      y.2 * rel vp y.1 := by
  have h := hasFDerivAt_fst (𝕜 := ℝ) (p := y)
  rw [first, lieF]
  unfold level rel gap
  erw [((h.fst.const_sub vp).add (hasFDerivAt_snd.mul (h.snd.sub_const δ))).fderiv]
  simp [joint, augment, sys, integrator]

theorem input_row (y : State) (w : ℝ × ℝ) :
    (joint (sys vp lo hi) integrator).lieG (psi (sys vp lo hi) integrator (D δ) 1) y w =
      -w.1 + w.2 * gap δ y.1 := by
  have h := hasFDerivAt_fst (𝕜 := ℝ) (p := y)
  rw [first, lieG]
  unfold level rel gap
  erw [((h.fst.const_sub vp).add (hasFDerivAt_snd.mul (h.snd.sub_const δ))).fderiv]
  simp [joint, augment, sys, integrator, mul_comm]

theorem exact_value (y : State) (r : ℝ) (w : ℝ × ℝ) :
    value (sys vp lo hi) integrator (D δ) y r w = row vp δ y.1 y.2 w.2 r w.1 := by
  change (joint (sys vp lo hi) integrator).lieF (psi (sys vp lo hi) integrator (D δ) 1) y +
    (joint (sys vp lo hi) integrator).lieG (psi (sys vp lo hi) integrator (D δ) 1) y w +
    r * psi (sys vp lo hi) integrator (D δ) 1 y = _
  rw [drift, input_row, first, row]
  ring

theorem equation (y : State) (w : ℝ × ℝ) :
    value (sys vp lo hi) integrator (D δ) y 1 w =
      -w.1 + gap δ y.1 * w.2 + y.2 * rel vp y.1 + rel vp y.1 + y.2 * gap δ y.1 := by
  rw [exact_value, equation_6_15]

/-- The acceleration and auxiliary command in (6.15) are the same pair
as in the recursive inequality and the auxiliary certificate. -/
theorem accepts_iff (t : ℝ) (y : State) (r : ℝ) (w : ℝ × ℝ) :
    accepts vp lo hi δ y.1 y.2 w.2 r w.1 ↔
      0 ≤ r ∧ w ∈ PACBF.inputs (sys vp lo hi) integrator (D δ)
        (value (sys vp lo hi) integrator (D δ)) t y r := by
  simp only [accepts, PACBF.inputs, mem_ofPred_eq, decisions_iff, exact_value, and_assoc]
  tauto

/-- In (6.12) the only remaining drift term is p times the relative speed. -/
def O (vp : ℝ) (y : State) : ℝ := y.2 * rel vp y.1

theorem expansion :
    printed (sys vp lo hi) integrator (D δ) (O vp) =
      value (sys vp lo hi) integrator (D δ) := by
  funext y r
  apply funext
  apply (printed_eq_value_iff (O vp) y r).mpr
  constructor
  · change O vp y =
      (joint (sys vp lo hi) integrator).lieF (psi (sys vp lo hi) integrator (D δ) 1) y -
      leadingDrift (sys vp lo hi) integrator (D δ) y
    rw [drift]
    simp only [leadingDrift, D, Nat.reduceSub, Finset.sum_range_one, Nat.reduceAdd]
    change _ = _ - ((sys vp lo hi).lieF ((sys vp lo hi).lieF (gap δ)) y.1 +
      integrator.lieF id y.2 * _)
    rw [ACC.lieF_gap, ACC.lieF_rel]
    simp [lieF, integrator, O]
  · intro w
    change _ = (joint (sys vp lo hi) integrator).lieG
      (psi (sys vp lo hi) integrator (D δ) 1) y w
    rw [input_row]
    simp only [leadingInput, D, Nat.reduceSub, Finset.sum_range_one, Nat.reduceAdd]
    change (sys vp lo hi).lieG ((sys vp lo hi).lieF (gap δ)) y.1 w.1 +
      integrator.lieG id y.2 w.2 * gap δ y.1 = _
    rw [ACC.lieF_gap, ACC.lieG_rel]
    simp [lieG, integrator, fderiv_id]

/-- On b = 0 the auxiliary command drops out, even without a bound on ν. -/
theorem boundary_value (y : State) (hb : gap δ y.1 = 0) (r : ℝ) (w : ℝ × ℝ) :
    value (sys vp lo hi) integrator (D δ) y r w =
      (y.2 + r) * rel vp y.1 - w.1 := by
  rw [exact_value, row, level, hb]
  ring

variable {vp lo hi δ}

theorem boundary_sup (hbox : lo ≤ hi) (t : ℝ) (y : State) (hb : gap δ y.1 = 0) (r : ℝ) :
    (⨆ w : decisions (sys vp lo hi) integrator (D δ) t y.2,
      (value (sys vp lo hi) integrator (D δ) y r w : EReal)) =
      (((y.2 + r) * rel vp y.1 - lo : ℝ) : EReal) := by
  apply le_antisymm
  · refine iSup_le fun w ↦ EReal.coe_le_coe_iff.mpr ?_
    rw [boundary_value _ _ _ _ _ hb]
    exact sub_le_sub_left w.property.1.1 _
  · have hw := (decisions_iff vp lo hi δ t y.2 (lo, -y.2)).mpr
      ⟨left_mem_Icc.mpr hbox, by simp⟩
    refine le_iSup_of_le ⟨_, hw⟩ (EReal.coe_le_coe_iff.mpr ?_)
    rw [boundary_value _ _ _ _ _ hb]

theorem boundary_feasible_iff (hbox : lo ≤ hi) (t : ℝ) (y : State)
    (hb : gap δ y.1 = 0) (r : ℝ) :
    (PACBF.inputs (sys vp lo hi) integrator (D δ)
      (value (sys vp lo hi) integrator (D δ)) t y r).Nonempty ↔
      lo ≤ (y.2 + r) * rel vp y.1 := by
  constructor
  · rintro ⟨w, hw⟩
    have h := sup_nonneg_of_mem hw
    rwa [boundary_sup hbox t y hb, EReal.coe_nonneg, sub_nonneg] at h
  · intro h
    refine ⟨(lo, -y.2), (decisions_iff _ _ _ _ _ _ _).mpr
      ⟨left_mem_Icc.mpr hbox, by simp⟩, ?_⟩
    rw [boundary_value _ _ _ _ _ hb]
    exact sub_nonneg.mpr h

/-- A common pointwise choice works for every r ≥ 0, even on the boundary.
This does not assert global existence for the feedback p' = p². -/
theorem common_choice (hbox : lo ≤ hi) (hlo : lo ≤ 0) {t : ℝ} {y : State}
    (hy : y ∈ safe (sys vp lo hi) integrator (D δ) t) (r : ℝ) (hr : 0 ≤ r) :
    (lo, y.2 ^ 2) ∈ PACBF.inputs (sys vp lo hi) integrator (D δ)
      (value (sys vp lo hi) integrator (D δ)) t y r := by
  obtain ⟨_, hh, hp⟩ := (safe_iff _ _ _ _ _ _).mp hy
  refine ⟨(decisions_iff _ _ _ _ _ _ _).mpr ⟨left_mem_Icc.mpr hbox,
    add_nonneg (sq_nonneg _) hp⟩, ?_⟩
  rw [exact_value, row]
  change 0 ≤ -lo + (y.2 ^ 2 * gap δ y.1 + y.2 * rel vp y.1) + r * level vp δ y.1 y.2
  have h := add_nonneg (neg_nonneg.mpr hlo) (mul_nonneg (add_nonneg hp hr) hh)
  unfold level at h ⊢
  linarith

theorem certificate (vp δ : ℝ) (hbox : lo ≤ hi) (hlo : lo ≤ 0) :
    IsPACBFOnSafeWith (sys vp lo hi) integrator (D δ)
      (value (sys vp lo hi) integrator (D δ)) 0 := by
  refine ⟨ACC.degree vp lo hi δ, ?_, fun _ _ ↦ id_classKOn _, fun _ _ ↦ contDiffOn_id, ?_⟩
  · intro j hj
    change j + 1 < 2 at hj
    obtain rfl : j = 0 := by omega
    exact aux_certificate
  · intro t _ y hy r hr
    exact sup_nonneg_of_mem (common_choice hbox hlo hy r hr)

/-- At zero gap and matching speeds the largest row is exactly −lo.
This single safe state also rules out the reversed interval. -/
theorem certificate_iff (vp lo hi δ : ℝ) :
    IsPACBFOnSafeWith (sys vp lo hi) integrator (D δ)
      (value (sys vp lo hi) integrator (D δ)) 0 ↔ lo ≤ hi ∧ lo ≤ 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hbox, hlo⟩ ↦ certificate vp δ hbox hlo⟩
  let y : State := ((vp, δ), 0)
  have hy : y ∈ safe (sys vp lo hi) integrator (D δ) 0 := by
    rw [safe_iff]
    simp [y, gap, level, rel]
  have hs := h.sup_nonneg 0 le_rfl y hy 0 le_rfl
  obtain ⟨w, _⟩ := lt_iSup_iff.mp (EReal.bot_lt_zero.trans_le hs)
  have hbox : lo ≤ hi := w.property.1.1.trans w.property.1.2
  rw [boundary_sup hbox 0 y (sub_self δ) 0, EReal.coe_nonneg, sub_nonneg] at hs
  exact ⟨hbox, by simpa [y] using hs⟩

/-- Fixed identity gains cannot certify the unrestricted main intersection
for any finite acceleration interval. Only the specified gains are tested. -/
theorem not_full (vp lo hi δ : ℝ) :
    ¬ IsPACBFWith (sys vp lo hi) integrator (D δ)
      (value (sys vp lo hi) integrator (D δ)) 0 := by
  intro h
  have hbox := ((certificate_iff vp lo hi δ).mp h.onSafe).1
  let y : State := ((vp - 1, δ), lo - 1)
  have hy : y ∈ region (sys vp lo hi) integrator (D δ) := by
    rw [region_iff]
    simp [y, gap, level, rel]
  have hs := h.sup_nonneg 0 le_rfl y hy 0 le_rfl
  rw [boundary_sup hbox 0 y (sub_self δ) 0, EReal.coe_nonneg, sub_nonneg] at hs
  norm_num [y, rel] at hs

/-- The physical distance grows while the first penalty evolves from zero.
The actual command does not use the pointwise choice in the certificate. -/
def path (t : ℝ) : State := ((1, 1 + t), t)

theorem path_solution :
    IsSolution ((joint (sys 2 (-1) 1) integrator).closedLoop (fun _ ↦ (0, 1))) path := by
  intro t _
  have dt := hasDerivAt_id' t
  have h := ((hasDerivAt_const t (1 : ℝ)).prodMk (dt.const_add 1)).prodMk dt
  convert! h.hasDerivWithinAt using 1
  norm_num [path, closedLoop, joint, augment, sys, integrator]

theorem path_inputs (t r : ℝ) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    ((0, 1) : ℝ × ℝ) ∈ PACBF.inputs (sys 2 (-1) 1) integrator (D 1)
      (value (sys 2 (-1) 1) integrator (D 1)) t (path t) r := by
  refine ⟨(decisions_iff _ _ _ _ _ _ _).mpr ⟨by norm_num, add_nonneg zero_le_one ht⟩, ?_⟩
  rw [exact_value]
  norm_num [path, row, level, rel, gap]
  exact add_nonneg (add_nonneg ht ht) (mul_nonneg hr (add_nonneg zero_le_one (mul_self_nonneg t)))

theorem path_safe {d : ℝ} {r : ℝ → ℝ} (hr : ∀ t ∈ Icc 0 d, 0 ≤ r t) :
    ∀ t ∈ Icc 0 d, path t ∈ safe (sys 2 (-1) 1) integrator (D 1) t := by
  apply (certificate 2 1 (show (-1 : ℝ) ≤ 1 by norm_num) (by norm_num)).mem_on
    (regular _ _ _ _) (signs _)
    (IsSolutionOn.mono (T := Ici 0) path_solution Icc_subset_Ici_self) _ hr
  · exact fun t ht ↦ path_inputs t _ ht.1 (hr t ht)
  · rw [safe_iff]
    norm_num [path, level, gap, rel]

end

end Examples.PACBFSACCDomain
