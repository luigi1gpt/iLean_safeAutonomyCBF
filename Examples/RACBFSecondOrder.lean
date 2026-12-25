module

public import Examples.DoubleIntegrator
public import ILeanSafeAutonomyCBF.Adaptive.RACBF
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A second-order RACBF with a bounded physical force

For the damped plant x'' + 2 x' + x = u and the auxiliary double
integrator r'' = ν, both chains use identity gains. Their last rows
add up to u. Choosing u = 0 forces both inequalities to be tight.
The joint feasibility witness works on the entire state space, including
points outside the auxiliary initial region.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open SafeAutonomyCBF.RACBF
open Examples.DoubleIntegrator

namespace Examples.RACBFSecondOrder

@[expose] public noncomputable section

abbrev State := (ℝ × ℝ) × (ℝ × ℝ)

def S : ControlAffineSystem (ℝ × ℝ) ℝ where
  f x := (x.2, -2 * x.2 - x.1)
  g _ := ContinuousLinearMap.inr ℝ ℝ ℝ
  inputs := Icc (-1) 1
  closed_inputs := isClosed_Icc
  drift_lip := by
    let b := ContinuousLinearMap.fst ℝ ℝ ℝ
    let v := ContinuousLinearMap.snd ℝ ℝ ℝ
    exact (v.prod ((-2 : ℝ) • v - b)).lipschitzWith.locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

abbrev A := integrator

def k (p : ℝ × State) : ℝ × ℝ := (0, -2 * p.2.2.2 - p.2.2.1)

theorem degree : S.HasRelativeDegreeOn Prod.fst univ 2 := by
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
    exact lieG_position z
  · intro z _
    change S.lieG (S.lieF Prod.fst) z ≠ 0
    rw [h]
    change integrator.lieG Prod.snd z ≠ 0
    rw [lieG_velocity]
    exact fun he ↦ one_ne_zero (DFunLike.congr_fun he 1)

private theorem id_gain : ClassKOn id (Ici 0) :=
  ⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩, strictMono_id.strictMonoOn _, rfl⟩

section

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  {P : ControlAffineSystem E U} {c : E → ℝ}

/-- For identity gains the first level is the sum of velocity and position. -/
private theorem first_level :
    P.hocbfPsi (c ∘ Prod.snd) (fun _ ↦ id) 1 = (P.lieF c + c) ∘ Prod.snd := by
  rw [hocbfPsi_autonomous]
  rfl

private theorem region_two (t : ℝ) (x : E) :
    x ∈ P.hocbfRegion (c ∘ Prod.snd) (fun _ ↦ id) 2 t ↔
      0 ≤ c x ∧ 0 ≤ P.lieF c x + c x := by
  rw [mem_hocbfRegion_iff]
  constructor
  · intro h
    have h₁ := h 1 (by decide)
    rw [first_level] at h₁
    exact ⟨h 0 (by decide), h₁⟩
  · intro h i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact h.1
    · rw [first_level]
      exact h.2

private theorem input_two (h : P.HasRelativeDegreeOn c univ 2) (y : ℝ × E) :
    P.timeLieG (P.hocbfPsi (c ∘ Prod.snd) (fun _ ↦ id) 1) y = P.lieG (P.lieF c) y.2 := by
  rw [first_level]
  change P.lieG (P.lieF c + c) y.2 = _
  have hd : DifferentiableAt ℝ (P.lieF c) y.2 := h.smooth 1 (by decide) _ (mem_univ _)
  have hb : DifferentiableAt ℝ c y.2 := h.smooth 0 (by decide) _ (mem_univ _)
  have hl : P.lieG c y.2 = 0 := h.lower 0 (by decide) _ (mem_univ _)
  apply ContinuousLinearMap.ext
  intro u
  have he : fderiv ℝ c y.2 (P.g y.2 u) = 0 := DFunLike.congr_fun hl u
  simp only [lieG, fderiv_add hd hb, ContinuousLinearMap.comp_apply,
    add_apply, he, add_zero]

private theorem chain_two (h : P.HasRelativeDegreeOn c univ 2) (hc : ContDiff ℝ 2 c) :
    P.HasHOCBFChain (c ∘ Prod.snd) (fun _ ↦ id) 2 0 := by
  refine ⟨?_, fun _ _ _ ↦ (hc.comp contDiff_snd).contDiffAt, ?_, ?_, ?_, ?_⟩
  · exact hasTimeRelativeDegreeOn_autonomous_iff.mpr
      (h.mono (subset_univ _) ((nonempty_Ici.prod univ_nonempty).image _))
  · exact fun _ _ ↦ Or.inr ⟨id_gain, differentiable_id.differentiableOn⟩
  · intro i hi t _ x
    have hb : DifferentiableAt ℝ c x := h.smooth 0 (by decide) _ (mem_univ _)
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact hb.comp (f := Prod.snd) (g := c) (t, x) differentiableAt_snd
    · rw [first_level]
      have hd : DifferentiableAt ℝ (P.lieF c) x := h.smooth 1 (by decide) _ (mem_univ _)
      exact (hd.add hb).comp (t, x) differentiableAt_snd
  · intro i hi t _ x
    obtain rfl : i = 0 := by omega
    exact h.lower 0 (by decide) _ (mem_univ _)
  · intro t _ x
    rw [show 2 - 1 = (1 : ℕ) by decide, input_two h, iteratedTotalF_autonomous]
    rfl

private theorem value_two (h : P.HasRelativeDegreeOn c univ 2) (y : ℝ × E) (u : U) :
    P.hocbfValue (c ∘ Prod.snd) (fun _ ↦ id) 2 y u =
      P.lieF (P.lieF c) y.2 + P.lieG (P.lieF c) y.2 u + 2 * P.lieF c y.2 + c y.2 := by
  rw [hocbfValue, show 2 - 1 = (1 : ℕ) by decide, input_two h, hocbfPsi_autonomous]
  have hd : DifferentiableAt ℝ (P.lieF c) y.2 := h.smooth 1 (by decide) _ (mem_univ _)
  have hb : DifferentiableAt ℝ c y.2 := h.smooth 0 (by decide) _ (mem_univ _)
  have he : P.lieF (P.lieF c + c) y.2 = P.lieF (P.lieF c) y.2 + P.lieF c y.2 := by
    rw [lieF, fderiv_add hd hb]
    rfl
  change P.lieF (P.lieF c + c) y.2 + (P.lieF c y.2 + c y.2) + _ = _
  rw [he]
  ring

end

def D : Data (ℝ × ℝ) (ℝ × ℝ) :=
  ⟨2, Prod.fst, Prod.fst, fun _ ↦ id, fun _ ↦ id⟩

theorem signs : Signs D :=
  ⟨fun _ _ _ h ↦ h.le, fun _ _ _ h ↦ h.le⟩

theorem aux_first (t : ℝ) (z : ℝ × ℝ) :
    A.hocbfPsi (D.r ∘ Prod.snd) D.β 1 (t, z) = z.2 + z.1 := by
  change integrator.hocbfPsi (Prod.fst ∘ Prod.snd) (fun _ ↦ id) 1 (t, z) = _
  rw [first_level, lieF_position]
  rfl

theorem aux_iff (t : ℝ) (z : ℝ × ℝ) :
    z ∈ auxRegion A D t ↔ 0 ≤ z.1 ∧ 0 ≤ z.2 + z.1 := by
  rw [← show integrator.lieF Prod.fst z = z.2 from congrFun lieF_position z]
  exact region_two t z

theorem aux_value (t : ℝ) (z : ℝ × ℝ) (ν : ℝ) :
    A.hocbfValue (D.r ∘ Prod.snd) D.β D.m (t, z) ν = ν + 2 * z.2 + z.1 := by
  refine (value_two position_degree (t, z) ν).trans ?_
  rw [lieF_position, lieF_velocity, lieG_velocity]
  simp

theorem aux_certificate : A.IsHOCBFWith (D.r ∘ Prod.snd) D.β D.m 0 := by
  apply isHOCBFWith_of_inputs (chain_two position_degree contDiff_fst)
  intro t _ z _
  refine ⟨-2 * z.2 - z.1, mem_univ _, ?_⟩
  erw [aux_value t z]
  exact le_of_eq (by ring)

private def gap (y : State) : ℝ := y.1.1 - y.2.1

private def speed (y : State) : ℝ := y.1.2 - y.2.2

private theorem gapF :
    (joint S A).lieF gap = speed := by
  funext y
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := y)).fst.sub hasFDerivAt_snd.fst
  rw [lieF]
  erw [h.fderiv]
  simp [joint, augment, S, A, integrator, speed]

private theorem gapG (y : State) : (joint S A).lieG gap y = 0 := by
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := y)).fst.sub hasFDerivAt_snd.fst
  rw [lieG]
  erw [h.fderiv]
  apply ContinuousLinearMap.ext
  intro w
  simp [joint, augment, S, A, integrator]

private theorem speedF (y : State) :
    (joint S A).lieF speed y = -2 * y.1.2 - y.1.1 := by
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := y)).snd.sub hasFDerivAt_snd.snd
  rw [lieF]
  erw [h.fderiv]
  simp [joint, augment, S, A, integrator]

private theorem speedG (y : State) (w : ℝ × ℝ) :
    (joint S A).lieG speed y w = w.1 - w.2 := by
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := y)).snd.sub hasFDerivAt_snd.snd
  rw [lieG]
  erw [h.fderiv]
  simp [joint, augment, S, A, integrator]

private theorem gap_degree : (joint S A).HasRelativeDegreeOn gap univ 2 := by
  refine ⟨univ_nonempty, by decide, ?_, ?_, ?_⟩
  · intro i hi y _
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact differentiableAt_fst.fst.sub differentiableAt_snd.fst
    · change DifferentiableAt ℝ ((joint S A).lieF gap) y
      rw [gapF]
      exact differentiableAt_fst.snd.sub differentiableAt_snd.snd
  · intro i hi y _
    obtain rfl : i = 0 := by omega
    exact gapG y
  · intro y _
    change (joint S A).lieG ((joint S A).lieF gap) y ≠ 0
    rw [gapF]
    intro h
    have hz := speedG y (1, 0)
    norm_num [h] at hz

theorem main_chain : (joint S A).HasHOCBFChain D.margin D.α D.m 0 :=
  chain_two gap_degree (contDiff_fst.fst.sub contDiff_snd.fst)

theorem first (t : ℝ) (y : State) :
    psi S A D 1 (t, y) = y.1.2 - y.2.2 + (y.1.1 - y.2.1) := by
  change (joint S A).hocbfPsi (gap ∘ Prod.snd) (fun _ ↦ id) 1 (t, y) = _
  rw [first_level, gapF]
  rfl

theorem region_iff (t : ℝ) (y : State) :
    y ∈ region S A D t ↔ 0 ≤ y.1.1 - y.2.1 ∧ 0 ≤ y.1.2 - y.2.2 + (y.1.1 - y.2.1) := by
  refine (region_two (P := joint S A) (c := gap) t y).trans ?_
  rw [gapF]
  rfl

theorem main_value (t : ℝ) (y : State) (w : ℝ × ℝ) :
    value S A D t y w = w.1 - (w.2 + 2 * y.2.2 + y.2.1) := by
  refine (value_two gap_degree (t, y) w).trans ?_
  rw [gapF, speedF, speedG]
  dsimp [speed, gap]
  ring

theorem admissible (t : ℝ) (y : State) : k (t, y) ∈ inputs S A D t y := by
  refine ⟨⟨⟨by norm_num [k], by norm_num [k]⟩, mem_univ _, ?_⟩, ?_⟩
  · rw [aux_value]
    exact le_of_eq (by dsimp [k]; ring)
  · rw [main_value]
    exact le_of_eq (by dsimp [k]; ring)

theorem certificate : IsRACBFWith S A D 0 :=
  ⟨degree, aux_certificate, main_chain, fun _ _ ↦ contDiff_id.contDiffOn,
    fun t _ y _ ↦ sup_nonneg_of_mem (admissible t y)⟩

theorem expansion (y : State) (w : ℝ × ℝ) :
    A.autonomousValue D.r D.β D.m y.2 w.2 = w.2 + 2 * y.2.2 + y.2.1 ∧
      (joint S A).autonomousValue (fun z ↦ D.b z.1 - D.r z.2) D.α D.m y w =
        w.1 - (w.2 + 2 * y.2.2 + y.2.1) := by
  have he : Expandable (joint S A) (fun z ↦ D.b z.1 - D.r z.2) D.α D.m := by
    intro i j h
    change i + j + 1 < 2 at h
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    exact differentiable_fst.fst.sub differentiable_snd.fst
  have hr : Expandable A D.r D.β D.m := by
    intro i j h
    change i + j + 1 < 2 at h
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    exact differentiable_fst
  rw [← value_eq_expansion certificate.aux.chain hr le_rfl,
    ← value_eq_expansion certificate.main he le_rfl]
  exact ⟨aux_value 0 y.2 w.2, main_value 0 y w⟩

/-- The auxiliary residual is shared by the two inequalities. -/
theorem inputs_iff (t : ℝ) (y : State) (w : ℝ × ℝ) :
    w ∈ inputs S A D t y ↔
      w.1 ∈ Icc (-1) 1 ∧ w.2 + 2 * y.2.2 + y.2.1 ∈ Icc 0 w.1 := by
  change (w.1 ∈ Icc (-1) 1 ∧ w.2 ∈ auxInputs A D t y.2) ∧
    0 ≤ value S A D t y w ↔ _
  rw [auxInputs, mem_hocbfInputs_iff, aux_value, main_value, sub_nonneg,
    and_iff_right (show w.2 ∈ A.inputs from mem_univ _), and_assoc]
  rfl

/-- In Remark 6.4 varying the auxiliary control can relax a fixed choice,
but the feasible physical controls still form a proper subinterval. -/
theorem projection_iff (t : ℝ) (y : State) (u : ℝ) :
    (∃ ν, (u, ν) ∈ inputs S A D t y) ↔ u ∈ Icc 0 1 := by
  constructor
  · rintro ⟨ν, hw⟩
    obtain ⟨hu, hv⟩ := (inputs_iff _ _ _).mp hw
    exact ⟨hv.1.trans hv.2, hu.2⟩
  · intro hu
    refine ⟨-2 * y.2.2 - y.2.1, (inputs_iff _ _ _).mpr ?_⟩
    simp only [mem_Icc] at hu ⊢
    exact ⟨⟨by linarith, hu.2⟩, by constructor <;> linarith⟩

theorem noncompact (t : ℝ) (y : State) : ¬ IsCompact (decisions S A D t y.2) := by
  intro hc
  obtain ⟨v, hv, hm⟩ := hc.exists_isMaxOn ⟨_, (admissible t y).1⟩ continuous_snd.continuousOn
  have h₂ := hv.2.2
  rw [aux_value] at h₂
  have hν : (v.1, v.2 + 1) ∈ decisions S A D t y.2 := by
    refine ⟨hv.1, mem_univ _, ?_⟩
    rw [aux_value]
    dsimp only
    linarith
  exact (lt_add_one v.2).not_ge (hm hν)

/-- Despite the unbounded auxiliary input, the upper bound in (6.30) is
attained at a physical command of one with zero auxiliary residual. -/
theorem maximum (t : ℝ) (y : State) :
    ∃ w ∈ inputs S A D t y, value S A D t y w = 1 ∧
      IsMaxOn (value S A D t y) (decisions S A D t y.2) w := by
  let w : ℝ × ℝ := (1, -2 * y.2.2 - y.2.1)
  have ha : w.2 + 2 * y.2.2 + y.2.1 = 0 := by dsimp [w]; ring
  have hm : value S A D t y w = 1 := by rw [main_value, ha, sub_zero]
  refine ⟨w, (inputs_iff _ _ _).mpr ?_, hm, isMaxOn_iff.mpr ?_⟩
  · rw [ha]
    norm_num [w]
  · intro v hv
    have h₁ : v.1 ≤ 1 := hv.1.2
    have h₂ := hv.2.2
    rw [aux_value] at h₂
    rw [hm, main_value]
    exact (sub_le_self _ h₂).trans h₁

theorem supremum (t : ℝ) (y : State) :
    (⨆ w : decisions S A D t y.2, (value S A D t y w : EReal)) = 1 := by
  obtain ⟨w, hw, he, hm⟩ := maximum t y
  rw [← EReal.coe_one, ← he]
  exact le_antisymm (iSup_le fun v ↦
    EReal.coe_le_coe_iff.mpr (isMaxOn_iff.mp hm v v.property))
    (le_iSup (fun v : decisions S A D t y.2 ↦ (value S A D t y v : EReal)) ⟨w, hw.1⟩)

end

end Examples.RACBFSecondOrder
