module

public import ILeanSafeAutonomyCBF
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An integrated actuator, using the public downstream API

The physical plant is x' = u with u ∈ [0,1]. Set u = z, z' = ν.
The direct channel is fixed to zero. The order-two condition for x ≥ 0
and both order-one conditions for z must use the same decision.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

namespace IntegralDemo

@[expose] public noncomputable section

def plant : ControlAffineSystem ℝ ℝ where
  f _ := 0
  g _ := ContinuousLinearMap.id ℝ ℝ
  inputs := Icc 0 1
  closed_inputs := isClosed_Icc
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def aux : ControlAffineSystem ℝ ℝ :=
  { plant with inputs := univ, closed_inputs := isClosed_univ }

def gains (_ : ℕ) : ℝ → ℝ := id

def bounds : AuxiliaryBounds ℝ Unit where
  coord _ := id
  lo _ := 0
  hi _ := 1
  order _ := 1
  gain _ _ := gains

def W : IntegralExtension plant ℝ ℝ ℝ Unit where
  aux := aux
  direct := {0}
  closed := isClosed_singleton
  R := 0
  J := ContinuousLinearMap.id ℝ ℝ
  bounds := bounds
  admissible _ _ z hz := by
    rw [zero_apply, zero_add]
    exact hz ()

theorem dynamics (k : ℝ × ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ × ℝ) :
    W.system.closedLoop k p = (p.2.2, (k p).2) := by
  ext <;> simp [W, IntegralExtension.system, closedLoop, augment, aux, plant]

private theorem aux_row (t z ν : ℝ) (j : Unit) (s : Bool) :
    aux.timeLieG (bounds.margin j s) (t,z) ν = if s then -ν else ν := by
  change fderiv ℝ (fun x ↦ bounds.margin j s (t, x)) z ν = _
  cases s
  · erw [((hasFDerivAt_id (𝕜 := ℝ) z).sub_const 0).fderiv]
    rfl
  · erw [((hasFDerivAt_id (𝕜 := ℝ) z).const_sub 1).fderiv]
    rfl

private theorem aux_value (t z ν : ℝ) (j : Unit) (s : Bool) :
    aux.hocbfValue (bounds.margin j s) gains 1 (t,z) ν =
      if s then 1 - z - ν else z + ν := by
  rw [hocbfValue, hocbfPsi_succ, hocbfPsi_zero, aux_row]
  dsimp only [totalDerivative]
  have hd := hasFDerivAt_snd (𝕜 := ℝ) (p := (t, z))
  cases s
  · change fderiv ℝ (fun p : ℝ × ℝ ↦ p.2 - 0) (t,z) (1, (0 : ℝ)) + (z-0) + ν = z+ν
    rw [(hd.sub_const 0).fderiv]
    simp
  · change fderiv ℝ (fun p : ℝ × ℝ ↦ 1 - p.2) (t,z) (1, (0 : ℝ)) + (1-z) + -ν = 1-z-ν
    rw [(hd.const_sub 1).fderiv]
    simp [sub_eq_add_neg]

/-- The joint domain before testing the main row depends on z. -/
theorem domain (t x z : ℝ) : W.domain (t,x,z) = {0} ×ˢ Icc (-z) (1-z) := by
  suffices h : bounds.inputs aux (t,z) = Icc (-z) (1-z) by
    change ({0} : Set ℝ) ×ˢ bounds.inputs aux (t,z) = _
    rw [h]
  ext ν
  change (_ ∧ ∀ j s, 0 ≤ aux.hocbfValue (bounds.margin j s) gains 1 (t,z) ν) ↔
    -z ≤ ν ∧ ν ≤ 1-z
  simp only [aux_value]
  constructor
  · rintro ⟨_, h⟩
    exact ⟨by linarith only [show 0 ≤ z + ν from h () false], sub_nonneg.mp (h () true)⟩
  · rintro ⟨hl, hr⟩
    refine ⟨mem_univ _, fun _ s ↦ ?_⟩
    cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> linarith

private abbrev out : ℝ × ℝ × ℝ → ℝ := integralOutput id

private theorem drift : W.system.iteratedTotalF out 1 = fun p ↦ p.2.2 := by
  funext p
  rw [iteratedTotalF_succ, iteratedTotalF_zero, totalDerivative]
  erw [(hasFDerivAt_snd (𝕜 := ℝ) (p := p)).fst.fderiv]
  change 0 + p.2.2 = _
  exact zero_add _

private theorem first : W.system.hocbfPsi out gains 1 = fun p ↦ p.2.2 + p.2.1 := by
  funext p
  change W.system.iteratedTotalF out 1 p + _ = _
  rw [drift]
  rfl

private theorem row1 (p : ℝ × ℝ × ℝ) (u : ℝ × ℝ) :
    W.system.timeLieG (W.system.hocbfPsi out gains 1) p u = u.2 := by
  rw [first, timeLieG, lieG]
  erw [((hasFDerivAt_snd (𝕜 := ℝ) (p := p.2)).add hasFDerivAt_fst).fderiv]
  change u.2 + 0 = _
  exact add_zero _

theorem value (t x z : ℝ) (u : ℝ × ℝ) :
    W.system.hocbfValue (integralOutput id) gains 2 (t,x,z) u = u.2 + 2*z + x := by
  rw [hocbfValue, show 2 - 1 = (1 : ℕ) by decide, row1, hocbfPsi_succ, first]
  dsimp only [totalDerivative]
  have h := hasFDerivAt_snd (𝕜 := ℝ) (p := (t,x,z))
  erw [(h.snd.add h.fst).fderiv]
  change 0 + (0 + z) + (z + x) + u.2 = _
  ring

private theorem gain_ok :
    ClassKOn id (Ici (0 : ℝ)) ∧ DifferentiableOn ℝ id (Ici (0 : ℝ)) :=
  ⟨⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩, strictMono_id.strictMonoOn _, rfl⟩,
    differentiable_id.differentiableOn⟩

private theorem aux_chains (a : ℝ) : bounds.HasChains aux a := by
  intro j s
  have hc : ContDiff ℝ 1 (bounds.margin j s) := by
    cases s
    · exact contDiff_snd.sub contDiff_const
    · exact contDiff_const.sub contDiff_snd
  have hd := hc.differentiable one_ne_zero
  change aux.HasHOCBFChain (bounds.margin j s) gains 1 a
  refine ⟨⟨⟨(a, 0), le_rfl, mem_univ _⟩, Nat.one_pos, ?_, ?_, ?_⟩,
    fun _ _ _ ↦ hc.contDiffAt, fun _ _ ↦ Or.inr gain_ok, ?_, ?_, fun _ _ _ ↦ rfl⟩
  · intro i hi p _
    obtain rfl : i = 0 := by omega
    exact hd p
  · intro i hi
    omega
  · rintro ⟨t, z⟩ _ he
    have h := DFunLike.congr_fun he 1
    change aux.timeLieG (bounds.margin j s) (t,z) 1 = 0 at h
    rw [aux_row] at h
    cases s <;> simp at h
  · intro i hi t _ z
    obtain rfl : i = 0 := by omega
    exact hd _
  · intro i hi
    omega

private theorem chain (a : ℝ) : W.system.HasHOCBFChain out gains 2 a := by
  have h₀ (p) : W.system.timeLieG out p = 0 := by
    apply ContinuousLinearMap.ext
    intro u
    rw [timeLieG, lieG]
    erw [(hasFDerivAt_fst (𝕜 := ℝ) (p := p.2)).fderiv]
    rfl
  have h₁ (p) (u : ℝ × ℝ) :
      W.system.timeLieG (W.system.iteratedTotalF out 1) p u = u.2 := by
    rw [drift, timeLieG, lieG, fderiv_snd]
    rfl
  refine ⟨⟨⟨(a, 0), le_rfl, mem_univ _⟩, by decide, ?_, ?_, ?_⟩,
    fun _ _ _ ↦ contDiff_snd.fst.contDiffAt, fun _ _ ↦ Or.inr gain_ok, ?_, ?_, ?_⟩
  · intro i hi p _
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact differentiableAt_snd.fst
    · rw [drift]
      exact differentiableAt_snd.snd
  · intro i hi p _
    obtain rfl : i = 0 := by omega
    exact h₀ p
  · intro p _ he
    have h := h₁ p (0,1)
    rw [show W.system.timeLieG (W.system.iteratedTotalF out 1) p = 0 from he] at h
    simp at h
  · intro i hi t _ z
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact differentiableAt_snd.fst
    · rw [first]
      exact differentiableAt_snd.snd.add differentiableAt_snd.fst
  · intro i hi t _ z
    obtain rfl : i = 0 := by omega
    exact h₀ _
  · intro t _ z
    exact ContinuousLinearMap.ext fun u ↦ (row1 (t,z) u).trans (h₁ (t,z) u).symm

theorem region (t x z : ℝ) :
    (x,z) ∈ W.system.hocbfRegion (integralOutput id) gains 2 t ↔ 0 ≤ x ∧ 0 ≤ z + x := by
  rw [mem_hocbfRegion_iff]
  constructor
  · intro h
    have h₁ := h 1 (by decide)
    rw [first] at h₁
    exact ⟨h 0 (by decide), h₁⟩
  · rintro ⟨hx, hz⟩ i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact hx
    · rw [first]
      exact hz

/-- The upper endpoint works even when z is outside its physical box.
The certificate quantifies over the full main region. -/
theorem certificate (a : ℝ) : W.IsIHOCBFWith id gains 2 a := by
  refine IntegralExtension.isIHOCBFWith_of_inputs (chain a) (aux_chains a)
    (fun _ ↦ Nat.lt_succ_self 1) ?_
  rintro t _ ⟨x,z⟩ hy
  refine ⟨(0,1-z), ?_, ?_⟩
  · rw [domain]
    exact ⟨rfl, by linarith, le_rfl⟩
  · rw [value]
    dsimp
    linarith only [((region t x z).mp hy).2]

/-- IHOCBF-008. Identify the actual maximizing pair and its main row
using the maximum supplied by the theorem and both actuator inequalities. -/
theorem maximum {a t x z : ℝ} (ht : a ≤ t) (hx : 0 ≤ x) (hz : 0 ≤ z + x) :
    (0,1-z) ∈ W.inputs id gains 2 (t,x,z) ∧
    IsMaxOn (W.system.hocbfValue (integralOutput id) gains 2 (t,x,z))
      (W.domain (t,x,z)) (0,1-z) ∧
    W.system.hocbfValue (integralOutput id) gains 2 (t,x,z) (0,1-z) = 1+z+x := by
  have hc : IsCompact (W.domain (t,x,z)) := by
    rw [domain]
    exact isCompact_singleton.prod isCompact_Icc
  obtain ⟨w, hw, hm⟩ := (certificate a).exists_isMaxOn ht
    ((region t x z).mpr ⟨hx, hz⟩) hc
  have htop : (0,1-z) ∈ W.domain (t,x,z) := by
    rw [domain]
    exact ⟨rfl, by linarith, le_rfl⟩
  have hle := isMaxOn_iff.mp hm _ htop
  rw [value, value] at hle
  have hdom := hw.1
  rw [domain] at hdom
  have he : w = (0,1-z) := by
    refine Prod.ext hdom.1 ?_
    dsimp at hle ⊢
    exact le_antisymm hdom.2.2 (by linarith only [hle])
  subst w
  refine ⟨hw, hm, ?_⟩
  rw [value]
  dsimp
  ring

def control (r : ℝ) (_ : ℝ × ℝ) := r

/-- Every constant admissible input has an explicit plant solution from each initial state. -/
theorem trajectory (a x₀ r : ℝ) :
    IsSolutionFrom (plant.closedLoop (control r)) (fun t ↦ x₀ + (t-a)*r) a ∧
    x₀ + (a-a)*r = x₀ := by
  refine ⟨fun t _ ↦ ?_, by simp⟩
  have h := (((hasDerivAt_id' t).sub_const a).mul_const r).const_add x₀
  simpa [closedLoop, plant, control] using h.hasDerivWithinAt (s := Ici a)

/-- IHOCBF-014. Lift every supplied safe-start solution, not just the
explicit trajectory above. The auxiliary control is identically zero. -/
theorem invariant (a : ℝ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    IsForwardInvariantFrom (plant.closedLoop (control r)) (safeSet id) a ∧
    ∀ x, IsSolutionFrom (plant.closedLoop (control r)) x a → x a ∈ safeSet id →
      ∀ t ≥ a, control r (t, x t) ∈ plant.inputs := by
  refine (certificate a).forwardInvariant_of_lifts (k := fun _ ↦ (0,0))
    (fun _ _ _ h ↦ h.le) (fun _ _ _ _ _ h ↦ h.le) ?_
  intro x hx ha
  have hd (t : ℝ) (ht : t ∈ Ici a) : HasDerivWithinAt x r (Ici a) t := by
    simpa [closedLoop, plant, control] using hx t ht
  have hmono : MonotoneOn x (Ici a) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun _ ↦ r) (convex_Ici a)
      (fun t ht ↦ (hd t ht).continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).mono interior_subset) (fun _ _ ↦ hr.1)
  change 0 ≤ x a at ha
  refine ⟨fun s ↦ (x s,r), ?_, ⟨?_, ?_⟩, ?_⟩
  · intro t ht
    rw [dynamics]
    exact (hd t ht).prodMk (hasDerivAt_const t r).hasDerivWithinAt
  · exact (region a (x a) r).mpr ⟨ha, add_nonneg hr.1 ha⟩
  · rw [AuxiliaryBounds.region_eq_box_of_one (fun _ ↦ rfl)]
    exact fun _ ↦ hr
  · intro t ht
    refine ⟨rfl, ?_, ⟨?_, ?_⟩⟩
    · simp [liftedInput, W, control]
    · rw [domain]
      exact ⟨rfl, neg_nonpos.mpr hr.1, sub_nonneg.mpr hr.2⟩
    · rw [value]
      exact add_nonneg (add_nonneg le_rfl (mul_nonneg zero_le_two hr.1))
        (ha.trans (hmono self_mem_Ici ht ht))

end

end IntegralDemo
