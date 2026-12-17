module

public import Examples.IntegralBounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A compact iHOCBF decision domain with compatible lifts of all plant solutions

For q′ = p² − q + z, p′ = n and z′ = ν, the output q has first level p² + z.
The augmented input row (2p, 1) stays nonzero even at p = 0. The decision domain
for (n, ν) is [−1, 1] × [−z, 1−z], which depends on the auxiliary state z.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

namespace Examples.CompactIntegral

@[expose] public noncomputable section

abbrev Plane := ℝ × ℝ
abbrev State := Plane × ℝ
abbrev Point := ℝ × State

def plant : ControlAffineSystem Plane Plane where
  f x := (x.2 ^ 2 - x.1, 0)
  g _ := (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  inputs := Icc (-1) 1 ×ˢ Icc 0 1
  closed_inputs := isClosed_Icc.prod isClosed_Icc
  drift_lip := by
    apply ContDiff.locallyLipschitz (𝕂 := ℝ)
    exact ((contDiff_snd.pow 2).sub contDiff_fst).prodMk contDiff_const
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def W : IntegralExtension plant ℝ ℝ ℝ Unit where
  aux := IntegralBounds.integrator
  direct := Icc (-1) 1
  closed := isClosed_Icc
  R := ContinuousLinearMap.inl ℝ ℝ ℝ
  J := ContinuousLinearMap.inr ℝ ℝ ℝ
  bounds := IntegralBounds.bounds 0 1
  admissible := by
    intro n hn z hz
    rw [IntegralBounds.box] at hz
    simp only [ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, Prod.mk_add_mk,
      add_zero, zero_add]
    exact ⟨hn, hz⟩

def gains (_ : ℕ) : ℝ → ℝ := id
def out : Point → ℝ := integralOutput Prod.fst

theorem drift :
    W.system.iteratedTotalF out 1 = fun w ↦ w.2.1.2 ^ 2 - w.2.1.1 + w.2.2 := by
  funext w
  rw [iteratedTotalF_succ, iteratedTotalF_zero, totalDerivative]
  erw [(hasFDerivAt_snd (𝕜 := ℝ) (p := w)).fst.fst.fderiv]
  rfl

theorem first :
    W.system.hocbfPsi out gains 1 = fun w ↦ w.2.1.2 ^ 2 + w.2.2 := by
  funext w
  change W.system.iteratedTotalF out 1 w + w.2.1.1 = _
  rw [drift]
  ring

theorem row0 (w : Point) : W.system.timeLieG out w = 0 := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  rw [timeLieG, lieG]
  erw [(hasFDerivAt_fst (𝕜 := ℝ) (p := w.2)).fst.fderiv]
  rfl

theorem drift_row (w : Point) (u : Plane) :
    W.system.timeLieG (W.system.iteratedTotalF out 1) w u = 2 * w.2.1.2 * u.1 + u.2 := by
  rw [drift, timeLieG, lieG]
  have h := hasFDerivAt_fst (𝕜 := ℝ) (p := w.2)
  erw [(((h.snd.pow 2).sub h.fst).add hasFDerivAt_snd).fderiv]
  simp [W, IntegralExtension.system, augment, plant, IntegralBounds.integrator,
    SingleIntegrator.integrator, two_smul, two_mul]

theorem row1 (w : Point) (u : Plane) :
    W.system.timeLieG (W.system.hocbfPsi out gains 1) w u = 2 * w.2.1.2 * u.1 + u.2 := by
  rw [first, timeLieG, lieG]
  have h := hasFDerivAt_fst (𝕜 := ℝ) (p := w.2)
  erw [((h.snd.pow 2).add hasFDerivAt_snd).fderiv]
  simp [W, IntegralExtension.system, augment, plant, IntegralBounds.integrator,
    SingleIntegrator.integrator, two_smul, two_mul]

theorem value (w : Point) (u : Plane) :
    W.system.hocbfValue out gains 2 w u =
      2 * w.2.1.2 * u.1 + u.2 + w.2.1.2 ^ 2 + w.2.2 := by
  rw [hocbfValue, show 2 - 1 = (1 : ℕ) by decide, row1, hocbfPsi_succ, first]
  have h := hasFDerivAt_snd (𝕜 := ℝ) (p := w)
  dsimp only [totalDerivative]
  erw [((h.fst.snd.pow 2).add h.snd).fderiv]
  simp [W, IntegralExtension.system, augment, plant, IntegralBounds.integrator,
    SingleIntegrator.integrator, gains, timeDrift]
  ring

theorem chain (a : ℝ) : W.system.HasHOCBFChain out gains 2 a := by
  refine ⟨⟨⟨(a, 0), le_rfl, mem_univ _⟩, by decide, ?_, ?_, ?_⟩,
    fun _ _ _ ↦ contDiff_snd.fst.fst.contDiffAt, ?_, ?_, ?_, ?_⟩
  · intro i hi w _
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact differentiableAt_snd.fst.fst
    · rw [drift]
      exact ((differentiableAt_snd.fst.snd.pow 2).sub differentiableAt_snd.fst.fst).add
        differentiableAt_snd.snd
  · intro i hi w _
    obtain rfl : i = 0 := by omega
    exact row0 w
  · intro w _ he
    have hv := drift_row w (0, 1)
    rw [show W.system.timeLieG (W.system.iteratedTotalF out 1) w = 0 from he] at hv
    simp at hv
  · exact fun _ _ ↦ Or.inr
      ⟨SingleIntegrator.id_classKOn _, differentiable_id.differentiableOn⟩
  · intro i hi t _ z
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact differentiableAt_snd.fst.fst
    · rw [first]
      exact (differentiableAt_snd.fst.snd.pow 2).add differentiableAt_snd.snd
  · intro i hi t _ z
    obtain rfl : i = 0 := by omega
    exact row0 _
  · intro t _ z
    exact ContinuousLinearMap.ext fun u ↦ (row1 (t,z) u).trans (drift_row (t,z) u).symm

theorem domain (w : Point) :
    W.domain w = Icc (-1) 1 ×ˢ Icc (-w.2.2) (1 - w.2.2) := by
  change Icc (-1) 1 ×ˢ (IntegralBounds.bounds 0 1).inputs IntegralBounds.integrator
    (w.1, w.2.2) = _
  rw [IntegralBounds.inputs, zero_sub]

theorem compact (w : Point) : IsCompact (W.domain w) := by
  rw [domain]
  exact isCompact_Icc.prod isCompact_Icc

theorem inputs (w : Point) (u : Plane) :
    u ∈ W.inputs Prod.fst gains 2 w ↔
      u.1 ∈ Icc (-1) 1 ∧ -w.2.2 ≤ u.2 ∧ u.2 ≤ 1 - w.2.2 ∧
        0 ≤ 2 * w.2.1.2 * u.1 + u.2 + w.2.1.2 ^ 2 + w.2.2 := by
  change u ∈ W.domain w ∧ 0 ≤ W.system.hocbfValue out gains 2 w u ↔ _
  rw [domain, value, mem_prod, mem_Icc, mem_Icc]
  simp only [and_assoc]

/-- The pair (0, −z) leaves the main row equal to p², even outside the auxiliary box.
This proves the global supremum condition on the full main intersection. -/
theorem certificate (a : ℝ) : W.IsIHOCBFWith Prod.fst gains 2 a := by
  refine IntegralExtension.isIHOCBFWith_of_inputs (chain a) (IntegralBounds.bounds_chain 0 1 a)
    (fun _ ↦ Nat.lt_succ_self 1) ?_
  intro t _ y _
  refine ⟨(0, -y.2), (inputs _ _).mpr ?_⟩
  dsimp
  exact ⟨⟨neg_nonpos.mpr zero_le_one, zero_le_one⟩, le_rfl, by linarith,
    by linarith only [sq_nonneg y.1.2]⟩

/-- IHOCBF-008 gives a maximizing decision in the actual joint input set.
Unpack the direct box, the two auxiliary rows and the main inequality for this same pair. -/
theorem attained {a t : ℝ} {y : State} (ht : a ≤ t)
    (hy : y ∈ W.region Prod.fst gains 2 t) :
    ∃ u : Plane, IsMaxOn (W.system.hocbfValue out gains 2 (t, y)) (W.domain (t, y)) u ∧
      u.1 ∈ Icc (-1) 1 ∧ -y.2 ≤ u.2 ∧ u.2 ≤ 1 - y.2 ∧
      0 ≤ 2 * y.1.2 * u.1 + u.2 + y.1.2 ^ 2 + y.2 := by
  obtain ⟨u, hu, hmax⟩ := (certificate a).exists_isMaxOn ht hy (compact _)
  exact ⟨u, hmax, (inputs _ _).mp hu⟩

/-- The plant uses a fixed integrated channel c, realized by holding ν at zero. -/
def control (c : ℝ) (_ : ℝ × Plane) : Plane := (0, c)

def hold (_ : Point) : Plane := (0, 0)

def lift (c : ℝ) (x : ℝ → Plane) (t : ℝ) : State := (x t, c)

theorem recovered (c : ℝ) (x : ℝ → Plane) :
    liftedInput W.R W.J hold (lift c x) = control c := by
  funext r
  simp [liftedInput, W, hold, lift, control]

theorem lifted_solution {a c : ℝ} {x : ℝ → Plane}
    (hx : IsSolutionFrom (plant.closedLoop (control c)) x a) :
    IsSolutionFrom (W.system.closedLoop hold) (lift c x) a := by
  refine solutionOn_augment_iff.mpr ⟨?_, ?_⟩
  · rw [recovered]
    exact hx
  · intro t _
    change HasDerivWithinAt (fun _ ↦ c) (0 + 0) (Ici a) t
    rw [zero_add]
    exact (hasDerivAt_const t c).hasDerivWithinAt

theorem initial {a c : ℝ} {x : ℝ → Plane}
    (hc : c ∈ Icc (0 : ℝ) 1) (ha : x a ∈ safeSet Prod.fst) :
    lift c x a ∈ W.jointRegion Prod.fst gains 2 a := by
  constructor
  · intro i hi
    change 0 ≤ W.system.hocbfPsi out gains i (a, lift c x a)
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact ha
    · rw [first]
      exact add_nonneg (sq_nonneg _) hc.1
  · rw [AuxiliaryBounds.region_eq_box_of_one (fun _ ↦ rfl)]
    change c ∈ (IntegralBounds.bounds 0 1).box
    rwa [IntegralBounds.box]

/-- The decision condition along the lift does not presuppose safety at later times. -/
theorem admissible {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (x : ℝ → Plane) (t : ℝ) :
    hold (t, lift c x t) ∈ W.inputs Prod.fst gains 2 (t, lift c x t) := by
  rw [inputs]
  refine ⟨⟨neg_nonpos.mpr zero_le_one, zero_le_one⟩, neg_nonpos.mpr hc.1, sub_nonneg.mpr hc.2, ?_⟩
  simpa only [hold, lift, mul_zero, zero_add] using add_nonneg (sq_nonneg (x t).2) hc.1

/-- IHOCBF-014. Lift every solution of the fixed plant feedback, using only
its safe initial condition. Input admissibility is obtained on the full ray. -/
theorem invariant (a : ℝ) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    IsForwardInvariantFrom (plant.closedLoop (control c)) (safeSet Prod.fst) a ∧
      ∀ x, IsSolutionFrom (plant.closedLoop (control c)) x a → x a ∈ safeSet Prod.fst →
        ∀ t ≥ a, control c (t, x t) ∈ plant.inputs := by
  refine (certificate a).forwardInvariant_of_lifts (k := hold) (fun _ _ _ hr ↦ hr.le)
    (IntegralBounds.bounds_sign 0 1) ?_
  intro x hx ha
  refine ⟨lift c x, lifted_solution hx, initial hc ha, ?_⟩
  intro t _
  rw [recovered]
  exact ⟨rfl, rfl, admissible hc x t⟩

end

end Examples.CompactIntegral
