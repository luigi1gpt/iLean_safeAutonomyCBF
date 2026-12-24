module

import ILeanSafeAutonomyCBF.Adaptive.PACBF
import Examples.DoubleIntegrator
import Examples.SingleIntegrator
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # An order-two PACBF with a genuine dynamic penalty

The plant is x' = v, v' = u and the auxiliary system is z' = ν. Both
sets of gains are identities. The last multiplier r need not be positive.
The witness below works even beyond the initial safe intersection.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.PACBF

namespace PACBFDouble

noncomputable section

abbrev State := (ℝ × ℝ) × ℝ
abbrev S := Examples.DoubleIntegrator.integrator
abbrev A := Examples.SingleIntegrator.integrator

def D : Data (ℝ × ℝ) ℝ where
  m := 2
  b := Prod.fst
  p _ := id
  α _ := id
  β _ _ := id

theorem aux_degree : A.HasRelativeDegreeOn id univ 1 := by
  apply hasRelativeDegreeOn_one_iff.mpr
  refine ⟨univ_nonempty, fun _ _ ↦ differentiableAt_id, ?_⟩
  intro z _ h
  have hz := DFunLike.congr_fun h 1
  simp [lieG, A, Examples.SingleIntegrator.integrator, fderiv_id] at hz

theorem aux_input (t z : ℝ) :
    -z ∈ A.hocbfInputs (id ∘ Prod.snd) (fun _ ↦ id) 1 (t, z) := by
  rw [hocbfInputs_one_autonomous]
  exact Examples.SingleIntegrator.neg_safe_input z

theorem aux_certificate :
    A.IsHOCBFWith (id ∘ Prod.snd) (fun _ ↦ id) 1 0 := by
  apply isHOCBFWith_of_inputs _ (fun t _ z _ ↦ ⟨_, aux_input t z⟩)
  refine ⟨?_, fun _ _ _ ↦ contDiff_snd.contDiffAt, ?_, ?_, ?_, fun _ _ _ ↦ rfl⟩
  · apply hasTimeRelativeDegreeOn_autonomous_iff.mpr
    exact aux_degree.mono (subset_univ _) ((nonempty_Ici.prod univ_nonempty).image _)
  · exact fun _ _ ↦ Or.inr ⟨Examples.SingleIntegrator.id_classKOn _,
      differentiable_id.differentiableOn⟩
  · intro j hj _ _ _
    obtain rfl : j = 0 := by omega
    exact differentiableAt_snd
  · intro j hj
    omega

theorem first : psi S A D 1 = fun y ↦ y.1.2 + y.2 * y.1.1 := by
  funext y
  change (joint S A).lieF (fun a ↦ a.1.1) y + y.2 * y.1.1 = _
  rw [lieF]
  erw [(hasFDerivAt_fst (𝕜 := ℝ) (p := y)).fst.fderiv]
  simp [joint, augment, S, Examples.DoubleIntegrator.integrator]

theorem regular : Regular S A D := by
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

theorem signs : Signs D :=
  ⟨fun _ _ _ h ↦ h.le, fun _ _ _ _ _ h ↦ h.le⟩

theorem drift (y : State) :
    (joint S A).lieF (psi S A D 1) y = y.2 * y.1.2 := by
  have h := hasFDerivAt_fst (𝕜 := ℝ) (p := y)
  rw [first, lieF]
  erw [(h.snd.add (hasFDerivAt_snd.mul h.fst)).fderiv]
  simp [joint, augment, S, A, Examples.DoubleIntegrator.integrator,
    Examples.SingleIntegrator.integrator]

theorem row (y : State) (w : ℝ × ℝ) :
    (joint S A).lieG (psi S A D 1) y w = w.1 + w.2 * y.1.1 := by
  have h := hasFDerivAt_fst (𝕜 := ℝ) (p := y)
  rw [first, lieG]
  erw [(h.snd.add (hasFDerivAt_snd.mul h.fst)).fderiv]
  simp [joint, augment, S, A, Examples.DoubleIntegrator.integrator,
    Examples.SingleIntegrator.integrator, mul_comm]

theorem exact_value (y : State) (r : ℝ) (w : ℝ × ℝ) :
    value S A D y r w = w.1 + y.2 * y.1.2 + w.2 * y.1.1 + r * (y.1.2 + y.2 * y.1.1) := by
  change (joint S A).lieF (psi S A D 1) y + (joint S A).lieG (psi S A D 1) y w +
    r * psi S A D 1 y = _
  rw [drift, row, first]
  ring

theorem leading_drift (y : State) : leadingDrift S A D y = 0 := by
  simp only [leadingDrift, D, Nat.reduceSub, Finset.sum_range_one, Nat.reduceAdd]
  change S.lieF (S.lieF Prod.fst) y.1 + A.lieF id y.2 * _ = _
  rw [Examples.DoubleIntegrator.lieF_position, Examples.DoubleIntegrator.lieF_velocity]
  simp [lieF, A, Examples.SingleIntegrator.integrator]

theorem leading_input (y : State) (w : ℝ × ℝ) :
    leadingInput S A D y w = w.1 + w.2 * y.1.1 := by
  simp only [leadingInput, D, Nat.reduceSub, Finset.sum_range_one, Nat.reduceAdd]
  change S.lieG (S.lieF Prod.fst) y.1 w.1 + A.lieG id y.2 w.2 * y.1.1 = _
  rw [Examples.DoubleIntegrator.lieF_position, Examples.DoubleIntegrator.lieG_velocity]
  simp [lieG, A, Examples.SingleIntegrator.integrator, fderiv_id]

def O (y : State) := y.2 * y.1.2

theorem remainder_eq : remainder S A D = O := by
  funext y
  change (joint S A).lieF (psi S A D 1) y - leadingDrift S A D y = _
  rw [drift, leading_drift, sub_zero]
  rfl

theorem expansion : printed S A D O = value S A D := by
  funext y r
  apply funext
  apply (printed_eq_value_iff O y r).mpr
  exact ⟨congrFun remainder_eq.symm y, fun w ↦ (leading_input y w).trans (row y w).symm⟩

/-- Choose ν = −z. The plant acceleration cancels all remaining terms. -/
def choose (y : State) (r : ℝ) : ℝ × ℝ :=
  (y.2 * y.1.1 - y.2 * y.1.2 - r * (y.1.2 + y.2 * y.1.1), -y.2)

theorem chosen (t : ℝ) (y : State) (r : ℝ) :
    choose y r ∈ decisions S A D t y.2 ∧ value S A D y r (choose y r) = 0 := by
  refine ⟨⟨mem_univ _, mem_univ _, ?_⟩, ?_⟩
  · intro j hj
    change j + 1 < 2 at hj
    obtain rfl : j = 0 := by omega
    exact aux_input _ _
  · rw [exact_value]
    dsimp [choose]
    ring

theorem certificate : IsPACBFWith S A D (value S A D) 0 := by
  refine ⟨Examples.DoubleIntegrator.position_degree, ?_,
    fun _ _ ↦ Examples.SingleIntegrator.id_classKOn _, fun _ _ ↦ contDiffOn_id, ?_⟩
  · intro j hj
    change j + 1 < 2 at hj
    obtain rfl : j = 0 := by omega
    exact aux_certificate
  · intro t _ y hy
    apply (sup_all_iff_zero (by decide : 0 < D.m) hy
      (Examples.SingleIntegrator.id_classKOn _) (t := t)).mpr
    exact sup_nonneg_of_mem (w := choose y 0) ⟨(chosen t y 0).1, (chosen t y 0).2.ge⟩

theorem printed_certificate : IsBookPACBFWith S A D O 0 := by
  rw [IsBookPACBFWith, expansion]
  exact certificate

theorem existential_certificate : IsPACBF S A Prod.fst (fun _ ↦ id) 2 0 :=
  ⟨D.α, D.β, certificate⟩

theorem safe_iff (y : State) (t : ℝ) :
    y ∈ safe S A D t ↔ 0 ≤ y.1.1 ∧ 0 ≤ y.1.2 + y.2 * y.1.1 ∧ 0 ≤ y.2 := by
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

/-- Any supplied solution of the feedback attaining the last row at equality
stays in the full safe region. This includes weights r that touch zero. -/
theorem invariant {r : ℝ → ℝ} (hr : ∀ t ≥ (0 : ℝ), 0 ≤ r t) :
    IsTimeVaryingInvariantFrom
      ((joint S A).closedLoop (fun p ↦ choose p.2 (r p.1))) (safe S A D) 0 := by
  apply certificate.forwardInvariant regular signs hr
  intro y _ _ t _
  exact ⟨(chosen t (y t) (r t)).1, (chosen t (y t) (r t)).2.ge⟩

/-- The same policy also works when selected using the expanded row (6.14). -/
theorem printed_invariant {r : ℝ → ℝ} (hr : ∀ t ≥ (0 : ℝ), 0 ≤ r t) :
    IsTimeVaryingInvariantFrom
      ((joint S A).closedLoop (fun p ↦ choose p.2 (r p.1))) (safe S A D) 0 := by
  apply printed_certificate.forwardInvariant regular signs (congrFun remainder_eq.symm)
    (fun y w ↦ (leading_input y w).trans (row y w).symm) hr
  intro y _ _ t _
  rw [expansion]
  exact ⟨(chosen t (y t) (r t)).1, (chosen t (y t) (r t)).2.ge⟩

/-- Under u = ν = 0 and z = 0, x moves at constant speed c ≥ 0.
The last residual is r(t)c. No strict lower bound on r is needed. -/
def coast (c t : ℝ) : State := ((1 + c * t, c), 0)

theorem coast_solution (c : ℝ) :
    IsSolution ((joint S A).closedLoop (fun _ ↦ 0)) (coast c) := by
  intro t _
  have hx := ((hasDerivAt_id' t).const_mul c).const_add 1
  have h := (hx.prodMk (hasDerivAt_const t c)).prodMk (hasDerivAt_const t (0 : ℝ))
  convert! h.hasDerivWithinAt using 1
  simp [coast, closedLoop, joint, augment, S, A, Examples.DoubleIntegrator.integrator,
    Examples.SingleIntegrator.integrator]
  rfl

theorem coast_safe {c d : ℝ} (hc : 0 ≤ c) {r : ℝ → ℝ} (hr : ∀ t ∈ Icc 0 d, 0 ≤ r t) :
    ∀ t ∈ Icc 0 d, coast c t ∈ safe S A D t := by
  apply certificate.mem_on regular signs
    (IsSolutionOn.mono (T := Ici 0) (coast_solution c) Icc_subset_Ici_self) _ hr
  · intro t ht
    refine ⟨?_, ?_⟩
    · have h := (chosen t (coast c t) 0).1
      have he : choose (coast c t) 0 = 0 := by simp [choose, coast]
      rwa [he] at h
    · rw [exact_value]
      simpa [coast] using mul_nonneg (hr t ht) hc
  · rw [safe_iff]
    simp [coast, hc]

theorem both_zero (d : ℝ) :
    ∀ t ∈ Icc 0 d, coast 0 t ∈ safe S A D t :=
  coast_safe (c := 0) le_rfl (r := fun _ ↦ 0) fun _ _ ↦ le_rfl

theorem touches_zero (d : ℝ) :
    ∀ t ∈ Icc 0 d, coast 1 t ∈ safe S A D t :=
  coast_safe zero_le_one (r := fun t ↦ (t - 1) ^ 2) fun _ _ ↦ sq_nonneg _

/-- The auxiliary input actively drives z = exp(−t) while x stays at 1. -/
def decay (t : ℝ) : State := ((1, 0), Real.exp (-t))

theorem decay_solution :
    IsSolution ((joint S A).closedLoop (fun p ↦ choose p.2 1)) decay := by
  intro t _
  have h := (hasDerivAt_const t ((1, 0) : ℝ × ℝ)).prodMk (hasDerivAt_id' t).neg.exp
  convert! h.hasDerivWithinAt using 1
  simp [decay, choose, closedLoop, joint, augment, S, A, Examples.DoubleIntegrator.integrator,
    Examples.SingleIntegrator.integrator]

theorem decay_safe : ∀ t ≥ (0 : ℝ), decay t ∈ safe S A D t := by
  apply invariant (r := fun _ ↦ 1) (fun _ _ ↦ zero_le_one) decay decay_solution
  rw [safe_iff]
  norm_num [decay]

/-- The projection uses the same auxiliary history as the decaying solution. -/
theorem decay_projection (d : ℝ) :
    IsSolutionOn (S.closedLoop (liftedInput (ContinuousLinearMap.id ℝ ℝ) 0
      (fun p ↦ choose p.2 1) decay)) (fun t ↦ (decay t).1) (Icc 0 d) ∧
    ∀ t ∈ Icc 0 d, 0 ≤ (decay t).1.1 ∧ 0 ≤ (decay t).2 := by
  have h := certificate.project_on regular signs (r := fun _ ↦ 1)
    (IsSolutionOn.mono (T := Ici 0) (T' := Icc 0 d) decay_solution Icc_subset_Ici_self)
    (decay_safe 0 le_rfl) (fun _ _ ↦ zero_le_one)
    (fun t _ ↦ ⟨(chosen t (decay t) 1).1, (chosen t (decay t) 1).2.ge⟩)
  exact ⟨h.1, fun t ht ↦ ⟨(h.2 t ht).1, (h.2 t ht).2 0 (by decide)⟩⟩

end

end PACBFDouble
