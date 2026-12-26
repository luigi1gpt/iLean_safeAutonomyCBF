module

import ILeanSafeAutonomyCBF
import all IntegralDemo.PACBF
import all IntegralDemo.RACBF

/-! # Global safe solutions for adaptive controllers

Check the joint fields of two time-dependent controllers. Then isolate
the quadratic drift in counterexample 134 by removing just that term.
None of the constructions takes a trajectory as input.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

namespace IntegralDemo.AdaptiveExistence

noncomputable section

namespace Parameter

open PACBF ParameterAdaptive

/-- Saturate at one after the first second. -/
def command (p : ℝ × ℝ × Z) : ℝ × Z := (min p.1 1, 0)

abbrev field := (joint S A).closedLoop command

theorem field_eq (t : ℝ) (y : ℝ × Z) : field (t, y) = (min t 1, 0) := by
  change ((0 : ℝ) + 0 + min t 1, (0 : Z) + 0) = _
  simp

theorem state_lipschitz (t : ℝ) (_ : 0 ≤ t) :
    LipschitzWith 0 (fun y ↦ field (t, y)) := by
  simp_rw [field_eq]
  exact LipschitzWith.const _

theorem time_continuous (y : ℝ × Z) : ContinuousOn (fun t ↦ field (t, y)) (Ici 0) := by
  simp_rw [field_eq]
  exact ((continuous_id.min continuous_const).prodMk continuous_const).continuousOn

theorem allowed (t : ℝ) (ht : 0 ≤ t) (y : ℝ × Z) :
    command (t, y) ∈ PACBF.inputs S A D (value S A D) t y 0 := by
  have hu := le_min ht zero_le_one
  refine ⟨⟨⟨hu, min_le_right _ _⟩, mem_univ _, ?_⟩, ?_⟩
  · intro j hj
    change j + 1 < 1 at hj
    omega
  · rw [row, zero_mul, add_zero]
    exact hu

theorem start {x : ℝ} (hx : 0 ≤ x) : (x, (0 : Z)) ∈ safe S A D 0 := by
  constructor
  · intro j hj
    change j < 1 at hj
    obtain rfl : j = 0 := by omega
    exact hx
  · intro j hj
    change j + 1 < 1 at hj
    omega

/-- Every nonnegative initial position admits a global safe execution. -/
theorem global_safe {x : ℝ} (hx : 0 ≤ x) :
    ∃ y, IsSolutionFrom field y 0 ∧ y 0 = (x, 0) ∧
      ∀ t ≥ 0, y t ∈ safe S A D t ∧ 0 ≤ (y t).1 :=
  certificate.onSafe.exists_safe_of_lipschitz (k := command) (r := fun _ ↦ 0)
    regular signs (fun _ _ ↦ le_rfl) allowed state_lipschitz time_continuous (start hx)

/-- At terminal weight one, statewise execution fails outside the safe set. -/
theorem rejected :
    command (0, -1, 0) ∉ PACBF.inputs S A D (value S A D) 0 (-1, 0) 1 := by
  intro h
  have hv := h.2
  rw [row] at hv
  simp [command] at hv
  exact not_le_of_gt zero_lt_one hv

/-- First apply the zero-weight theorem to the same closed loop. Along any
safe-start solution the extra term at weight one is then nonnegative. -/
theorem along (y : ℝ → ℝ × Z) (hy : IsSolutionFrom field y 0)
    (hi : y 0 ∈ safe S A D 0) (t : ℝ) (ht : 0 ≤ t) :
    command (t, y t) ∈ PACBF.inputs S A D (value S A D) t (y t) 1 := by
  have inv := certificate.onSafe.forwardInvariant (k := command) (r := fun _ ↦ 0)
    regular signs (fun _ _ ↦ le_rfl) (fun z _ _ s hs ↦ allowed s hs (z s))
  refine ⟨(allowed t ht (y t)).1, ?_⟩
  rw [row, one_mul]
  exact add_nonneg (le_min ht zero_le_one) ((inv y hy hi t ht).1 0 Nat.one_pos)

theorem positive_weight {x : ℝ} (hx : 0 ≤ x) :
    ∃ y, IsSolutionFrom field y 0 ∧ y 0 = (x, 0) ∧
      ∀ t ≥ 0, y t ∈ safe S A D t ∧ 0 ≤ (y t).1 :=
  certificate.onSafe.exists_safe (k := command) (r := fun _ ↦ 1)
    regular signs (fun _ _ ↦ zero_le_one) along
    (isForwardCompleteFrom_of_lipschitz state_lipschitz time_continuous (x, 0)) (start hx)

end Parameter

namespace Relaxation

open RACBF RelaxationAdaptive

abbrev field := (joint S S).closedLoop k

theorem field_eq (t : ℝ) (y : ℝ × ℝ) : field (t, y) = (t + 3, t + 2) - y := by
  change ((0 : ℝ) + 0 + (t + 3 - y.1), (0 : ℝ) + (t + 2 - y.2)) = _
  rw [zero_add, zero_add, zero_add]
  rfl

theorem state_lipschitz (t : ℝ) (_ : 0 ≤ t) :
    LipschitzWith 1 (fun y ↦ field (t, y)) := by
  simp_rw [field_eq]
  simpa using (LipschitzWith.const (t + 3, t + 2)).sub (LipschitzWith.id (α := ℝ × ℝ))

theorem time_continuous (y : ℝ × ℝ) : ContinuousOn (fun t ↦ field (t, y)) (Ici 0) := by
  simp_rw [field_eq]
  exact (((continuous_id.add_const 3).prodMk (continuous_id.add_const 2)).sub
    continuous_const).continuousOn

theorem start {x r : ℝ} (hr : 0 ≤ r) (hx : r ≤ x) : (x, r) ∈ safe S S D 0 := by
  constructor <;> intro i hi <;> change i < 1 at hi <;> obtain rfl : i = 0 := by omega
  · exact sub_nonneg.mpr hx
  · exact hr

/-- The time forcing is unbounded on the ray. The state Lipschitz
constant of the closed loop is nevertheless one at every time. -/
theorem global_safe {x r : ℝ} (hr : 0 ≤ r) (hx : r ≤ x) :
    ∃ y, IsSolutionFrom field y 0 ∧ y 0 = (x, r) ∧
      ∀ t ≥ 0, y t ∈ safe S S D t ∧ 0 ≤ (y t).1 :=
  certificate.exists_safe (k := k) signs (fun y _ _ t ht ↦ executes t ht (y t))
    (isForwardCompleteFrom_of_lipschitz state_lipschitz time_continuous (x, r)) (start hr hx)

end Relaxation

namespace LinearDrift

open RACBF RelaxationAdaptive

/-- Keep the physical box and both identity gains from counterexample 134. -/
def plant : ControlAffineSystem ℝ ℝ where
  f x := -x
  g _ := ContinuousLinearMap.id ℝ ℝ
  inputs := Icc (-1) 1
  closed_inputs := isClosed_Icc
  drift_lip := LipschitzWith.id.neg.locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def command (p : ℝ × ℝ × ℝ) : ℝ × ℝ := (0, -p.2.2)

abbrev field := (joint plant S).closedLoop command

theorem field_eq (t : ℝ) (y : ℝ × ℝ) : field (t, y) = -y := by
  change (-y.1 + 0 + 0, 0 + -y.2) = _
  rw [add_zero, add_zero, zero_add]
  rfl

theorem rows (t : ℝ) (y : ℝ × ℝ) :
    S.hocbfValue (D.r ∘ Prod.snd) D.β D.m (t, y.2) (command (t, y)).2 = 0 ∧
    value plant S D t y (command (t, y)) = 0 := by
  constructor
  · rw [aux_row]
    exact neg_add_cancel _
  · have dg : DifferentiableAt ℝ (gap ∘ Prod.snd) (t, y) :=
      differentiableAt_snd.fst.sub differentiableAt_snd.snd
    change (joint plant S).hocbfValue (gap ∘ Prod.snd) D.α 1 (t, y) (command (t, y)) = _
    rw [hocbfValue_one_eq_bookValue _ _ dg, bookValue_one_autonomous]
    unfold cbfValue lieF lieG gap
    erw [((hasFDerivAt_fst (𝕜 := ℝ) (p := y)).sub hasFDerivAt_snd).fderiv]
    change -y.1 + 0 - 0 + (0 - -y.2) + (y.1 - y.2) = 0
    ring

theorem allowed (t : ℝ) (y : ℝ × ℝ) :
    command (t, y) ∈ RACBF.inputs plant S D t y :=
  ⟨⟨⟨neg_nonpos.mpr zero_le_one, zero_le_one⟩, mem_univ _, (rows t y).1.ge⟩, (rows t y).2.ge⟩

theorem cert : IsRACBFWith plant S D 0 := by
  have hv := hasRelativeDegreeOn_one_iff.mp degree
  have hw := hasRelativeDegreeOn_one_iff.mp joint_degree
  have hp : plant.HasRelativeDegreeOn id univ 1 :=
    hasRelativeDegreeOn_one_iff.mpr hv
  have hj : (joint plant S).HasRelativeDegreeOn gap univ 1 :=
    hasRelativeDegreeOn_one_iff.mpr hw
  exact ⟨hp, certificate.aux, chain_one hj (contDiff_fst.sub contDiff_snd),
    certificate.smooth, fun t _ z _ ↦ sup_nonneg_of_mem (allowed t z)⟩

theorem state_lipschitz (t : ℝ) (_ : 0 ≤ t) :
    LipschitzWith 1 (fun y ↦ field (t, y)) := by
  simp_rw [field_eq]
  exact LipschitzWith.id.neg

theorem time_continuous (y : ℝ × ℝ) : ContinuousOn (fun t ↦ field (t, y)) (Ici 0) := by
  simp_rw [field_eq]
  exact continuousOn_const

theorem start {x r : ℝ} (hr : 0 ≤ r) (hx : r ≤ x) : (x, r) ∈ safe plant S D 0 := by
  constructor <;> intro i hi <;> change i < 1 at hi <;> obtain rfl : i = 0 := by omega
  · exact sub_nonneg.mpr hx
  · exact hr

theorem global_safe {x r : ℝ} (hr : 0 ≤ r) (hx : r ≤ x) :
    ∃ y, IsSolutionFrom field y 0 ∧ y 0 = (x, r) ∧
      ∀ t ≥ 0, y t ∈ safe plant S D t ∧ 0 ≤ (y t).1 :=
  cert.exists_safe_of_lipschitz (k := command) signs (fun t _ ↦ allowed t)
    state_lipschitz time_continuous (start hr hx)

/-- Same initial pair, input box and feedback as in counterexample 134. -/
theorem from_two_one :
    ∃ y, IsSolutionFrom field y 0 ∧ y 0 = (2, 1) ∧
      ∀ t ≥ 0, y t ∈ safe plant S D t ∧ 0 ≤ (y t).1 :=
  global_safe zero_le_one one_le_two

end LinearDrift

end

end IntegralDemo.AdaptiveExistence
