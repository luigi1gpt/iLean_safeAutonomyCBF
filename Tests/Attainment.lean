module

import ILeanSafeAutonomyCBF
import Examples.SingleIntegrator
import Mathlib.Tactic.Ring

/-! # Compact comparison for the unattained extrema in (2.13) and (2.16)

Keep x' = -x - a, but allow a in [0,1]. This changes the admissible inputs:
the endpoint a = 0 excluded in Counterexamples 28 and 29 is now available.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem Examples.SingleIntegrator

namespace AttainmentTests

noncomputable section

def sys : ControlAffineSystem ℝ ℝ where
  f := fun x ↦ -x
  g := fun _ ↦ -ContinuousLinearMap.id ℝ ℝ
  inputs := (InputBox.scalar 0 1).inputs
  closed_inputs := (InputBox.scalar 0 1).isClosed_inputs
  drift_lip := LipschitzWith.id.neg.locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

theorem compact : IsCompact sys.inputs := InputBox.isCompact_scalar 0 1

theorem zero_mem : (0 : ℝ) ∈ sys.inputs := InputBox.mem_scalar.mpr ⟨le_rfl, zero_le_one⟩

theorem cbf_value (x a : ℝ) : sys.cbfValue id id x a = -a := by
  simp [cbfValue, lieF, lieG, sys, fderiv_id, add_comm]

theorem clf_value (x a : ℝ) : sys.clfValue quadratic 2 x a = -2 * x * a := by
  calc
    _ = integrator.clfValue quadratic 2 x (-x - a) := by
      simp [clfValue, lieF, lieG, sys, integrator, add_mul, sub_eq_add_neg]
    _ = _ := by rw [quadratic_value]; ring

theorem cbf : sys.IsCBFWith id id := by
  refine ⟨contDiff_id, Or.inr (id_classKOn _), ?_, ?_⟩
  · intro x _
    refine le_iSup_of_le (⟨0, zero_mem⟩ : sys.inputs) (EReal.coe_nonneg.mpr ?_)
    simp [cbf_value]
  · intro x _ h
    have he := DFunLike.congr_fun h 1
    simp [lieG, sys, fderiv_id] at he

theorem clf : sys.IsCLFWith quadratic 1 1 2 := by
  refine { quadratic_clf with inf_nonpos := ?_ }
  intro x
  refine iInf_le_of_le (⟨0, zero_mem⟩ : sys.inputs) (EReal.coe_nonpos.mpr ?_)
  simp [clf_value]

/-- The maximizing safe input supplied by the certificate has to be zero. -/
theorem maximum {x : ℝ} (hx : 0 ≤ x) :
    (0 : ℝ) ∈ sys.safeInputs id id x ∧ IsMaxOn (sys.cbfValue id id x) sys.inputs 0 := by
  obtain ⟨a, ha, hmax⟩ := cbf.exists_isMaxOn compact (x := x) hx
  have h := ha.2
  rw [cbf_value, neg_nonneg] at h
  have he : a = 0 := le_antisymm h (InputBox.mem_scalar.mp ha.1).1
  exact he ▸ And.intro ha hmax

/-- At negative states the minimizing hard CLF input must also be zero. -/
theorem minimum {x : ℝ} (hx : x < 0) :
    (0 : ℝ) ∈ sys.clfInputs quadratic 2 x ∧
      IsMinOn (sys.clfValue quadratic 2 x) sys.inputs 0 := by
  obtain ⟨a, ha, hmin⟩ := clf.exists_isMinOn compact x
  have h := ha.2
  rw [clf_value] at h
  have he : a = 0 := le_antisymm (le_of_not_gt fun hp ↦
    (mul_pos (mul_pos_of_neg_of_neg (neg_lt_zero.mpr zero_lt_two) hx) hp).not_ge h)
    (InputBox.mem_scalar.mp ha.1).1
  exact he ▸ And.intro ha hmin

def problem : OCP ℝ ℝ Unit where
  sys := sys
  box := InputBox.scalar 0 1
  inputs_eq := rfl
  T := 1
  T_pos := zero_lt_one
  initial := 0
  target := 0
  running := fun r ↦ r ^ 2
  increasing := fun _ ha _ hb hab ↦ (sq_lt_sq₀ ha hb).mpr hab
  weight := 1
  weight_nonneg := zero_le_one
  b := id
  smooth := contDiff_id

def data : problem.CBFData where
  α := id
  classK := cbf.classK
  ε := 2
  ε_pos := zero_lt_two
  form := ContinuousLinearMap.mul ℝ ℝ
  pos := fun _ he ↦ mul_self_pos.mpr he

/-- QP-008 needs only the CBF certificate, even at the zero threshold. -/
theorem pointwise {x : ℝ} (hx : 0 ≤ x) : (data.pointwise x).IsFeasible :=
  data.pointwise_isFeasible_of_cbf x (InputBox.isCompact_scalar 0 1) cbf hx

end

end AttainmentTests
