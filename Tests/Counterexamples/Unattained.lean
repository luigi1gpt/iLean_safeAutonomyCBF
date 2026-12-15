module

import ILeanSafeAutonomyCBF
import Examples.SingleIntegrator
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Ring

/-! # Closed inputs need not attain the extrema in (2.13) or (2.16)

The first coordinate of every input is positive but can approach zero as
the second goes to infinity. Both rows use the same system x' = -x - u₁.
-/

open Set Filter Topology SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open Examples.SingleIntegrator

namespace Unattained

noncomputable section

def U : Set (ℝ × ℝ) := {u | 0 ≤ u.1 ∧ 0 ≤ u.2 ∧ 1 ≤ u.1 * u.2}

theorem closed : IsClosed U :=
  (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_const (continuous_fst.mul continuous_snd)))

theorem pair {s : ℝ} (hs : 0 < s) : (s, 1 / s) ∈ U :=
  ⟨hs.le, (one_div_pos.mpr hs).le, (mul_one_div_cancel hs.ne').ge⟩

theorem nonempty : U.Nonempty := ⟨_, pair zero_lt_one⟩

theorem fst_pos {u : ℝ × ℝ} (hu : u ∈ U) : 0 < u.1 := by
  refine lt_of_le_of_ne hu.1 ?_
  intro h
  have hprod := hu.2.2
  rw [← h, zero_mul] at hprod
  exact zero_lt_one.not_ge hprod

/-- On a compact set the continuous first projection would have a minimum. -/
theorem not_compact : ¬ IsCompact U := by
  intro hc
  obtain ⟨u, hu, hmin⟩ := hc.exists_isMinOn nonempty continuous_fst.continuousOn
  have h := fst_pos hu
  exact (half_lt_self h).not_ge (hmin (pair (half_pos h)))

def sys : ControlAffineSystem ℝ (ℝ × ℝ) where
  f := fun x ↦ -x
  g := fun _ ↦ -ContinuousLinearMap.fst ℝ ℝ ℝ
  inputs := U
  closed_inputs := closed
  drift_lip := LipschitzWith.id.neg.locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

theorem cbf_value (x : ℝ) (u : ℝ × ℝ) : sys.cbfValue id id x u = -u.1 := by
  simp [cbfValue, lieF, lieG, sys, fderiv_id]

theorem clf_value (x : ℝ) (u : ℝ × ℝ) :
    sys.clfValue quadratic 2 x u = -2 * x * u.1 := by
  have hd : HasDerivAt quadratic (x + x) x := by
    unfold quadratic
    simpa [sq, Pi.mul_def] using (hasDerivAt_id' x).mul (hasDerivAt_id' x)
  simp [clfValue, lieF, lieG, sys, hd.deriv, quadratic]
  ring

/-- Evaluate either row at (s, 1/s) and take the right limit as s goes to zero. -/
theorem linear_limit (k : ℝ) :
    Tendsto (fun s : ℝ ↦ ((k * s : ℝ) : EReal)) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  rw [← EReal.coe_zero, EReal.tendsto_coe]
  simpa only [mul_zero] using h.const_mul k

theorem cbf_neg (x : ℝ) {u : ℝ × ℝ} (hu : u ∈ sys.inputs) :
    sys.cbfValue id id x u < 0 := by
  rw [cbf_value]
  exact neg_lt_zero.mpr (fst_pos hu)

theorem cbf_sup (x : ℝ) : (⨆ u : sys.inputs, (sys.cbfValue id id x u : EReal)) = 0 := by
  refine le_antisymm (iSup_le fun u ↦ EReal.coe_nonpos.mpr (cbf_neg x u.property).le) ?_
  apply le_of_tendsto (linear_limit (-1))
  filter_upwards [self_mem_nhdsWithin] with s hs
  refine le_iSup_of_le (⟨_, pair hs⟩ : sys.inputs) ?_
  simp [cbf_value]

theorem cbf : sys.IsCBFWith id id := by
  refine ⟨contDiff_id, Or.inr (id_classKOn _), fun x _ ↦ (cbf_sup x).ge, ?_⟩
  intro x _ h
  have h1 := DFunLike.congr_fun h (1, 1)
  simp [lieG, sys, fderiv_id] at h1

/-- Counterexample 28. Even with a regular boundary the CBF certificate
does not supply an admissible safe input at any safe state. -/
theorem cbf_unattained :
    sys.IsCBFWith id id ∧ ∀ x ∈ safeSet id,
      (⨆ u : sys.inputs, (sys.cbfValue id id x u : EReal)) = 0 ∧
      sys.safeInputs id id x = ∅ := by
  refine ⟨cbf, fun x _ ↦ ⟨cbf_sup x, eq_empty_of_forall_notMem ?_⟩⟩
  exact fun _ hu ↦ (cbf_neg x hu.1).not_ge hu.2

theorem clf_inf_nonpos (x : ℝ) :
    (⨅ u : sys.inputs, (sys.clfValue quadratic 2 x u : EReal)) ≤ 0 := by
  apply ge_of_tendsto (linear_limit (-2 * x))
  filter_upwards [self_mem_nhdsWithin] with s hs
  refine iInf_le_of_le (⟨_, pair hs⟩ : sys.inputs) ?_
  simp [clf_value]

theorem clf : sys.IsCLFWith quadratic 1 1 2 :=
  { quadratic_clf with inf_nonpos := clf_inf_nonpos }

theorem clf_pos {x : ℝ} (hx : x < 0) {u : ℝ × ℝ} (hu : u ∈ sys.inputs) :
    0 < sys.clfValue quadratic 2 x u := by
  rw [clf_value]
  exact mul_pos (mul_pos_of_neg_of_neg (neg_lt_zero.mpr zero_lt_two) hx) (fst_pos hu)

/-- Counterexample 29. The global CLF certificate holds, yet no admissible
input achieves the prescribed decrease at a negative state. -/
theorem clf_unattained :
    sys.IsCLFWith quadratic 1 1 2 ∧ ∀ x < 0,
      (⨅ u : sys.inputs, (sys.clfValue quadratic 2 x u : EReal)) = 0 ∧
      sys.clfInputs quadratic 2 x = ∅ := by
  refine ⟨clf, fun x hx ↦ ⟨le_antisymm (clf_inf_nonpos x) ?_, eq_empty_of_forall_notMem ?_⟩⟩
  · exact le_iInf fun u ↦ EReal.coe_nonneg.mpr (clf_pos hx u.property).le
  · exact fun _ hu ↦ (clf_pos hx hu.1).not_ge hu.2

theorem clf_nonneg_state {x : ℝ} (hx : 0 ≤ x) : sys.clfInputs quadratic 2 x = sys.inputs := by
  ext u
  refine ⟨fun h ↦ h.1, fun hu ↦ ⟨hu, ?_⟩⟩
  rw [clf_value]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr zero_le_two) hx) hu.1

end

end Unattained
