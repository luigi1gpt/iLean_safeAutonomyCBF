module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-! # Finite-time recovery of the first PACBF level in Section 6.2.3

For linear terminal gain the actual residual is y' + p y. A negative y
may increase strictly without ever reaching zero. The sign of the
integrating-factor solution determines whether a given deadline suffices.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.PACBF

/-- Regularity of one scalar level on an actual interval, including its
one-sided derivatives. Neither an initial sign nor a row inequality is assumed. -/
structure RecoveryOn (y dy p : ℝ → ℝ) (a d : ℝ) : Prop where
  deriv : ∀ t ∈ Icc a d, HasDerivWithinAt y (dy t) (Icc a d) t
  rate : ContinuousOn dy (Icc a d)
  weight : ContinuousOn p (Icc a d)

/-- Integrating factor normalized to one at the restart time. -/
def recoveryFactor (a : ℝ) (p : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (∫ s in a..t, p s)

/-- Accumulated weighted residual of the executed linear row. -/
def weightedResidual (a : ℝ) (y dy p : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in a..t, recoveryFactor a p s * (dy s + p s * y s)

namespace RecoveryOn

variable {a d s t : ℝ} {y dy p : ℝ → ℝ}

private theorem factor_deriv (h : RecoveryOn y dy p a d) (ht : t ∈ Icc a d) :
    HasDerivWithinAt (recoveryFactor a p) (recoveryFactor a p t * p t) (Icc a d) t := by
  have := Fact.mk ht
  have hi : HasDerivWithinAt (fun u ↦ ∫ s in a..u, p s) (p t) (Icc a d) t := by
    apply intervalIntegral.integral_hasDerivWithinAt_right
    · exact (h.weight.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
    · exact h.weight.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
    · exact h.weight t ht
  exact hi.exp

private theorem product_deriv (h : RecoveryOn y dy p a d) (ht : t ∈ Icc a d) :
    HasDerivWithinAt (fun u ↦ recoveryFactor a p u * y u)
      (recoveryFactor a p t * (dy t + p t * y t)) (Icc a d) t := by
  simpa only [Pi.mul_def, mul_add, mul_assoc, add_comm] using
    (h.factor_deriv ht).mul (h.deriv t ht)

/-- Exact integrating-factor identity, valid even for signed weights or residuals. -/
theorem balance (h : RecoveryOn y dy p a d) (ht : t ∈ Icc a d) :
    recoveryFactor a p t * y t = y a + weightedResidual a y dy p t := by
  have sub : Icc a t ⊆ Icc a d := Icc_subset_Icc le_rfl ht.2
  have hc : ContinuousOn (recoveryFactor a p) (Icc a d) :=
    fun _ hu ↦ (h.factor_deriv hu).continuousWithinAt
  have hy : ContinuousOn y (Icc a d) := fun u hu ↦ (h.deriv u hu).continuousWithinAt
  have hi := (hc.mul (h.rate.add (h.weight.mul hy))).mono sub
  unfold weightedResidual
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 ((hc.mul hy).mono sub)
    (fun u hu ↦ (h.product_deriv (sub (Ioo_subset_Icc_self hu))).hasDerivAt
      (Icc_mem_nhds hu.1 (hu.2.trans_le ht.2))) (hi.intervalIntegrable_of_Icc ht.1)]
  simp [recoveryFactor]

private theorem monotone (h : RecoveryOn y dy p a d)
    (hr : ∀ u ∈ Icc a d, 0 ≤ dy u + p u * y u) :
    MonotoneOn (fun u ↦ recoveryFactor a p u * y u) (Icc a d) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg
    (f' := fun u ↦ recoveryFactor a p u * (dy u + p u * y u)) (convex_Icc a d)
    (fun _ hu ↦ (h.product_deriv hu).continuousWithinAt)
    (fun _ hu ↦ (h.product_deriv (interior_subset hu)).mono interior_subset) ?_
  exact fun u hu ↦ mul_nonneg (Real.exp_pos _).le (hr u (interior_subset hu))

/-- With a nonnegative executed row, hitting the closed half-line by t
is equivalent to covering exactly the initial deficit or more. -/
theorem recovered_iff (h : RecoveryOn y dy p a d)
    (hr : ∀ u ∈ Icc a d, 0 ≤ dy u + p u * y u) (ht : t ∈ Icc a d) :
    (∃ s ∈ Icc a t, 0 ≤ y s) ↔ -y a ≤ weightedResidual a y dy p t := by
  have he := h.balance ht
  constructor
  · rintro ⟨s, hs, hn⟩
    have hm := h.monotone hr (Icc_subset_Icc le_rfl ht.2 hs) ht hs.2
    have h0 : 0 ≤ recoveryFactor a p s * y s := mul_nonneg (Real.exp_pos _).le hn
    linarith
  · intro hw
    exact ⟨t, right_mem_Icc.mpr ht.1,
      nonneg_of_mul_nonneg_right (by linarith : 0 ≤ recoveryFactor a p t * y t)
        (Real.exp_pos _)⟩

/-- Reaching a strictly positive value requires a strict excess. -/
theorem positive_iff (h : RecoveryOn y dy p a d)
    (hr : ∀ u ∈ Icc a d, 0 ≤ dy u + p u * y u) (ht : t ∈ Icc a d) :
    (∃ s ∈ Icc a t, 0 < y s) ↔ -y a < weightedResidual a y dy p t := by
  have he := h.balance ht
  constructor
  · rintro ⟨s, hs, hn⟩
    have hm := h.monotone hr (Icc_subset_Icc le_rfl ht.2 hs) ht hs.2
    have h0 : 0 < recoveryFactor a p s * y s := mul_pos (Real.exp_pos _) hn
    linarith
  · intro hw
    exact ⟨t, right_mem_Icc.mpr ht.1,
      pos_of_mul_pos_right (by linarith : 0 < recoveryFactor a p t * y t)
        (Real.exp_pos _).le⟩

/-- Integrating a uniform surplus yields a bound on the recovery time,
regardless of any upper bound on the nonnegative penalty. -/
theorem residual_lower (h : RecoveryOn y dy p a d) {ε : ℝ} (hε : 0 < ε)
    (hp : ∀ u ∈ Icc a d, 0 ≤ p u)
    (hr : ∀ u ∈ Icc a d, ε ≤ dy u + p u * y u) (ht : t ∈ Icc a d) :
    (t - a) * ε ≤ weightedResidual a y dy p t := by
  have sub : Icc a t ⊆ Icc a d := Icc_subset_Icc le_rfl ht.2
  have hc : ContinuousOn (recoveryFactor a p) (Icc a d) :=
    fun _ hu ↦ (h.factor_deriv hu).continuousWithinAt
  have hy : ContinuousOn y (Icc a d) := fun u hu ↦ (h.deriv u hu).continuousWithinAt
  have hi := (hc.mul (h.rate.add (h.weight.mul hy))).mono sub
  rw [← smul_eq_mul, ← intervalIntegral.integral_const]
  apply intervalIntegral.integral_mono_on ht.1 intervalIntegrable_const
    (hi.intervalIntegrable_of_Icc ht.1)
  intro u hu
  have hf : 1 ≤ recoveryFactor a p u := Real.one_le_exp_iff.mpr
    (intervalIntegral.integral_nonneg hu.1 (fun v hv ↦ hp v (Icc_subset_Icc le_rfl (sub hu).2 hv)))
  exact (hr u (sub hu)).trans (le_mul_of_one_le_left (hε.le.trans (hr u (sub hu))) hf)

/-- If y starts negative and the entire deadline lies in the solution
interval, a uniformly positive executed residual gives a unique crossing
by that time, followed by strict positivity. -/
theorem crossing (h : RecoveryOn y dy p a d) {ε : ℝ} (hε : 0 < ε)
    (h0 : y a < 0) (hp : ∀ u ∈ Icc a d, 0 ≤ p u)
    (hr : ∀ u ∈ Icc a d, ε ≤ dy u + p u * y u)
    (hd : a + (-y a) / ε ≤ d) :
    ∃ s ∈ Icc a (a + (-y a) / ε), y s = 0 ∧ (∀ u ∈ Ico a s, y u < 0) ∧
      ∀ u ∈ Ioc s d, 0 < y u := by
  let b := a + (-y a) / ε
  have hb : b ∈ Icc a d := ⟨le_add_of_nonneg_right (div_nonneg (neg_nonneg.mpr h0.le) hε.le), hd⟩
  have hbound := h.residual_lower hε hp hr hb
  dsimp [b] at hbound
  rw [add_sub_cancel_left, div_mul_cancel₀ _ hε.ne'] at hbound
  obtain ⟨t, ht, hyt⟩ := (h.recovered_iff (fun u hu ↦ hε.le.trans (hr u hu)) hb).mpr hbound
  have hsub : Icc a t ⊆ Icc a d := Icc_subset_Icc le_rfl (ht.2.trans hd)
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc ht.1
    (show ContinuousOn y (Icc a t) from fun u hu ↦
      ((h.deriv u (hsub hu)).mono hsub).continuousWithinAt)
    (show (0 : ℝ) ∈ Icc (y a) (y t) from ⟨h0.le, hyt⟩)
  have hm : StrictMonoOn (fun u ↦ recoveryFactor a p u * y u) (Icc a d) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos
      (f' := fun u ↦ recoveryFactor a p u * (dy u + p u * y u)) (convex_Icc a d)
      (fun _ hu ↦ (h.product_deriv hu).continuousWithinAt)
      (fun _ hu ↦ (h.product_deriv (interior_subset hu)).mono interior_subset) ?_
    exact fun u hu ↦ mul_pos (Real.exp_pos _) (hε.trans_le (hr u (interior_subset hu)))
  refine ⟨s, ⟨hs.1, hs.2.trans ht.2⟩, hs0, ?_, ?_⟩
  · intro u hu
    have hu' := hm ⟨hu.1, hu.2.le.trans (hsub hs).2⟩ (hsub hs) hu.2
    simp only [hs0, mul_zero] at hu'
    by_contra! hn
    exact hu'.not_ge (mul_nonneg (Real.exp_pos _).le hn)
  · intro u hu
    have hu' := hm (hsub hs) ⟨hs.1.trans hu.1.le, hu.2⟩ hu.1
    simp only [hs0, mul_zero] at hu'
    exact pos_of_mul_pos_right hu' (Real.exp_pos _).le

end RecoveryOn

end SafeAutonomyCBF.PACBF
