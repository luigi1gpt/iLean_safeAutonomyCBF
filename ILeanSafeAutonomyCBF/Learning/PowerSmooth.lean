module

public import ILeanSafeAutonomyCBF.Learning.Online

set_option linter.style.header false

/-! # Regularity of the signed powers used by the learned gains

On either side of zero every real exponent is smooth. At zero the two
branches must be glued. Odd natural powers agree with a polynomial, and
strictly more than k powers suffice for k continuous derivatives.
-/

@[expose] public noncomputable section

open Filter Set
open scoped Topology ENat

namespace SafeAutonomyCBF.Learning

variable {p q x : ℝ} {k : ℕ} {n : WithTop ℕ∞}

/-- Every real exponent works locally when the level avoids zero. -/
theorem contDiffAt_powerGain_of_ne (hx : x ≠ 0) : ContDiffAt ℝ n (powerGain p q) x := by
  rcases hx.lt_or_gt with hx | hx
  · have hs : ContDiffAt ℝ n (fun s : ℝ ↦ -(p * (-s) ^ q)) x :=
      (contDiffAt_const.mul (contDiffAt_id.neg.rpow_const_of_ne (neg_ne_zero.mpr hx.ne))).neg
    refine hs.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx] with s h
    exact ite_eq_right (not_le.mpr h)
  · have hs : ContDiffAt ℝ n (fun s : ℝ ↦ p * s ^ q) x :=
      contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne hx.ne')
    refine hs.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hx] with s h
    exact powerGain_of_nonneg (le_of_lt h)

/-- An odd natural exponent, including one, recovers a polynomial on all of ℝ. -/
theorem contDiff_powerGain_of_odd {m : ℕ} (hm : Odd m) :
    ContDiff ℝ n (powerGain p (m : ℝ)) := by
  have he : powerGain p (m : ℝ) = fun s ↦ p * s ^ m := by
    ext s
    simp [powerGain, Real.rpow_natCast, hm.neg_pow]
  rw [he]
  exact contDiff_const.mul (contDiff_id.pow m)

private def cutPower (q x : ℝ) := (max x 0) ^ q

private theorem hasDerivAt_cutPower (hq : 1 < q) (x : ℝ) :
    HasDerivAt (cutPower q) (q * cutPower (q - 1) x) x := by
  have hn := (sub_pos.mpr hq).ne'
  have hp := (zero_lt_one.trans hq).ne'
  have h := Real.hasDerivAt_rpow_const (x := x) (p := q) (.inr hq.le)
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [show cutPower (q - 1) x = 0 by simp [cutPower, max_eq_right hx.le, Real.zero_rpow hn],
      mul_zero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx] with s hs
    exact (congrArg (· ^ q) (max_eq_right (le_of_lt hs))).trans (Real.zero_rpow hp)
  · rw [show cutPower (q - 1) 0 = 0 by simp [cutPower, Real.zero_rpow hn], mul_zero]
    have hl : HasDerivWithinAt (cutPower q) 0 (Iic 0) 0 := by
      refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr ?_ ?_
      · intro s hs
        exact (congrArg (· ^ q) (max_eq_right hs)).trans (Real.zero_rpow hp)
      · simp [cutPower, Real.zero_rpow hp]
    rw [Real.zero_rpow hn, mul_zero] at h
    have hr : HasDerivWithinAt (cutPower q) 0 (Ici 0) 0 :=
      h.hasDerivWithinAt.congr (fun _ hs ↦ congrArg (· ^ q) (max_eq_left hs))
        (congrArg (· ^ q) (max_self (0 : ℝ)))
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hl.union hr
  · rw [show cutPower (q - 1) x = x ^ (q - 1) from congrArg (· ^ (q - 1)) (max_eq_left hx.le)]
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hx] with s hs
    exact congrArg (· ^ q) (max_eq_left (le_of_lt hs))

private theorem contDiff_cutPower (hq : (k : ℝ) < q) : ContDiff ℝ k (cutPower q) := by
  induction k generalizing q with
  | zero =>
    exact contDiff_zero.mpr ((continuous_id.max continuous_const).rpow_const
      fun _ ↦ .inr (by simpa using hq.le))
  | succ k ih =>
    have h1 : 1 < q := lt_of_le_of_lt (by simp) hq
    have he : deriv (cutPower q) = fun s ↦ q * cutPower (q - 1) s :=
      funext fun s ↦ (hasDerivAt_cutPower h1 s).deriv
    rw [Nat.cast_add_one, ← lt_sub_iff_add_lt] at hq
    rw [Nat.cast_add_one, contDiff_succ_iff_deriv, he]
    simp only [WithTop.natCast_ne_top, analyticOn_univ, IsEmpty.forall_iff, true_and]
    exact ⟨fun s ↦ (hasDerivAt_cutPower h1 s).differentiableAt, contDiff_const.mul (ih hq)⟩

/-- When q exceeds the required finite order, derivatives match across zero. -/
theorem contDiff_powerGain_of_lt (hq : (k : ℝ) < q) : ContDiff ℝ k (powerGain p q) := by
  have hn := ((Nat.cast_nonneg k).trans_lt hq).ne'
  have he : powerGain p q = fun s ↦ p * (cutPower q s - cutPower q (-s)) := by
    ext s
    rcases le_or_gt 0 s with hs | hs
    · simp [powerGain, hs, cutPower, Real.zero_rpow hn]
    · simp [powerGain, hs.not_ge, cutPower, max_eq_right hs.le,
        max_eq_left (neg_nonneg.mpr hs.le), Real.zero_rpow hn]
  rw [he]
  have hc := contDiff_cutPower hq
  exact contDiff_const.mul (hc.sub (hc.comp contDiff_id.neg))

/-- A local test at a particular layer argument. No assumption on the scale
is needed for regularity alone. -/
theorem contDiffAt_powerGain (h : x ≠ 0 ∨ (k : ℝ) < q ∨ ∃ m : ℕ, Odd m ∧ q = (m : ℝ)) :
    ContDiffAt ℝ k (powerGain p q) x := by
  rcases h with hx | hq | ⟨m, hm, rfl⟩
  · exact contDiffAt_powerGain_of_ne hx
  · exact (contDiff_powerGain_of_lt hq).contDiffAt
  · exact (contDiff_powerGain_of_odd hm).contDiffAt

/-- The admitted range of exponents in (5.4) guarantees one continuous derivative. -/
theorem contDiff_one_powerGain (hq : 1 ≤ q) : ContDiff ℝ 1 (powerGain p q) := by
  rcases eq_or_lt_of_le hq with rfl | ht
  · simpa using (contDiff_powerGain_of_odd (n := 1) (p := p) (m := 1) odd_one)
  · simpa using (contDiff_powerGain_of_lt (p := p) (k := 1) (q := q) (by simpa))

/-- With a nonzero scale and positive exponent, even pointwise differentiability
at zero requires the exponent bound in (5.4). -/
theorem differentiableAt_powerGain_zero_iff (hp : p ≠ 0) (hq : 0 < q) :
    DifferentiableAt ℝ (powerGain p q) 0 ↔ 1 ≤ q := by
  refine ⟨fun h ↦ ?_, fun h ↦ (contDiff_one_powerGain h).differentiable one_ne_zero 0⟩
  by_contra! lt
  have ht : Tendsto (fun t : ℝ ↦ t ^ (q - 1)) (𝓝[>] 0)
      (𝓝 (deriv (powerGain p q) 0 / p)) := by
    apply tendsto_nhdsWithin_congr _ (h.hasDerivAt.tendsto_slope_zero_right.div_const p)
    intro t (ht : 0 < t)
    simp only [zero_add, powerGain_of_nonneg ht.le, powerGain_of_nonneg le_rfl,
      Real.zero_rpow hq.ne', mul_zero, sub_zero, smul_eq_mul, Real.rpow_sub_one ht.ne']
    field_simp
  exact not_tendsto_nhds_of_tendsto_atTop (tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr lt)) _ ht

end SafeAutonomyCBF.Learning
