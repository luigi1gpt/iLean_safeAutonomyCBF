module

public import ILeanSafeAutonomyCBF.OptimalControl.TimeVariation
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-! # Exact fixed-time reduction for a unit trip

The elapsed time is free, the input bound is symmetric and the running cost
is u² + r(t). A tangent bound on every subinterval also identifies equality
cases without assuming continuity of the input.
-/

@[expose] public noncomputable section

open Set MeasureTheory

namespace SafeAutonomyCBF.QuadraticTrip

def model (cap : ℝ) : ControlAffineSystem ℝ ℝ where
  f _ := 0
  g _ := ContinuousLinearMap.id ℝ ℝ
  inputs := (InputBox.scalar (-cap) cap).inputs
  closed_inputs := InputBox.isClosed_inputs _
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

/-- A unit displacement with a time-dependent nonnegative surcharge. -/
def P (r : ℝ → ℝ) (hr : ∀ t, 0 ≤ r t) (cap : ℝ) : FreeOCP ℝ ℝ Unit Unit Unit where
  sys := model cap
  box := InputBox.scalar (-cap) cap
  inputs_eq := rfl
  states := InputBox.scalar (-2) 2
  X := univ
  t₀ := 0
  initial := 0
  target := 1
  b _ x := x + 1
  smooth _ := contDiff_id.add contDiff_const
  C _ u t := u ^ 2 + r t
  nonneg _ _ t := add_nonneg (sq_nonneg _) (hr t)

def trip (T : ℝ) : Plan ℝ ℝ :=
  ⟨T, fun t ↦ (1 / T) * t, fun _ ↦ 1 / T⟩

def value (r : ℝ → ℝ) (β T : ℝ) : ℝ :=
  β * T + (1 / T + ∫ t in (0 : ℝ)..T, r t)

variable {r : ℝ → ℝ} {hr : ∀ t, 0 ≤ r t} {cap β T : ℝ} {p : Plan ℝ ℝ}

theorem valid_trip (hr : ∀ t, 0 ≤ r t) (hc : Continuous r) (ht : 0 < T) (hu : 1 / T ≤ cap) :
    (P r hr cap).Valid (trip T) := by
  have hv := one_div_pos.mpr ht
  have hx (t : ℝ) (h : t ∈ Icc 0 T) : (1 / T) * t ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hv.le h.1, (mul_le_mul_of_nonneg_left h.2 hv.le).trans_eq
      (one_div_mul_cancel ht.ne')⟩
  refine ⟨⟨⟨ht, mul_zero _, ?_, ?_, fun _ _ ↦ mem_univ _, ?_, ?_⟩,
    one_div_mul_cancel ht.ne'⟩, ?_⟩
  · intro t _
    simpa [ControlAffineSystem.closedLoop, model, P, trip] using
      ((hasDerivAt_id' t).const_mul (1 / T)).hasDerivWithinAt (s := Icc 0 T)
  · exact fun _ _ ↦ InputBox.mem_scalar.mpr ⟨(neg_nonpos.mpr (hv.le.trans hu)).trans hv.le, hu⟩
  · exact fun t h ↦ InputBox.mem_scalar.mpr
      ⟨(by norm_num : (-2 : ℝ) ≤ 0).trans (hx t h).1, (hx t h).2.trans (by norm_num)⟩
  · exact fun _ t h ↦ add_nonneg (hx t h).1 zero_le_one
  · exact (intervalIntegrable_const (c := (1 / T) ^ 2)).add (hc.intervalIntegrable _ _)

theorem cost_trip (hr : ∀ t, 0 ≤ r t) (hc : Continuous r) (cap β : ℝ) (ht : 0 < T) :
    (P r hr cap).cost β (trip T) = value r β T := by
  change β * (T - 0) + (∫ t in (0 : ℝ)..T, (1 / T) ^ 2 + r t) = _
  rw [intervalIntegral.integral_add intervalIntegrable_const (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, value,
    show T * (1 / T) ^ 2 = 1 / T by field_simp]

private theorem velocity (hp : (P r hr cap).Feasible p) (t : ℝ) (h : t ∈ Icc 0 p.T) :
    HasDerivWithinAt p.x (p.u t) (Icc 0 p.T) t := by
  simpa [P, model, ControlAffineSystem.closedLoop] using hp.solution t h

/-- The input bound limits average speed even for a nonconstant classical control. -/
theorem mean_le_cap (hp : (P r hr cap).Feasible p) : 1 / p.T ≤ cap := by
  have ht : 0 < p.T := hp.time
  obtain ⟨t, h, he⟩ := exists_hasDerivAt_eq_slope p.x p.u ht
    (fun s hs ↦ (velocity hp s hs).continuousWithinAt)
    (fun s hs ↦ (velocity hp s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
  have hu : p.u t ≤ cap := (hp.inputs t (Ioo_subset_Icc_self h) ()).2
  simpa only [he, show p.x p.T = 1 from hp.terminal, show p.x 0 = 0 from hp.start,
    sub_zero] using hu

private theorem square_int (hp : (P r hr cap).Valid p) (hc : Continuous r) :
    IntervalIntegrable (fun t ↦ p.u t ^ 2) volume 0 p.T := by
  have h : IntervalIntegrable (fun t ↦ p.u t ^ 2 + r t) volume 0 p.T := hp.2
  simpa using h.sub (hc.intervalIntegrable 0 p.T)

private theorem segment (hp : (P r hr cap).Valid p) (hc : Continuous r)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ p.T) (z : ℝ) :
    2 * z * (p.x b - p.x a) - z ^ 2 * (b - a) ≤ ∫ t in a..b, p.u t ^ 2 := by
  have hi : Icc a b ⊆ Icc 0 p.T := Icc_subset_Icc ha hb
  have hsq := (square_int hp hc).mono_set (show uIcc a b ⊆ uIcc 0 p.T by
    rw [uIcc_of_le hab, uIcc_of_le (show 0 ≤ p.T from hp.1.time.le)]
    exact hi)
  have hd (t : ℝ) (h : t ∈ Icc a b) :
      HasDerivWithinAt (fun s ↦ 2 * z * p.x s - z ^ 2 * s) (2 * z * p.u t - z ^ 2) (Icc a b) t := by
    simpa only [Pi.sub_def, mul_one] using
      (((velocity hp.1 t (hi h)).mono hi).const_mul (2 * z)).sub
        ((hasDerivAt_id' t).const_mul (z ^ 2)).hasDerivWithinAt
  have hle := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab
    (fun t h ↦ (hd t h).continuousWithinAt)
    (g' := fun t ↦ 2 * z * p.u t - z ^ 2)
    (fun t h ↦ ((hd t (Ioo_subset_Icc_self h)).hasDerivAt
      (Icc_mem_nhds h.1 h.2)).hasDerivWithinAt)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hsq)
    (fun t _ ↦ by nlinarith only [sq_nonneg (p.u t - z)])
  linarith only [hle]

private theorem split (hp : (P r hr cap).Valid p) (hc : Continuous r) (β : ℝ) :
    (P r hr cap).cost β p = β * p.T +
      ((∫ t in (0 : ℝ)..p.T, p.u t ^ 2) + ∫ t in (0 : ℝ)..p.T, r t) := by
  change β * (p.T - 0) + (∫ t in (0 : ℝ)..p.T, p.u t ^ 2 + r t) = _
  rw [sub_zero, intervalIntegral.integral_add (square_int hp hc) (hc.intervalIntegrable _ _)]

theorem value_le (hp : (P r hr cap).Valid p) (hc : Continuous r) (β : ℝ) :
    value r β p.T ≤ (P r hr cap).cost β p := by
  have ht : 0 < p.T := hp.1.time
  have h := segment hp hc le_rfl ht.le le_rfl (1 / p.T)
  rw [show p.x 0 = 0 from hp.1.start, show p.x p.T = 1 from hp.1.terminal, sub_zero,
    sub_zero, mul_one, show (1 / p.T) ^ 2 * p.T = 1 / p.T by field_simp] at h
  rw [split hp hc, value]
  linarith only [h]

private theorem min_square (hp : (P r hr cap).TimeLocal β p) (hc : Continuous r) :
    (∫ t in (0 : ℝ)..p.T, p.u t ^ 2) ≤ 1 / p.T := by
  have ht : 0 < p.T := hp.1.1.time
  have he := hp.sameTime (valid_trip hr hc ht (mean_le_cap hp.1.1)) rfl
  rw [split hp.1 hc, cost_trip hr hc cap β ht, value] at he
  exact le_of_add_le_add_right (le_of_add_le_add_left he)

/-- At equality a tilted tangent on the prefix and the mean-speed tangent
on the suffix force the displacement at every intermediate time. -/
private theorem position (hp : (P r hr cap).TimeLocal β p) (hc : Continuous r)
    (t : ℝ) (h : t ∈ Icc 0 p.T) : p.x t = (1 / p.T) * t := by
  have ht : 0 < p.T := hp.1.1.time
  let v := 1 / p.T
  let y := (p.x t - v * t) / p.T
  have hv : v * p.T = 1 := one_div_mul_cancel ht.ne'
  have hy : y * p.T = p.x t - v * t := div_mul_cancel₀ _ ht.ne'
  have hi := square_int hp.1 hc
  have ha := hi.mono_set (show uIcc 0 t ⊆ uIcc 0 p.T by
    rw [uIcc_of_le h.1, uIcc_of_le ht.le]
    exact Icc_subset_Icc le_rfl h.2)
  have hb := hi.mono_set (show uIcc t p.T ⊆ uIcc 0 p.T by
    rw [uIcc_of_le h.2, uIcc_of_le ht.le]
    exact Icc_subset_Icc h.1 le_rfl)
  have hle := add_le_add (segment hp.1 hc le_rfl h.1 h.2 (v + y))
    (segment hp.1 hc h.1 h.2 le_rfl v)
  rw [intervalIntegral.integral_add_adjacent_intervals ha hb, show p.x 0 = 0 from hp.1.1.start,
    show p.x p.T = 1 from hp.1.1.terminal] at hle
  have hsum : _ ≤ v := hle.trans (min_square hp hc)
  have hsq : y ^ 2 * p.T ≤ 0 := by
    linarith only [hsum, congrArg (v * ·) hv, congrArg (y * ·) hy,
      mul_le_mul_of_nonneg_left h.2 (sq_nonneg y)]
  have hz := sq_eq_zero_iff.mp (le_antisymm
    ((mul_le_mul_iff_left₀ ht).mp (hsq.trans_eq (zero_mul _).symm))
    (sq_nonneg y))
  exact sub_eq_zero.mp (hy.symm.trans (by rw [hz, zero_mul]))

/-- The initial and terminal one-sided derivatives also determine the inputs.
No continuity hypothesis on the competitor's control is needed. -/
theorem timeLocal_path (hp : (P r hr cap).TimeLocal β p) (hc : Continuous r)
    (t : ℝ) (h : t ∈ Icc 0 p.T) :
    p.x t = (1 / p.T) * t ∧ p.u t = 1 / p.T := by
  have ht : 0 < p.T := hp.1.1.time
  have hd : HasDerivWithinAt p.x (1 / p.T) (Icc 0 p.T) t := by
    have d : HasDerivWithinAt (fun s ↦ (1 / p.T) * s) (1 / p.T) (Icc 0 p.T) t := by
      simpa using ((hasDerivAt_id' t).const_mul (1 / p.T)).hasDerivWithinAt (s := Icc 0 p.T)
    exact d.congr (position hp hc) (position hp hc t h)
  exact ⟨position hp hc t h,
    ((velocity hp.1.1 t h).derivWithin (uniqueDiffOn_Icc ht t h)).symm.trans
      (hd.derivWithin (uniqueDiffOn_Icc ht t h))⟩

end SafeAutonomyCBF.QuadraticTrip
