module

public import ILeanSafeAutonomyCBF.Dynamics.Continuation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Exact forward lifetime for the closed loop in counterexample 134

For x' = x² − x the product x(t)D(t) must equal x₀ on any closed
solution interval. This argument also applies at a zero of D, without
assuming positivity of x or dividing by a quantity that might vanish.
-/

open Set Filter Topology SafeAutonomyCBF

namespace RACBFEscapeFlow

@[expose] public noncomputable section

def F (p : ℝ × ℝ × ℝ) : ℝ × ℝ := (p.2.1 ^ 2 - p.2.1, -p.2.2)

def denom (x t : ℝ) : ℝ := x + (1 - x) * Real.exp t

/-- The rational expression represents a solution only before the first pole. -/
def orbit (z : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (z.1 / denom z.1 t, z.2 * Real.exp (-t))

/-- Used when the initial physical state is strictly greater than one. -/
def τ (x : ℝ) : ℝ := Real.log (x / (x - 1))

variable {x t d : ℝ} {z : ℝ × ℝ}

theorem initial (z : ℝ × ℝ) : orbit z 0 = z := by simp [orbit, denom]

theorem coordinates (t : ℝ) : orbit (2, 1) t = (2 / (2 - Real.exp t), Real.exp (-t)) := by
  simp only [orbit, denom, one_mul]
  rw [show (2 : ℝ) + (1 - 2) * Real.exp t = 2 - Real.exp t by ring]

theorem τ_two : τ 2 = Real.log 2 := by norm_num [τ]

theorem τ_pos (h : 1 < x) : 0 < τ x :=
  Real.log_pos ((one_lt_div (sub_pos.mpr h)).mpr (by linarith))

theorem denom_zero (h : 1 < x) : denom x (τ x) = 0 := by
  have hx := sub_pos.mpr h
  rw [denom, τ, Real.exp_log (div_pos (zero_lt_one.trans h) hx)]
  field_simp
  ring

theorem denom_pos (h : 1 < x) (ht : t < τ x) : 0 < denom x t := by
  have he := Real.exp_lt_exp.mpr ht
  have hm := mul_lt_mul_of_neg_left he (sub_neg.mpr h)
  exact (denom_zero h).symm.trans_lt (add_lt_add_right hm x)

private theorem denom_deriv (x t : ℝ) :
    HasDerivAt (denom x) ((1 - x) * Real.exp t) t :=
  ((Real.hasDerivAt_exp t).const_mul (1 - x)).const_add x

private theorem aux_deriv (r t : ℝ) :
    HasDerivAt (fun s ↦ r * Real.exp (-s)) (-(r * Real.exp (-t))) t := by
  simpa using ((hasDerivAt_id' t).neg.exp.const_mul r)

private theorem orbit_deriv (h : 0 < denom z.1 t) :
    HasDerivAt (orbit z) (F (t, orbit z t)) t := by
  have hx : HasDerivAt (fun s ↦ z.1 / denom z.1 s)
      ((z.1 / denom z.1 t) ^ 2 - z.1 / denom z.1 t) t := by
    convert (hasDerivAt_const t z.1).div (denom_deriv z.1 t) h.ne' using 1
    field_simp
    unfold denom
    ring
  exact hx.prodMk (aux_deriv z.2 t)

theorem global (h : z.1 ≤ 1) : IsSolutionFrom F (orbit z) 0 := by
  intro s hs
  apply HasDerivAt.hasDerivWithinAt
  apply orbit_deriv
  have h₁ := mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr hs) (sub_nonneg.mpr h)
  unfold denom
  linarith

theorem prior (h : 1 < z.1) : IsSolutionOn F (orbit z) (Ico 0 (τ z.1)) :=
  fun _ ht ↦ (orbit_deriv (denom_pos h ht.2)).hasDerivWithinAt

theorem before (h : 1 < z.1) (hd : d < τ z.1) : IsSolutionOn F (orbit z) (Icc 0 d) :=
  (prior h).mono (Icc_subset_Ico_right hd)

theorem blowup (h : 1 < z.1) :
    Tendsto (fun t ↦ (orbit z t).1) (𝓝[<] (τ z.1)) atTop := by
  have hd : Tendsto (denom z.1) (𝓝[<] (τ z.1)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc := (denom_deriv z.1 (τ z.1)).continuousAt.continuousWithinAt (s := Iio (τ z.1))
      simpa only [ContinuousWithinAt, denom_zero h] using hc
    · exact eventually_mem_nhdsWithin.mono fun _ ht ↦ denom_pos h ht
  simp only [orbit, div_eq_mul_inv]
  exact hd.inv_tendsto_nhdsGT_zero.const_mul_atTop (zero_lt_one.trans h)

/-- A homogeneous scalar equation with zero initial value on a compact interval. -/
private theorem zero_on {u g : ℝ → ℝ} (hd : 0 ≤ d) (hg : ContinuousOn g (Icc 0 d))
    (hu : ∀ t ∈ Icc 0 d, HasDerivWithinAt u (g t * u t) (Icc 0 d) t)
    (h₀ : u 0 = 0) : ∀ t ∈ Icc 0 d, u t = 0 := by
  obtain ⟨s, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hd⟩ hg.norm
  apply eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f' := fun t ↦ g t * u t) (K := ‖g s‖)
    (fun t ht ↦ (hu t ht).continuousWithinAt) _ h₀
  · intro t ht
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hmax (Ico_subset_Icc_self ht)) (norm_nonneg _)
  · exact fun t ht ↦ (hu t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)

variable {y : ℝ → ℝ × ℝ}

/-- A denominator-free identity for *any* solution with the prescribed start. -/
theorem conserved (hd : 0 ≤ d) (hy : IsSolutionOn F y (Icc 0 d)) (hz : y 0 = z) :
    ∀ t ∈ Icc 0 d, (y t).1 * denom z.1 t = z.1 := by
  have hder (t : ℝ) (ht : t ∈ Icc 0 d) :
      HasDerivWithinAt (fun s ↦ (y s).1) ((y t).1 ^ 2 - (y t).1) (Icc 0 d) t :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := y t)).comp_hasDerivWithinAt t (hy t ht)
  have hu (t : ℝ) (ht : t ∈ Icc 0 d) :
      HasDerivWithinAt (fun s ↦ (y s).1 * denom z.1 s - z.1)
        ((y t).1 * ((y t).1 * denom z.1 t - z.1)) (Icc 0 d) t := by
    convert ((hder t ht).mul (denom_deriv z.1 t).hasDerivWithinAt).sub_const z.1 using 1
    unfold denom
    ring
  have hzero := zero_on (g := fun t ↦ (y t).1) hd
    (fun t ht ↦ (hder t ht).continuousWithinAt) hu (by simp [hz, denom])
  exact fun t ht ↦ sub_eq_zero.mp (hzero t ht)

/-- A closed solution segment exists precisely for durations strictly shorter
than τ. The endpoint itself is impossible for every possible solution. -/
theorem until_iff (h : 1 < z.1) (hd : 0 ≤ d) :
    (∃ y, IsSolutionOn F y (Icc 0 d) ∧ y 0 = z) ↔ d < τ z.1 := by
  refine ⟨?_, fun hlt ↦ ⟨orbit z, before h hlt, initial z⟩⟩
  rintro ⟨y, hy, hz⟩
  by_contra! hle
  have hbad := conserved hd hy hz (τ z.1) ⟨(τ_pos h).le, hle⟩
  rw [denom_zero h, mul_zero] at hbad
  linarith

theorem exists_iff (z : ℝ × ℝ) : HasSolutionFrom F 0 z ↔ z.1 ≤ 1 := by
  refine ⟨?_, fun h ↦ ⟨orbit z, global h, initial z⟩⟩
  rintro ⟨y, hy, hz⟩
  by_contra! h
  have ht := (τ_pos h).le
  exact lt_irrefl _ ((until_iff h ht).mp
    ⟨y, isSolutionFrom_iff_forall_on.mp hy _ ht, hz⟩)

/-- The physical component of every solution on the half-open lifetime blows
up, including when the particular solution is not given by a formula. -/
theorem blowup_of_solution (h : 1 < z.1)
    (hy : IsSolutionOn F y (Ico 0 (τ z.1))) (hz : y 0 = z) :
    Tendsto (fun t ↦ (y t).1) (𝓝[<] (τ z.1)) atTop := by
  refine (blowup h).congr' ?_
  filter_upwards [Ico_mem_nhdsLT (τ_pos h)] with t ht
  have he := conserved ht.1 (hy.mono (Icc_subset_Ico_right ht.2)) hz t (right_mem_Icc.mpr ht.1)
  exact ((eq_div_iff (denom_pos h ht.2).ne').mpr he).symm

end

end RACBFEscapeFlow
