module

import Examples.RACBFEscape
import Examples.RACBFEscapeFlow
import ILeanSafeAutonomyCBF.Adaptive.Existence
import ILeanSafeAutonomyCBF.Dynamics.LocalGrowth
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

/-! # Safe restarts on the compact triangle of counterexample 134

The trapping argument quantifies over all finite solution segments from
every restart in the triangle. It does not presume existence of a ray.
-/

open Set SafeAutonomyCBF RACBFEscapeFlow

namespace RACBFEscapeCompact

noncomputable section

def K : Set (ℝ × ℝ) := {z | 0 ≤ z.2 ∧ z.2 ≤ z.1 ∧ z.1 ≤ 1}

theorem compact : IsCompact K := by
  have hbox : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  apply hbox.of_isClosed_subset
  · exact (isClosed_le continuous_const continuous_snd).inter
      ((isClosed_le continuous_snd continuous_fst).inter
        (isClosed_le continuous_fst continuous_const))
  · exact fun _ h ↦ ⟨⟨h.1.trans h.2.1, h.2.2⟩, ⟨h.1, h.2.1.trans h.2.2⟩⟩

theorem local_field : LocallyLipschitz F := by
  have hd : ContDiff ℝ 1 F :=
    ((contDiff_snd.fst.pow 2).sub contDiff_snd.fst).prodMk contDiff_snd.snd.neg
  exact hd.locallyLipschitz

variable {a d : ℝ} {y : ℝ → ℝ × ℝ}

private theorem shift (hy : IsSolutionOn F y (Icc a d)) :
    IsSolutionOn F (fun t ↦ y (a + t)) (Icc 0 (d - a)) := by
  have hm : MapsTo (fun t ↦ a + t) (Icc 0 (d - a)) (Icc a d) := fun _ ht ↦
    ⟨le_add_of_nonneg_right ht.1, (add_comm _ _).le.trans (le_sub_iff_add_le.mp ht.2)⟩
  intro t ht
  have hs : HasDerivWithinAt (fun r ↦ a + r) 1 (Icc 0 (d - a)) t :=
    ((hasDerivAt_id' t).const_add a).hasDerivWithinAt
  simpa only [one_smul, Function.comp_def, F] using (hy _ (hm ht)).scomp t hs hm

private theorem aux_product (hy : IsSolutionOn F y (Icc 0 d)) :
    ∀ t ∈ Icc 0 d, (y t).2 * Real.exp t = (y 0).2 := by
  have hd (t : ℝ) (ht : t ∈ Icc 0 d) :
      HasDerivWithinAt (fun s ↦ (y s).2 * Real.exp s) 0 (Icc 0 d) t := by
    have hr : HasDerivWithinAt (fun s ↦ (y s).2) (-(y t).2) (Icc 0 d) t :=
      (hasFDerivAt_snd (𝕜 := ℝ) (p := y t)).comp_hasDerivWithinAt t (hy t ht)
    simpa only [neg_mul, neg_add_cancel] using! hr.mul (Real.hasDerivAt_exp t).hasDerivWithinAt
  have hc := constant_of_has_deriv_right_zero (f := fun s ↦ (y s).2 * Real.exp s)
    (a := 0) (b := d) (fun t ht ↦ (hd t ht).continuousWithinAt)
    (fun t ht ↦ (hd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
  simpa only [Real.exp_zero, mul_one] using hc

/-- On a segment starting at zero, the two identities x(t)D(t) = x₀
and r(t) exp(t) = r₀ preserve the ordering since 1 ≤ D(t) ≤ exp(t). -/
theorem trapped (hd : 0 ≤ d) (hy : IsSolutionOn F y (Icc 0 d)) (hi : y 0 ∈ K) :
    ∀ t ∈ Icc 0 d, y t ∈ K := by
  intro t ht
  obtain ⟨hr, hrx, hx⟩ := hi
  have hp := hr.trans hrx
  have he := Real.one_le_exp_iff.mpr ht.1
  have h₁ : 1 ≤ denom (y 0).1 t := by
    unfold denom
    linarith [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hx)]
  have h₂ : denom (y 0).1 t ≤ Real.exp t := by
    unfold denom
    linarith [mul_le_mul_of_nonneg_left he hp]
  have hj := conserved hd hy rfl t ht
  have ha := aux_product hy t ht
  have hr' := nonneg_of_mul_nonneg_left (hr.trans_eq ha.symm) (Real.exp_pos t)
  have hD := zero_lt_one.trans_le h₁
  refine ⟨hr', (mul_le_mul_iff_left₀ hD).mp ?_, (mul_le_mul_iff_left₀ hD).mp ?_⟩
  · rw [hj]
    exact (mul_le_mul_of_nonneg_left h₂ hr').trans (ha.le.trans hrx)
  · rw [hj, one_mul]
    exact hx.trans h₁

/-- Restarting the clock does not change the autonomous dynamics. -/
theorem restart (hd : a ≤ d) (hy : IsSolutionOn F y (Icc a d)) (hi : y a ∈ K) :
    ∀ t ∈ Icc a d, y t ∈ K := by
  intro t ht
  have hh := trapped (sub_nonneg.mpr hd) (shift hy) (by simpa using hi)
    (t - a) ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 a⟩
  simpa only [add_sub_cancel] using hh

/-- Construct a ray at any restart time through the compact-domain API. -/
theorem solution {z : ℝ × ℝ} (hz : z ∈ K) : HasSolutionFrom F a z :=
  hasSolutionFrom_of_compact local_field compact
    (fun _ _ _ hd _ hy hi ↦ restart hd hy hi) hz

/-- The safe solution is produced by extension of finite segments, without
using the explicit global branch of the equation. -/
theorem trapped_solution {z : ℝ × ℝ} (hz : z ∈ K) :
    ∃ y, IsSolutionFrom F y a ∧ y a = z ∧ ∀ t ≥ a, y t ∈ K := by
  obtain ⟨y, hy, he⟩ := solution (a := a) hz
  refine ⟨y, hy, he, fun t ht ↦ ?_⟩
  exact restart ht (isSolutionFrom_iff_forall_on.mp hy t ht)
    (he.symm ▸ hz) t (right_mem_Icc.mpr ht)

open SafeAutonomyCBF.RACBF Examples.RACBFEscape

/-- Feed the independently obtained existence witness into Theorem 6.4. -/
theorem safe_solution {z : ℝ × ℝ} (hz : z ∈ K) :
    ∃ y, IsSolutionFrom ((joint S A).closedLoop k) y 0 ∧ y 0 = z ∧
      ∀ t ≥ 0, y t ∈ safe S A D t ∧ 0 ≤ (y t).1 := by
  have hex : HasSolutionFrom ((joint S A).closedLoop k) 0 z := by
    rw [closedLoop_eq]
    exact solution hz
  exact certificate.exists_safe signs (fun y _ _ t _ ↦ executes t (y t))
    hex ((safe_iff 0 z).mpr ⟨hz.1, hz.2.1⟩)

end

end RACBFEscapeCompact
