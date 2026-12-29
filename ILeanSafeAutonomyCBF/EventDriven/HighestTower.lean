module

public import ILeanSafeAutonomyCBF.EventDriven.HighSafety
import Mathlib.Analysis.Calculus.FDeriv.Add

set_option linter.style.header false

/-!
# Highest error coefficient of the canonical drift recursion

A value identity on a physical trace need not fix the derivative transverse
to that trace. The canonical tower is a function on the full error jet.
Shifting a later slot leaves an earlier level and its derivative unchanged.
At the first level that uses a slot, its differential is exactly the
differential of the reconstructed output in that direction.
-/

@[expose] public noncomputable section

open Set Filter Topology SafeAutonomyCBF.ModelMatching

namespace SafeAutonomyCBF.EventDriven

variable {E U ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {m i j : ℕ}
  {P : HighData E U ι κ m} {z : Jet E m}

/-- Vary just the error derivative of order j. For j ≥ m this map is zero. -/
def injectError (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (m j : ℕ) :
    E →L[ℝ] Jet E m :=
  (0 : E →L[ℝ] E).prod (ContinuousLinearMap.pi fun k : Fin m ↦
    if k.val = j then ContinuousLinearMap.id ℝ E else 0)

theorem injectError_last (hm : 0 < m) : injectError E m (m - 1) = injectLast E m := by
  apply ContinuousLinearMap.ext
  intro d
  refine Prod.ext rfl (funext fun k ↦ ?_)
  by_cases h : k.val = m - 1
  · simp [injectError, injectLast, h, show ¬ (m - 1 + 1 < m) by omega]
  · simp [injectError, injectLast, h, show k.val + 1 < m by omega]

namespace HighData

/-- A shift of the next error slot changes only the preceding component
of the drift velocity. The model state and its drift are fixed. -/
theorem driftVec_add_injectError (P : HighData E U ι κ m) (z : Jet E m) (d : E)
    (hj : j + 1 < m) :
    P.driftVec (z + injectError E m (j + 1) d) = P.driftVec z + injectError E m j d := by
  refine Prod.ext (by simp [driftVec, injectError]) (funext fun k ↦ ?_)
  by_cases h : k.val + 1 < m
  · simp [driftVec, injectError, h, apply_ite]
  · simp [driftVec, injectError, h, show k.val ≠ j by omega]

private theorem deriv_shift {f : Jet E m → ℝ} {v : Jet E m}
    (h : ∀ w, f (w + v) = f w) (z : Jet E m) :
    fderiv ℝ f (z + v) = fderiv ℝ f z := by
  rw [← fderiv_comp_add_right, show (fun w ↦ f (w + v)) = f from funext h]

private theorem partial_comp {f : Jet E m → ℝ} (hs : DifferentiableAt ℝ f z) (i : ℕ) :
    fderiv ℝ (fun d ↦ f (z + injectError E m i d)) 0 =
      (fderiv ℝ f z).comp (injectError E m i) := by
  have h : HasFDerivAt f (fderiv ℝ f z) (z + injectError E m i 0) := by
    simpa using hs.hasFDerivAt
  exact (h.comp 0 ((injectError E m i).hasFDerivAt.const_add z)).fderiv

/-- A canonical level does not depend on higher slots. This is a global
functional identity, independent of admissible inputs and of the trajectory. -/
theorem tower_add_later (P : HighData E U ι κ m) (hi : i < j) (hj : j < m)
    (z : Jet E m) (d : E) :
    P.tower i (z + injectError E m j d) = P.tower i z := by
  induction i generalizing j z d with
  | zero =>
    simp [tower, errorZero, hi.trans hj, injectError, hi.ne]
  | succ i ih =>
    obtain _ | j := j
    · omega
    have hj' := ih (j := j + 1) (by omega) hj
    have hz := ih (j := j) (by omega) (by omega)
    have hzero : fderiv ℝ (P.tower i) z (injectError E m j d) = 0 := by
      by_cases hs : DifferentiableAt ℝ (P.tower i) z
      · have he : (fun w : E ↦ P.tower i (z + injectError E m j w)) =
            Function.const E (P.tower i z) := funext (hz z)
        have hcomp := partial_comp hs j
        rw [he, fderiv_const] at hcomp
        exact DFunLike.congr_fun hcomp.symm d
      · rw [fderiv_zero_of_not_differentiableAt hs]
        rfl
    simp only [tower]
    rw [deriv_shift (fun w ↦ hj' w d), driftVec_add_injectError _ _ _ hj,
      map_add, hzero, add_zero, hj']

/-- The new slot enters the successor level affinely through the previous
slot derivative. No differentiation of the gain or model field is needed. -/
theorem tower_add_next (P : HighData E U ι κ m) (hi : i + 1 < m) (z : Jet E m) (d : E) :
    P.tower (i + 1) (z + injectError E m (i + 1) d) =
      P.tower (i + 1) z + fderiv ℝ (P.tower i) z (injectError E m i d) := by
  have h := P.tower_add_later (Nat.lt_succ_self i) hi
  simp only [tower]
  rw [deriv_shift (fun w ↦ h w d), driftVec_add_injectError _ _ _ hi, map_add,
    h, add_right_comm]

/-- Diagonal partials of the drift recursion at any positive order.
Only differentiability of the levels at the given jet is required. -/
theorem tower_partial (hi : i < m)
    (hs : ∀ k ≤ i, DifferentiableAt ℝ (P.tower k) z) :
    (fderiv ℝ (P.tower i) z).comp (injectError E m i) =
      fderiv ℝ P.b (z.1 + errorZero z) := by
  induction i with
  | zero =>
    have he : (fun d ↦ P.tower 0 (z + injectError E m 0 d)) =
        fun d ↦ P.b (z.1 + errorZero z + d) := by
      funext d
      simp [tower, errorZero, hi, injectError, add_assoc]
    rw [← partial_comp (hs 0 le_rfl), he, fderiv_comp_add_left, add_zero]
  | succ i ih =>
    let A := (fderiv ℝ (P.tower i) z).comp (injectError E m i)
    have he : (fun d ↦ P.tower (i + 1) (z + injectError E m (i + 1) d)) =
        fun d ↦ P.tower (i + 1) z + A d := funext (P.tower_add_next hi z)
    rw [← partial_comp (hs _ le_rfl), he, fderiv_const_add, A.hasFDerivAt.fderiv]
    exact ih (by omega) (fun k hk ↦ hs k (by omega))

/-- Equality with the canonical last level on a neighborhood is enough.
Agreement only at realized jets would not determine a transverse derivative. -/
theorem highest_eq_of_local_tower (hm : 0 < m)
    (hl : P.level (m - 1) =ᶠ[𝓝 z] P.tower (m - 1))
    (hs : ∀ i < m, DifferentiableAt ℝ (P.tower i) z) :
    P.highest z = fderiv ℝ P.b (z.1 + errorZero z) := by
  rw [highest, grad, hl.fderiv_eq, ← injectError_last hm]
  exact tower_partial (by omega) (fun k hk ↦ hs k (by omega))

/-- A functional canonical recursion identifies the highest coefficient. -/
theorem highest_eq_of_tower (hm : 0 < m) (hl : ∀ i < m, P.level i = P.tower i)
    (hs : ∀ i < m, DifferentiableAt ℝ (P.level i) z) :
    P.highest z = fderiv ℝ P.b (z.1 + errorZero z) := by
  apply highest_eq_of_local_tower hm (Filter.EventuallyEq.of_eq (hl _ (by omega)))
  intro i hi
  rw [← hl i hi]
  exact hs i hi

/-- Nondegeneracy concerns the differential at the reconstructed state. -/
theorem highest_ne_zero_of_tower (hm : 0 < m) (hl : ∀ i < m, P.level i = P.tower i)
    (hs : ∀ i < m, DifferentiableAt ℝ (P.level i) z)
    (hn : fderiv ℝ P.b (z.1 + errorZero z) ≠ 0) : P.highest z ≠ 0 := by
  rwa [highest_eq_of_tower hm hl hs]

end HighData

end SafeAutonomyCBF.EventDriven
