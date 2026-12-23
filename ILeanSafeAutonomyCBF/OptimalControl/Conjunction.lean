module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic

set_option linter.style.header false

/-!
# Encoding a finite family of physical state constraints

The negative sum of squared violations is continuously differentiable
when every row is. It vanishes on the feasible set, so its derivative
cannot be used to infer a nonzero control coefficient there.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.OCP

variable {E J : Type*} [Fintype J]

/-- A scalar state constraint with the same feasible set as all the rows
together. An empty family contributes zero at every state. -/
def conjunction (b : J → E → ℝ) (x : E) : ℝ := -∑ j, min 0 (b j x) ^ 2

theorem conjunction_nonneg_iff (b : J → E → ℝ) (x : E) :
    0 ≤ conjunction b x ↔ ∀ j, 0 ≤ b j x := by
  rw [conjunction, neg_nonneg]
  constructor
  · intro h j
    have hj : min 0 (b j x) ^ 2 ≤ 0 :=
      (Finset.single_le_sum (f := fun i ↦ min 0 (b i x) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans h
    have he := sq_eq_zero_iff.mp (le_antisymm hj (sq_nonneg _))
    exact min_eq_left_iff.mp he
  · intro h
    simp [min_eq_left (h _)]

private def violation (t : ℝ) : ℝ := min 0 t ^ 2

/-- The two branches have the same derivative at the switching point. -/
private theorem violation_deriv (t : ℝ) : HasDerivAt violation (2 * min 0 t) t := by
  have left (ht : t ≤ 0) : HasDerivWithinAt violation (2 * min 0 t) (Iic 0) t := by
    have h : HasDerivAt (fun s : ℝ ↦ s * s) (2 * min 0 t) t := by
      simpa only [min_eq_right ht, one_mul, mul_one, two_mul, Pi.mul_def] using
        (hasDerivAt_id' t).mul (hasDerivAt_id' t)
    exact h.hasDerivWithinAt.congr (fun s hs ↦ by simp [violation, min_eq_right hs, sq])
      (by simp [violation, min_eq_right ht, sq])
  have right (ht : 0 ≤ t) : HasDerivWithinAt violation (2 * min 0 t) (Ici 0) t := by
    rw [min_eq_left ht, mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt.congr
      (fun s hs ↦ by simp [violation, min_eq_left hs]) (by simp [violation, min_eq_left ht])
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact (left ht.le).hasDerivAt (Iic_mem_nhds ht)
  · simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using
      (left le_rfl).union (right le_rfl)
  · exact (right ht.le).hasDerivAt (Ici_mem_nhds ht)

private theorem violation_contDiff : ContDiff ℝ 1 violation := by
  refine contDiff_one_iff_deriv.mpr ⟨fun t ↦ (violation_deriv t).differentiableAt, ?_⟩
  rw [show deriv violation = fun t ↦ 2 * min 0 t from funext fun t ↦ (violation_deriv t).deriv]
  exact continuous_const.mul (continuous_const.min continuous_id)

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {b : J → E → ℝ}

/-- Squaring the violations removes the kink of each truncated row. -/
theorem conjunction_contDiff (hb : ∀ j, ContDiff ℝ 1 (b j)) :
    ContDiff ℝ 1 (conjunction b) :=
  (ContDiff.sum (s := Finset.univ) (f := fun j ↦ violation ∘ b j)
    (fun j _ ↦ violation_contDiff.comp (hb j))).neg

/-- Every feasible point is a maximum. Use the actual derivative supplied
by continuous differentiability, including at an active constraint. -/
theorem fderiv_conjunction_eq_zero (hb : ∀ j, ContDiff ℝ 1 (b j))
    {x : E} (hx : ∀ j, 0 ≤ b j x) : fderiv ℝ (conjunction b) x = 0 := by
  have hm : IsLocalMax (conjunction b) x := by
    refine Filter.Eventually.of_forall fun y ↦ le_trans ?_ ((conjunction_nonneg_iff b x).mpr hx)
    exact neg_nonpos.mpr (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact hm.hasFDerivAt_eq_zero ((conjunction_contDiff hb).differentiable one_ne_zero x).hasFDerivAt

end SafeAutonomyCBF.OCP
