module

public import ILeanSafeAutonomyCBF.Constraints.BoxSupport

set_option linter.style.header false

/-!
# Symmetric limits and changing signs in (4.18)–(4.21)

The exact support of a symmetric interval involves the absolute value
of the coefficient. This pointwise identity alone gives no derivative
at a sign change.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF

namespace InputBox

/-- Equation (4.19), used only for intervals containing zero. -/
def symmetricRadius (l h : ℝ) : ℝ := min |l| h

variable {l h a u r : ℝ}

/-- The interval in (4.20) is the largest centered interval in [l,h].
The endpoint order is automatic when the original interval contains zero. -/
theorem symmetricRadius_spec (hl : l ≤ 0) (hh : 0 ≤ h) :
    0 ≤ symmetricRadius l h ∧
      Icc (-(symmetricRadius l h)) (symmetricRadius l h) ⊆ Icc l h ∧
      ∀ s : ℝ, 0 ≤ s → Icc (-s) s ⊆ Icc l h → s ≤ symmetricRadius l h := by
  unfold symmetricRadius
  rw [abs_of_nonpos hl]
  refine ⟨le_min (neg_nonneg.mpr hl) hh,
    Icc_subset_Icc (le_neg.mpr (min_le_left _ _)) (min_le_right _ _), ?_⟩
  intro s hs hsub
  have hord := neg_le_self hs
  exact le_min (le_neg.mpr (hsub (left_mem_Icc.mpr hord)).1)
    (hsub (right_mem_Icc.mpr hord)).2

/-- Simultaneously shrinking the actuator intervals cannot introduce
inputs outside the original box. -/
theorem euclidean_symmetric_subset {ι : Type*} [Fintype ι] {l h : ι → ℝ}
    (hl : l ≤ 0) (hh : 0 ≤ h) :
    (euclidean (fun i ↦ -symmetricRadius (l i) (h i))
      (fun i ↦ symmetricRadius (l i) (h i))).inputs ⊆ (euclidean l h).inputs :=
  fun _ hu i ↦ (symmetricRadius_spec (hl i) (hh i)).2.1 (hu i)

/-- Equations (4.18) and (4.21), using a = Lgᵢ b of either sign.
In particular when a ≤ 0 the projected lower endpoint is a r. -/
theorem neg_mul_mem_symmetric (a : ℝ) (hu : u ∈ Icc (-r) r) :
    -a * u ∈ Icc (-(|a| * r)) (|a| * r) := by
  apply abs_le.mp
  rw [abs_mul, abs_neg]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr hu) (abs_nonneg _)

/-- In the sign convention of (4.21), the full projected inner interval
lies in (4.18), including when the coefficient vanishes. -/
theorem symmetric_projection_subset (hl : l ≤ 0) (hh : 0 ≤ h) (ha : a ≤ 0) :
    Icc (a * symmetricRadius l h) (-a * symmetricRadius l h) ⊆
      Icc (-a * l) (-a * h) := by
  obtain ⟨hr, hsub, _⟩ := symmetricRadius_spec hl hh
  have hord := neg_le_self hr
  refine Icc_subset_Icc ?_ (mul_le_mul_of_nonneg_left (hsub (right_mem_Icc.mpr hord)).2
    (neg_nonneg.mpr ha))
  simpa only [neg_mul_neg] using
    mul_le_mul_of_nonneg_left (hsub (left_mem_Icc.mpr hord)).1 (neg_nonneg.mpr ha)

end InputBox

/-- Exact signed margin on a symmetric box. Zero coefficients do not
contribute, regardless of which corner is selected there. -/
theorem AffineConstraint.margin_symmetric {ι : Type*} [Fintype ι]
    (row : AffineConstraint (EuclideanSpace ℝ ι)) {r : ι → ℝ} (hr : 0 ≤ r) :
    row.margin (InputBox.euclidean (-r) r).inputs =
      row.bound + ∑ i, |row.linear (EuclideanSpace.basisFun ι ℝ i)| * r i := by
  rw [row.margin_euclidean (neg_le_self hr), AffineConstraint.slack, sub_eq_add_neg]
  congr 1
  let v := row.minCorner (-r) r
  let e := EuclideanSpace.basisFun ι ℝ
  have decomp : row.linear v = ∑ i, v i * row.linear (e i) := by
    conv => lhs; rw [← e.sum_repr v]
    simp only [map_sum, map_smul, smul_eq_mul, e, EuclideanSpace.basisFun_repr]
  change -row.linear v = _
  rw [decomp, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change -((if 0 ≤ row.linear (e i) then -r i else r i) * row.linear (e i)) = _
  by_cases hs : 0 ≤ row.linear (e i)
  · rw [ite_eq_left hs, neg_mul, neg_neg, mul_comm, abs_of_nonneg hs]
  · rw [ite_eq_right hs, abs_of_neg (not_le.mp hs), neg_mul, mul_comm]

end SafeAutonomyCBF
