module

public import ILeanSafeAutonomyCBF.Optimization.QuadraticProgram

set_option linter.style.header false

/-! # Scalar tracking on a hard interval

The projection of the reference minimizes squared tracking error. If the
soft row already holds there, the pair with zero slack attains this lower
bound on total cost. This only requires a sign test at the projection.
-/

public section

open Set

namespace SafeAutonomyCBF.PointProblem

variable {Q : PointProblem ℝ} {lo hi r : ℝ}

private theorem closer {u : ℝ} (hu : u ∈ Icc lo hi)
    (hne : u ≠ max lo (min hi r)) :
    (max lo (min hi r) - r) ^ 2 < (u - r) ^ 2 := by
  apply sq_lt_sq.mpr
  rcases lt_or_gt_of_ne hne with h | h
  · have hmin := (lt_max_iff.mp h).resolve_left (not_lt.mpr hu.1)
    have hur := hmin.trans_le (min_le_right hi r)
    have hl := max_le (hu.1.trans hur.le) (min_le_right hi r)
    rw [abs_of_nonpos (sub_nonpos.mpr hl), abs_of_nonpos (sub_nonpos.mpr hur.le)]
    exact neg_lt_neg (sub_lt_sub_right h r)
  · have hmin := (max_lt_iff.mp h).2
    have hr := (min_lt_iff.mp hmin).resolve_left (not_lt.mpr hu.2)
    have hl : r ≤ max lo (min hi r) := le_max_of_le_right (le_min (hr.le.trans hu.2) le_rfl)
    rw [abs_of_nonneg (sub_nonneg.mpr hl), abs_of_nonneg (sub_nonneg.mpr hr.le)]
    exact sub_lt_sub_right h r

/-- Project the reference onto the hard interval when the projected input
needs no slack. A zero penalty is allowed for attainment. -/
theorem isOptimal_project_Icc (hd : Q.hard = Icc lo hi) (hle : lo ≤ hi)
    (he : ∀ u ∈ Q.hard, Q.effort u = (u - r) ^ 2)
    (hs : Q.residual (max lo (min hi r)) ≤ 0) :
    Q.IsOptimal (max lo (min hi r), 0) := by
  have hm : max lo (min hi r) ∈ Q.hard := by
    rw [hd]
    exact ⟨le_max_left _ _, max_le hle (min_le_left _ _)⟩
  refine ⟨⟨hm, hs⟩, ?_⟩
  rintro ⟨u, d⟩ hu
  have hb : u ∈ Q.hard := hu.1
  have hc : (max lo (min hi r) - r) ^ 2 ≤ (u - r) ^ 2 := by
    rcases eq_or_ne u (max lo (min hi r)) with h | h
    · rw [h]
    · exact (closer (hd ▸ hb) h).le
  simp only [cost, he _ hm, he _ hb, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
  exact hc.trans (le_add_of_nonneg_right (mul_nonneg Q.weight_nonneg (sq_nonneg d)))

/-- With a positive penalty this gives the only optimal pair. Reversed
endpoints preclude an optimum, just as they preclude feasibility. -/
theorem isOptimal_iff_project_Icc (hd : Q.hard = Icc lo hi) (hp : 0 < Q.weight)
    (he : ∀ u ∈ Q.hard, Q.effort u = (u - r) ^ 2)
    (hs : Q.residual (max lo (min hi r)) ≤ 0) {z : ℝ × ℝ} :
    Q.IsOptimal z ↔ lo ≤ hi ∧ z = (max lo (min hi r), 0) := by
  refine ⟨fun hz ↦ ?_, ?_⟩
  · have hu : z.1 ∈ Icc lo hi := hd ▸ hz.1.1
    have hle := hu.1.trans hu.2
    have hm := isOptimal_project_Icc hd hle he hs
    have hu' : z.1 = max lo (min hi r) := by
      by_contra hn
      have h := hz.2 _ hm.1
      simp only [cost, he _ hz.1.1, he _ hm.1.1, zero_pow (by decide : 2 ≠ 0),
        mul_zero, add_zero] at h
      exact (closer hu hn).not_ge
        ((le_add_of_nonneg_right (mul_nonneg Q.weight_nonneg (sq_nonneg _))).trans h)
    refine ⟨hle, Prod.ext hu' ?_⟩
    rw [hz.slack hp, bestSlack, hu', max_eq_left hs]
  · rintro ⟨hle, rfl⟩
    exact isOptimal_project_Icc hd hle he hs

end SafeAutonomyCBF.PointProblem
