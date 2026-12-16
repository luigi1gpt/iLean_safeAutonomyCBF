module

public import ILeanSafeAutonomyCBF.Foundations.QuadraticComparison
public import ILeanSafeAutonomyCBF.HOCBF.Basic

set_option linter.style.header false

/-!
# High order safety from comparison along one solution

The trajectory proof needs the full recursive row along the given solution.
It can therefore be used with bounded controls even when some other point
of the intersection admits no control. No global class K or supremum
certificate is inferred from this result.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.ControlAffineSystem

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  {S : ControlAffineSystem E U} {b : ℝ × E → ℝ} {α : ℕ → ℝ → ℝ}
  {m : ℕ} {a d : ℝ} {x : ℝ → E} {k : ℝ × E → U}

/-- Propagate nonnegativity by descending through the constrained levels.
The input rows below the last derivative and the differentiability tests
need only be checked on the actual graph, without presupposing safety. -/
theorem hocbf_mem_on_of_comparison
    (hx : IsSolutionOn (S.closedLoop k) x (Icc a d))
    (ha : x a ∈ S.hocbfRegion b α m a)
    (hreg : ∀ i < m, ∀ t ∈ Icc a d, DifferentiableAt ℝ (S.hocbfPsi b α i) (t, x t))
    (hlow : ∀ i, i + 1 < m → ∀ t ∈ Icc a d, S.timeLieG (S.hocbfPsi b α i) (t, x t) = 0)
    (hcmp : ∀ i < m, ∀ y v : ℝ → ℝ,
      (∀ t ∈ Icc a d, HasDerivWithinAt y (v t) (Icc a d) t) → 0 ≤ y a →
      (∀ t ∈ Icc a d, 0 ≤ v t + α i (y t)) → ∀ t ∈ Icc a d, 0 ≤ y t)
    (hu : ∀ t ∈ Icc a d, k (t, x t) ∈ S.hocbfInputs b α m (t, x t)) :
    ∀ t ∈ Icc a d, x t ∈ S.hocbfRegion b α m t := by
  let y := fun i s ↦ S.hocbfPsi b α i (s, x s)
  let v := fun i s ↦ totalDerivative (S.closedLoop k) (S.hocbfPsi b α i) (s, x s)
  have step (i : ℕ) (hi : i < m) (t : ℝ) (ht : t ∈ Icc a d) :
      v i t + α i (y i t) =
        y (i + 1) t + S.timeLieG (S.hocbfPsi b α i) (t, x t) (k (t, x t)) := by
    dsimp only [v, y]
    rw [totalDerivative_closedLoop k (hreg i hi t ht), hocbfPsi_succ, add_right_comm]
  have compare (i : ℕ) (hi : i < m) :=
    hcmp i hi (y i) (v i)
      (fun t ht ↦ hx.hasDerivWithinAt_totalDerivative ht (hreg i hi t ht))
      (mem_hocbfRegion_iff.mp ha i hi)
  have levels : ∀ i < m, ∀ t ∈ Icc a d, 0 ≤ y i t := by
    intro i hi
    have hlast : m - 1 < m := by omega
    have hle : i ≤ m - 1 := by omega
    clear hi
    induction hle using Nat.decreasingInduction with
    | self =>
      apply compare _ hlast
      intro t ht
      rw [step _ hlast t ht, Nat.sub_add_cancel (show 1 ≤ m by omega)]
      exact (hu t ht).2
    | of_succ j hj ih =>
      apply compare _ (hj.trans hlast)
      intro t ht
      rw [step _ (hj.trans hlast) t ht, hlow j (by omega) t ht, zero_apply, add_zero]
      exact ih t ht
  exact fun t ht ↦ mem_hocbfRegion_iff.mpr fun i hi ↦ levels i hi t ht

/-- A sign-preserving extension, in particular a positive linear gain,
supplies the comparison rule without a global certificate. -/
theorem hocbf_mem_on_of_sign
    (hx : IsSolutionOn (S.closedLoop k) x (Icc a d))
    (ha : x a ∈ S.hocbfRegion b α m a)
    (hreg : ∀ i < m, ∀ t ∈ Icc a d, DifferentiableAt ℝ (S.hocbfPsi b α i) (t, x t))
    (hlow : ∀ i, i + 1 < m → ∀ t ∈ Icc a d, S.timeLieG (S.hocbfPsi b α i) (t, x t) = 0)
    (hsign : ∀ i < m, ∀ r < (0 : ℝ), α i r ≤ 0)
    (hu : ∀ t ∈ Icc a d, k (t, x t) ∈ S.hocbfInputs b α m (t, x t)) :
    ∀ t ∈ Icc a d, x t ∈ S.hocbfRegion b α m t := by
  refine hocbf_mem_on_of_comparison hx ha hreg hlow ?_ hu
  intro i hi y v hd hy hv
  apply nonneg_of_deriv_nonneg_of_neg_on hy hd
  exact fun t ht hn ↦ (hv t ht).trans (add_le_of_nonpos_right (hsign i hi _ hn))

/-- Literal quadratic gains at arbitrary order. Their coefficients may
differ by level. The comparison uses no sign condition at negative values. -/
theorem hocbf_mem_on_quadratic {p : ℕ → ℝ}
    (hx : IsSolutionOn (S.closedLoop k) x (Icc a d))
    (ha : x a ∈ S.hocbfRegion b α m a)
    (hreg : ∀ i < m, ∀ t ∈ Icc a d, DifferentiableAt ℝ (S.hocbfPsi b α i) (t, x t))
    (hlow : ∀ i, i + 1 < m → ∀ t ∈ Icc a d, S.timeLieG (S.hocbfPsi b α i) (t, x t) = 0)
    (hg : ∀ i < m, ∀ r, α i r = p i * r ^ 2)
    (hu : ∀ t ∈ Icc a d, k (t, x t) ∈ S.hocbfInputs b α m (t, x t)) :
    ∀ t ∈ Icc a d, x t ∈ S.hocbfRegion b α m t := by
  refine hocbf_mem_on_of_comparison hx ha hreg hlow ?_ hu
  intro i hi y v hd hy hv
  refine nonneg_of_quadratic_deriv (p := p i) hd hy ?_
  intro t ht
  rw [← hg i hi]
  exact hv t ht

end SafeAutonomyCBF.ControlAffineSystem
