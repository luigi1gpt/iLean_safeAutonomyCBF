module

import ILeanSafeAutonomyCBF
import Examples.CompleteChain
import Examples.IntegralBarrier

/-! # P2-01: safety, existence and extension are distinct obligations. -/

open Set SafeAutonomyCBF Examples.EscapeChain

namespace ContinuationTests

noncomputable section

/-- The same safe initial state admits a safe ray after changing only r′. -/
theorem same_start (a : ℝ) :
    ∃ x, IsSolutionFrom Examples.CompleteChain.F x a ∧ x a = z₀ ∧ ∀ t ≥ a, x t ∈ region t :=
  (Examples.CompleteChain.invariant a).exists_safe_solution
    (Examples.CompleteChain.complete a z₀) (initial a)

theorem safe_restart {a d : ℝ} (had : a ≤ d) {x : ℝ → X}
    (hx : IsSolutionOn Examples.CompleteChain.F x (Icc a d)) (ha : x a ∈ region a) :
    ∃ y, IsSolutionFrom Examples.CompleteChain.F y a ∧ EqOn x y (Icc a d) ∧
      ∀ t ≥ a, y t ∈ region t :=
  (Examples.CompleteChain.invariant a).exists_safe_extension had hx ha
    (Examples.CompleteChain.complete d (x d))

example (a : ℝ) : ∀ d ≥ a, IsTimeVaryingInvariantOn Examples.CompleteChain.F region a d :=
  (isTimeVaryingInvariantFrom_iff_forall_on_of_complete
    (fun t _ ↦ Examples.CompleteChain.complete t)).mp (Examples.CompleteChain.invariant a)

example : IsForwardComplete Examples.CompleteChain.F :=
  isForwardCompleteFrom_zero_iff.mp (Examples.CompleteChain.complete 0)

/-- A non-autonomous field, unbounded in time, still has uniform state constant zero. -/
theorem clock_complete (a : ℝ) :
    IsForwardCompleteFrom (fun p : ℝ × ℝ ↦ p.1) a :=
  isForwardCompleteFrom_of_lipschitz (fun t _ ↦ LipschitzWith.const t)
    (fun _ ↦ continuous_id.continuousOn)

example (a : ℝ) (z : ℝ) :
    ∃ y, IsSolutionFrom (fun p : ℝ × ℝ ↦ p.1) y a ∧ EqOn (fun _ ↦ z) y (Icc a a) := by
  have hx : IsSolutionOn (fun p : ℝ × ℝ ↦ p.1) (fun _ ↦ z) (Icc a a) := by
    rw [Icc_self]
    intro t ht
    obtain rfl : t = a := ht
    exact HasFDerivWithinAt.singleton
  exact (hx.exists_extension_iff le_rfl).mpr (clock_complete a z)

/-- Theorem 3.1, using the actual top condition on each finite prefix. -/
theorem hobf_safe_from {F : ℝ × ℝ → ℝ} {B : ℝ × ℝ → ℝ} {α : ℕ → ℝ → ℝ}
    {m : ℕ} {a z : ℝ} (h : IsHOBFWith F B α m a)
    (hs : ∀ i < m, ∀ r < (0 : ℝ), α i r ≤ 0)
    (ht : ∀ d ≥ a, ∀ x, IsSolutionOn F x (Icc a d) → x a ∈ hobfIntersection F B α m a →
      ∀ t ∈ Icc a d, 0 ≤ hobfPsi F B α m (t, x t))
    (hex : HasSolutionFrom F a z) (hz : z ∈ hobfIntersection F B α m a) :
    ∃ x, IsSolutionFrom F x a ∧ x a = z ∧ ∀ t ≥ a, x t ∈ hobfIntersection F B α m t := by
  refine IsTimeVaryingInvariantFrom.exists_safe_solution
    (isTimeVaryingInvariantFrom_of_forall_on ?_) hex hz
  intro d hd x hx ha
  exact h.mem_on le_rfl hx ha (fun i hi _ _ ↦ hs i hi _) (ht d hd x hx ha)

/-- Theorem 3.2: finite safety of the escaping system does imply the universal
ray statement, without furnishing any witness for the initial state. -/
example (a : ℝ) : IsTimeVaryingInvariantFrom (S.closedLoop k) region a :=
  isTimeVaryingInvariantFrom_of_forall_on (fun _ hd _ hx ha ↦ segment hd hx ha)

namespace Integral

open Examples.IntegralBarrier (W feedback selection)

/-- Theorem 3.3: joint preservation starting later than the certificate. -/
theorem joint_segment {a t d : ℝ} (hat : a ≤ t) :
    IsTimeVaryingInvariantOn (W.system.closedLoop feedback)
      (W.jointRegion Prod.fst Examples.IntegralBarrier.gains 2)
      t d := by
  intro x hx ht
  exact (Examples.IntegralBarrier.certificate a).stays_on hat (fun _ _ _ hr ↦ hr.le)
    (Examples.IntegralBounds.bounds_sign 0 1)
    hx ht (fun _ _ ↦ selection _)

end Integral
end
end ContinuationTests
