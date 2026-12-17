module

public import ILeanSafeAutonomyCBF.HOCBF.Basic

set_option linter.style.header false

/-! # Extracting the output inequality from the high-order intersection

The intersection in (3.4) contains the output test exactly when the order
is positive. The transfer to a trajectory uses only membership, so it works
on both solution intervals and time sets covered by sampled executions.
-/

@[expose] public section

open Set

namespace SafeAutonomyCBF

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  {S : ControlAffineSystem E U} {b : ℝ × E → ℝ} {α : ℕ → ℝ → ℝ}
  {m : ℕ} {x : ℝ → E} {t : ℝ}

namespace ControlAffineSystem

/-- At order zero the intersection has no constraints. -/
@[simp]
theorem hocbfRegion_zero : S.hocbfRegion b α 0 t = univ := by
  ext z
  simp [mem_hocbfRegion_iff]

/-- At every positive order the first test is the original output. -/
theorem hocbf_nonneg_of_mem {z : E} (hm : 0 < m) (hz : z ∈ S.hocbfRegion b α m t) :
    0 ≤ b (t, z) :=
  hobf_nonneg_of_mem hm hz

/-- Extract output safety on the same time set as the membership proof. -/
theorem hocbf_nonneg_on {I : Set ℝ} (hm : 0 < m)
    (hx : ∀ t ∈ I, x t ∈ S.hocbfRegion b α m t) :
    ∀ t ∈ I, 0 ≤ b (t, x t) :=
  fun t ht ↦ hocbf_nonneg_of_mem hm (hx t ht)

end ControlAffineSystem

/-- A solution starting in the full invariant intersection has safe output.
This makes no assertion about starts satisfying only the output inequality. -/
theorem IsTimeVaryingInvariantFrom.hocbf_nonneg {F : ℝ × E → E} {a : ℝ}
    (h : IsTimeVaryingInvariantFrom F (S.hocbfRegion b α m) a) (hm : 0 < m)
    (hx : IsSolutionFrom F x a) (ha : x a ∈ S.hocbfRegion b α m a) :
    ∀ t ≥ a, 0 ≤ b (t, x t) :=
  ControlAffineSystem.hocbf_nonneg_on (I := Ici a) hm (h x hx ha)

end SafeAutonomyCBF
