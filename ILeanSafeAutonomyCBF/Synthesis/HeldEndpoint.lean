module

public import ILeanSafeAutonomyCBF.Feasibility.Endpoint
public import ILeanSafeAutonomyCBF.SampledData.IntervalSafety

set_option linter.style.header false

/-! # Feasibility at the end of an actual hold

The stitched state supplies the limit. The auxiliary row uses the
physical signal strictly before the switch, with no condition on the
next decision or on the original row along the trajectory.
-/

public section

open Set

namespace SafeAutonomyCBF.SampledData.IsHeldExecution

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  {S : ControlAffineSystem E U} {b : E → ℝ} {β αf : ℝ → ℝ} {lo : U}
  {τ : Schedule} {u : ℕ → U} {x : ℕ → ℝ → E}

/-- An admissible reference input passes the original row up to and
including the next sample. Only (4.13) is imposed on the active signal. -/
theorem feasible_of_hold_Ico (hx : IsHeldExecution τ S u x) (i : ℕ)
    (hlo : lo ∈ S.inputs) (hi : 0 ≤ S.feasibilityBarrier b β lo (τ.stitch x (τ.tick i)))
    (hs : ContDiff ℝ 1 (S.feasibilityBarrier b β lo))
    (hn : ∀ r : ℝ, r < 0 → αf r ≤ 0)
    (hr : ∀ t ∈ Ico (τ.tick i) (τ.tick (i + 1)),
      0 ≤ S.cbfValue (S.feasibilityBarrier b β lo) αf (τ.stitch x t) (τ.hold u t)) :
    ∀ t ∈ Icc (τ.tick i) (τ.tick (i + 1)),
      0 ≤ S.feasibilityBarrier b β lo (τ.stitch x t) ∧ lo ∈ S.safeInputs b β (τ.stitch x t) := by
  have hd := hx.execution.solution_stitch i _
    (right_mem_Icc.mpr (τ.strict i.lt_succ_self).le)
  have hl := hd.continuousWithinAt.mono Ico_subset_Icc_self
  intro t ht
  have hv := (hx.solution_hold i).safe_of_cbf_Ico hl hs hn hi hr t ht
  exact ⟨hv, hlo, hv⟩

/-- The same construction for (4.25) gives a physical HOCBF witness
even at the switch. This does not certify the new command. -/
theorem high_feasible_of_hold_Ico {α : ℕ → ℝ → ℝ} {n : ℕ}
    (hx : IsHeldExecution τ S u x) (i : ℕ)
    (hlo : lo ∈ S.inputs)
    (hi : 0 ≤ S.highFeasibilityBarrier b α n lo (τ.stitch x (τ.tick i)))
    (hs : ContDiff ℝ 1 (S.highFeasibilityBarrier b α n lo))
    (hn : ∀ r : ℝ, r < 0 → αf r ≤ 0)
    (hr : ∀ t ∈ Ico (τ.tick i) (τ.tick (i + 1)),
      0 ≤ S.cbfValue (S.highFeasibilityBarrier b α n lo) αf (τ.stitch x t) (τ.hold u t)) :
    ∀ t ∈ Icc (τ.tick i) (τ.tick (i + 1)),
      0 ≤ S.highFeasibilityBarrier b α n lo (τ.stitch x t) ∧
      lo ∈ S.hocbfInputs (b ∘ Prod.snd) α (n + 1) (t, τ.stitch x t) := by
  simp only [ControlAffineSystem.hocbfInputs_eq_safeInputs_last]
  exact hx.feasible_of_hold_Ico i hlo hi hs hn hr

end SafeAutonomyCBF.SampledData.IsHeldExecution
