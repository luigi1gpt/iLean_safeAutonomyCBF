module

public import ILeanSafeAutonomyCBF.SampledData.Coverage
public import ILeanSafeAutonomyCBF.Synthesis.HeldSafety

set_option linter.style.header false

/-! # Projecting an actual held execution on its covered time set

Membership in the joint region gives pointwise inequalities. Coverage also
places each observation on a real piece of both projected trajectories.
The state at a switch is shared, while the direct decision is the new one.
-/

public section

open Set

namespace SafeAutonomyCBF.SampledData.IsHeldExecution

variable {E U Z N V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {S : ControlAffineSystem E U} {W : IntegralExtension S Z N V ι}
  {τ : Schedule} {v : ℕ → N × V} {y : ℕ → ℝ → E × Z}
  {g : E → ℝ} {α : ℕ → ℝ → ℝ} {m : ℕ} {I : Set ℝ} {t : ℝ}

/-- Both projected equations hold on the active half-open interval
containing the requested time. No two-sided derivative at a jump is used. -/
theorem solution_project_on (hx : IsHeldExecution τ W.system v y)
    (hcov : τ.Covers I) (ht : t ∈ I) :
    let J := Ico (τ.tick (τ.index t)) (τ.tick (τ.index t + 1))
    t ∈ J ∧
    IsSolutionOn (S.closedLoop (fun p ↦ W.R (τ.hold v p.1).1 + W.J (τ.stitch y p.1).2))
      (fun s ↦ (τ.stitch y s).1) J ∧
    IsSolutionOn (W.aux.closedLoop (fun p ↦ (τ.hold v p.1).2))
      (fun s ↦ (τ.stitch y s).2) J :=
  ⟨hcov.mem_active ht, hx.solution_hold_project (τ.index t)⟩

/-- At a switch the last state of the preceding piece combines with
the next direct decision to determine the physical input. -/
theorem project_at_switch (hx : IsHeldExecution τ W.system v y) (n : ℕ) :
    let s := τ.tick (n + 1)
    τ.stitch y s = y n s ∧ τ.hold v s = v (n + 1) ∧
    W.R (τ.hold v s).1 + W.J (τ.stitch y s).2 = W.R (v (n + 1)).1 + W.J (y n s).2 := by
  have hy := hx.execution.stitch_eq (n := n)
    (right_mem_Icc.mpr (τ.strict n.lt_succ_self).le)
  have hv := τ.hold_tick v (n + 1)
  exact ⟨hy, hv, by rw [hy, hv]⟩

/-- For each target time, certify the active piece as well as output safety
and legality of the actual reconstructed input. -/
theorem project_safe_on (hx : IsHeldExecution τ W.system v y) (hcov : τ.Covers I)
    (hm : 0 < m) (hp : ∀ j, 0 < W.bounds.order j)
    (hjoint : ∀ s ∈ I, τ.stitch y s ∈ W.jointRegion g α m s) :
    ∀ s ∈ I, s ∈ Ico (τ.tick (τ.index s)) (τ.tick (τ.index s + 1)) ∧
      (τ.stitch y s).1 ∈ safeSet g ∧
      W.R (τ.hold v s).1 + W.J (τ.stitch y s).2 ∈ S.inputs :=
  fun s hs ↦ ⟨hcov.mem_active hs, hx.project_safe hm hp hjoint s hs⟩

end SafeAutonomyCBF.SampledData.IsHeldExecution
