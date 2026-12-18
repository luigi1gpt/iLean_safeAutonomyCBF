module

public import ILeanSafeAutonomyCBF.Feasibility.CertifiedHold
public import ILeanSafeAutonomyCBF.SampledData.IntervalSafety

set_option linter.style.header false

/-! # Connect specified certificates to actual zero-order holds

States agree at a switch. The applied input agrees with the command for
this piece only on the half-open interval. A local witness of the same
duration and input can also be used, by uniqueness of the held solution.
-/

public section

open Set

namespace SafeAutonomyCBF.SampledData

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  {S : ControlAffineSystem E U} {B : E → ℝ} {αf : ℝ → ℝ} {X : Set E}
  {τ : Schedule} {u : ℕ → U} {x : ℕ → ℝ → E} {I : Set ℝ}

/-- Certify the stitched solution on a specific closed interval by checking
the actual piece and its own command, including the left limit at the end. -/
theorem IsHeldExecution.certifiedHoldOn (hx : IsHeldExecution τ S u x) (n : ℕ)
    (hX : ∀ t ∈ Icc (τ.tick n) (τ.tick (n + 1)), x n t ∈ X)
    (hr : ∀ t ∈ Icc (τ.tick n) (τ.tick (n + 1)), 0 ≤ S.cbfValue B αf (x n t) (u n)) :
    S.IsCertifiedHoldOn B αf X (τ.tick n) (τ.tick (n + 1)) (u n) (τ.stitch x) := by
  refine ⟨τ.strict n.lt_succ_self, hx.inputs n, hx.execution.solution_stitch n,
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hx.execution.stitch_eq ht]
    exact hX t ht
  · rw [hx.execution.stitch_eq ht]
    exact hr t ht

/-- On the active half-open interval the legal input and the auxiliary row
refer to the held signal itself. The next sample has its own command. -/
theorem Schedule.hold_mem_of_certified {n : ℕ} {t : ℝ} {y : ℝ → E}
    (h : S.IsCertifiedHoldOn B αf X (τ.tick n) (τ.tick (n + 1)) (u n) y)
    (ht : t ∈ Ico (τ.tick n) (τ.tick (n + 1))) :
    τ.hold u t ∈ S.safeInputs B αf (y t) := by
  rw [τ.hold_eq u ht]
  exact ⟨h.input, h.row t (Ico_subset_Icc_self ht)⟩

/-- Local witnesses at the actual durations, initial states and inputs
propagate the domain and auxiliary level through all covered times.
No matching terminal states or divergence of the schedule is assumed. -/
theorem IsHeldExecution.along_of_aligned_holds (hx : IsHeldExecution τ S u x)
    (hcov : τ.Covers I) (hs : ContDiff ℝ 1 B) (hn : ∀ r : ℝ, r < 0 → αf r ≤ 0)
    (hX : x 0 (τ.tick 0) ∈ X) (hi : 0 ≤ B (x 0 (τ.tick 0)))
    (hstep : ∀ n, x n (τ.tick n) ∈ X → 0 ≤ B (x n (τ.tick n)) →
      ∃ w, S.IsCertifiedHoldOn B αf X 0 (τ.tick (n + 1) - τ.tick n) (u n) w ∧
        w 0 = x n (τ.tick n)) :
    ∀ t ∈ I, τ.stitch x t ∈ X ∧ 0 ≤ B (τ.stitch x t) := by
  apply hx.execution.safe_of_step (C := X ∩ safeSet B) hcov ⟨hX, hi⟩
  intro n h
  have hc := (ControlAffineSystem.isCertifiedHoldOn_iff_aligned
    (hx.execution.solution n)).mpr (hstep n h.1 h.2)
  exact hc.along hs hn h.2

end SafeAutonomyCBF.SampledData
