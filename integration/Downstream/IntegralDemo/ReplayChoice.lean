module

import ILeanSafeAutonomyCBF
import all IntegralDemo.ParameterSearch
import all IntegralDemo.CertifiedRegion
import all IntegralDemo.Horizon

/-! # Unique feedback records for the downstream integrator

Use the public replay API with unrestricted optimizer choices. The two
stationary certificates supply both a real hold and uniqueness of the
physical input at each reachable decision.
-/

open SafeAutonomyCBF.Learning
open IntegralDemo.ParameterSearch IntegralDemo.CertifiedRegion

namespace IntegralDemo.ReplayChoice

noncomputable section

variable {p : ℝ} {old : Option (StateClassifier ℝ Unit)}

private theorem inputs (h : O.Stationary p old 0 (0, 0)) (n : ℕ) :
    O.UniqueReplayInputs p n old 0 Online.anyInput := by
  intro i _ r hr y z w hz _ hw _
  have hy : y = 0 := h.fixed hr.toWindow _ ⟨O.τ.strict.monotone (Nat.zero_le i), le_rfl⟩
  rw [hy] at hz hw
  exact (h.forced i z hz).trans (h.forced i w hw).symm

private theorem advance (h : O.Stationary p old 0 (0, 0)) (n : ℕ) :
    O.CanAdvance p n old 0 Online.anyInput := by
  intro i _ r hr y Q _
  have hy : y = 0 := h.fixed hr.toWindow _ ⟨O.τ.strict.monotone (Nat.zero_le i), le_rfl⟩
  refine ⟨(0, 0), ?_, trivial, fun _ ↦ 0, hy.symm, (h.window (i + 1)).ode i (Nat.lt_succ_self i)⟩
  change (O.feedbackProblem p old (O.τ.tick i, y)).IsOptimal (0, 0)
  rw [hy]
  exact h.optimal i

/-- Every positive depth has exactly one sign and query count. -/
theorem unique (h : O.Stationary p old 0 (0, 0)) {n : ℕ} (hn : 0 < n) :
    ∃! out : ℤ × ℕ, O.feedbackLabel p n old 0 out.1 out.2 := by
  obtain ⟨out, ho, hu⟩ := (advance h n).existsUnique (inputs h n) hn
  exact ⟨out, ho.feedbackLabel, fun z hz ↦ hu z (Online.replayLabel_any_iff.mpr hz)⟩

theorem sixty_unique (p : ℝ) :
    (∃! out : ℤ × ℕ, O.feedbackLabel p 60 none 0 out.1 out.2) ∧
    (∃! out : ℤ × ℕ, O.feedbackLabel p 60 (some C) 0 out.1 out.2) :=
  ⟨unique (Horizon.stationary p) (by decide), unique (Horizon.augmented p) (by decide)⟩

/-- Even an independently recorded trial must agree with the known witness. -/
theorem sixty_result {ℓ : ℤ} {q : ℕ}
    (a : O.feedbackLabel p 60 none 0 ℓ q ∨ O.feedbackLabel p 60 (some C) 0 ℓ q) :
    ℓ = 1 ∧ q = 60 := by
  rcases a with a | a
  · exact Online.feedbackLabel_unique (inputs (Horizon.stationary p) 60) a (Horizon.sixty p).1
  · exact Online.feedbackLabel_unique (inputs (Horizon.augmented p) 60) a (Horizon.sixty p).2

end
end IntegralDemo.ReplayChoice
