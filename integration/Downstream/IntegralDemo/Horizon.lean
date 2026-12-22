module

import IntegralDemo.Model
import all IntegralDemo.ParameterSearch
import all IntegralDemo.CertifiedRegion
import all IntegralDemo.AugmentedQP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Section 5.2.6. Sixty decisions on the downstream integrator

The search trial has one decision. We use the same plant, objective,
classifier and one-second clock to check longer windows. A positive
label can coexist with no motion towards the target x ≥ 1.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.Learning
open IntegralDemo.ParameterSearch IntegralDemo.CertifiedRegion IntegralDemo.AugmentedQP

namespace IntegralDemo.Horizon

noncomputable section

private theorem zero_feasible (p t : ℝ) : (O.problem p (t, 0)).Feasible (0, 0) := by
  have hf := (Online.augmented_feasible_iff.mp (kept p).1.1).1
  obtain ⟨hu, _, hδ⟩ := Online.feasible_iff.mp hf
  exact Online.feasible_iff.mpr ⟨hu, fun _ ↦ (row p t).ge, hδ⟩

/-- At every sample the minimum cost is zero, which forces the input to vanish. -/
theorem stationary (p : ℝ) : O.Stationary p none 0 (0, 0) where
  field := zero_add (0 : ℝ)
  optimal i := by
    refine ⟨zero_feasible p _, fun z _ ↦ ?_⟩
    apply (kept p).2.trans_le
    change 0 ≤ ‖z.1‖ ^ 2 + 1 * z.2 ^ 2
    rw [one_mul]
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  forced i z hz := by
    have hc := (hz.2 _ (zero_feasible p (O.τ.tick i))).trans_eq (kept p).2
    change ‖z.1‖ ^ 2 + 1 * z.2 ^ 2 ≤ 0 at hc
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖z.1‖, sq_nonneg z.2]))

theorem augmented (p : ℝ) : O.Stationary p (some C) 0 (0, 0) :=
  (stationary p).augment joint_zero

/-- Reuse the same physical trial in both problems, including the last hold. -/
theorem retained (p : ℝ) (n : ℕ) :
    O.Window p none 0 (trial p) n ∧ O.Window p (some C) 0 (trial p) n := by
  have w : O.Window p none 0 (trial p) n := (stationary p).window n
  exact ⟨w, w.retained_iff.mpr (fun _ _ ↦ joint_zero)⟩

theorem sixty (p : ℝ) :
    O.feedbackLabel p 60 none 0 1 60 ∧ O.feedbackLabel p 60 (some C) 0 1 60 :=
  ⟨(stationary p).label (by decide), (augmented p).label (by decide)⟩

/-- Every admissible optimal replay stays at zero, including between ticks. -/
theorem fixed (p : ℝ) (r : Trial ℝ ℝ)
    (h : O.Window p none 0 r 60 ∨ O.Window p (some C) 0 r 60) :
    ∀ t ∈ Icc (O.τ.tick 0) (O.τ.tick 60), r.x t = 0 :=
  h.elim (stationary p).fixed (augmented p).fixed

/-- The pre-hit progress premise with a 1/30 decrease of squared distance
would force a hit in sixty steps, contradicting the stationary replay. -/
theorem no_progress {p : ℝ} {r : Trial ℝ ℝ} (h : O.Window p (some C) 0 r 60) :
    ¬ ∀ i < 60, r.x (O.τ.tick i) ∉ Ici 1 →
      (1 - r.x (O.τ.tick (i + 1))) ^ 2 + 1 / 30 ≤ (1 - r.x (O.τ.tick i)) ^ 2 := by
  intro hs
  obtain ⟨i, hi, hit⟩ := h.hits_of_progress (D := Ici 1) (V := fun x ↦ (1 - x) ^ 2)
    (δ := 1 / 30) (by norm_num) (by norm_num) (sq_nonneg _) hs
  rw [fixed p r (.inr h) _ ⟨O.τ.strict.monotone (Nat.zero_le i), O.τ.strict.monotone hi⟩] at hit
  exact one_pos.not_ge hit

end
end IntegralDemo.Horizon
