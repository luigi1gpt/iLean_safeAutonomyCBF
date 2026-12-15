module

public import ILeanSafeAutonomyCBF.OptimalControl.CBF
public import ILeanSafeAutonomyCBF.CBF.Interval

set_option linter.style.header false

/-! # Feasibility of the two trajectory problems in Section 2.5.1

This is a proof along an existing finite-interval solution. A class K witness
on nonnegative values alone says nothing about its extension to negative values.
The sign assumption below is satisfied, for example, by α(s) = s.
-/

public section

open Set

namespace SafeAutonomyCBF.OCP.CBFData

variable {E U ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {P : OCP E U ι} {D : P.CBFData}
  {x : ℝ → E} {u : ℝ → U} {δ : ℝ → ℝ}

/-- A feasible trajectory of (2.20) satisfies (2.18) under initial safety
and a sign-preserving extension of α. The slack does not enter this proof. -/
theorem Feasible.toOCP (h : D.Feasible x u δ) (h₀ : 0 ≤ P.b P.initial)
    (hα : ∀ r : ℝ, r < 0 → D.α r ≤ 0) : P.Feasible x u := by
  have hs : x 0 ∈ safeSet P.b := h.start.symm ▸ h₀
  exact ⟨h.toAdmissible, h.solution.safe_of_cbf P.smooth hα hs h.barrier⟩

/-- Problem-level implication, preserving the same witnesses for state and input. -/
theorem IsFeasible.toOCP (h : D.IsFeasible) (h₀ : 0 ≤ P.b P.initial)
    (hα : ∀ r : ℝ, r < 0 → D.α r ≤ 0) : P.IsFeasible := by
  obtain ⟨x, u, δ, hx⟩ := h
  exact ⟨x, u, hx.toOCP h₀ hα⟩

/-- Precisely which extra constraint remains after eliminating the free CLF slack?
It must hold on one entire feasible path, with that path's actual control. -/
theorem isFeasible_iff_exists_safe_path (h₀ : 0 ≤ P.b P.initial)
    (hα : ∀ r : ℝ, r < 0 → D.α r ≤ 0) :
    D.IsFeasible ↔ ∃ x u, P.Feasible x u ∧
      ∀ t ∈ Icc 0 P.T, 0 ≤ P.sys.cbfValue P.b D.α (x t) (u t) := by
  constructor
  · rintro ⟨x, u, δ, hx⟩
    exact ⟨x, u, hx.toOCP h₀ hα, hx.barrier⟩
  · rintro ⟨x, u, hx, hb⟩
    exact ⟨x, u, exists_slack_iff.mpr ⟨hx.toAdmissible, hb⟩⟩

end SafeAutonomyCBF.OCP.CBFData
