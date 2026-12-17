module

public import ILeanSafeAutonomyCBF.Dynamics.Continuation
public import ILeanSafeAutonomyCBF.Invariance.TimeVarying

set_option linter.style.header false

/-!
# Safety with a solution from the specified state

Separate universal statements on closed intervals and on rays from
existence. Continuing a given solution restarts at its terminal state.
-/

@[expose] public section

open Set

namespace SafeAutonomyCBF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Safety of all solutions of the given field on one closed interval. -/
def IsTimeVaryingInvariantOn (F : ℝ × E → E) (C : ℝ → Set E) (a d : ℝ) : Prop :=
  ∀ x, IsSolutionOn F x (Icc a d) → x a ∈ C a → ∀ t ∈ Icc a d, x t ∈ C t

variable {F : ℝ × E → E} {C : ℝ → Set E} {a d : ℝ} {z : E} {x : ℝ → E}

/-- Compatibility with the existing interval predicate for a fixed set. -/
theorem isTimeVaryingInvariantOn_const_iff {S : Set E} :
    IsTimeVaryingInvariantOn F (fun _ ↦ S) a d ↔ IsForwardInvariantOn F S a d := Iff.rfl

/-- Universal safety on finite intervals restricts to every existing ray. -/
theorem isTimeVaryingInvariantFrom_of_forall_on (h : ∀ d ≥ a, IsTimeVaryingInvariantOn F C a d) :
    IsTimeVaryingInvariantFrom F C a := by
  intro u hu ha t ht
  exact h t ht u (isSolutionFrom_iff_forall_on.mp hu t ht) ha t (right_mem_Icc.mpr ht)

/-- Supply existence at the requested time and state, not just somewhere in C. -/
theorem IsTimeVaryingInvariantFrom.exists_safe_solution (h : IsTimeVaryingInvariantFrom F C a)
    (hex : HasSolutionFrom F a z) (hz : z ∈ C a) :
    ∃ y, IsSolutionFrom F y a ∧ y a = z ∧ ∀ t ≥ a, y t ∈ C t := by
  obtain ⟨y, hy, he⟩ := hex
  exact ⟨y, hy, he, h y hy (he.symm ▸ hz)⟩

/-- Safe continuation retaining every point of the supplied prefix. No
uniqueness is needed, but the restart must be available at x d. -/
theorem IsTimeVaryingInvariantFrom.exists_safe_extension (h : IsTimeVaryingInvariantFrom F C a)
    (had : a ≤ d) (hx : IsSolutionOn F x (Icc a d)) (ha : x a ∈ C a)
    (hend : HasSolutionFrom F d (x d)) :
    ∃ y, IsSolutionFrom F y a ∧ EqOn x y (Icc a d) ∧ ∀ t ≥ a, y t ∈ C t := by
  obtain ⟨y, hy, he⟩ := (hx.exists_extension_iff had).mpr hend
  exact ⟨y, hy, he, h y hy (he (left_mem_Icc.mpr had) ▸ ha)⟩

/-- For the converse implication, only endpoints of safe-start prefixes
need to admit a restart. They are not assumed safe in advance. -/
theorem IsTimeVaryingInvariantFrom.on_of_restart (h : IsTimeVaryingInvariantFrom F C a)
    (had : a ≤ d)
    (hr : ∀ x, IsSolutionOn F x (Icc a d) → x a ∈ C a → HasSolutionFrom F d (x d)) :
    IsTimeVaryingInvariantOn F C a d := by
  intro u hu ha t ht
  obtain ⟨y, _, he, hs⟩ := h.exists_safe_extension had hu ha (hr u hu ha)
  rw [he ht]
  exact hs t ht.1

/-- Completeness at every restart time makes the two universal assertions
equivalent. Completeness at the initial time alone is not used as a restart. -/
theorem isTimeVaryingInvariantFrom_iff_forall_on_of_complete
    (hc : ∀ d ≥ a, IsForwardCompleteFrom F d) :
    IsTimeVaryingInvariantFrom F C a ↔ ∀ d ≥ a, IsTimeVaryingInvariantOn F C a d :=
  ⟨fun h d hd ↦ h.on_of_restart hd (fun u _ _ ↦ hc d hd (u d)),
    isTimeVaryingInvariantFrom_of_forall_on⟩

end SafeAutonomyCBF
