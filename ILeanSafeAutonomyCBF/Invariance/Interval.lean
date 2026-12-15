module

public import ILeanSafeAutonomyCBF.Invariance.Basic

set_option linter.style.header false

/-! # Forward invariance on closed intervals and time rays

Every solution on the specified domain is quantified. Restricting an
existing safe solution does not give invariance for new initial states.
-/

@[expose] public section

open Set

namespace SafeAutonomyCBF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Safety of every solution starting in `C` on the closed interval `[a,b]`. -/
def IsForwardInvariantOn (F : ℝ × E → E) (C : Set E) (a b : ℝ) : Prop :=
  ∀ x, IsSolutionOn F x (Icc a b) → x a ∈ C → ∀ t ∈ Icc a b, x t ∈ C

/-- Safety of every solution starting in `C` at time `a` on the entire ray. -/
def IsForwardInvariantFrom (F : ℝ × E → E) (C : Set E) (a : ℝ) : Prop :=
  ∀ x, IsSolutionFrom F x a → x a ∈ C → ∀ t ≥ a, x t ∈ C

variable {F : ℝ × E → E} {C : Set E} {a b c d : ℝ}

/-- The existing predicate is precisely the ray version at time zero. -/
theorem isForwardInvariantFrom_zero_iff :
    IsForwardInvariantFrom F C 0 ↔ IsForwardInvariant F C := Iff.rfl

/-- A degenerate interval only checks the initial state. -/
theorem isForwardInvariantOn_self (F : ℝ × E → E) (C : Set E) (a : ℝ) :
    IsForwardInvariantOn F C a a := by
  intro x _ hx t ht
  exact (le_antisymm ht.2 ht.1).symm ▸ hx

/-- Restrict a given solution together with its safety guarantee. -/
theorem IsForwardInvariantOn.restrict_solution (h : IsForwardInvariantOn F C a b)
    {x : ℝ → E} (hx : IsSolutionOn F x (Icc a b)) (ha : x a ∈ C)
    (hsub : Icc c d ⊆ Icc a b) :
    IsSolutionOn F x (Icc c d) ∧ ∀ t ∈ Icc c d, x t ∈ C :=
  ⟨hx.mono hsub, fun t ht ↦ h x hx ha t (hsub ht)⟩

/-- A solution of the same field on two consecutive intervals is safe throughout. -/
theorem IsForwardInvariantOn.trans (h₁ : IsForwardInvariantOn F C a b)
    (h₂ : IsForwardInvariantOn F C b c) (hab : a ≤ b) (hbc : b ≤ c) :
    IsForwardInvariantOn F C a c := by
  intro x hx ha t ht
  have hs := h₁ x (hx.mono (Icc_subset_Icc le_rfl hbc)) ha
  rcases le_total t b with h | h
  · exact hs t ⟨ht.1, h⟩
  · exact h₂ x (hx.mono (Icc_subset_Icc hab le_rfl)) (hs b (right_mem_Icc.mpr hab))
      t ⟨h, ht.2⟩

/-- Restrict each ray solution to the interval ending at the queried time. -/
theorem isForwardInvariantFrom_of_forall_on (h : ∀ b ≥ a, IsForwardInvariantOn F C a b) :
    IsForwardInvariantFrom F C a := by
  intro x hx ha t ht
  exact h t ht x (IsSolutionOn.mono (T := Ici a) hx Icc_subset_Ici_self)
    ha t (right_mem_Icc.mpr ht)

/-- The converse holds when every safe-start interval solution extends to a ray. -/
theorem IsForwardInvariantFrom.on_of_extension (h : IsForwardInvariantFrom F C a)
    (extend : ∀ x, IsSolutionOn F x (Icc a b) → x a ∈ C →
      ∃ y, IsSolutionFrom F y a ∧ EqOn x y (Icc a b)) :
    IsForwardInvariantOn F C a b := by
  intro x hx ha t ht
  obtain ⟨y, hy, heq⟩ := extend x hx ha
  rw [heq ht]
  exact h y hy (heq (left_mem_Icc.mpr (ht.1.trans ht.2)) ▸ ha) t ht.1

end SafeAutonomyCBF
