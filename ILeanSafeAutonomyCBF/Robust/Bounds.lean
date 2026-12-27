module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option linter.style.header false

/-!
# Signed input bounds for (7.15)–(7.16)

The endpoints bound the coefficient of each held input. The sign of the
input determines its worst endpoint. A linear formulation allows the input
to be chosen together with the auxiliary variables.
-/

@[expose] public noncomputable section

namespace SafeAutonomyCBF.Robust

/-- The contribution from one input channel in (7.15). -/
def signedTerm (l h u : ℝ) : ℝ := (if 0 ≤ u then l else h) * u

theorem signedTerm_zero (l h : ℝ) : signedTerm l h 0 = 0 := by
  rw [signedTerm, mul_zero]

/-- The coefficient may change sign within its interval. -/
theorem signedTerm_le {l h g u : ℝ} (hl : l ≤ g) (hh : g ≤ h) :
    signedTerm l h u ≤ g * u := by
  unfold signedTerm
  split
  · exact mul_le_mul_of_nonneg_right hl ‹_›
  · exact mul_le_mul_of_nonpos_right hh (le_of_not_ge ‹_›)

/-- The worst product is the smaller of the two affine terms in the input. -/
theorem signedTerm_eq_min {l h u : ℝ} (hlh : l ≤ h) :
    signedTerm l h u = min (l * u) (h * u) := by
  refine le_antisymm (le_min (signedTerm_le le_rfl hlh) (signedTerm_le hlh le_rfl)) ?_
  unfold signedTerm
  split
  · exact min_le_left _ _
  · exact min_le_right _ _

variable {ι : Type*} [Fintype ι]

/-- In (7.16), the scalar term collects the bounds independent of the control. -/
def robustRow (a : ℝ) (l h u : ι → ℝ) : ℝ :=
  a + ∑ i, signedTerm (l i) (h i) (u i)

/-- Each coefficient can be bounded separately without assuming the extremizers coincide. -/
theorem robustRow_le {a b : ℝ} {l h g u : ι → ℝ} (hab : a ≤ b)
    (hl : ∀ i, l i ≤ g i) (hh : ∀ i, g i ≤ h i) :
    robustRow a l h u ≤ b + ∑ i, g i * u i :=
  add_le_add hab (Finset.sum_le_sum fun i _ ↦ signedTerm_le (hl i) (hh i))

/-- A linear description for fixed bounds. Each auxiliary variable is capped
by both endpoint products and carries no cost in an equivalent optimization. -/
def lift (a : ℝ) (l h u r : ι → ℝ) : Prop :=
  (∀ i, r i ≤ l i * u i ∧ r i ≤ h i * u i) ∧ 0 ≤ a + ∑ i, r i

/-- Eliminating the auxiliary variables recovers the exact feasible input set.
The solver need not predict a sign pattern. -/
theorem robustRow_nonneg_iff {a : ℝ} {l h u : ι → ℝ} (hlh : ∀ i, l i ≤ h i) :
    0 ≤ robustRow a l h u ↔ ∃ r, lift a l h u r := by
  constructor
  · intro hr
    exact ⟨fun i ↦ signedTerm (l i) (h i) (u i), fun i ↦
      ⟨signedTerm_le le_rfl (hlh i), signedTerm_le (hlh i) le_rfl⟩, hr⟩
  · rintro ⟨r, bounds, hr⟩
    refine hr.trans (add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_))
    rw [signedTerm_eq_min (hlh i)]
    exact le_min (bounds i).1 (bounds i).2

/-- Exact robustness against the full product of intervals. When coefficients
are coupled by a common state, this product can strictly enlarge their range. -/
theorem robustRow_nonneg_iff_forall {a : ℝ} {l h u : ι → ℝ} (hlh : ∀ i, l i ≤ h i) :
    0 ≤ robustRow a l h u ↔ ∀ g : ι → ℝ, (∀ i, l i ≤ g i) → (∀ i, g i ≤ h i) →
      0 ≤ a + ∑ i, g i * u i := by
  constructor
  · exact fun hr _ hl hh ↦ hr.trans (robustRow_le le_rfl hl hh)
  · intro hall
    apply hall (fun i ↦ if 0 ≤ u i then l i else h i)
    · intro i
      split
      · exact le_rfl
      · exact hlh i
    · intro i
      split
      · exact hlh i
      · exact le_rfl

end SafeAutonomyCBF.Robust
