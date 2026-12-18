module

public import ILeanSafeAutonomyCBF.Dynamics.RelativeDegree

set_option linter.style.header false

/-!
# The three global bounds in Section 4.1

The ranges are sets of real values, not sets of maximizing inputs. All
order arguments for real extrema use explicit boundedness and witnesses.
Closed domains alone need not give finite bounds.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.ControlAffineSystem

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Values of the negated input term over all admissible state-input pairs. -/
def penaltyLoads (S : ControlAffineSystem E U) (c : E → ℝ) (m : ℕ) (X : Set E) : Set ℝ :=
  {r | ∃ x ∈ X, ∃ u ∈ S.inputs, -S.lieG (S.iteratedLieF c (m - 1)) x u = r}

/-- Values of the unweighted drift term on the state domain. -/
def penaltyDrifts (S : ControlAffineSystem E U) (c : E → ℝ) (m : ℕ) (X : Set E) : Set ℝ :=
  S.iteratedLieF c m '' X

/-- Section 4.1, lower bound on the input term. -/
def penaltyUmin (S : ControlAffineSystem E U) (c : E → ℝ) (m : ℕ) (X : Set E) : ℝ :=
  sInf (S.penaltyLoads c m X)

/-- Section 4.1, upper bound on the input term. -/
def penaltyUmax (S : ControlAffineSystem E U) (c : E → ℝ) (m : ℕ) (X : Set E) : ℝ :=
  sSup (S.penaltyLoads c m X)

/-- Section 4.1, lower bound on the drift term. -/
def penaltyFmin (S : ControlAffineSystem E U) (c : E → ℝ) (m : ℕ) (X : Set E) : ℝ :=
  sInf (S.penaltyDrifts c m X)

variable {S : ControlAffineSystem E U} {c : E → ℝ} {m : ℕ} {X : Set E} {x : E} {u : U}

/-- Two-sided input estimate from the proof of Theorem 4.1. -/
theorem penaltyLoad_bounds (hl : BddBelow (S.penaltyLoads c m X))
    (hu : BddAbove (S.penaltyLoads c m X)) (hx : x ∈ X) (hi : u ∈ S.inputs) :
    S.penaltyUmin c m X ≤ -S.lieG (S.iteratedLieF c (m - 1)) x u ∧
      -S.lieG (S.iteratedLieF c (m - 1)) x u ≤ S.penaltyUmax c m X :=
  ⟨csInf_le hl ⟨x, hx, u, hi, rfl⟩, le_csSup hu ⟨x, hx, u, hi, rfl⟩⟩

/-- The global comparison separates *all* loads from *all* drifts,
including those at different states. The lower input bound plays no role. -/
theorem penaltyUmax_le_Fmin_iff (hX : X.Nonempty) (hi : S.inputs.Nonempty)
    (hu : BddAbove (S.penaltyLoads c m X)) (hf : BddBelow (S.penaltyDrifts c m X)) :
    S.penaltyUmax c m X ≤ S.penaltyFmin c m X ↔
      ∀ x ∈ X, ∀ u ∈ S.inputs, ∀ y ∈ X,
        -S.lieG (S.iteratedLieF c (m - 1)) x u ≤ S.iteratedLieF c m y := by
  constructor
  · intro h x hx u hu' y hy
    exact (le_csSup hu ⟨x, hx, u, hu', rfl⟩).trans
      (h.trans (csInf_le hf (mem_image_of_mem _ hy)))
  · intro h
    obtain ⟨x, hx⟩ := hX
    obtain ⟨u, hu'⟩ := hi
    refine csSup_le ⟨_, x, hx, u, hu', rfl⟩ ?_
    rintro _ ⟨z, hz, w, hw, rfl⟩
    refine le_csInf ⟨_, x, hx, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact h z hz w hw y hy

end SafeAutonomyCBF.ControlAffineSystem
