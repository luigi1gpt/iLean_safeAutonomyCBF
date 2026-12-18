module

public import ILeanSafeAutonomyCBF.Feasibility.Extrema
public import ILeanSafeAutonomyCBF.Feasibility.Penalty

set_option linter.style.header false

/-!
# Theorem 4.1 and Corollary 4.1 with nonnegative weights

One weight vector is chosen before quantifying over the weighted initial
region. The witnesses below actually work on the whole domain X. They do
not assert that a prescribed state stays in the region when gains change,
that two hard rows share an input, or that a closed loop is safe.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.ControlAffineSystem

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- One admissible input at each point in the weighted region satisfies
both the recursive row and the printed autonomous expression (3.8). -/
def PenaltyCompatibleOn (S : ControlAffineSystem E U) (c : E → ℝ)
    (α : ℕ → ℝ → ℝ) (m : ℕ) (X : Set E) (p : ℕ → ℝ) : Prop :=
  ∀ x ∈ X, ∀ t, x ∈ S.hocbfRegion (c ∘ Prod.snd) (penaltyGain p α) m t →
    ∃ u ∈ S.hocbfInputs (c ∘ Prod.snd) (penaltyGain p α) m (t, x),
      0 ≤ S.autonomousValue c (penaltyGain p α) m x u

variable {S : ControlAffineSystem E U} {c : E → ℝ} {m : ℕ} {X : Set E}
  {α : ℕ → ℝ → ℝ} {x : E} {u : U} {t : ℝ}

/-- The exact feasibility test for a given input at zero weight. -/
theorem zero_penalty_input_iff :
    (u ∈ S.hocbfInputs (c ∘ Prod.snd) (penaltyGain 0 α) m (t, x) ∧
      0 ≤ S.autonomousValue c (penaltyGain 0 α) m x u) ↔
      u ∈ S.inputs ∧ -S.lieG (S.iteratedLieF c (m - 1)) x u ≤ S.iteratedLieF c m x := by
  rw [mem_hocbfInputs_iff, hocbfValue_zero_penalty, autonomousValue_zero_penalty,
    neg_le_iff_add_nonneg, and_assoc, and_self]

/-- Theorem 4.1, stronger pointwise conclusion. At zero weight every
admissible input works, even outside the weighted initial region. -/
theorem zero_penalty_of_extrema (hd : S.HasRelativeDegreeOn c X m)
    (hu : BddAbove (S.penaltyLoads c m X)) (hf : BddBelow (S.penaltyDrifts c m X))
    (h : S.penaltyUmax c m X ≤ S.penaltyFmin c m X) (hx : x ∈ X) (hi : u ∈ S.inputs) :
    u ∈ S.hocbfInputs (c ∘ Prod.snd) (penaltyGain 0 α) m (t, x) ∧
      0 ≤ S.autonomousValue c (penaltyGain 0 α) m x u :=
  zero_penalty_input_iff.mpr
    ⟨hi, (penaltyUmax_le_Fmin_iff hd.nonempty ⟨_, hi⟩ hu hf).mp h x hx u hi x hx⟩

/-- Corollary 4.1 uses the zero input directly, without any assumption
on extreme values of the other admissible inputs. -/
theorem zero_penalty_of_zero_input (hi : (0 : U) ∈ S.inputs)
    (hf : 0 ≤ S.iteratedLieF c m x) :
    (0 : U) ∈ S.hocbfInputs (c ∘ Prod.snd) (penaltyGain 0 α) m (t, x) ∧
      0 ≤ S.autonomousValue c (penaltyGain 0 α) m x 0 :=
  zero_penalty_input_iff.mpr ⟨hi, by rwa [map_zero, neg_zero]⟩

/-- Theorem 4.1, existence reading of "small enough" with zero allowed.
The lower endpoint of the weight interval is essential in general. -/
theorem exists_nonneg_penalty_of_extrema (hd : S.HasRelativeDegreeOn c X m)
    (hi : S.inputs.Nonempty)
    (hu : BddAbove (S.penaltyLoads c m X)) (hf : BddBelow (S.penaltyDrifts c m X))
    (h : S.penaltyUmax c m X ≤ S.penaltyFmin c m X) (α : ℕ → ℝ → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℕ → ℝ, (∀ i < m, p i ∈ Ico 0 ε) ∧ S.PenaltyCompatibleOn c α m X p := by
  obtain ⟨u, hmem⟩ := hi
  exact ⟨0, fun _ _ ↦ ⟨le_rfl, hε⟩, fun _ hx _ _ ↦
    ⟨u, zero_penalty_of_extrema hd hu hf h hx hmem⟩⟩

/-- Corollary 4.1, existence with the same quantifier order as Theorem 4.1.
Zero is a single common input for all states, even on unbounded domains. -/
theorem exists_nonneg_penalty_of_zero_input (_hd : S.HasRelativeDegreeOn c X m)
    (hi : (0 : U) ∈ S.inputs) (hf : ∀ x ∈ X, 0 ≤ S.iteratedLieF c m x)
    (α : ℕ → ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℕ → ℝ, (∀ i < m, p i ∈ Ico 0 ε) ∧ S.PenaltyCompatibleOn c α m X p := by
  exact ⟨0, fun _ _ ↦ ⟨le_rfl, hε⟩, fun x hx _ _ ↦
    ⟨0, zero_penalty_of_zero_input hi (hf x hx)⟩⟩

end SafeAutonomyCBF.ControlAffineSystem
