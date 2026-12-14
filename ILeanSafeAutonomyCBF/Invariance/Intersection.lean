module

public import ILeanSafeAutonomyCBF.Invariance.Basic

set_option linter.style.header false

/-! # Intersections of invariant sets for one fixed vector field -/

public section

open Set

namespace SafeAutonomyCBF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ × E → E}

/-- Both invariance proofs apply to the same solution of the same vector field. -/
theorem IsForwardInvariant.inter {A B : Set E}
    (hA : IsForwardInvariant F A) (hB : IsForwardInvariant F B) :
    IsForwardInvariant F (A ∩ B) := by
  intro x hx hz t ht
  exact ⟨hA x hx hz.1 t ht, hB x hx hz.2 t ht⟩

/-- An arbitrary intersection of forward invariant sets is forward invariant.
For an empty family this specializes to the whole state space. -/
theorem IsForwardInvariant.iInter {ι : Sort*} {C : ι → Set E}
    (h : ∀ i, IsForwardInvariant F (C i)) :
    IsForwardInvariant F (⋂ i, C i) := by
  intro x hx hz t ht
  exact mem_iInter.mpr fun i ↦ h i x hx (mem_iInter.mp hz i) t ht

end SafeAutonomyCBF
