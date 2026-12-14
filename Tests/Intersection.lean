module

import ILeanSafeAutonomyCBF

/-! # Intersection lemmas exposed through the library root -/

open Set SafeAutonomyCBF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ × E → E}

example {A B : Set E} (hA : IsForwardInvariant F A) (hB : IsForwardInvariant F B) :
    IsForwardInvariant F (A ∩ B) :=
  hA.inter hB

example {ι : Type*} {C : ι → Set E} (h : ∀ i, IsForwardInvariant F (C i)) :
    IsForwardInvariant F (⋂ i, C i) :=
  IsForwardInvariant.iInter h

example (C : Empty → Set E) : IsForwardInvariant F (⋂ i, C i) :=
  IsForwardInvariant.iInter (fun i ↦ nomatch i)
