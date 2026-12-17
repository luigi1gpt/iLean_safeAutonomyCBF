module

import Examples.DirectChannels
import all Tests.DirectChannels

/-! # Attainment and direct channels in Definition 3.5

Separate what follows from the attained maximum alone from what needs
positive auxiliary orders. Neither test assumes a nonempty label type.
-/

open Set SafeAutonomyCBF

namespace ChannelMaximumTests

section

variable {E U Z N V κ ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup N] [NormedSpace ℝ N]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype κ] [Fintype ι]
  {S : ControlAffineSystem E U} {D : Set E} {b : E → ℝ}
  {dirs : κ ⊕ ι → U} {m : ℕ} {a : ℝ}

/-- Only the channel family and membership part of the maximum are needed. -/
theorem attained (h : S.IsIHOCBF Z N V b D dirs m a) :
    Nonempty (κ ⊕ ι) ∧ D.Nonempty ∧ 0 < m := by
  obtain ⟨_, _, _, family, hmax, _⟩ := h
  obtain ⟨j, _⟩ := hmax.1
  exact ⟨⟨j⟩, (family j).nonempty, family.order_pos hmax.1⟩

theorem preserving_attained (h : S.IsChannelPreservingIHOCBF Z N V b D dirs m a) :
    Nonempty (κ ⊕ ι) ∧ D.Nonempty ∧ 0 < m :=
  attained h.toIsIHOCBF

/-- With no labels either version fails, even on a nonempty state domain. -/
theorem empty_total [IsEmpty κ] [IsEmpty ι] :
    (¬ S.IsIHOCBF Z N V b D dirs m a) ∧
    (¬ S.IsChannelPreservingIHOCBF Z N V b D dirs m a) := by
  have hn : ¬ Nonempty (κ ⊕ ι) := fun ⟨j⟩ ↦ isEmptyElim j
  exact ⟨fun h ↦ hn (attained h).1, fun h ↦ hn (preserving_attained h).1⟩

/-- Integrated labels alone make the sum nonempty, but cannot attain the
maximum under the positive auxiliary-depth condition. -/
theorem no_direct [IsEmpty κ] :
    (¬ S.IsIHOCBF Z N V b D dirs m a) ∧
    (¬ S.IsChannelPreservingIHOCBF Z N V b D dirs m a) := by
  have hn : ¬ S.IsIHOCBF Z N V b D dirs m a := by
    intro h
    obtain ⟨j, _⟩ := h.exists_direct_channel
    exact isEmptyElim j
  exact ⟨hn, fun h ↦ hn h.toIsIHOCBF⟩

end

open Examples.IntegralBarrier Examples.DirectChannels

/-- Both direct axes have order two. The third channel has order one. -/
theorem mixed (a : ℝ) :
    (∃ j : Bool, sys.HasChannelDegreeOn Prod.fst univ (dirs (.inl j)) 2) ∧
    sys.HasChannelDegreeOn Prod.fst univ (dirs (.inr ())) 1 :=
  ⟨(standard a).toIsIHOCBF.exists_direct_channel, channels (.inr ())⟩

/-- Attainment in the original plant is compatible with the failed simultaneous
reconstruction in the one-dimensional decision model from P1-02. -/
theorem attainment_without_preservation (a : ℝ) :
    (∃ j : Bool, sys.HasChannelDegreeOn Prod.fst univ (dirs (.inl j)) 2) ∧
    ¬ sys.IsChannelPreservingIHOCBF ℝ ℝ ℝ Prod.fst univ dirs 2 a := by
  obtain ⟨h, hn⟩ := ChannelPreservationTests.strict a
  exact ⟨h.exists_direct_channel, hn⟩

end ChannelMaximumTests
