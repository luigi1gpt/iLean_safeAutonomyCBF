module

public import ILeanSafeAutonomyCBF.Invariance.Interval

set_option linter.style.header false

/-! # Forward invariance of time-dependent sets -/

@[expose] public section

open Set

namespace SafeAutonomyCBF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every solution on the ray starting in the initial set stays in the set at
the current time. Existence of solutions is a separate question. -/
def IsTimeVaryingInvariantFrom (F : ℝ × E → E) (C : ℝ → Set E) (a : ℝ) : Prop :=
  ∀ x, IsSolutionFrom F x a → x a ∈ C a → ∀ t ≥ a, x t ∈ C t

variable {F : ℝ × E → E} {C : ℝ → Set E} {a : ℝ}

/-- A constant family gives the fixed-set predicate at the same initial time. -/
theorem isTimeVaryingInvariantFrom_const_iff {S : Set E} :
    IsTimeVaryingInvariantFrom F (fun _ ↦ S) a ↔ IsForwardInvariantFrom F S a := Iff.rfl

/-- Intersect the sets pointwise for a common field and initial time. -/
theorem IsTimeVaryingInvariantFrom.inter {D : ℝ → Set E}
    (hC : IsTimeVaryingInvariantFrom F C a) (hD : IsTimeVaryingInvariantFrom F D a) :
    IsTimeVaryingInvariantFrom F (fun t ↦ C t ∩ D t) a := by
  intro x hx ha t ht
  exact ⟨hC x hx ha.1 t ht, hD x hx ha.2 t ht⟩

/-- This includes finite intersections and the empty family. Invariance of each
member is sufficient but need not follow from invariance of the intersection. -/
theorem IsTimeVaryingInvariantFrom.iInter {ι : Sort*} {S : ι → ℝ → Set E}
    (h : ∀ i, IsTimeVaryingInvariantFrom F (S i) a) :
    IsTimeVaryingInvariantFrom F (fun t ↦ ⋂ i, S i t) a := by
  intro x hx ha t ht
  exact mem_iInter.mpr fun i ↦ h i x hx (mem_iInter.mp ha i) t ht

/-- A closed set of times containing the start and locally persistent to the
right reaches the endpoint. Apply this on each prefix to obtain all times. -/
theorem mem_of_closed_of_right_local {P : ℝ → Prop} {a b : ℝ}
    (hab : a ≤ b) (ha : P a) (hc : IsClosed {t | t ∈ Icc a b ∧ P t})
    (hr : ∀ t ∈ Ico a b, P t → ∃ u ∈ Ioc t b, ∀ s ∈ Icc t u, P s) :
    P b := by
  have hcompact := isCompact_Icc.of_isClosed_subset hc (fun _ ht ↦ ht.1)
  obtain ⟨t, ⟨ht, hpt⟩, hlast⟩ := hcompact.exists_isGreatest
    ⟨a, left_mem_Icc.mpr hab, ha⟩
  rcases ht.2.eq_or_lt with he | hlt
  · exact he ▸ hpt
  · obtain ⟨u, hu, hpu⟩ := hr t ⟨ht.1, hlt⟩ hpt
    exact False.elim (hu.1.not_ge (hlast ⟨⟨ht.1.trans hu.1.le, hu.2⟩, hpu u
      (right_mem_Icc.mpr hu.1.le)⟩))

/-- If membership times are closed on each finite prefix, invariance is
equivalent to local persistence along solutions with the prescribed safe start. -/
theorem isTimeVaryingInvariantFrom_iff_right_local
    (hc : ∀ x, IsSolutionFrom F x a → x a ∈ C a → ∀ b ≥ a,
      IsClosed {t | t ∈ Icc a b ∧ x t ∈ C t}) :
    IsTimeVaryingInvariantFrom F C a ↔ ∀ x, IsSolutionFrom F x a → x a ∈ C a →
      ∀ t ≥ a, x t ∈ C t → ∃ u > t, ∀ s ∈ Icc t u, x s ∈ C s := by
  constructor
  · intro h x hx ha t ht _
    obtain ⟨u, hu⟩ := exists_gt t
    exact ⟨u, hu, fun s hs ↦ h x hx ha s (ht.trans hs.1)⟩
  · intro hr x hx ha b hab
    apply mem_of_closed_of_right_local (P := fun t ↦ x t ∈ C t) hab ha (hc x hx ha b hab)
    intro t ht hpt
    obtain ⟨u, hu, hpu⟩ := hr x hx ha t ht.1 hpt
    exact ⟨min u b, ⟨lt_min hu ht.2, min_le_right _ _⟩,
      fun s hs ↦ hpu s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩⟩

end SafeAutonomyCBF
