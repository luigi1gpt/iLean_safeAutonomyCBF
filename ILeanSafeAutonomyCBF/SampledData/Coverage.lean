module

public import ILeanSafeAutonomyCBF.SampledData.Schedule

set_option linter.style.header false

/-! # What a sampling schedule covers

Closed pieces certify the dynamics up to their right endpoints. Decisions use
half-open pieces. The clock has a next tick after every tick, even if the
ticks accumulate, so both descriptions cover exactly the same times.
-/

public section

open Set

namespace SafeAutonomyCBF.SampledData.Schedule

variable {τ : Schedule} {I : Set ℝ} {t : ℝ}

/-- A covered instant belongs to the actual piece selected by the clock.
At a right endpoint the following piece is active. -/
theorem Covers.mem_active (h : τ.Covers I) (ht : t ∈ I) :
    t ∈ Ico (τ.tick (τ.index t)) (τ.tick (τ.index t + 1)) := by
  obtain ⟨n, hn⟩ := h t ht
  rcases hn.2.eq_or_lt with he | hl
  · subst t
    have hs : τ.tick (n + 1) ∈ Ico (τ.tick (n + 1)) (τ.tick (n + 1 + 1)) :=
      ⟨le_rfl, τ.strict (n + 1).lt_succ_self⟩
    rw [τ.index_eq hs]
    exact hs
  · have hs : t ∈ Ico (τ.tick n) (τ.tick (n + 1)) := ⟨hn.1, hl⟩
    rw [τ.index_eq hs]
    exact hs

/-- Coverage of an arbitrary target is equivalent to a unique active
piece at every requested instant. No divergent-clock hypothesis is needed. -/
theorem covers_iff_unique_active :
    τ.Covers I ↔ ∀ t ∈ I, ∃! n, t ∈ Ico (τ.tick n) (τ.tick (n + 1)) := by
  constructor
  · exact fun h s hs ↦ ⟨τ.index s, h.mem_active hs, fun _ hn ↦ (τ.index_eq hn).symm⟩
  · intro h s hs
    obtain ⟨n, hn, _⟩ := h s hs
    exact ⟨n, Ico_subset_Icc_self hn⟩

/-- Off-piece extensions of traces cannot affect a covered observation. -/
theorem Covers.stitch_eqOn {E : Type*} (h : τ.Covers I) {x y : ℕ → ℝ → E}
    (he : ∀ n, EqOn (x n) (y n) (Icc (τ.tick n) (τ.tick (n + 1)))) :
    EqOn (τ.stitch x) (τ.stitch y) I :=
  fun _ ht ↦ he _ (Ico_subset_Icc_self (h.mem_active ht))

/-- Even for scalar traces, independence of all off-piece extensions
characterizes coverage. This is about readings, without ODE assumptions. -/
theorem covers_iff_stitch_eqOn :
    τ.Covers I ↔ ∀ x y : ℕ → ℝ → ℝ,
      (∀ n, EqOn (x n) (y n) (Icc (τ.tick n) (τ.tick (n + 1)))) →
      EqOn (τ.stitch x) (τ.stitch y) I := by
  refine ⟨fun h _ _ he ↦ h.stitch_eqOn he, ?_⟩
  intro h s hs
  by_contra hn
  have he := h (fun _ _ ↦ 0) (fun _ r ↦ if r = s then 1 else 0) (by
    intro n r hr
    exact (ite_eq_right (show r ≠ s from fun he ↦ hn ⟨n, he ▸ hr⟩)).symm) hs
  simp [stitch] at he

end SafeAutonomyCBF.SampledData.Schedule
