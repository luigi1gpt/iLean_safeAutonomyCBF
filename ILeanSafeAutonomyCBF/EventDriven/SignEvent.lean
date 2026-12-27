module

public import ILeanSafeAutonomyCBF.EventDriven.Trigger
public import Mathlib.Basic.Real.Sign

set_option linter.style.header false

/-!
# Event 7 of §7.2.3

The sign of a scalar input coefficient is compared with its value at
the most recent update. Touching zero and acquiring the strictly opposite
sign have different first-occurrence properties. The coefficient itself
must use the two physical states and the model input column.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.EventDriven.SignEvent

/-- Compare the three values −1, 0, 1, including departure from zero. -/
def Changed (c : ℝ → ℝ) (a t : ℝ) : Prop := Real.sign (c t) ≠ Real.sign (c a)

/-- Strict reversal skips the intermediate value zero. -/
def Opposite (c : ℝ → ℝ) (a t : ℝ) : Prop := c a * c t < 0

/-- Closed guard for a coefficient initialized away from zero. -/
def Zero (c : ℝ → ℝ) (t : ℝ) : Prop := c t = 0

variable {c : ℝ → ℝ} {a b : ℝ}

/-- A zero changes the three-valued sign provided the initial value is nonzero. -/
theorem changed_of_zero (ha : c a ≠ 0) (hb : Zero c b) : Changed c a b := by
  unfold Changed
  rw [show c b = 0 from hb, Real.sign_zero]
  exact fun he ↦ ha (Real.sign_eq_zero_iff.mp he.symm)

/-- Every observed sign change has a zero witness at or before that time. -/
theorem zero_by_changed (hc : ContinuousOn c (Icc a b)) (ha : c a ≠ 0)
    (hab : a < b) (hb : Changed c a b) : ∃ t ∈ Ioc a b, Zero c t := by
  have witness : (0 : ℝ) ∈ c '' Icc a b := by
    rcases ha.lt_or_gt with h | h
    · apply intermediate_value_Icc hab.le hc
      exact ⟨h.le, le_of_not_gt fun hn ↦ hb ((Real.sign_of_neg hn).trans
        (Real.sign_of_neg h).symm)⟩
    · apply intermediate_value_Icc' hab.le hc
      exact ⟨le_of_not_gt fun hp ↦ hb ((Real.sign_of_pos hp).trans
        (Real.sign_of_pos h).symm), h.le⟩
  obtain ⟨t, ht, ht₀⟩ := witness
  exact ⟨t, ⟨ht.1.lt_of_ne (by rintro rfl; exact ha ht₀), ht.2⟩, ht₀⟩

/-- With nonzero initial coefficient the first sign change is exactly the
first zero, including tangency. -/
theorem first_iff_zero (hc : ContinuousOn c (Icc a b)) (ha : c a ≠ 0) :
    FirstAfter (Changed c a) a b ↔ FirstAfter (Zero c) a b := by
  constructor
  · intro h
    have hn : ∀ t ∈ Ioo a b, ¬ Zero c t :=
      fun t ht hz ↦ h.2.2 t ht (changed_of_zero ha hz)
    obtain ⟨t, ht, hz⟩ := zero_by_changed hc ha h.1 h.2.1
    rcases ht.2.eq_or_lt with rfl | hlt
    · exact ⟨h.1, hz, hn⟩
    · exact (hn t ⟨ht.1, hlt⟩ hz).elim
  · intro h
    refine ⟨h.1, changed_of_zero ha h.2.1, ?_⟩
    intro t ht he
    obtain ⟨s, hs, hz⟩ := zero_by_changed (hc.mono (Icc_subset_Icc le_rfl ht.2.le))
      ha ht.1 he
    exact h.2.2 s ⟨hs.1, hs.2.trans_lt ht.2⟩ hz

/-- Under the nonzero restart condition, either a unique first event occurs
or the original sign persists for the entire supplied future trace. -/
theorem first_or_forever (hc : ContinuousOn c (Ici a)) (ha : c a ≠ 0) :
    (∃! b, FirstAfter (Changed c a) a b) ∨ ∀ t ∈ Ici a, Real.sign (c t) = Real.sign (c a) := by
  by_cases h : ∃ t ∈ Ioi a, Zero c t
  · obtain ⟨t, ht, hz⟩ := h
    have closed : IsClosed {s ∈ Icc a t | c s = 0} :=
      isClosed_Icc.isClosed_eq (hc.mono Icc_subset_Ici_self) continuousOn_const
    have compact := isCompact_Icc.of_isClosed_subset closed (fun _ hs ↦ hs.1)
    obtain ⟨b, ⟨hb, hb₀⟩, hmin⟩ := compact.exists_isLeast ⟨t, ⟨le_of_lt ht, le_rfl⟩, hz⟩
    have hf : FirstAfter (Changed c a) a b := by
      apply (first_iff_zero (hc.mono Icc_subset_Ici_self) ha).mpr
      refine ⟨hb.1.lt_of_ne (by rintro rfl; exact ha hb₀), hb₀, ?_⟩
      intro s hs he
      exact hs.2.not_ge (hmin ⟨⟨hs.1.le, hs.2.le.trans hb.2⟩, he⟩)
    exact .inl ⟨b, hf, fun _ he ↦ he.unique hf⟩
  · right
    intro t ht
    by_contra hne
    have hlt : a < t := lt_of_le_of_ne ht (by rintro rfl; exact hne rfl)
    obtain ⟨s, hs, hz⟩ := zero_by_changed (hc.mono Icc_subset_Ici_self) ha hlt hne
    exact h ⟨s, hs.1, hz⟩

/-- For continuous traces strict reversal is an open condition. Whenever
it holds at a positive delay, it held at an earlier positive delay. -/
theorem not_first_opposite (hc : ContinuousOn c (Icc a b)) :
    ¬ FirstAfter (Opposite c a) a b := by
  intro h
  have hb : c a * c b < 0 := h.2.1
  obtain ⟨v, h₁, h₂⟩ := exists_between hb
  have cont : ContinuousOn (fun t ↦ c a * c t) (Icc a b) := continuousOn_const.mul hc
  obtain ⟨t, ht, he⟩ := intermediate_value_Ioo' h.1.le cont
    (show v ∈ Ioo (c a * c b) (c a * c a) from ⟨h₁, h₂.trans_le (mul_self_nonneg _)⟩)
  exact h.2.2 t ht (he.trans_lt h₂)

/-- Movement to zero must consume at least the available initial margin. -/
theorem dwell_le {η L : ℝ} (hη : η ≤ |c a|) (hL : 0 < L)
    (growth : ∀ t ∈ Icc a b, |c t - c a| ≤ L * (t - a))
    (hab : a ≤ b) (hb : Zero c b) : η / L ≤ b - a := by
  rw [div_le_iff₀ hL, mul_comm]
  have h := growth b ⟨hab, le_rfl⟩
  rw [show c b = 0 from hb, zero_sub, abs_neg] at h
  exact hη.trans h

end SafeAutonomyCBF.EventDriven.SignEvent
