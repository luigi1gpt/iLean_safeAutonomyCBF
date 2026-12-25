module

public import ILeanSafeAutonomyCBF.Adaptive.WeightedChain
public import ILeanSafeAutonomyCBF.Adaptive.WeightSelection
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-! # A first-order hybrid suggested by §6.3.2

This is a project extension. Only the row for b − r carries the adjustable
penalty p. The reserve r has its own fixed linear gain k. The scalar db is
the physical output rate at the proposed command, and ν is the reserve rate.
Projection uses unrestricted ν. Physical input bounds apply separately.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.AdaptiveComparison.Hybrid

/-- Simultaneous rows with a nonnegative penalty on the gap. -/
def Rows (k b r db p ν : ℝ) : Prop :=
  0 ≤ p ∧ 0 ≤ db - ν + p * (b - r) ∧ 0 ≤ ν + k * r

variable {k b r db p M : ℝ}

/-- Projection at fixed penalty. Taking ν = −kr saturates the reserve row. -/
theorem project_iff : (∃ ν, Rows k b r db p ν) ↔
    0 ≤ p ∧ 0 ≤ db + k * r + p * (b - r) := by
  constructor
  · rintro ⟨ν, hp, hm, ha⟩
    exact ⟨hp, by linarith⟩
  · rintro ⟨hp, h⟩
    exact ⟨-(k * r), hp, by linarith, by linarith⟩

/-- With equal linear gains the projected first-order RACBF row is independent
of the reserve. The executed auxiliary command must still satisfy both rows. -/
theorem equal_gains_iff (hk : 0 ≤ k) :
    (∃ ν, Rows k b r db k ν) ↔ 0 ≤ db + k * b := by
  rw [project_iff, and_iff_right hk, mul_sub]
  constructor <;> intro h <;> linarith

/-- Holding r at zero recovers exactly the first-order PACBF row. -/
theorem zero_reserve_iff :
    Rows k b 0 db p 0 ↔ 0 ≤ p ∧ 0 ≤ db + p * b := by
  simp [Rows]

private theorem id_gain : ClassKOn id (Ici (0 : ℝ)) :=
  ⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩, strictMono_id.strictMonoOn _, rfl⟩

/-- At b = r the multiplier disappears, even when b itself is positive. -/
theorem free_iff (hr : r ≤ b) :
    (∃ p ν, Rows k b r db p ν) ↔ r < b ∨ 0 ≤ db + k * r := by
  simp_rw [project_iff]
  simpa only [id_eq, sub_pos] using
    PACBF.exists_weight_iff (v := db + k * r) id_gain (sub_nonneg.mpr hr)

/-- A cap M is an extra constraint. The best admissible penalty for
feasibility of the gap row is M itself when the gap is nonnegative. -/
theorem capped_iff (hr : r ≤ b) (hM : 0 ≤ M) :
    (∃ p ≤ M, ∃ ν, Rows k b r db p ν) ↔ 0 ≤ db + k * r + M * (b - r) := by
  simp_rw [project_iff]
  constructor
  · rintro ⟨p, hp, _, h⟩
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hr)))
  · exact fun h ↦ ⟨M, le_rfl, hM, h⟩

/-- Inclusion of all scalar rates admitted by the pure PACBF with the
same cap. Necessity tests the extremal rate −Mb, which a particular plant
or input box need not realize. -/
theorem capped_dominates_iff (hr : 0 ≤ r) (hb : r ≤ b) (hM : 0 ≤ M) :
    (∀ v : ℝ, 0 ≤ v + M * b → ∃ p ≤ M, ∃ ν, Rows k b r v p ν) ↔
      r = 0 ∨ M ≤ k := by
  simp_rw [capped_iff hb hM, mul_sub]
  constructor
  · intro h
    rcases hr.eq_or_lt with h0 | hpos
    · exact Or.inl h0.symm
    · right
      exact le_of_mul_le_mul_right (by linarith [h (-(M * b)) (by linarith)]) hpos
  · rintro (h0 | hle) v hv
    · rw [h0, mul_zero, mul_zero]
      linarith
    · linarith [mul_le_mul_of_nonneg_right hle hr]

/-- Both derivatives and both constraints refer to the same executed
signals on a closed interval. No continuity of the penalty is imposed. -/
structure Execution (k a d : ℝ) (b r db p ν : ℝ → ℝ) : Prop where
  gain : 0 ≤ k
  initial : 0 ≤ r a ∧ r a ≤ b a
  physical : ∀ t ∈ Icc a d, HasDerivWithinAt b (db t) (Icc a d) t
  reserve : ∀ t ∈ Icc a d, HasDerivWithinAt r (ν t) (Icc a d) t
  rows : ∀ t ∈ Icc a d, Rows k (b t) (r t) (db t) (p t) (ν t)

variable {a d : ℝ} {x z v w ν : ℝ → ℝ}

/-- Preservation of both inequalities along a given execution. -/
theorem safe_on (h : Execution k a d x z v w ν) :
    ∀ t ∈ Icc a d, 0 ≤ z t ∧ z t ≤ x t ∧ 0 ≤ x t := by
  have hz := PACBF.weighted_nonneg (α := id) (p := fun _ ↦ k)
    h.initial.1 h.reserve (fun _ hs ↦ hs.le) (fun _ _ ↦ h.gain)
    (fun t ht ↦ (h.rows t ht).2.2)
  have hg := PACBF.weighted_nonneg (α := id) (p := w) (y := fun t ↦ x t - z t)
    (dy := fun t ↦ v t - ν t) (sub_nonneg.mpr h.initial.2)
    (fun t ht ↦ (h.physical t ht).sub (h.reserve t ht)) (fun _ hs ↦ hs.le)
    (fun t ht ↦ (h.rows t ht).1) (fun t ht ↦ (h.rows t ht).2.1)
  intro t ht
  have hgap := sub_nonneg.mp (hg t ht)
  exact ⟨hz t ht, hgap, (hz t ht).trans hgap⟩

/-- A positive initial reserve already suffices for strict physical safety.
When it starts at zero, a finite penalty bound suffices instead. -/
theorem positive_on (h : Execution k a d x z v w ν) (hx : 0 < x a)
    (hb : z a = 0 → ∃ C : ℝ, ∀ t ∈ Icc a d, w t ≤ C) :
    ∀ t ∈ Icc a d, 0 < x t := by
  intro t ht
  obtain ⟨hz, hle, _⟩ := safe_on h t ht
  rcases h.initial.1.eq_or_lt with h0 | hp
  · have hg := PACBF.positive_on (p := w) (y := fun s ↦ x s - z s)
      (dy := fun s ↦ v s - ν s) (sub_pos.mpr (h0 ▸ hx : z a < x a))
      (fun s hs ↦ (h.physical s hs).sub (h.reserve s hs)) id_gain
      (fun s hs ↦ (h.rows s hs).1) (hb h0.symm)
      (fun s hs ↦ (h.rows s hs).2.1)
    exact hz.trans_lt (sub_pos.mp (hg t ht))
  · exact (PACBF.positive_on (p := fun _ ↦ k) hp h.reserve id_gain
      (fun _ _ ↦ h.gain) ⟨k, fun _ _ ↦ le_rfl⟩
      (fun s hs ↦ (h.rows s hs).2.2) t ht).trans_le hle

end SafeAutonomyCBF.AdaptiveComparison.Hybrid
