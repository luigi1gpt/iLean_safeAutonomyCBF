module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-! # One bounded scalar command for hard rows (8.24)–(8.26)

At a fixed time and state the slopes may have either sign or vanish.
Eliminating the common input gives division-free tests even for an infinite
family. The budget version separates the dependence on the disturbance bound.
-/

@[expose] public section

open Set

namespace SafeAutonomyCBF

private theorem pos_cut {a b u : ℝ} (ha : 0 < a) :
    -b / a ≤ u ↔ 0 ≤ a * u + b := by
  rw [div_le_iff₀ ha, mul_comm u, neg_le_iff_add_nonneg]

private theorem neg_cut {a b u : ℝ} (ha : a < 0) :
    u ≤ b / -a ↔ 0 ≤ a * u + b := by
  rw [le_div_iff₀ (neg_pos.mpr ha), mul_neg, mul_comm u, neg_le_iff_add_nonneg']

private theorem cuts_compatible {a b d e : ℝ} (ha : 0 < a) (hd : d < 0) :
    -b / a ≤ e / -d ↔ d * b ≤ a * e := by
  rw [div_le_div_iff₀ ha (neg_pos.mpr hd), neg_mul_neg, mul_comm b, mul_comm e]

variable {ι : Type*} {l h M : ℝ} {a b c : ι → ℝ}

/-- Test the interval, constant rows, best endpoints and all pairs of opposite
slopes. The witness is the supremum of the actuator floor and all lower cuts. -/
theorem scalar_intersection_iff :
    (∃ u ∈ Icc l h, ∀ i, 0 ≤ a i * u + b i) ↔
      l ≤ h ∧ (∀ i, a i = 0 → 0 ≤ b i) ∧
      (∀ i, 0 < a i → 0 ≤ a i * h + b i) ∧
      (∀ i, a i < 0 → 0 ≤ a i * l + b i) ∧
      ∀ i j, 0 < a i → a j < 0 → a j * b i ≤ a i * b j := by
  constructor
  · rintro ⟨u, ⟨hl, hu⟩, hr⟩
    exact ⟨hl.trans hu, fun i hi ↦ by simpa [hi] using hr i,
      fun i hi ↦ (pos_cut hi).mp (((pos_cut hi).mpr (hr i)).trans hu),
      fun i hi ↦ (neg_cut hi).mp (hl.trans ((neg_cut hi).mpr (hr i))),
      fun i j hi hj ↦ (cuts_compatible hi hj).mp
        (((pos_cut hi).mpr (hr i)).trans ((neg_cut hj).mpr (hr j)))⟩
  · rintro ⟨hlh, hz, hp, hn, hc⟩
    let L : Set ℝ := insert l {v | ∃ i, 0 < a i ∧ v = -b i / a i}
    have hmem : l ∈ L := Or.inl rfl
    have hupper : h ∈ upperBounds L := by
      rintro _ (rfl | ⟨i, hi, rfl⟩)
      · exact hlh
      · exact (pos_cut hi).mpr (hp i hi)
    refine ⟨sSup L, ⟨le_csSup ⟨h, hupper⟩ hmem, csSup_le ⟨l, hmem⟩ hupper⟩, fun i ↦ ?_⟩
    rcases lt_trichotomy (a i) 0 with hi | hi | hi
    · refine (neg_cut hi).mp (csSup_le ⟨l, hmem⟩ ?_)
      rintro _ (rfl | ⟨j, hj, rfl⟩)
      · exact (neg_cut hi).mpr (hn i hi)
      · exact (cuts_compatible hj hi).mpr (hc j i hj hi)
    · simpa [hi] using hz i hi
    · exact (pos_cut hi).mp (le_csSup ⟨h, hupper⟩ (Or.inr ⟨i, hi, rfl⟩))

/-- Exact budget inequalities for the tightened scalar rows. For nonnegative
loss factors the left coefficient of every opposed-pair test is nonnegative.
No division by it is needed, including when it vanishes. -/
theorem scalar_budget_iff :
    (∃ u ∈ Icc l h, ∀ i, c i * M ≤ a i * u + b i) ↔
      l ≤ h ∧ (∀ i, a i = 0 → c i * M ≤ b i) ∧
      (∀ i, 0 < a i → c i * M ≤ a i * h + b i) ∧
      (∀ i, a i < 0 → c i * M ≤ a i * l + b i) ∧
      ∀ i j, 0 < a i → a j < 0 →
        (a i * c j - a j * c i) * M ≤ a i * b j - a j * b i := by
  have hr (i : ι) (u : ℝ) : c i * M ≤ a i * u + b i ↔ 0 ≤ a i * u + (b i - c i * M) := by
    rw [← add_sub_assoc, sub_nonneg]
  simp only [hr, scalar_intersection_iff, sub_nonneg]
  refine and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right' ?_)))
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ ?_
  constructor <;> intro he <;> linarith only [he]

end SafeAutonomyCBF
