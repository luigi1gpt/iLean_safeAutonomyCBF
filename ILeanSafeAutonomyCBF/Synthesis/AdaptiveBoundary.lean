module

public import ILeanSafeAutonomyCBF.Synthesis.AdaptiveComparison
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-! # Physical input projections at a zero terminal multiplier coefficient

The terminal multiplier enters only the principal inequality. In contrast,
a cap on the dynamic auxiliary input changes the joint domain. All statements
concern feasibility of a frozen program and leave its objective unchanged.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.AdaptiveComparison

variable {U V : Type*} {n : ℕ} {G : Set ℝ}

section Terminal

variable (P : PACBF.Program (U × V) n)

/-- At a zero coefficient the only condition on the terminal multiplier
is the availability of at least one permitted nonnegative value. -/
theorem zero_slope_iff (u : U) (hs : P.slope = 0) :
    u ∈ penaltyCommands P G ↔
      (∃ p ∈ G, 0 ≤ p) ∧ ∃ ν, (u, ν) ∈ P.domain ∧ 0 ≤ P.offset (u, ν) := by
  constructor
  · rintro ⟨ν, p, _, hp, hd, hp₀, hr, _⟩
    exact ⟨⟨p, hp, hp₀⟩, ν, hd, by simpa [hs] using hr⟩
  · rintro ⟨⟨p, hp, hp₀⟩, ν, hd, hr⟩
    exact ⟨ν, p, P.soft (u, ν), hp, hd, hp₀, by simpa [hs], fun _ ↦ le_rfl⟩

/-- A nonnegative upper budget, a singleton positive multiplier, or any
other such set gives the same projection as unrestricted choice. -/
theorem zero_slope_eq (hs : P.slope = 0) (hg : ∃ p ∈ G, 0 ≤ p) :
    penaltyCommands P G = penaltyCommands P univ := by
  ext u
  rw [zero_slope_iff P u hs, zero_slope_iff P u hs]
  exact ⟨fun h ↦ ⟨⟨0, mem_univ _, le_rfl⟩, h.2⟩, fun h ↦ ⟨hg, h.2⟩⟩

end Terminal

variable (P : PACBF.Program (ℝ × ℝ) n) {l h L a c M b : ℝ}

/-- An engineering constraint on the auxiliary input of the frozen problem.
The physical input, terminal multiplier, soft rows and cost retain their roles. -/
def auxCap (M : ℝ) : PACBF.Program (ℝ × ℝ) n :=
  { P with domain := {w ∈ P.domain | w.2 ≤ M} }

/-- Relaxing the upper bound preserves witnesses, even away from the boundary. -/
theorem auxCap_mono {N : ℝ} (hm : M ≤ N) :
    penaltyCommands (auxCap P M) G ⊆ penaltyCommands (auxCap P N) G := by
  rintro u ⟨ν, p, δ, hp, ⟨hd, hm'⟩, hf⟩
  exact ⟨ν, p, δ, hp, ⟨hd, hm'.trans hm⟩, hf⟩

/-- The cap may already be inconsistent with the auxiliary domain. -/
theorem auxCap_empty (hd : ∀ u ν, (u, ν) ∈ P.domain → L ≤ ν) (hm : M < L) :
    penaltyCommands (auxCap P M) G = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro u ⟨ν, _, _, _, ⟨hu, hv⟩, _⟩
  exact hm.not_ge ((hd u ν hu).trans hv)

/-- A positive coefficient on the unbounded auxiliary input can cover the
entire box even when the coefficient on the terminal multiplier vanishes. -/
theorem zero_slope_full (hs : P.slope = 0)
    (hd : ∀ u ν, (u, ν) ∈ P.domain ↔ u ∈ Icc l h ∧ L ≤ ν)
    (ho : ∀ u ν, P.offset (u, ν) = u - a + c * ν)
    (hc : 0 < c) (hg : ∃ p ∈ G, 0 ≤ p) :
    penaltyCommands P G = Icc l h := by
  ext u
  rw [zero_slope_iff P u hs]
  constructor
  · rintro ⟨_, ν, hu, _⟩
    exact ((hd u ν).mp hu).1
  · intro hu
    let ν := max L ((a - u) / c)
    refine ⟨hg, ν, (hd u ν).mpr ⟨hu, le_max_left _ _⟩, ?_⟩
    have hν : a - u ≤ ν * c := (div_le_iff₀ hc).mp (le_max_right _ _)
    rw [ho]
    linarith

/-- Exact projection for a nonnegative auxiliary coefficient. At fixed u
the cap itself is a best feasible witness for the principal inequality. -/
theorem auxCap_projection (hs : P.slope = 0)
    (hd : ∀ u ν, (u, ν) ∈ P.domain ↔ u ∈ Icc l h ∧ L ≤ ν)
    (ho : ∀ u ν, P.offset (u, ν) = u - a + c * ν)
    (hc : 0 ≤ c) (hg : ∃ p ∈ G, 0 ≤ p) (hm : L ≤ M) :
    penaltyCommands (auxCap P M) G = cut l h (a - c * M) := by
  ext u
  rw [zero_slope_iff (auxCap P M) u hs]
  constructor
  · rintro ⟨_, ν, ⟨hu, hv⟩, hrow⟩
    obtain ⟨⟨hl, hh⟩, _⟩ := (hd u ν).mp hu
    change 0 ≤ P.offset (u, ν) at hrow
    rw [ho] at hrow
    exact ⟨max_le hl (by linarith [mul_le_mul_of_nonneg_left (show ν ≤ M from hv) hc]), hh⟩
  · rintro ⟨hlo, hhi⟩
    obtain ⟨hl, ht⟩ := max_le_iff.mp hlo
    refine ⟨hg, M, ⟨(hd u M).mpr ⟨⟨hl, hhi⟩, hm⟩, le_rfl⟩, ?_⟩
    change 0 ≤ P.offset (u, M)
    rw [ho]
    linarith

variable {A R : Set ℝ}

/-- Compare the capped projection with a nonempty reference interval
strictly narrower than the box. The capped projection may itself be empty. -/
theorem auxCap_compare (hp : A = cut l h (a - c * M)) (hr : R = Icc b h)
    (hl : l < b) (hb : b ≤ h) (hc : 0 < c) :
    (A ⊂ R ↔ M < (a - b) / c) ∧ (A = R ↔ M = (a - b) / c) ∧
    (R ⊂ A ↔ (a - b) / c < M) := by
  have hR : R = cut l h b := by rw [hr, cut, max_eq_right hl.le]
  rw [hp, hR, cut_strict_iff, cut_eq_iff, cut_strict_iff, max_eq_right hl.le,
    lt_div_iff₀ hc, eq_div_iff hc.ne', div_lt_iff₀ hc]
  refine ⟨?_, ?_, ?_⟩
  · rw [lt_max_iff]
    exact ⟨fun h ↦ by linarith [h.2.resolve_left hl.not_gt], fun ht ↦ ⟨hb, Or.inr (by linarith)⟩⟩
  · constructor
    · rintro (he | ⟨_, hlt⟩)
      · rcases le_total l (a - c * M) with hle | hle
        · rw [max_eq_right hle] at he
          linarith
        · rw [max_eq_left hle] at he
          exact False.elim (hl.ne he)
      · exact False.elim (hb.not_gt hlt)
    · intro he
      left
      rw [show a - c * M = b by linarith, max_eq_right hl.le]
  · rw [max_lt_iff]
    exact ⟨fun ht ↦ by linarith [ht.2.2], fun ht ↦
      ⟨max_le (hl.le.trans hb) (by linarith), hl, by linarith⟩⟩

/-- Covering the full physical box can require a larger cap than matching
the reference interval. Nonemptiness of the physical box is essential. -/
theorem auxCap_full_iff (hp : A = cut l h (a - c * M)) (hl : l ≤ h) (hc : 0 < c) :
    A = Icc l h ↔ (a - l) / c ≤ M := by
  rw [hp, div_le_iff₀ hc]
  constructor
  · intro he
    have hmem : l ∈ cut l h (a - c * M) := he.symm ▸ left_mem_Icc.mpr hl
    linarith [(max_le_iff.mp hmem.1).2]
  · intro hm
    rw [cut, max_eq_left (by linarith : a - c * M ≤ l)]

end SafeAutonomyCBF.AdaptiveComparison
