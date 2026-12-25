module

public import ILeanSafeAutonomyCBF.Adaptive.RelaxationGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-! # Exact physical projection of two second-order inequalities

The actuator box is imposed before projecting. Auxiliary controls are
unbounded unless an extra interval is supplied explicitly. The resulting
test concerns a single instant, independently of trajectory existence.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.RACBF.Gap

variable (k₁ k₂ j₁ j₂ ra ρ σ b s r q : ℝ)

/-- Maximum allowed physical acceleration, including unequal auxiliary gains. -/
def cap :=
  (k₁ + k₂) * (s - ρ) + k₁ * k₂ * b - σ - j₁ * j₂ * ra +
    (j₁ + j₂ - k₁ - k₂) * q + (j₁ * j₂ - k₁ * k₂) * r

/-- For implementation limits, all four scalar bounds must overlap. -/
theorem bounded_iff (a l h : ℝ) :
    (∃ ν ∈ Icc l h, 0 ≤ aux j₁ j₂ ra r q ν ∧ 0 ≤ main k₁ k₂ ρ σ b s r q a ν) ↔
      max l (-aux j₁ j₂ ra r q 0) ≤ min h (main k₁ k₂ ρ σ b s r q a 0) := by
  constructor
  · rintro ⟨ν, hν, ha, hm⟩
    apply le_trans (b := ν)
    · exact max_le hν.1 (by unfold aux at *; linarith)
    · exact le_min hν.2 (by unfold main at *; linarith)
  · intro hh
    refine ⟨max l (-aux j₁ j₂ ra r q 0), ⟨le_max_left _ _, hh.trans (min_le_left _ _)⟩, ?_, ?_⟩
    · have := le_max_right l (-aux j₁ j₂ ra r q 0)
      unfold aux at *
      linarith
    · have := hh.trans (min_le_right _ _)
      unfold main at *
      linarith

/-- The auxiliary lower endpoint realizes every feasible physical acceleration. -/
theorem exists_iff (a : ℝ) :
    (∃ ν, 0 ≤ aux j₁ j₂ ra r q ν ∧ 0 ≤ main k₁ k₂ ρ σ b s r q a ν) ↔
      a ≤ cap k₁ k₂ j₁ j₂ ra ρ σ b s r q := by
  unfold aux main cap
  constructor
  · rintro ⟨ν, hν, hm⟩
    linarith
  · intro h
    exact ⟨-((j₁ + j₂) * q + j₁ * j₂ * (r-ra)), by linarith, by linarith⟩

/-- For monotone force-to-acceleration laws it suffices to check maximal braking. -/
theorem box_iff (lo hi : ℝ) {acc : ℝ → ℝ} (ha : Monotone acc) :
    (∃ u ∈ Icc lo hi, ∃ ν, 0 ≤ aux j₁ j₂ ra r q ν ∧
      0 ≤ main k₁ k₂ ρ σ b s r q (acc u) ν) ↔
      lo ≤ hi ∧ acc lo ≤ cap k₁ k₂ j₁ j₂ ra ρ σ b s r q := by
  simp_rw [exists_iff]
  exact ⟨fun ⟨_, hu, hm⟩ ↦ ⟨hu.1.trans hu.2, (ha hu.1).trans hm⟩,
    fun h ↦ ⟨lo, left_mem_Icc.mpr h.1, h.2⟩⟩

/-- Matched gains remove both auxiliary states. The reserve remains. -/
theorem matched :
    cap k₁ k₂ k₁ k₂ ra ρ σ b s r q = (k₁ + k₂) * (s - ρ) + k₁ * k₂ * (b - ra) - σ := by
  unfold cap
  ring

/-- The unshifted robust HOCBF threshold for the same gains and uncertainty. -/
def ceiling := (k₁ + k₂) * (s - ρ) + k₁ * k₂ * b - σ

/-- A reserve and a tightening consume additive acceleration margins. -/
theorem loss :
    cap k₁ k₂ k₁ k₂ ra ρ σ b s r q =
      ceiling k₁ k₂ 0 0 b s - (k₁ * k₂ * ra + σ + (k₁ + k₂) * ρ) := by
  rw [matched]
  unfold ceiling
  ring

variable {U : Type*} (D : Set U) (acc : U → ℝ)

/-- Nonnegative reserve loss never enlarges the matched-gain input projection. -/
theorem subset (h : 0 ≤ k₁ * k₂ * ra) :
    {u ∈ D | acc u ≤ cap k₁ k₂ k₁ k₂ ra ρ σ b s r q} ⊆
      {u ∈ D | acc u ≤ ceiling k₁ k₂ ρ σ b s} := by
  intro u hu
  refine ⟨hu.1, hu.2.trans ?_⟩
  rw [matched]
  unfold ceiling
  linarith

/-- Strictness needs an actual physical command inside the lost band. -/
theorem strict_iff (h : 0 ≤ k₁ * k₂ * ra) :
    {u ∈ D | acc u ≤ cap k₁ k₂ k₁ k₂ ra ρ σ b s r q} ⊂
      {u ∈ D | acc u ≤ ceiling k₁ k₂ ρ σ b s} ↔
    ∃ u ∈ D, acc u ∈ Ioc (ceiling k₁ k₂ ρ σ b s - k₁ * k₂ * ra) (ceiling k₁ k₂ ρ σ b s) := by
  rw [show cap k₁ k₂ k₁ k₂ ra ρ σ b s r q = ceiling k₁ k₂ ρ σ b s - k₁ * k₂ * ra by
    rw [matched]; unfold ceiling; ring]
  constructor
  · intro hs
    obtain ⟨u, ⟨hu, hhi⟩, hn⟩ := Set.exists_of_ssubset hs
    exact ⟨u, hu, lt_of_not_ge (fun hl ↦ hn ⟨hu, hl⟩), hhi⟩
  · rintro ⟨u, hu, hl, hh⟩
    exact ⟨fun _ hx ↦ ⟨hx.1, hx.2.trans (sub_le_self _ h)⟩,
      fun hs ↦ (not_le.mpr hl) (hs ⟨hu, hh⟩).2⟩

end SafeAutonomyCBF.RACBF.Gap
