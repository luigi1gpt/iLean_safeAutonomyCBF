module

import ILeanSafeAutonomyCBF
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sampled activation with one auxiliary row

An independent discrete model. The physical decision is bounded by one
at the current tick and by two in the certificate. The auxiliary hard
row is ν ≥ 0, and the soft row is ν ≤ δ. The zero-cost optimizer at
weight one sees the row x (x−1)². A competitor can add x to this row.
-/

open Set SafeAutonomyCBF.PACBF

namespace IntegralDemo.PACBFSampled

noncomputable section

abbrev Cmd := Choice (ℝ × ℝ) 1

def B : Set (ℝ × ℝ) := Icc 0 2 ×ˢ Ici 0
def aux (w : ℝ × ℝ) (_ : Fin 1) := w.2

def Q (_ : ℕ) (x : ℝ) : Program (ℝ × ℝ) 1 where
  domain := Icc 0 1 ×ˢ Ici 0
  offset w := x * (x * (x - 2) + w.1)
  slope := x
  soft := aux
  cost z := z.1.1 ^ 2 + z.1.2 ^ 2 + (z.2.1 - 1) ^ 2 + z.2.2 0 ^ 2

def best : Cmd := ((0, 0), 1, 0)

theorem subset (i : ℕ) (x : ℝ) : (Q i x).domain ⊆ B :=
  fun _ h ↦ ⟨⟨h.1.1, h.1.2.trans (by norm_num : (1 : ℝ) ≤ 2)⟩, h.2⟩

theorem row (i : ℕ) (x : ℝ) (w : ℝ × ℝ) :
    (Q i x).offset w + best.2.1 * (Q i x).slope = x * ((x - 1) ^ 2 + w.1) := by
  dsimp [Q, best]
  ring

theorem optimal (i : ℕ) (x : ℝ) (hx : 0 ≤ x) : (Q i x).IsOptimal best := by
  refine ⟨⟨⟨left_mem_Icc.mpr zero_le_one, le_rfl⟩, zero_le_one, ?_, fun _ ↦ le_rfl⟩, ?_⟩
  · rw [row]
    exact mul_nonneg hx (add_nonneg (sq_nonneg _) le_rfl)
  · intro w _
    norm_num [Q, best]
    positivity

/-- At x = 1 the selected input gives equality. Even a competitor in
the current box, with the same auxiliary row tight, has positive value. -/
theorem distinct :
    (Q 1 1).Active aux best ∧ ¬(Q 1 1).SupActive B aux best := by
  refine ⟨⟨(optimal 1 1 zero_le_one).1, ?_, fun _ ↦ rfl⟩, ?_⟩
  · rw [row]
    norm_num [best]
  · intro h
    have hu := (((Q 1 1).supActive_iff (subset 1 1) aux best).mp h).2
      (1, 0) ⟨⟨zero_le_one, by norm_num⟩, le_rfl⟩
    rw [row] at hu
    norm_num at hu

theorem simultaneous : (Q 2 0).SupActive B aux best := by
  rw [(Q 2 0).supActive_iff (subset 2 0)]
  refine ⟨⟨(optimal 2 0 le_rfl).1, ?_, fun _ ↦ rfl⟩, fun w _ ↦ ?_⟩
  all_goals rw [row]; norm_num

/-- The main supremum is still zero, but a positive auxiliary command
does not meet the auxiliary equality. -/
theorem auxiliary_slack :
    let w : Cmd := ((0, 1), 1, fun _ ↦ 1)
    (Q 2 0).Feasible w ∧ ¬(Q 2 0).SupActive B aux w := by
  intro w
  refine ⟨⟨⟨left_mem_Icc.mpr zero_le_one, zero_le_one⟩, zero_le_one, ?_, fun _ ↦ le_rfl⟩,
    fun h ↦ one_ne_zero (h.2.2 0)⟩
  norm_num [Q, w]

def step (_ : ℕ) (x : ℝ) (w : Cmd) (y : ℝ) : Prop := y = max (x - 1) 0 + w.1.1
def path (i : ℕ) : ℝ := max (2 - i) 0

theorem run (i : ℕ) :
    (Q i (path i)).IsOptimal best ∧ step i (path i) best (path (i + 1)) := by
  refine ⟨optimal i _ (le_max_right _ _), ?_⟩
  simp only [step, path, best, add_zero, Nat.cast_add, Nat.cast_one]
  rcases le_total (2 - (i : ℝ)) 0 with h | h
  · rw [max_eq_right h, max_eq_right (show 2 - ((i : ℝ) + 1) ≤ 0 by linarith)]
    norm_num
  · rw [max_eq_left h, show 2 - ((i : ℝ) + 1) = 2 - (i : ℝ) - 1 by ring]

theorem first_hits :
    FirstSampleActive (fun k ↦ (Q k (path k)).Active aux best) 1 ∧
    FirstSampleActive (fun k ↦ (Q k (path k)).SupActive B aux best) 2 := by
  have h₀ : ¬(Q 0 (path 0)).Active aux best := by
    intro h
    have hrow := h.2.1
    rw [row] at hrow
    norm_num [path, best] at hrow
  have h₁ : path 1 = 1 := by norm_num [path]
  have h₂ : path 2 = 0 := by norm_num [path]
  rw [firstSampleActive_iff, firstSampleActive_iff]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simpa only [h₁] using distinct.1
  · intro j hj
    obtain rfl : j = 0 := by omega
    exact h₀
  · simpa only [h₂] using simultaneous
  · intro j hj
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact fun h ↦ h₀ (h.active (subset _ _))
    · simpa only [h₁] using distinct.2

/-- Every optimal successor stays in the nonnegative half-line. -/
theorem all_depths (N k : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    Program.Recursive Q step N k x := by
  apply (Program.recursive_iff_exists_invariant Q step).mpr
  refine ⟨fun _ ↦ Ici 0, hx, ?_, ?_, ?_, ?_⟩
  · exact fun i _ y hy ↦ (Q i y).isFeasible_iff.mp ⟨best, (optimal i y hy).1⟩
  · exact fun i _ y hy ↦ ⟨best, optimal i y hy⟩
  · exact fun _ _ _ _ _ _ ↦ ⟨_, rfl⟩
  · rintro i _ y _ w hw u rfl
    exact add_nonneg (le_max_right _ _) hw.1.1.1.1

/-- Removing the lower saturation changes the successor, even at a
simultaneously active optimum of the same frozen program. -/
def uncapped (_ : ℕ) (x : ℝ) (w : Cmd) (y : ℝ) : Prop := y = x - 1 + w.1.1

theorem failing_transition :
    (Q 2 0).SupActive B aux best ∧ (Q 2 0).IsOptimal best ∧
    uncapped 2 0 best (-1) ∧ ¬Program.Recursive Q uncapped 1 2 0 := by
  have hs : uncapped 2 0 best (-1) := by norm_num [uncapped, best]
  refine ⟨simultaneous, optimal _ _ le_rfl, hs, fun h ↦ ?_⟩
  obtain ⟨w, hw, hbad⟩ :=
    (((Program.recursive_one_iff Q uncapped).mp h).2 best (optimal _ _ le_rfl)).2 _ hs
  have hu : 0 ≤ w.1 := hw.1.1
  change -1 * (-1 * (-1 - 2) + w.1) ≥ 0 ∨ 0 < (-1 : ℝ) at hbad
  rcases hbad with hbad | hbad <;> linarith

end

end IntegralDemo.PACBFSampled
