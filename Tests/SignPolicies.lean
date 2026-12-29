module

import all Tests.SignPlant
import all Tests.SignBounds
import all Tests.SignBand
import ILeanSafeAutonomyCBF.EventDriven.SignSafety
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The very same reset, command, model and full robust bound yield two
different well-defined common clocks. Check the physical residual at both cuts. -/

open Set SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven
open Counterexamples.RestartSign SignBoundsTests

namespace SignPolicyTests

noncomputable section

def keep : Set Bool := {j | j = true}
def agents (_ : Unit) := neighbor 1
def retained := watchCols keep (pieceAt 3).egoColumn
def guarded (j : Bool) := SignBand.signal 1 ((pieceAt 2).egoColumn j) 1

theorem selective : FirstAfter (seven (ego 1) agents retained 1) 1 3 := by
  have eq : seven (ego 1) agents retained 1 = (pieceAt 3).monitor.Hit := by
    funext t
    rw [split_monitor, seven_eq_race]
    have silent : ¬ switches retained 1 t := by
      rintro ⟨⟨j, hj⟩, h⟩
      change j = true at hj
      subst j
      apply h
      change Real.sign ((pieceAt 3).egoColumn true t) = Real.sign ((pieceAt 3).egoColumn true 1)
      rw [(pair_columns 3 t).2, (pair_columns 3 1).2]
    simp [race, silent, agents]
  rw [eq]
  exact first_contact

theorem empty : FirstAfter (seven (ego 1) agents (watchCols ∅ col) 1) 1 3 := by
  rw [seven_empty]
  have h := first_six 1
  rw [show (1 : ℝ) + 2 = 3 by norm_num] at h
  simpa only [FirstAfter, race, agents, exists_const, or_comm] using h

theorem edge : FirstAfter (seven (ego 1) agents guarded 1) 1 2 := by
  have g0 : guarded false = SignBandTests.guard 1 := by
    rw [guarded, show (pieceAt 2).egoColumn false = SignBandTests.c from
      funext fun t ↦ (pair_columns 2 t).1]
    rfl
  have g1 (t : ℝ) : guarded true t = 1 := by
    norm_num [guarded, SignBand.signal, (pair_columns 2 _).2]
  refine ⟨one_lt_two, .inr (.inr ⟨false, g0.symm ▸ SignBandTests.edge.2.1⟩), ?_⟩
  intro t ht
  obtain ⟨he, hn⟩ := inside (a := 1) (t := t) ⟨ht.1.le, by linarith [ht.2]⟩
  rintro (⟨_, h⟩ | h | ⟨j, h⟩)
  · exact hn.not_hit h
  · exact he.not_hit h
  cases j
  · rw [g0] at h
    exact SignBandTests.edge.2.2 t ht h
  · exact h (by rw [g1, g1])

def SafeTo (b : ℝ) : Prop := ∀ t ∈ Icc (1 : ℝ) b,
  0 ≤ g (p t) ∧ 0 ≤ rate (field A) g (p t) 0 + g (p t)

theorem cut {J : Type} {c : J → ℝ → ℝ} {b : ℝ}
    (hit : FirstAfter (seven (ego 1) agents c 1) 1 b) : SafeTo b := by
  have h := watched_hold (F := fun _ : Unit ↦ field A) (g := fun _ ↦ g)
    (x := x) (y := fun _ ↦ y) (u := 0) (M := ego 1) (B := agents)
    (fun _ ↦ pieceAt b) (fun _ ↦ controlled b) (fun _ ↦ split_monitor b)
    hit (fun _ ↦ initial)
  exact fun t ht ↦ h t ht ()

theorem compared : SafeTo 3 ∧ SafeTo 2 := ⟨cut selective, cut edge⟩

end

end SignPolicyTests
