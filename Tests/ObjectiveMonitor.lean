module

import all Tests.Counterexamples.ObjectiveReversal
import ILeanSafeAutonomyCBF.EventDriven.RobustRow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Common event data for the two objective comparisons in counterexample 159

All three radii are one. The search domain allows independent model, state-error
and velocity-error coordinates, even though the actual model is exact.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven
open Counterexamples.ObjectiveReversal

namespace ObjectiveMonitorTests

noncomputable section

def C : Cell ℝ Unit where
  c _ := ContinuousLinearMap.id ℝ ℝ
  X := univ
  center := Q.y
  w _ := 1
  v _ := 1
  s _ := 1
  b := P.b

def monitor (u : ℝ) : Monitor Unit :=
  observe C.c (field model) Q.model (path u) (path u) (command Q.dir (coord u)) 0 C.w C.v C.s

theorem traces (u t : ℝ) :
    (monitor u).e t () = 0 ∧ (monitor u).de t () = 0 ∧ (monitor u).shift t () = u * t := by
  simp [monitor, observe, C, stateError, errorRate, path, Q]

/-- Both commands stay strictly inside all three boxes even at the end of the hold. -/
theorem inside {u t : ℝ} (hu : u ∈ Icc (0 : ℝ) (1 / 2)) (ht : t ∈ Icc (0 : ℝ) 1) :
    (monitor u).Inside t := by
  obtain ⟨he, hd, hs⟩ := traces u t
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟩
    rw [he, abs_zero]
    exact zero_lt_one
  · rintro ⟨⟩
    rw [hd, abs_zero]
    exact zero_lt_one
  · rintro ⟨⟩
    rw [hs, abs_of_nonneg (mul_nonneg hu.1 ht.1)]
    change u * t < 1
    exact lt_of_le_of_lt (mul_le_of_le_one_right hu.1 ht.2) (hu.2.trans_lt (by norm_num))

theorem no_hit {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (1 / 2)) :
    ∀ t ∈ Icc (0 : ℝ) 1, ¬ (monitor u).Hit t :=
  fun _ ht ↦ (inside hu ht).not_hit

theorem both_no_hit :
    (∀ t ∈ Icc (0 : ℝ) P.T, ¬ (monitor (2 / 5)).Hit t) ∧
    (∀ t ∈ Icc (0 : ℝ) P.T, ¬ (monitor (1 / 2)).Hit t) :=
  ⟨no_hit (by norm_num), no_hit (by norm_num)⟩

def corner : ℝ × ℝ × ℝ := (-1, -1, -1)

theorem corner_mem : corner ∈ C.points := by
  norm_num [Cell.points, modelBox, corner, C, Q, P]

theorem slope (z : ℝ) : fderiv ℝ C.b z = ContinuousLinearMap.id ℝ ℝ :=
  ((hasFDerivAt_id (𝕜 := ℝ) z).add_const 10).fderiv

theorem noise (q : ℝ × ℝ × ℝ) : C.noise q = q.2.2 := by
  rw [Cell.noise, slope]
  rfl

/-- The same corner realizes every extreme in (7.12)–(7.15). -/
theorem extrema : Exact C Q.model id Q.dir Q.R := by
  have hf (q : ℝ × ℝ × ℝ) : C.drift model q = 0 := map_zero _
  have hg (q : ℝ × ℝ × ℝ) : C.col model 1 q = 1 := by
    rw [Cell.col, slope]
    rfl
  refine ⟨⟨⟨corner, corner_mem, hf _⟩, ?_⟩, ⟨⟨corner, corner_mem, ?_⟩, ?_⟩,
    ⟨⟨corner, corner_mem, noise _⟩, ?_⟩, fun _ ↦ ⟨⟨corner, corner_mem, hg _⟩, ?_⟩,
    fun _ ↦ ⟨⟨corner, corner_mem, hg _⟩, ?_⟩⟩
  · rintro _ ⟨q, _, rfl⟩
    exact (hf q).ge
  · norm_num [Cell.comparison, C, Q, P, corner]
  · rintro _ ⟨q, hq, rfl⟩
    have hy : 0 - 1 ≤ q.1 := (hq.1.2 ()).1
    have he : -1 ≤ q.2.1 := (abs_le.mp (hq.2.1 ())).1
    change 8 ≤ q.1 + q.2.1 + 10
    linarith
  · rintro _ ⟨q, hq, rfl⟩
    rw [noise]
    exact (abs_le.mp (hq.2.2.2 ())).1
  · rintro _ ⟨q, _, rfl⟩
    exact (hg q).ge
  · rintro _ ⟨q, _, rfl⟩
    exact (hg q).le

/-- Joint minimization of the three base terms also yields seven. -/
theorem joint_min : IsLeast (C.base Q.model id '' C.points) 7 := by
  have h : Q.R.f + Q.R.k + Q.R.d = 7 := by norm_num [Q]
  rw [← h]
  refine ⟨⟨corner, corner_mem, ?_⟩, ?_⟩
  · rw [Cell.base, noise]
    norm_num [Cell.drift, Cell.comparison, model, C, Q, P, corner]
  · rintro _ ⟨q, hq, rfl⟩
    exact extrema.separate.base q hq

/-- The robust constraint is strictly slack even at the lower input bound. -/
theorem row_margin {u : ℝ} (hu : u ∈ P.sys.inputs) :
    6 ≤ Q.R.row (coord u) := by
  rw [row]
  have h : -1 ≤ u := (InputBox.mem_scalar.mp hu).1
  change 6 ≤ 7 + u
  linarith

end

end ObjectiveMonitorTests
