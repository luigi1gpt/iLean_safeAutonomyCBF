module

import Examples.RobotDiskRows
import ILeanSafeAutonomyCBF.Learning.FeedbackTraining
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Section 5.2.6. Figure 5.6, Table 5.3 and the position projection

The decimals below are exact transcriptions of the displayed values.
The tests compare those values. No raw training data or learned surface
are used. The position example uses the project's unit gains in (5.3).
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.Learning Examples.RobotDisks

namespace RobotDiskTable

noncomputable section

structure Metrics where
  rate : ℝ
  accuracy : ℝ

structure Round where
  metrics : Metrics
  train : ℕ
  test : ℕ
  parenthesized : ℕ

/-- Table 5.3, iterations 1 through 3 indexed from zero. Preserve the
parenthesized entry of each Test cell without assigning it a denominator. -/
def rounds : Fin 3 → Round :=
  ![⟨⟨0.0811, 0.8280⟩, 5000, 1000, 36668⟩,
    ⟨⟨0.0109, 0.8400⟩, 1200, 800, 89656⟩,
    ⟨⟨0.0021, 0.9250⟩, 1000, 200, 269051⟩]

/-- Figure 5.6 labels panel (a) with (5.3) and panels (b,c) with (5.22).
Table 5.3 uses the same (5.22) column heading for all three rates. -/
def figure : Fin 3 → ℕ × Metrics :=
  ![(3, ⟨0.0811, 0.8280⟩), (22, ⟨0.0109, 0.8400⟩), (22, ⟨0.0021, 0.9250⟩)]

theorem figure_table_agree (i : Fin 3) :
    (figure i).1 = (if i = 0 then 3 else 22) ∧ (figure i).2 = (rounds i).metrics := by
  fin_cases i <;> exact ⟨rfl, rfl⟩

theorem reported_trends :
    StrictMono (fun i ↦ (rounds i).metrics.accuracy) ∧
    StrictAnti (fun i ↦ (rounds i).metrics.rate) := by
  constructor <;> intro i j hij <;> fin_cases i <;> fin_cases j <;>
    norm_num at hij <;> norm_num [rounds]

structure Evaluation where
  rate : ℝ
  accuracy : Option ℝ
  test : ℕ

def test : Evaluation := ⟨0.0004, none, 100000⟩
def generalization : Evaluation := ⟨0, some 1.0000, 100000⟩

theorem reported_evaluations :
    0 < test.rate ∧ test.rate = 0.0004 ∧ test.accuracy = none ∧
    generalization.rate = 0 ∧ generalization.accuracy = some 1 ∧
    test.test = 100000 ∧ generalization.test = 100000 := by
  norm_num [test, generalization]

/-- Section 5.2.4 divides by the number of QP calls. A count of forty
follows if that denominator equals the Test entry and the rate is exact. -/
theorem exact_failures {I X : Type*} (batch : Feedback.Batch I X)
    (hc : batch.calls = test.test) (hr : batch.HasRate test.rate) :
    batch.failures.card = 40 := by
  have h := hr.2
  rw [hc, div_eq_iff (by norm_num [test] : (test.test : ℝ) ≠ 0)] at h
  norm_num [test] at h
  exact_mod_cast h

/-- What would print as a given rate under rounding to nearest with
ties rounded up. The rounding convention is an explicit hypothesis. -/
def roundsToFour (n d : ℕ) (r : ℝ) : Prop :=
  0 < d ∧ (n : ℝ) / d ∈ Ico (r - 0.00005) (r + 0.00005)

theorem rounded_failures (n : ℕ) :
    roundsToFour n test.test test.rate ↔ 35 ≤ n ∧ n < 45 := by
  rw [roundsToFour, and_iff_right (by decide : 0 < test.test), mem_Ico,
    le_div_iff₀ (by norm_num [test] : (0 : ℝ) < test.test),
    div_lt_iff₀ (by norm_num [test] : (0 : ℝ) < test.test)]
  norm_num [test]

/-! ### Projecting a four-dimensional sample to the x-y plane -/

def position (z : State) : ℝ × ℝ := (z.1, z.2.1)

def screened : Set State :=
  {z | Safe z ∧ ({ O with initial := z } : Online Unit State Input Bool).InitialOK ()}

/-- Exact one-step feasibility threshold on this part of the approach
line. Full braking witnesses sufficiency with the same input for both disks. -/
theorem first_qp_iff (x v : ℝ) (hx : x ≤ 15) (hv : v ∈ Icc 0 2) :
    O.HasQPPath () 1 (axis x v) ↔ 2 * v ≤ 15 - x + 0.5 := by
  rw [Online.hasQPPath_one_iff, Online.isFeasible_iff]
  constructor
  · rintro ⟨u, hu, h⟩
    have hn := h false
    rw [axis_row _ _ _ hx] at hn
    linarith [((inputs u).mp hu).2.1]
  · intro h
    refine ⟨!₂[0, -0.5], (inputs _).mpr (by norm_num), ?_⟩
    rintro (_ | _)
    · rw [axis_row _ _ _ hx]
      change 0 ≤ 15 - x - 2 * v - (-0.5)
      linarith
    · exact far_row x v _ _ hx hv (by norm_num)

theorem passes (v : ℝ) (hv : v ∈ Icc 0 2) : axis 12.5 v ∈ screened := by
  refine ⟨safe_axis _ _ (by norm_num) hv, fun j ↦ ⟨show 0 < 2 by decide, ?_⟩⟩
  exact axis_levels _ _ (O.τ.tick 0) (by norm_num) hv (by linarith [hv.2]) j

/-- The two starts have the same position and heading. Both pass all
initial levels, but at speed two even full braking fails the near row. -/
theorem opposite_labels :
    axis 12.5 1 ∈ screened ∧ axis 12.5 2 ∈ screened ∧
    position (axis 12.5 1) = position (axis 12.5 2) ∧
    O.HasQPPath () 1 (axis 12.5 1) ∧ ¬ O.HasQPPath () 1 (axis 12.5 2) := by
  refine ⟨passes _ (by norm_num), passes _ (by norm_num), rfl, ?_⟩
  rw [first_qp_iff _ _ (by norm_num) (by norm_num), first_qp_iff _ _ (by norm_num) (by norm_num)]
  norm_num

/-- This concerns first-QP labels on the screened domain. It makes no
assumption that either start appeared in the book's training set. -/
theorem no_position_classifier : ¬ ∃ H, FitsStates position H (O.HasQPPath () 1) screened := by
  intro h
  obtain ⟨ha, hb, he, yes, no⟩ := opposite_labels
  exact no ((exists_fitsStates_iff.mp h _ ha _ hb he).mp yes)

end
end RobotDiskTable
