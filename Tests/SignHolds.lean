module

import all Tests.SignPlant
import all Tests.SignBounds
import ILeanSafeAutonomyCBF.EventDriven.Network
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Renewal of the full-box certificate at every reset

The first model coordinate grows without bound. A common lower bound
on the combined drift, comparison and velocity error follows by completing
the square, even though the separate column endpoints move with the center.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven
open Counterexamples.RestartSign SignBoundsTests

namespace SignHoldsTests

noncomputable section

def shifted (a : ℝ) : Cell PairState (Bool ⊕ Bool) := { cell with center := p a }

def endpoints (a : ℝ) : Envelope Bool :=
  ⟨a - 4, 94, -(|a - 1| + 5), fun i ↦ if i then 1 else a - 4,
    fun i ↦ if i then 1 else a + 2⟩

theorem radius {a : ℝ} {z : PairState × PairState × PairState} (hz : z ∈ (shifted a).points)
    (i : Bool ⊕ Bool) : |axes i (z.1 + z.2.1) - axes i (p a)| ≤ 3 := by
  have hy := (mem_modelBox_iff.mp hz.1).2 i
  change |axes i (z.1 - p a)| ≤ 2 at hy
  rw [map_sub] at hy
  rw [map_add, add_sub_right_comm]
  exact (abs_add_le _ _).trans ((add_le_add hy (hz.2.1 i)).trans (by norm_num [shifted, cell]))

theorem moving_column {a : ℝ} {z : PairState × PairState × PairState}
    (hz : z ∈ (shifted a).points) :
    a - 4 ≤ (shifted a).col A (dir false) z ∧ (shifted a).col A (dir false) z ≤ a + 2 := by
  have hq : |(z.1 + z.2.1).1.1 - (a - 1)| ≤ 3 := radius hz (.inl false)
  have he : (shifted a).col A (dir false) z = (z.1 + z.2.1).1.1 := (cell_columns z).1
  rw [he]
  constructor <;> linarith only [(abs_le.mp hq).1, (abs_le.mp hq).2]

theorem square_lower (q d : ℝ) (hd : |d| ≤ 1) :
    -2 ≤ q ^ 2 / 2 + q + q * d := by
  have h := abs_le.mp hd
  linarith only [sq_nonneg (q + 1 + d),
    mul_nonneg (show 0 ≤ 1 - d by linarith) (show 0 ≤ 3 + d by linarith)]

theorem uniform_base (a : ℝ) (z : PairState × PairState × PairState)
    (hz : z ∈ (shifted a).points) : 90 ≤ (shifted a).base A id z := by
  have hr : |(z.1 + z.2.1).1.2 - 0| ≤ 3 := radius hz (.inl true)
  have hy : |(z.1 + z.2.1).2.1 - 0| ≤ 3 := radius hz (.inr false)
  have hdq : |z.2.2.1.1| ≤ 1 := hz.2.2.2 (.inl false)
  have hdr : |z.2.2.1.2| ≤ 1 := hz.2.2.2 (.inl true)
  have hdy : |z.2.2.2.1| ≤ 1 := hz.2.2.2 (.inr false)
  simp only [Cell.base, Cell.drift, Cell.comparison, Cell.noise, shifted, cell, derivative, id_eq]
  change 90 ≤ ((z.1 + z.2.1).1.1 * 1 + 0 - 0) + g (z.1 + z.2.1) +
    ((z.1 + z.2.1).1.1 * z.2.2.1.1 + z.2.2.1.2 - z.2.2.2.1)
  unfold g
  linarith only [square_lower (z.1 + z.2.1).1.1 _ hdq,
    (abs_le.mp hr).1, (abs_le.mp hy).2, (abs_le.mp hdr).1, (abs_le.mp hdy).2]

theorem renewed (a : ℝ) : Bound (shifted a) A id dir (endpoints a) 90 := by
  refine ⟨uniform_base a, ?_, ?_⟩
  · rintro z hz (_ | _)
    · exact (moving_column hz).1
    · exact (cell_columns z).2.ge
  · rintro z hz (_ | _)
    · exact (moving_column hz).2
    · exact (cell_columns z).2.le

def hold (a b : ℝ) : LowPiece (Bool ⊕ Bool) Bool (field A) g p a (Icc a b) where
  y := p
  A := A
  C := shifted a
  α := id
  dir := dir
  u := fun _ ↦ 0
  R := endpoints a
  j := 90
  D := univ
  out := rfl
  bound := renewed a
  row := by norm_num [Robust.robustRow, Robust.signedTerm_zero]
  zero := rfl
  center := rfl
  degree := degree
  plant := fun _ _ ↦ mem_univ _
  model := fun _ _ ↦ mem_univ _
  run := by
    rw [zero_command]
    exact ⟨fun t _ ↦ run.admissible t (mem_univ _),
      fun t _ ↦ (run.plant t (mem_univ _)).mono (subset_univ _),
      fun t _ ↦ (run.model t (mem_univ _)).mono (subset_univ _)⟩
  velocity := by
    simp only [dynamics]
    exact continuousOn_const
  inside := by
    rw [zero_command]
    norm_num [shifted, cell, observe, Monitor.Inside, stateError, errorRate]

theorem shared (a b : ℝ) : command (hold a b).dir (hold a b).u = 0 := zero_command

theorem split_hold (a b : ℝ) : (hold a b).monitor = (ego a).pair (neighbor a) := by
  rw [LowPiece.monitor, shared]
  exact split_obs a

theorem column_eq (a b : ℝ) : (hold a b).egoColumn = col := rfl

theorem faces (a b : ℝ) : (ego a).Dwell a b 1 1 ∧ (neighbor a).Dwell a b 1 1 := by
  have still (r : ℝ) (hr : 1 ≤ r) : FaceDwell (fun _ ↦ 0) r a b 1 1 :=
    ⟨by simpa using hr, fun _ ht ↦ by simpa using sub_nonneg.mpr ht.1⟩
  have fixed := still 1 le_rfl
  have other := still 2 (by norm_num)
  simp only [Monitor.Dwell, ego, neighbor, observe, stateError, errorRate, sub_self, map_zero]
  refine ⟨⟨fun _ ↦ fixed, fun _ ↦ fixed, ?_⟩, fun _ ↦ fixed, fun _ ↦ fixed, ?_⟩
  · rintro (_ | _)
    · refine ⟨by norm_num, fun t ht ↦ ?_⟩
      change |(t - 1 - (a - 1)) - (a - 1 - (a - 1))| ≤ 1 * (t - a)
      rw [abs_le]
      constructor <;> linarith only [ht.1]
    · simpa [axes, coord, p, x] using other
  · intro i
    simpa [axes, p, y] using other

end

end SignHoldsTests
