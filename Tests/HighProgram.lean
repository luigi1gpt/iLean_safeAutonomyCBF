module

import Examples.DoubleIntegrator
import ILeanSafeAutonomyCBF.EventDriven.HighProgram
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # A nonzero remainder in a second-order event problem

The double integrator starts at (b, −b), with identity gains. A singleton
search isolates the effect of the remainder on one optimization problem.
The zero radii in this test do not give strict margins for a hold.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.EventDriven Examples.DoubleIntegrator

namespace HighProgramTests

noncomputable section

abbrev E := ℝ × ℝ

def box := InputBox.scalar (-2) 2

def coord : Bool → E →L[ℝ] ℝ
  | false => ContinuousLinearMap.fst ℝ ℝ ℝ
  | true => ContinuousLinearMap.snd ℝ ℝ ℝ

def last : Jet E 2 →L[ℝ] ℝ :=
  let y := ContinuousLinearMap.fst ℝ E (Fin 2 → E)
  let e := ContinuousLinearMap.snd ℝ E (Fin 2 → E)
  let z : (Fin 2 → E) →L[ℝ] E := ContinuousLinearMap.proj 0
  let d : (Fin 2 → E) →L[ℝ] E := ContinuousLinearMap.proj 1
  (coord true).comp y + (coord false).comp (d.comp e) +
    ((coord false).comp y + (coord false).comp (z.comp e))

def data (b : ℝ) : HighData E ℝ Bool Unit 2 where
  A := { integrator with inputs := box.inputs, closed_inputs := box.isClosed_inputs }
  b := Prod.fst
  α _ := id
  dir _ := 1
  c := coord
  X := univ
  center := (b, -b)
  w _ := 0
  v _ _ := 0
  s _ := 0
  level i z := if i = 0 then z.1.1 + (z.2 0).1 else last z

def q (b : ℝ) : Jet E 2 × E := (((b, -b), 0), 0)

def R : Envelope Unit := ⟨0, 0, 0, fun _ ↦ 1, fun _ ↦ 1⟩

theorem zero_of_coords {z : E} (h : ∀ i, |coord i z| ≤ 0) : z = 0 :=
  Prod.ext (abs_nonpos_iff.mp (h false)) (abs_nonpos_iff.mp (h true))

theorem search {b : ℝ} (hb : 0 ≤ b) : (data b).points = {q b} := by
  ext p
  rw [mem_singleton_iff]
  constructor
  · rintro ⟨hy, he, hd, _, hv⟩
    have hy' : p.1.1 = (b, -b) := sub_eq_zero.mp (zero_of_coords (mem_modelBox_iff.mp hy).2)
    have he' : p.1.2 = 0 := by
      funext i
      fin_cases i
      · exact zero_of_coords he
      · exact zero_of_coords (hd 1 (by decide))
    exact Prod.ext (Prod.ext hy' he') (zero_of_coords hv)
  · rintro rfl
    refine ⟨mem_modelBox_iff.mpr ⟨mem_univ _, ?_⟩, ?_, ?_, ?_, ?_⟩
    · simp [data, q]
    · simp [data, q, errorZero]
    · simp [data, q]
    · intro i hi
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · simpa [data, q] using hb
      · change 0 ≤ -b + 0 + (b + 0)
        simp
    · simp [data, q]

theorem exact_bounds {b : ℝ} (hb : 0 ≤ b) : HighExact (data b) R (-b) := by
  have hf : (data b).drift (q b) = 0 := by
    have hfun : (fun y ↦ (data b).b (y + errorZero (q b).1)) = Prod.fst := by
      funext y
      simp [data, q, errorZero]
    rw [HighData.drift, hfun]
    change integrator.lieF (integrator.lieF Prod.fst) (b, -b) = 0
    rw [lieF_position, lieF_velocity]
    rfl
  have hg : (data b).grad (q b).1 = last := last.hasFDerivAt.fderiv
  have hr : (data b).remainder (q b) = -b := by
    rw [HighData.remainder, hf, sub_zero, hg]
    change (0 : ℝ) + 0 + (-b + 0) = -b
    simp
  have hk : (data b).comparison (q b) = 0 := by
    change -b + 0 + (b + 0) = 0
    simp
  have hn : (data b).noise (q b) = 0 := map_zero _
  have hc (i : Unit) : (data b).col i (q b) = 1 := by
    rw [HighData.col, hg]
    change (1 : ℝ) + 0 + (0 + 0) = 1
    simp
  constructor <;> simp only [search hb, image_singleton, hf, hr, hk, hn, hc, R] <;>
    simp [isLeast_singleton, isGreatest_singleton]

/-- The omitted remainder would give u ≥ 0. Including it gives u ≥ b. -/
theorem threshold {b : ℝ} (hb : 0 ≤ b) :
    ((exact_bounds hb).program box rfl 0 zero_lt_one zero_lt_one).lifted.HasOptimum ↔ b ≤ 2 := by
  have hc (u : Unit → ℝ) : command (data b).dir u = u () := by
    simp [command, data, smul_eq_mul]
  have hcoord (u : Unit → ℝ) (i : Unit) : box.coord i (command (data b).dir u) = u i := hc u
  refine Iff.trans (Program.lifted_hasOptimum_iff _) ?_
  refine Iff.trans ((exact_bounds hb).program_hasOptimum_iff box rfl 0
    zero_lt_one zero_lt_one hcoord) ?_
  have hrow (u : Unit → ℝ) : 0 ≤ (R.withRemainder (-b)).row u ↔ b ≤ u () := by
    simp [Envelope.row, Envelope.withRemainder, R, Robust.robustRow, Robust.signedTerm]
  simp only [hc, box, InputBox.mem_scalar, hrow]
  exact ⟨fun ⟨_, h, hu⟩ ↦ hu.trans h.2, fun h ↦ ⟨fun _ ↦ 2, ⟨by norm_num, le_rfl⟩, h⟩⟩

end

end HighProgramTests
