module

import all Tests.RatePlant
import ILeanSafeAutonomyCBF.EventDriven.Program
import ILeanSafeAutonomyCBF.EventDriven.RobustRow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Frozen decision at the origin for the velocity-error example

The barrier reads the second coordinate. The velocity-error box allows
a loss of one in this coordinate, even though the actual error grows in
the first coordinate. The CLF residual vanishes at the initial target.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open SafeAutonomyCBF.EventDriven RatePlant

namespace RateOptimum

noncomputable section

def Q : Program E ℝ Unit where
  model := model
  y := 0
  target := 0
  ε := 1
  ε_pos := one_pos
  box := InputBox.scalar 1 2
  inputs_eq := rfl
  dir _ := 1
  R := ⟨0, 0, -1, fun _ ↦ 1, fun _ ↦ 1⟩
  ordered _ := le_rfl
  p := 1
  p_pos := one_pos

def C : Cell E (Fin 2) where
  c := c
  X := univ
  center := Q.y
  s := mon.s
  w := mon.w
  v := mon.v
  b := c 1

theorem physical (u : Unit → ℝ) : command Q.dir u = u () := by
  simp [Q, command]

theorem row (u : Unit → ℝ) : Q.R.row u = u () - 1 := by
  simp [Q, Envelope.row, Robust.robustRow, Robust.signedTerm]
  ring

theorem drift (q : E × E × E) : C.drift model q = 0 := by
  rw [Cell.drift, show C.b = c 1 from rfl, (c 1).hasFDerivAt.fderiv]
  rfl

theorem column (q : E × E × E) (i : Unit) : C.col model (Q.dir i) q = 1 := by
  rw [Cell.col, show C.b = c 1 from rfl, (c 1).hasFDerivAt.fderiv, gain]
  rfl

theorem noise (q : E × E × E) : C.noise q = q.2.2 1 := by
  rw [Cell.noise, show C.b = c 1 from rfl, (c 1).hasFDerivAt.fderiv]
  rfl

/-- A common extremizer in the safe search domain of (7.12)–(7.15). -/
def witness : E × E × E := (0, 0, vec 0 (-1))

theorem witness_mem : witness ∈ C.points := by
  refine ⟨mem_modelBox_iff.mpr ⟨mem_univ _, ?_⟩, ?_, ?_, ?_⟩
  · intro i
    change |c i ((0 : E) - 0)| ≤ 2
    norm_num
  · intro i
    change |c i 0| ≤ 2
    norm_num
  · change 0 ≤ c 1 (0 + 0)
    simp
  · intro i
    change |c i (vec 0 (-1))| ≤ 1
    fin_cases i <;> norm_num

theorem comparison_zero : C.comparison id witness = 0 := by
  change c 1 (0 + 0) = 0
  simp

theorem envelope : Exact C model id Q.dir Q.R := by
  refine ⟨⟨⟨witness, witness_mem, drift _⟩, ?_⟩,
    ⟨⟨witness, witness_mem, comparison_zero⟩, ?_⟩,
    ⟨⟨witness, witness_mem, noise _⟩, ?_⟩,
    fun i ↦ ⟨⟨witness, witness_mem, column _ i⟩, ?_⟩,
    fun i ↦ ⟨⟨witness, witness_mem, column _ i⟩, ?_⟩⟩
  · rintro _ ⟨q, _, rfl⟩
    exact (drift q).ge
  · rintro _ ⟨q, hq, rfl⟩
    exact hq.2.2.1
  · rintro _ ⟨q, hq, rfl⟩
    rw [noise]
    exact (abs_le.mp (hq.2.2.2 1)).1
  · rintro _ ⟨q, _, rfl⟩
    exact (column q i).ge
  · rintro _ ⟨q, _, rfl⟩
    exact (column q i).le

theorem bound : Bound C model id Q.dir Q.R (-1) := by
  simpa [Q] using envelope.separate

theorem joint : IsLeast (C.base model id '' C.points) (-1) := by
  refine ⟨⟨witness, witness_mem, ?_⟩, ?_⟩
  · rw [Cell.base, drift, comparison_zero, zero_add, zero_add]
    exact noise witness
  · rintro _ ⟨q, hq, rfl⟩
    exact bound.base q hq

/-- The robust row equals the minimum of (7.6) on the whole search cell. -/
theorem row_minimum (u : Unit → ℝ) :
    IsLeast ((fun q : E × E × E ↦
      modelCBFValue model C.b id q.1 q.2.1 q.2.2 (command Q.dir u)) '' C.points) (Q.R.row u) := by
  obtain ⟨p, hp, he⟩ := joint.1
  refine ⟨⟨p, hp, ?_⟩, ?_⟩
  · change modelCBFValue model C.b id p.1 p.2.1 p.2.2 (command Q.dir u) = Q.R.row u
    rw [Cell.expand, he, row]
    simp [column]
    ring
  · rintro _ ⟨q, hq, rfl⟩
    exact envelope.separate.row_le hq u

theorem clf (u : ℝ) : model.clfValue (fun z ↦ ‖z - 0‖ ^ 2) 1 0 u = 0 := by
  simp [clfValue, lieF, lieG, fderiv_norm_sq_apply]

theorem feasible_iff (u : Unit → ℝ) (d : ℝ) :
    Q.point.Feasible (u, d) ↔ u () ∈ Icc (1 : ℝ) 2 ∧ 0 ≤ d := by
  rw [Program.feasible_iff, physical, row, sub_nonneg]
  change u () ∈ (InputBox.scalar 1 2).inputs ∧ 1 ≤ u () ∧
    model.clfValue (fun z ↦ ‖z - 0‖ ^ 2) 1 0 (u ()) ≤ d ↔ _
  rw [InputBox.mem_scalar, clf]
  exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, h.1.1, h.2⟩⟩

theorem cost (u : Unit → ℝ) (d : ℝ) : Q.point.cost (u, d) = u () ^ 2 + d ^ 2 := by
  change ‖command Q.dir u‖ ^ 2 + 1 * d ^ 2 = _
  rw [physical, Real.norm_eq_abs, sq_abs, one_mul]

theorem feasible : Q.point.Feasible (fun _ ↦ 1, 0) :=
  (feasible_iff _ _).mpr ⟨⟨le_rfl, by norm_num⟩, le_rfl⟩

theorem optimal : Q.point.IsOptimal (fun _ ↦ 1, 0) := by
  refine ⟨feasible, ?_⟩
  rintro ⟨u, d⟩ hz
  have hu := ((feasible_iff _ _).mp hz).1.1
  rw [cost, cost, zero_pow (by decide : 2 ≠ 0)]
  exact add_le_add (pow_le_pow_left₀ zero_le_one hu 2) (sq_nonneg d)

theorem unique (z : (Unit → ℝ) × ℝ) :
    Q.point.IsOptimal z ↔ z = (fun _ ↦ 1, 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.symm ▸ optimal⟩
  obtain ⟨u, d⟩ := z
  have hu := ((feasible_iff _ _).mp h.1).1.1
  have hc := h.2 _ feasible
  rw [cost, cost] at hc
  change u () ^ 2 + d ^ 2 ≤ 1 ^ 2 + 0 ^ 2 at hc
  have he : u () = 1 := by nlinarith [sq_nonneg d]
  rw [he] at hc
  exact Prod.ext (funext fun i ↦ by cases i; exact he) (by change d = 0; nlinarith)

theorem command_eq_one {z : (Unit → ℝ) × ℝ} (h : Q.point.IsOptimal z) :
    command Q.dir z.1 = 1 := by
  rw [physical, (unique z).mp h]

end

end RateOptimum
