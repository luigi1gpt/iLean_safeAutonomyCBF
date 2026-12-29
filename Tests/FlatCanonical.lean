module

import all Tests.FlatPlant
import all Tests.FlatRow
import ILeanSafeAutonomyCBF.EventDriven.HighestTower
import ILeanSafeAutonomyCBF.EventDriven.HighUniform
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Canonical repair on the plant of counterexample 163

The corrected first level restores the position error and its derivative.
Their values vanish on the original trace. Their derivatives in independent
error directions change the robust decision at the very first instant.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.EventDriven
open FlatPlant FlatRow

namespace FlatCanonical

noncomputable section

def Q : HighData State ℝ (Fin 3) Unit 2 := { P with level := P.tower }

theorem tower : Q.level = Q.tower := by
  change P.tower = Q.tower
  funext i
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [HighData.tower, ih]
    rfl

def correction : J →L[ℝ] ℝ := p.comp (slot 0) + p.comp (slot 1)

theorem repair (z : J) : Q.level 1 z = P.level 1 z + ((z.2 0).1 + (z.2 1).1) := by
  change fderiv ℝ (⇑rootMap) z (P.driftVec z) + rootMap z = _
  rw [rootMap.hasFDerivAt.fderiv]
  change z.1.2.1 - z.1.2.2 ^ 2 + (z.2 1).1 + (z.1.1 + (z.2 0).1) =
    z.1.1 + z.1.2.1 - z.1.2.2 ^ 2 + _
  ring

theorem upper : Q.level 1 = P.level 1 + (⇑correction) := funext repair

theorem smooth_levels (z : J) : ∀ i < 2, DifferentiableAt ℝ (Q.level i) z := by
  intro i hi
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact rootMap.differentiableAt
  · rw [upper]
    exact (upper_deriv z).differentiableAt.add correction.differentiableAt

theorem canonical_consistent (z : J) (u : ℝ) (d : State) : Q.Consistent z u d := by
  apply HighData.consistent_of_tower tower (smooth_levels z)
  intro i hi
  obtain rfl : i = 0 := by omega
  change fderiv ℝ (⇑rootMap) z (Q.inputVec z u + injectLast State 2 d) = 0
  rw [rootMap.hasFDerivAt.fderiv]
  change (u * 0 + 0) + (0 + 0) = 0
  ring

theorem uniform : Q.UniformOn univ := fun _ _ _ _ ↦ canonical_consistent _ _ _

theorem coefficient (z : J) : Q.highest z = p := by
  rw [HighData.highest_eq_of_tower (by decide) (fun i _ ↦ congrFun tower i) (smooth_levels z)]
  exact p.hasFDerivAt.fderiv

theorem nonzero (z : J) : Q.highest z ≠ 0 :=
  HighData.highest_ne_zero_of_tower (by decide) (fun i _ ↦ congrFun tower i)
    (smooth_levels z) (output_deriv z)

/-- Equality of both constrained levels on every realized jet does not
identify their partial derivatives in the independent error directions. -/
theorem same_trace (t : ℝ) :
    (∀ i < 2, Q.level i (jetAt 2 x x T t) = P.level i (jetAt 2 x x T t)) ∧
    Q.highest (jetAt 2 x x T t) ≠ P.highest (jetAt 2 x x T t) := by
  refine ⟨?_, by rw [highest]; exact nonzero _⟩
  intro i hi
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · rfl
  · rw [jet, repair]
    simp

theorem gradient (z h : J) :
    Q.grad z h = P.grad z h + ((h.2 0).1 + (h.2 1).1) := by
  change fderiv ℝ (Q.level 1) z h = fderiv ℝ (P.level 1) z h + _
  rw [upper, ((upper_deriv z).add correction.hasFDerivAt).fderiv, (upper_deriv z).fderiv]
  rfl

theorem terminal_value (e : Fin 2 → State) (u : ℝ) (d : State) :
    Q.terminal (0, e) u d = u + (e 0).1 + 2 * (e 1).1 + d.1 := by
  rw [HighData.terminal, gradient, grad]
  change (0 - 0 ^ 2 + u * 0 + 0 + (0 + u * 1 + 0) - 2 * 0 * (1 + u * 1 + 0) +
      ((e 1).1 + 0 + 0 + (0 + 0 + d.1))) + Q.level 1 (0, e) = _
  rw [repair]
  change _ + (0 + 0 - 0 ^ 2 + ((e 0).1 + (e 1).1)) = _
  ring

def adverse : State := (-1, 0, 0)

theorem adverse_allowed : ∀ i, |Q.c i adverse| ≤ Q.v 2 i := by
  intro i
  fin_cases i <;> norm_num [Q, P, coord, p, v, r, adverse]

theorem origin : (0, adverse) ∈ Q.points := by
  refine ⟨origin_mem.1, origin_mem.2.1, origin_mem.2.2.1, ?_, adverse_allowed⟩
  intro i hi
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact safe_origin 0 (by decide)
  · rw [repair]
    simpa using safe_origin 1 (by decide)

theorem zero_value : Q.terminal 0 0 adverse = -1 := by
  change Q.terminal (0, 0) 0 adverse = -1
  rw [terminal_value]
  norm_num [adverse]

theorem rejects_zero {B : Envelope Unit} (h : HighBound Q B) : B.row 0 ≤ -1 := by
  have hu : command Q.dir 0 = 0 := command_zero
  simpa only [hu, zero_value] using h.row_le origin 0

/-- Both lower error slots are independent in the search set. They need
not equal the derivatives of the zero-error trace of this plant. -/
def mixed : Fin 2 → State := ![(1, 0, 0), adverse]

theorem mixed_mem : ((0, mixed), adverse) ∈ Q.points := by
  refine ⟨origin_mem.1, ?_, ?_, ?_, adverse_allowed⟩
  · intro i
    fin_cases i <;> norm_num [Q, P, errorZero, coord, p, v, r, mixed]
  · intro k _ i
    fin_cases k <;> fin_cases i <;> norm_num [Q, P, coord, p, v, r, mixed, adverse]
  · intro i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · change (0 : ℝ) ≤ 0 + 1
      norm_num
    · rw [repair]
      change (0 : ℝ) ≤ 0 + 0 - 0 ^ 2 + (1 + -1)
      norm_num

theorem mixed_terminal (u : ℝ) : Q.terminal (0, mixed) u adverse = u - 2 := by
  rw [terminal_value]
  change u + 1 + 2 * -1 + -1 = _
  ring

/-- A sharper joint lower bound can be attained without assuming the
level constraints along the future physical trajectory. -/
theorem base_eq (q : J × State) :
    Q.base q = 2 * Q.level 1 q.1 - q.1.1.1 - (q.1.2 0).1 - 2 * q.1.1.2.2 + q.2.1 := by
  rw [HighData.base, HighData.remainder, gradient, grad, HighData.noise, coefficient]
  change Q.drift q + (q.1.1.2.1 - q.1.1.2.2 ^ 2 + 0 - 2 * q.1.1.2.2 * 1 +
      ((q.1.2 1).1 + 0) - Q.drift q) + Q.level 1 q.1 + q.2.1 = _
  rw [repair]
  change _ + (q.1.1.1 + q.1.1.2.1 - q.1.1.2.2 ^ 2 + _) + q.2.1 =
    2 * (q.1.1.1 + q.1.1.2.1 - q.1.1.2.2 ^ 2 + _) - _ - _ - _ + _
  ring

theorem column_eq (q : J × State) (i : Unit) :
    Q.col i q = 1 - 2 * q.1.1.2.2 := by
  rw [HighData.col, gradient, grad]
  change 1 * 0 + 1 * 1 - 2 * q.1.1.2.2 * (1 * 1) + (0 + 0) = _
  ring

def B : Envelope Unit := ⟨-(5/2), 0, 0, fun _ ↦ 1/2, fun _ ↦ 3/2⟩

theorem bound : HighBound Q B := by
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    have hp : q.1.1.1 ≤ 0 := hq.1.1.1
    have hr : q.1.1.2.2 ≤ 1 / 4 := (abs_le.mp hq.1.1.2.2).2
    have he : (q.1.2 0).1 ≤ 1 := (abs_le.mp (hq.2.1 0)).2
    have hd : -1 ≤ q.2.1 := (abs_le.mp (hq.2.2.2.2 0)).1
    have hs := hq.2.2.2.1 1 (by decide)
    rw [base_eq]
    change -(5 / 2 : ℝ) + 0 + 0 ≤ _
    linarith
  · intro q hq i
    rw [column_eq]
    exact coefficient_lower hq.1.1
  · intro q hq i
    have hr : -(1 / 4 : ℝ) ≤ q.1.1.2.2 := (abs_le.mp hq.1.1.2.2).1
    rw [column_eq]
    change _ ≤ (3 / 2 : ℝ)
    linarith

def sharp : J × State :=
  (((0, 0, 1 / 4), ![(1, 0, 0), (-(15 / 16), 0, 0)]), adverse)

theorem sharp_mem : sharp ∈ Q.points := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, adverse_allowed⟩
  · norm_num [sharp, Q, P, X]
  · intro i
    fin_cases i <;> norm_num [sharp, Q, P, coord, p, v, r]
  · intro i
    fin_cases i <;> norm_num [sharp, Q, P, coord, p, v, r, errorZero]
  · intro k _ i
    fin_cases k <;> fin_cases i <;> norm_num [sharp, Q, P, coord, p, v, r]
  · intro i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · change (0 : ℝ) ≤ 0 + 1
      norm_num
    · rw [repair]
      change (0 : ℝ) ≤ 0 + 0 - (1 / 4) ^ 2 + (1 + -(15 / 16))
      norm_num

theorem sharp_level : Q.level 1 sharp.1 = 0 := by
  rw [repair]
  change (0 : ℝ) + 0 - (1 / 4) ^ 2 + (1 + -(15 / 16)) = 0
  norm_num

theorem sharp_base : Q.base sharp = -(5 / 2) := by
  rw [base_eq, sharp_level]
  norm_num [sharp, adverse]

theorem minimum : IsLeast (Q.base '' Q.points) (-(5 / 2)) := by
  refine ⟨⟨_, sharp_mem, sharp_base⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  simpa [B] using bound.base q hq

theorem sharp_value (u : Unit → ℝ) :
    Q.terminal sharp.1 (command Q.dir u) sharp.2 = -(5 / 2) + (1 / 2) * u () := by
  rw [Q.expand, sharp_base]
  have hc : ∀ i, Q.col i sharp = 1 / 2 := by
    intro i
    rw [column_eq]
    norm_num [sharp]
  simp [hc]

/-- This is infeasibility of the independent-box robust certificate.
It is not a claim about infeasibility of the physical control problem. -/
theorem rejects_allowed {D : Envelope Unit} (h : HighBound Q D) {u : Unit → ℝ}
    (hu : command Q.dir u ∈ Q.A.inputs) : D.row u ≤ -2 := by
  have hv : u () ≤ 1 := by simpa [command, Q, P] using hu.2
  have hh := h.row_le sharp_mem u
  rw [sharp_value] at hh
  linarith

theorem no_input {D : Envelope Unit} (h : HighBound Q D) :
    ¬∃ u, command Q.dir u ∈ Q.A.inputs ∧ 0 ≤ D.row u := by
  rintro ⟨u, hu, hr⟩
  linarith [rejects_allowed h hu]

theorem sharp_row : B.row (fun _ ↦ 1) = -2 := by
  norm_num [B, Envelope.row, Robust.robustRow, Robust.signedTerm]

end

end FlatCanonical
