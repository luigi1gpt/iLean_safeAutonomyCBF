module

import all Tests.FlatPlant
import ILeanSafeAutonomyCBF.EventDriven.HighUniform
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A flat highest-error coefficient with a nonzero input column

The first level is consistent on the common zero-error trace. On the
independent search box consistency would require an extra identity. The
constraint on this level collapses the model-state projection of the
safe search domain to the origin, but leaves error slots free.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven

namespace FlatRow

open FlatPlant

noncomputable section

abbrev J := Jet State 2

def stateMap : J →L[ℝ] State := ContinuousLinearMap.fst ℝ _ _
def slot (i : Fin 2) : J →L[ℝ] State :=
  (ContinuousLinearMap.proj i : (Fin 2 → State) →L[ℝ] State).comp (ContinuousLinearMap.snd ℝ _ _)

def rootMap : J →L[ℝ] ℝ := p.comp stateMap + p.comp (slot 0)

theorem upper_deriv (z : J) :
    HasFDerivAt (P.level 1) (p.comp stateMap + v.comp stateMap -
      (2 * z.1.2.2) • r.comp stateMap) z := by
  have h := ((p.comp stateMap).hasFDerivAt (x := z)).add (v.comp stateMap).hasFDerivAt
  have hf := h.sub ((r.comp stateMap).hasFDerivAt.pow 2)
  simpa using! hf

theorem grad (z h : J) :
    P.grad z h = h.1.1 + h.1.2.1 - 2 * z.1.2.2 * h.1.2.2 := by
  change fderiv ℝ (P.level 1) z h = _
  rw [(upper_deriv z).fderiv]
  rfl

/-- Zero as a linear map on the entire jet space. -/
theorem highest (z : J) : P.highest z = 0 := by
  apply ContinuousLinearMap.ext
  intro d
  rw [HighData.highest, ContinuousLinearMap.comp_apply, grad]
  change (0 : ℝ) + 0 - 2 * z.1.2.2 * 0 = 0
  ring

theorem output_deriv (z : J) : fderiv ℝ P.b (z.1 + errorZero z) ≠ 0 := by
  change fderiv ℝ (⇑p) _ ≠ 0
  rw [p.hasFDerivAt.fderiv]
  intro h
  exact one_ne_zero (DFunLike.congr_fun h (1, 0, 0) : (1 : ℝ) = 0)

theorem lower_iff (z : J) (u : ℝ) (d : State) :
    P.level 1 z = fderiv ℝ (P.level 0) z (P.velocity z u d) + P.α 0 (P.level 0 z) ↔
      (z.2 0).1 + (z.2 1).1 = 0 := by
  change _ = fderiv ℝ (⇑rootMap) z (P.velocity z u d) + _ ↔ _
  rw [rootMap.hasFDerivAt.fderiv]
  change z.1.1 + z.1.2.1 - z.1.2.2 ^ 2 =
    ((z.1.2.1 - z.1.2.2 ^ 2 + u * 0 + 0) + ((z.2 1).1 + 0 + 0)) +
      (z.1.1 + (z.2 0).1) ↔ _
  constructor <;> intro h <;> linarith

theorem consistent_iff (z : J) (u : ℝ) (d : State) :
    P.Consistent z u d ↔ (z.2 0).1 + (z.2 1).1 = 0 := by
  refine ⟨fun h ↦ (lower_iff z u d).mp (h.lower 0 (by decide)), fun h ↦ ⟨rfl, ?_, ?_⟩⟩
  · intro i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact rootMap.differentiableAt
    · exact (upper_deriv z).differentiableAt
  · intro i hi
    obtain rfl : i = 0 := by omega
    exact (lower_iff z u d).mpr h

/-- The model-state projection is a singleton. This conclusion does
not impose any differential identity on independent error candidates. -/
theorem only_origin (q : J × State) (hq : q ∈ P.points) : q.1.1 = 0 := by
  have hp : q.1.1.1 ≤ 0 := hq.1.1.1
  have hv : q.1.1.2.1 ≤ 0 := hq.1.1.2.1
  have hu : 0 ≤ q.1.1.1 + q.1.1.2.1 - q.1.1.2.2 ^ 2 := hq.2.2.2.1 1 (by decide)
  have hr := sq_nonneg q.1.1.2.2
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change q.1.1.1 = 0
    linarith
  · change q.1.1.2.1 = 0
    linarith
  · change q.1.1.2.2 = 0
    exact sq_eq_zero_iff.mp (by linarith)

theorem safe_origin : P.Safe 0 := by
  intro i hi
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals norm_num [P]

theorem origin_mem : (0, 0) ∈ P.points := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, safe_origin, ?_⟩
  · norm_num [P, X]
  · intro i
    norm_num [P]
  · intro i
    norm_num [P, errorZero]
  · intro k _ i
    norm_num [P]
  · intro i
    norm_num [P]

def offTrace : J × State := ((0, fun i ↦ if i = 0 then 0 else (1, 0, 0)), 0)

theorem offTrace_mem : offTrace ∈ P.points := by
  refine ⟨origin_mem.1, ?_, ?_, ?_, origin_mem.2.2.2.2⟩
  · intro i
    norm_num [P, errorZero, offTrace]
  · intro k _ i
    fin_cases k <;> fin_cases i <;>
      norm_num [P, offTrace, coord, p, v, r]
  · intro i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals norm_num [P, offTrace]

theorem not_uniform : ¬P.UniformOn {0} := by
  intro h
  have hp := h 0 (mem_singleton _) offTrace
    (HighData.mem_points_iff_box_safe.mp offTrace_mem).1
  norm_num [consistent_iff, offTrace] at hp

theorem consistent (t : ℝ) :
    P.Consistent (jetAt 2 x x T t) (command P.dir 0)
      (iteratedDerivWithin 2 (stateError x x) T t) := by
  rw [jet, consistent_iff]
  exact zero_add _

theorem initial : P.Safe (jetAt 2 x x T 0) := by
  rw [jet, x_initial]
  exact safe_origin

theorem frozen (q : J × State) : P.drift q = -(2 * q.1.1.2.2) := by
  have hf : model.lieF (fun y ↦ p (y + errorZero q.1)) =
      fun z ↦ z.2.1 - z.2.2 ^ 2 := by
    funext z
    simp only [map_add]
    rw [lieF, (p.hasFDerivAt.add_const _).fderiv]
    rfl
  change model.lieF (model.lieF (fun y ↦ p (y + errorZero q.1))) q.1.1 = _
  rw [hf, lieF, (speed_deriv _).fderiv]
  change 0 - 2 * q.1.1.2.2 * 1 = _
  ring

theorem remainder (q : J × State) :
    P.remainder q = q.1.1.2.1 - q.1.1.2.2 ^ 2 := by
  rw [HighData.remainder, grad, frozen]
  change q.1.1.2.1 - q.1.1.2.2 ^ 2 + 0 - 2 * q.1.1.2.2 * 1 - -(2 * q.1.1.2.2) = _
  ring

theorem noise (q : J × State) : P.noise q = 0 := by
  rw [HighData.noise, highest]
  rfl

theorem column (i : Unit) (q : J × State) :
    P.col i q = 1 - 2 * q.1.1.2.2 := by
  rw [HighData.col, grad]
  change 1 * 0 + 1 * 1 - 2 * q.1.1.2.2 * (1 * 1) = _
  ring

def R : Envelope Unit := ⟨0, 0, 0, fun _ ↦ 1, fun _ ↦ 1⟩

/-- All extremal values are attained at every member of the search set. -/
theorem values (q : J × State) (hq : q ∈ P.points) :
    P.drift q = 0 ∧ P.comparison q = 0 ∧ P.noise q = 0 ∧ P.remainder q = 0 ∧
    ∀ i, P.col i q = 1 := by
  have h := only_origin q hq
  refine ⟨?_, ?_, noise q, ?_, ?_⟩
  · rw [frozen, h]
    norm_num
  · change q.1.1.1 + q.1.1.2.1 - q.1.1.2.2 ^ 2 = 0
    rw [h]
    norm_num
  · rw [remainder, h]
    norm_num
  · intro i
    rw [column, h]
    norm_num

theorem attained {g : J × State → ℝ} {a : ℝ} (h : ∀ q ∈ P.points, g q = a) :
    IsLeast (g '' P.points) a ∧ IsGreatest (g '' P.points) a := by
  have hm : a ∈ g '' P.points := ⟨_, origin_mem, h _ origin_mem⟩
  refine ⟨⟨hm, ?_⟩, ⟨hm, ?_⟩⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact (h q hq).ge
  · rintro _ ⟨q, hq, rfl⟩
    exact (h q hq).le

theorem exact_bounds : HighExact P R 0 := by
  exact ⟨(attained fun q h ↦ (values q h).1).1,
    (attained fun q h ↦ (values q h).2.1).1,
    (attained fun q h ↦ (values q h).2.2.1).1,
    (attained fun q h ↦ (values q h).2.2.2.1).1,
    fun i ↦ (attained fun q h ↦ (values q h).2.2.2.2 i).1,
    fun i ↦ (attained fun q h ↦ (values q h).2.2.2.2 i).2⟩

theorem row (u : Unit → ℝ) : (R.withRemainder 0).row u = u () := by
  simp [Envelope.row, Envelope.withRemainder, R, Robust.robustRow, Robust.signedTerm]

theorem command_zero : command P.dir 0 = 0 := by simp [command]

theorem row_zero : (R.withRemainder 0).row 0 = 0 := row 0

/-- Even the joint optimum of the four scalar terms gives no improvement. -/
theorem joint : IsLeast (P.base '' P.points) 0 := by
  apply And.left (b := IsGreatest (P.base '' P.points) 0)
  apply attained
  intro q hq
  obtain ⟨hf, hk, hd, hr, _⟩ := values q hq
  simp only [HighData.base, hf, hr, hk, hd, add_zero]

theorem terminal (t : ℝ) :
    P.terminal (jetAt 2 x x T t) (command P.dir 0)
      (iteratedDerivWithin 2 (stateError x x) T t) =
      -(t ^ 3) / 3 - 2 * t ^ 2 - 2 * t := by
  rw [jet, error_deriv, HighData.terminal, grad, command_zero]
  change (0 - t ^ 2 + 0 * 0 + 0 + (0 + 0 * 1 + 0) -
    2 * t * (1 + 0 * 1 + 0)) + (-(t ^ 3) / 3 + 0 - t ^ 2) = _
  ring

theorem no_strict (t : ℝ) :
    ¬ (0 < (R.withRemainder 0).row 0 ∨ P.highest (jetAt 2 x x T t) ≠ 0) := by
  simp [row_zero, highest]

theorem wrong_coefficient (z : J) :
    P.highest z ≠ fderiv ℝ P.b (z.1 + errorZero z) := by
  rw [highest]
  exact (output_deriv z).symm

theorem terminal_negative {t : ℝ} (ht : 0 < t) :
    P.terminal (jetAt 2 x x T t) (command P.dir 0)
      (iteratedDerivWithin 2 (stateError x x) T t) < 0 := by
  rw [terminal]
  linarith only [ht, sq_nonneg t, pow_pos ht 3]

theorem terminal_origin :
    P.terminal (jetAt 2 x x T 0) (command P.dir 0)
      (iteratedDerivWithin 2 (stateError x x) T 0) = 0 := by
  rw [terminal]
  norm_num

end

end FlatRow
