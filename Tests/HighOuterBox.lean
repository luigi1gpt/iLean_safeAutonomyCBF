module

import all Tests.HighProgram
import ILeanSafeAutonomyCBF.EventDriven.HighFamily
import Examples.DoubleIntegrator
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Cost of dropping the safe-level intersection from a high-order search

The very same levels apply to every command. A single point realizes all
extrema on each domain. Thus the loss of feasibility is due solely to the
extra points in the monitor box.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open SafeAutonomyCBF.EventDriven Examples.DoubleIntegrator HighProgramTests

namespace HighOuterBox

noncomputable section

abbrev J := Jet E 2

def P : HighData E ℝ Bool Unit 2 :=
  { data 0 with
    center := 0
    w _ := 1 / 4
    v k _ := if k = 1 then 1 else 1 / 4
    s _ := 1 / 4 }

def L (_ : ℝ) := P.level
def inner : Envelope Unit := { R with d := -(1 / 4) }
def outer : Envelope Unit := { inner with k := -(7 / 4) }

def a : J × E :=
  (((1 / 4, -(1 / 4)), fun k ↦ if k.val = 0 then (1 / 4, 0) else (-(1 / 4), 0)),
    (-(1 / 4), 0))

def b : J × E :=
  (((-(1 / 4), -(1 / 4)), fun k ↦ if k.val = 0 then (-(1 / 4), 0) else (-1, 0)),
    (-(1 / 4), 0))

theorem uniform : P.UniformOn P.A.inputs := by
  let Y := ContinuousLinearMap.fst ℝ E (Fin 2 → E)
  let W := ContinuousLinearMap.snd ℝ E (Fin 2 → E)
  let Z : (Fin 2 → E) →L[ℝ] E := ContinuousLinearMap.proj 0
  let H := (coord false).comp Y + (coord false).comp (Z.comp W)
  intro u _ p _
  refine ⟨rfl, ?_, ?_⟩
  · intro i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact H.differentiableAt
    · exact last.differentiableAt
  · intro i hi
    obtain rfl : i = 0 := by omega
    change last p.1 = fderiv ℝ (⇑H) p.1 (P.velocity p.1 u p.2) + H p.1
    rw [H.hasFDerivAt.fderiv, HighData.velocity, map_add, map_add]
    change p.1.1.2 + (p.1.2 1).1 + H p.1 =
      p.1.1.2 + (p.1.2 1).1 + (0 + 0) + (0 + 0) + H p.1
    simp

theorem drift (p : J × E) : P.drift p = 0 := by
  have hf : integrator.lieF (fun z ↦ (z + errorZero p.1).1) = Prod.snd := by
    funext z
    unfold lieF
    erw [((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).add_const (errorZero p.1).1).fderiv]
    rfl
  change integrator.lieF (integrator.lieF (fun z ↦ (z + errorZero p.1).1)) p.1.1 = 0
  rw [hf, lieF_velocity]
  rfl

theorem grad (z : J) : P.grad z = last := last.hasFDerivAt.fderiv

theorem column (i : Unit) (p : J × E) : P.col i p = 1 := by
  rw [HighData.col, grad]
  change (1 : ℝ) + 0 + (0 + 0) = 1
  norm_num

theorem noise (p : J × E) : P.noise p = p.2.1 := by
  rw [HighData.noise, HighData.highest, ContinuousLinearMap.comp_apply, grad]
  change 0 + p.2.1 + (0 + 0) = _
  simp

theorem remainder (p : J × E) : P.remainder p = p.1.1.2 + (p.1.2 1).1 := by
  rw [HighData.remainder, drift, sub_zero, grad]
  change 0 + 0 + (p.1.1.2 + (p.1.2 1).1) = _
  simp

theorem comparison (p : J × E) :
    P.comparison p = P.remainder p + (p.1.1.1 + (p.1.2 0).1) := by
  rw [remainder]
  rfl

theorem a_mem : a ∈ P.points := by
  refine ⟨⟨mem_univ _, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rintro (_ | _) <;> norm_num [P, data, a, coord]
  · rintro (_ | _) <;> norm_num [P, data, a, coord, errorZero]
  · intro i hi
    obtain rfl : i = 1 := by omega
    rintro (_ | _) <;> norm_num [P, data, a, coord]
  · intro i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · change 0 ≤ (1 / 4 : ℝ) + 1 / 4
      norm_num
    · change 0 ≤ P.comparison a
      rw [comparison, remainder]
      norm_num [a]
  · rintro (_ | _) <;> norm_num [P, data, a, coord]

theorem b_mem : b ∈ P.monitorBox := by
  refine ⟨⟨mem_univ _, ?_⟩, ?_, ?_, ?_⟩
  · rintro (_ | _) <;> norm_num [P, data, b, coord]
  · rintro (_ | _) <;> norm_num [P, data, b, coord, errorZero]
  · intro i hi
    obtain rfl : i = 1 := by omega
    rintro (_ | _) <;> norm_num [P, data, b, coord]
  · rintro (_ | _) <;> norm_num [P, data, b, coord]

theorem b_excluded : b ∉ P.points := by
  intro h
  have h0 := h.2.2.2.1 0 (by decide)
  change 0 ≤ -(1 / 4 : ℝ) + -(1 / 4) at h0
  norm_num at h0

theorem position_bounds {p : J × E} (h : p ∈ P.monitorBox) :
    -(1 / 2) ≤ p.1.1.1 + (p.1.2 0).1 ∧ p.1.1.1 + (p.1.2 0).1 ≤ 1 / 2 := by
  have hy : 0 - 1 / 4 ≤ p.1.1.1 ∧ p.1.1.1 ≤ 0 + 1 / 4 := h.1.2 false
  have he : |(p.1.2 0).1| ≤ 1 / 4 := h.2.1 false
  constructor <;> linarith [abs_le.mp he]

theorem exact_bounds : HighExact P inner (-(1 / 2)) := by
  refine ⟨⟨⟨a, a_mem, drift _⟩, ?_⟩, ⟨⟨a, a_mem, ?_⟩, ?_⟩,
    ⟨⟨a, a_mem, noise _⟩, ?_⟩, ⟨⟨a, a_mem, ?_⟩, ?_⟩,
    fun i ↦ ⟨⟨a, a_mem, column i _⟩, ?_⟩, fun i ↦ ⟨⟨a, a_mem, column i _⟩, ?_⟩⟩
  · rintro _ ⟨p, _, rfl⟩
    exact (drift p).ge
  · rw [comparison, remainder]
    norm_num [a, inner, R]
  · rintro _ ⟨p, hp, rfl⟩
    exact hp.2.2.2.1 1 (by decide)
  · rintro _ ⟨p, hp, rfl⟩
    rw [noise]
    exact (abs_le.mp (hp.2.2.2.2 false)).1
  · rw [remainder]
    norm_num [a]
  · rintro _ ⟨p, hp, rfl⟩
    have h1 : 0 ≤ P.comparison p := hp.2.2.2.1 1 (by decide)
    rw [comparison] at h1
    linarith [(position_bounds (HighData.mem_points_iff_box_safe.mp hp).1).2]
  · rintro _ ⟨p, _, rfl⟩
    exact (column i p).ge
  · rintro _ ⟨p, _, rfl⟩
    exact (column i p).le

theorem lower {p : J × E} (h : p ∈ P.monitorBox) : -(5 / 4) ≤ P.remainder p := by
  have hy : 0 - 1 / 4 ≤ p.1.1.2 := (h.1.2 true).1
  have he : |(p.1.2 1).1| ≤ 1 := h.2.2.1 1 (by decide) false
  rw [remainder]
  linarith [(abs_le.mp he).1]

theorem common : CommonBound P L outer (-(5 / 4)) := by
  refine ⟨fun _ ↦ le_rfl, fun _ _ p _ ↦ (drift p).ge, ?_, ?_, fun _ _ _ h ↦ lower h,
    fun _ _ p _ i ↦ (column i p).ge, fun _ _ p _ i ↦ (column i p).le⟩
  · intro _ _ p h
    change -(7 / 4) ≤ P.comparison p
    rw [comparison]
    linarith [(position_bounds h).1, lower h]
  · intro _ _ p h
    change -(1 / 4) ≤ P.noise p
    rw [noise]
    exact (abs_le.mp (h.2.2.2 false)).1

theorem rows (u : Unit → ℝ) :
    (inner.withRemainder (-(1 / 2))).row u = u () - 3 / 4 ∧
    (outer.withRemainder (-(5 / 4))).row u = u () - 13 / 4 := by
  simp [Envelope.withRemainder, inner, outer, R, Envelope.row, Robust.robustRow,
    Robust.signedTerm]
  constructor <;> ring

theorem attained :
    P.drift b = outer.f ∧ P.remainder b = -(5 / 4) ∧ P.comparison b = outer.k ∧
      P.noise b = outer.d ∧ ∀ i, P.col i b = outer.lo i ∧ P.col i b = outer.hi i := by
  refine ⟨drift b, ?_, ?_, noise b, fun i ↦ ⟨column i b, column i b⟩⟩
  · rw [remainder]
    norm_num [b]
  · rw [comparison, remainder]
    norm_num [b, outer]

theorem tight (u : Unit → ℝ) :
    P.terminal b.1 (command P.dir u) b.2 = u () - 13 / 4 := by
  rw [P.expand b u, HighData.base, drift, noise, comparison, remainder]
  simp [column, b]
  ring

theorem physical (u : Unit → ℝ) : command P.dir u = u () := by
  simp [command, P, data, smul_eq_mul]

theorem feasible :
    (exact_bounds.program box rfl 0 zero_lt_one zero_lt_one).point.IsFeasible := by
  apply (exact_bounds.program_isFeasible_iff box rfl 0 zero_lt_one zero_lt_one).mpr
  refine ⟨fun _ ↦ 1, ?_, ?_⟩
  · rw [physical]
    norm_num [box]
  · rw [(rows _).1]
    norm_num

theorem rejected {B : Envelope Unit} {r : ℝ} (h : CommonBound P L B r) :
    ¬ (h.program box rfl 0 zero_lt_one zero_lt_one).point.IsFeasible := by
  intro hf
  obtain ⟨u, hu, hr⟩ := (h.program_isFeasible_iff box rfl 0 zero_lt_one zero_lt_one).mp hf
  have ht : 0 ≤ P.terminal b.1 (command P.dir u) b.2 := hr.trans (h.row_le hu b_mem)
  rw [tight] at ht
  change command P.dir u ∈ (InputBox.scalar (-2) 2).inputs at hu
  rw [physical, InputBox.mem_scalar] at hu
  linarith [hu.2]

example : (exact_bounds.program box rfl 0 zero_lt_one zero_lt_one).point.IsFeasible ∧
    ¬ (common.program box rfl 0 zero_lt_one zero_lt_one).point.IsFeasible :=
  ⟨feasible, rejected common⟩

end

end HighOuterBox
