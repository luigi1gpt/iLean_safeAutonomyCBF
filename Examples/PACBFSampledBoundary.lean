module

public import Examples.PACBFSampledPaths
public import Examples.PACBFSampledQP
public import Mathlib.Analysis.SpecialFunctions.Exp
import ILeanSafeAutonomyCBF.Dynamics.ConstantInput
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A sharp one-step condition at the sampled activation in counterexample 130

At time one the first control coordinate must vanish. The second is free
in the full box interval. Only its lower endpoint can be held for a
positive time without losing feasibility.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.PACBF

namespace Examples.PACBFSampled

@[expose] public noncomputable section

/-- The first coordinate of any feasible input at activation is zero. -/
theorem boundary_first {z : Cmd} (hz : (point 1 (path 1)).Feasible z) :
    z.1.1 0 = 0 := by
  obtain ⟨hu, _, hv⟩ := (feasible_iff _ _ _).mp hz
  rw [exact_value] at hv
  exact le_antisymm (hu 0).2 (by simpa [path] using hv)

/-- Solve the scalar equation with second input b and initial margin zero. -/
def boundaryPosition (b t : ℝ) : ℝ :=
  if b = 0 then (1 - t) ^ 3 else
    ((1 + b) / b) * (Real.exp (-b * (t - 1) ^ 3) - 1)

def boundaryPath (b t : ℝ) : State := ((boundaryPosition b t, t - 1), 0)

theorem boundary_deriv (b t : ℝ) :
    HasDerivAt (boundaryPosition b)
      (-3 * (t - 1) ^ 2 - 3 * (t - 1) ^ 2 * (1 + boundaryPosition b t) * b) t := by
  have ht := hasDerivAt_id' t
  by_cases hb : b = 0
  · subst b
    unfold boundaryPosition
    simp only [ite_true]
    convert! (ht.const_sub 1).pow 3 using 1
    ring
  · unfold boundaryPosition
    simp only [ite_eq_right hb]
    have h := (((((ht.sub_const 1).pow 3).const_mul (-b)).exp).sub_const 1).const_mul
      ((1 + b) / b)
    convert! h using 1
    norm_num
    field_simp
    ring

/-- One explicit path works on every hold interval for this command. -/
theorem boundary_hold {z : Cmd} (hz : (point 1 (path 1)).Feasible z) (d : ℝ) :
    IsHold S A 1 d (path 1) z.1 (boundaryPath (z.1.1 1)) := by
  refine ⟨by simp [boundaryPath, path, boundaryPosition], ?_⟩
  intro t _
  have h := (boundary_deriv (z.1.1 1) t).prodMk ((hasDerivAt_id' t).sub_const 1)
  convert! (h.prodMk (hasDerivAt_const t (0 : Z))).hasDerivWithinAt using 1
  apply Prod.ext _ (Subsingleton.elim _ _)
  change S.f (boundaryPath _ t).1 + S.g (boundaryPath _ t).1 0 +
    S.g (boundaryPath _ t).1 z.1.1 = _
  rw [map_zero, add_zero, dynamics, boundary_first hz, add_zero]
  rfl

theorem boundary_hold_exists {z : Cmd} (hz : (point 1 (path 1)).Feasible z) :
    ∃ p, ∀ d, IsHold S A 1 d (path 1) z.1 p :=
  ⟨_, boundary_hold hz⟩

variable {z : Cmd} {d : ℝ} {p : ℝ → State}

theorem boundary_hold_unique (hz : (point 1 (path 1)).Feasible z)
    (hp : IsHold S A 1 d (path 1) z.1 p) :
    EqOn p (boundaryPath (z.1.1 1)) (Icc 1 d) :=
  constantInput_unique hp.2 (boundary_hold hz d).2 (hp.1.trans (boundary_hold hz d).1.symm)

theorem boundary_negative {b t : ℝ} (hb : -1 < b) (hb' : b ≤ 0) (ht : 1 < t) :
    boundaryPosition b t < 0 := by
  unfold boundaryPosition
  rcases hb'.eq_or_lt with h | h
  · rw [ite_eq_left h, (show Odd 3 from ⟨1, rfl⟩).pow_neg_iff, sub_neg]
    exact ht
  · rw [ite_eq_right h.ne]
    have hp := mul_pos (neg_pos.mpr h) (pow_pos (sub_pos.mpr ht) 3)
    exact mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg (by linarith) h)
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr hp))

/-- Every other choice loses physical safety at every later hold time. -/
theorem boundary_unsafe (hz : (point 1 (path 1)).Feasible z)
    (hp : IsHold S A 1 d (path 1) z.1 p) (hb : z.1.1 1 ≠ -1)
    {t : ℝ} (ht : t ∈ Ioc 1 d) : D.b (p t).1 < 0 := by
  rw [boundary_hold_unique hz hp (Ioc_subset_Icc_self ht)]
  have hu := ((feasible_iff _ _ _).mp hz).1 1
  exact boundary_negative (lt_of_le_of_ne hu.1 (Ne.symm hb)) hu.2 ht.1

/-- The unique viable second input preserves both safety and the executed
row on the closed interval. The terminal weight need not be four. -/
theorem boundary_execution (hz : (point 1 (path 1)).Feasible z)
    (hp : IsHold S A 1 d (path 1) z.1 p) (hb : z.1.1 1 = -1) :
    ∀ t ∈ Icc 1 d, p t ∈ safe S A D t ∧
      z.1 ∈ PACBF.inputs S A D (value S A D) t (p t) z.2.1 ∧
      value S A D (p t) z.2.1 z.1 = 0 := by
  intro t ht
  rw [boundary_hold_unique hz hp ht, hb]
  have hv : value S A D (boundaryPath (-1) t) z.2.1 z.1 = 0 := by
    rw [exact_value, boundary_first hz, hb]
    norm_num [boundaryPath, boundaryPosition]
  refine ⟨⟨?_, ?_⟩,
    ⟨(decisions_iff _ _ _).mpr ((feasible_iff _ _ _).mp hz).1, hv.ge⟩, hv⟩
  · intro j hj
    change j < 1 at hj
    obtain rfl : j = 0 := by omega
    change 0 ≤ boundaryPosition (-1) t
    norm_num [boundaryPosition]
  · intro j hj
    change j + 1 < 1 at hj
    omega

/-- Re-solving at any later endpoint is feasible exactly for b = −1. -/
theorem boundary_successor_iff (hz : (point 1 (path 1)).Feasible z)
    (hd : 1 < d) (hp : IsHold S A 1 d (path 1) z.1 p) :
    (point d (p d)).IsFeasible ↔ z.1.1 1 = -1 := by
  have ht : d ∈ Icc 1 d := right_mem_Icc.mpr hd.le
  constructor
  · intro hf
    rcases (isFeasible_iff _ _).mp hf with hx | hs
    · by_contra hb
      exact (not_lt_of_ge hx) (boundary_unsafe hz hp hb (right_mem_Ioc.mpr hd))
    · rw [boundary_hold_unique hz hp ht] at hs
      exact (sub_ne_zero.mpr hd.ne' hs).elim
  · intro hb
    obtain ⟨hu, hr, _⟩ := (feasible_iff _ _ _).mp hz
    exact ⟨z, (feasible_iff _ _ _).mpr ⟨hu, hr, (boundary_execution hz hp hb d ht).2.2.ge⟩⟩

theorem boundary_execution_iff (hz : (point 1 (path 1)).Feasible z)
    (hd : 1 < d) (hp : IsHold S A 1 d (path 1) z.1 p) :
    (∀ t ∈ Icc 1 d, p t ∈ safe S A D t ∧
      z.1 ∈ PACBF.inputs S A D (value S A D) t (p t) z.2.1) ↔ z.1.1 1 = -1 := by
  refine ⟨fun h ↦ (boundary_successor_iff hz hd hp).mp ?_, ?_⟩
  · obtain ⟨hu, hr, _⟩ := (feasible_iff _ _ _).mp hz
    exact ⟨z, (feasible_iff _ _ _).mpr
      ⟨hu, hr, (h d (right_mem_Icc.mpr hd.le)).2.2⟩⟩
  · intro hb t ht
    have hs := boundary_execution hz hp hb t ht
    exact ⟨hs.1, hs.2.1⟩

/-- Keep the original objective and add the sharp linear constraint. -/
def boundaryProgram : Program W 0 :=
  { point 1 (path 1) with
    domain := {w ∈ (point 1 (path 1)).domain | w.1 1 = -1} }

theorem boundaryProgram_feasible (z : Cmd) :
    boundaryProgram.Feasible z ↔ (point 1 (path 1)).Feasible z ∧ z.1.1 1 = -1 :=
  ⟨fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

/-- Existence of a hold and feasibility after every such hold are part
of the test. The endpoint d need not be an integer sampling time. -/
theorem boundaryProgram_iff (hd : 1 < d) (z : Cmd) :
    boundaryProgram.Feasible z ↔ (point 1 (path 1)).Feasible z ∧
      (∃ p, IsHold S A 1 d (path 1) z.1 p) ∧
      ∀ p, IsHold S A 1 d (path 1) z.1 p → (point d (p d)).IsFeasible := by
  rw [boundaryProgram_feasible]
  constructor
  · rintro ⟨hz, hb⟩
    exact ⟨hz, ⟨_, boundary_hold hz d⟩, fun _ hp ↦ (boundary_successor_iff hz hd hp).mpr hb⟩
  · rintro ⟨hz, ⟨q, hq⟩, hf⟩
    exact ⟨hz, (boundary_successor_iff hz hd hq).mp (hf q hq)⟩

def boundaryOpt : Cmd := ((vec 0 (-1), 0), 4, 0)

theorem boundaryOpt_feasible : boundaryProgram.Feasible boundaryOpt := by
  refine (boundaryProgram_feasible _).mpr ⟨(feasible_iff _ _ _).mpr ⟨?_, by
    change (0 : ℝ) ≤ 4
    norm_num, ?_⟩, rfl⟩
  · change vec 0 (-1) ∈ box
    rw [← boundary_continuation.2.1]
    exact holdInput_mem le_rfl
  · rw [exact_value]
    norm_num [boundaryOpt, path]

theorem boundary_cost {w : Cmd} (hw : boundaryProgram.Feasible w) :
    boundaryProgram.cost w = 1 / 4 + (w.2.1 - 4) ^ 2 / 2 := by
  obtain ⟨h, hb⟩ := (boundaryProgram_feasible _).mp hw
  change cost w = _
  rw [cost_eq, effort, boundary_first h, hb]
  ring

theorem boundaryOpt_cost : boundaryProgram.cost boundaryOpt = 1 / 4 := by
  rw [boundary_cost boundaryOpt_feasible]
  norm_num [boundaryOpt]

theorem boundary_minimum : boundaryProgram.IsOptimal boundaryOpt := by
  refine ⟨boundaryOpt_feasible, fun w hw ↦ ?_⟩
  rw [boundaryOpt_cost, boundary_cost hw]
  exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (by norm_num))

theorem boundary_unique (w : Cmd) (hw : boundaryProgram.IsOptimal w) : w = boundaryOpt := by
  obtain ⟨h, hb⟩ := (boundaryProgram_feasible _).mp hw.1
  have hc := hw.2 _ boundaryOpt_feasible
  rw [boundary_cost hw.1, boundaryOpt_cost] at hc
  have hr : w.2.1 = 4 := by
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    linarith [sq_nonneg (w.2.1 - 4)]
  refine Prod.ext (Prod.ext ?_ (Subsingleton.elim _ _)) (Prod.ext hr (Subsingleton.elim _ _))
  ext i
  fin_cases i
  · exact boundary_first h
  · exact hb

end

end Examples.PACBFSampled
