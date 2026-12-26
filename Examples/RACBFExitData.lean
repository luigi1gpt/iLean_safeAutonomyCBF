module

public import Examples.RACBFBraking
public import Examples.RACBFExitFlow
public import Examples.RACBFHoldData
public import ILeanSafeAutonomyCBF.Adaptive.RelaxationStep
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A ready state with a narrow admissible input range in §6.3.3

Keep the corrected main gain 0.12 and auxiliary gain 0.1. This is a
different initial state from the first optimal hold of the book example.
The command ranges hold before minimization, independently of the slacks.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.PACBF SafeAutonomyCBF.RACBF.Gap
open Examples.ACC (gap rel)
open Examples.ACCResistance (table Model)
open Examples.PACBFACC (noisyRoad)
open Examples.RACBFACC (Cmd margin)
open Examples.RACBFHold (k)
open Examples.RACBFOptimalRun

namespace Examples.RACBFExit

@[expose] public noncomputable section

def Q := program k noisyRoad 0 start

def first (y : State) :=
  level k 4 (gap table.l₀ y.1) (rel table.vp y.1) y.2.1 y.2.2

def reserve (s : ℝ) (y : State) := margin k noisyRoad s 4 (9/10) y.1 y.2.1 y.2.2

theorem initial_values :
    first start = 88/1000 ∧ start.2.2 + 1/10 * (start.2.1 - 1) = 1/5 ∧
    reserve 0 start = 533/330000 := by
  norm_num [first, start, level, k, gap, rel, reserve, margin, cap, table, Model.acceleration,
    Model.resistance, Real.sign_of_pos, noisyRoad, ForceBounds.lower, PACBFForce.limits]

theorem ready : Ready k noisyRoad 0 start := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [start]
  · norm_num [gap, start, table]
  · change 0 ≤ first start
    rw [initial_values.1]
    norm_num
  · norm_num [start]
  · rw [initial_values.2.1]
    norm_num
  · change 0 ≤ reserve 0 start
    rw [initial_values.2.2]
    norm_num

theorem attained : ∃ z, Q.IsOptimal z := optimum ready

variable {z : Cmd} {f : ℝ → State}

/-- No selection of an optimizer or of the two slacks is used. -/
theorem ranges (hz : Q.Feasible z) :
    ForceOK z.1.1 ∧ z.1.2 ∈ Icc (-1/5 : ℝ) (-1/5 + 533/330000) ∧
      table.acceleration 25 z.1.1 ∈ Icc (-800849/330000 : ℝ) (-24252/10000) := by
  obtain ⟨hu, ha, hm⟩ := hz.1
  have hl := ((noisyRoad.mem_iff 0 _).mp hu).1
  norm_num [noisyRoad, ForceBounds.lower, PACBFForce.limits, table] at hl
  norm_num [start, k, aux, main, table, rel, gap, Model.acceleration, Model.resistance,
    Real.sign_of_pos] at ha hm ⊢
  unfold ForceOK
  simp only [mem_Icc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem exists_flow (hz : Q.Feasible z) : ∃ f, Flow start z storm f :=
  flow_exists (exists_sol (ranges hz).1)

/-- Integrate the acceleration and velocity bounds for the two auxiliary states. -/
theorem auxiliary (hz : Q.Feasible z) (hf : Flow start z storm f)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 10)) :
    (f t).2.2 ∈ Icc (-2/100 : ℝ) 0 ∧ (f t).2.1 ∈ Icc (2998/1000 : ℝ) 3 := by
  have hn := (ranges hz).2.1
  have dq : ∀ s ∈ Icc (0 : ℝ) (1 / 10), HasDerivWithinAt (fun τ ↦ (f τ).2.2) z.1.2
      (Icc 0 (1 / 10)) s := fun s hs ↦ (hf.2.2 s hs).2
  have hq (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (1 / 10)) : (f s).2.2 ∈ Icc (-2/100 : ℝ) 0 := by
    have l := margin_lower_on (dm := fun _ ↦ z.1.2) dq (fun _ _ ↦ hn.1) hs
    have u := margin_upper (dm := fun _ ↦ z.1.2) (c := 0) dq
      (fun _ _ ↦ by linarith [hn.2]) hs
    simp only [hf.1, start] at l u
    constructor <;> linarith [hs.2]
  have dr : ∀ s ∈ Icc (0 : ℝ) (1 / 10), HasDerivWithinAt (fun τ ↦ (f τ).2.1) (f s).2.2
      (Icc 0 (1 / 10)) s := fun s hs ↦ (hf.2.2 s hs).1
  have l := margin_lower_on (dm := fun s ↦ (f s).2.2) dr (fun s hs ↦ (hq s hs).1) ht
  have u := margin_upper (dm := fun s ↦ (f s).2.2) dr (fun s hs ↦ (hq s hs).2) ht
  simp only [hf.1, start] at l u
  exact ⟨hq t ht, by constructor <;> linarith [ht.2]⟩

end
end Examples.RACBFExit
