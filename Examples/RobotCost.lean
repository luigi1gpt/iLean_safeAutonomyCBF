module

public import Examples.Robot
public import ILeanSafeAutonomyCBF.Optimization.QuadraticProgram
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! # Section 3.5. Force, force rate and terminal distance

The physical input is (angular acceleration, force). After lifting, only
the second decision changes meaning. The Euclidean distance below avoids
the default maximum norm on a product of two copies of ℝ.
-/

open SafeAutonomyCBF Examples.Unicycle

namespace Examples.Robot

@[expose] public noncomputable section

def terminalDistance (z : State) : ℝ :=
  Real.sqrt (((position z).1 - target.1) ^ 2 + ((position z).2 - target.2) ^ 2)

/-- The book's finite-horizon cost, with physical (unscaled) force. -/
def bookCost (p T : ℝ) (x : ℝ → State) (u : ℝ → Input) : ℝ :=
  (∫ t in (0 : ℝ)..T, (u t).1 ^ 2 + (u t).2 ^ 2) + p * terminalDistance (x T)

/-- Freeze the current force s, with w = (angular acceleration, force rate). -/
def rawEffort (s : ℝ) (w : Input) := w.1 ^ 2 + s ^ 2

/-- A different objective which directly regularizes the rate. -/
def rateEffort (w : Input) := w.1 ^ 2 + w.2 ^ 2

def physical (s : ℝ) (w : Input) (t : ℝ) : Input := (w.1, s + t * w.2)

/-- Exact running cost over one hold of length h, without a terminal penalty. -/
def holdEffort (h s : ℝ) (w : Input) :=
  h * (w.1 ^ 2 + s ^ 2) + h ^ 2 * (s * w.2) + h ^ 3 * (w.2 ^ 2 / 3)

theorem rawEffort_quadratic (s : ℝ) : IsQuadraticObjective (rawEffort s) := by
  let f := ContinuousLinearMap.fst ℝ ℝ ℝ
  refine ⟨f.smulRight f, 0, s ^ 2, fun w ↦ ?_⟩
  change w.1 ^ 2 + s ^ 2 = w.1 * w.1 + 0 + s ^ 2
  ring

theorem rateEffort_quadratic : IsQuadraticObjective rateEffort := by
  let f := ContinuousLinearMap.fst ℝ ℝ ℝ
  let g := ContinuousLinearMap.snd ℝ ℝ ℝ
  refine ⟨f.smulRight f + g.smulRight g, 0, 0, fun w ↦ ?_⟩
  change w.1 ^ 2 + w.2 ^ 2 = w.1 * w.1 + w.2 * w.2 + 0 + 0
  ring

theorem holdEffort_quadratic (h s : ℝ) : IsQuadraticObjective (holdEffort h s) := by
  let f := ContinuousLinearMap.fst ℝ ℝ ℝ
  let g := ContinuousLinearMap.snd ℝ ℝ ℝ
  refine ⟨h • f.smulRight f + (h ^ 3 / 3) • g.smulRight g, (h ^ 2 * s) • g,
    h * s ^ 2, fun w ↦ ?_⟩
  change _ = h * (w.1 * w.1) + h ^ 3 / 3 * (w.2 * w.2) + h ^ 2 * s * w.2 + h * s ^ 2
  unfold holdEffort
  ring

theorem holdEffort_eq_integral (h s : ℝ) (w : Input) :
    holdEffort h s w =
      ∫ t in (0 : ℝ)..h, (physical s w t).1 ^ 2 + (physical s w t).2 ^ 2 := by
  have hd (t : ℝ) : HasDerivAt (fun r ↦ holdEffort r s w)
      ((physical s w t).1 ^ 2 + (physical s w t).2 ^ 2) t := by
    have d := hasDerivAt_id' t
    convert (((d.mul_const (w.1 ^ 2 + s ^ 2)).add
      ((d.pow 2).mul_const (s * w.2))).add ((d.pow 3).mul_const (w.2 ^ 2 / 3))) using 1
    · rfl
    · simp [physical]
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    (by unfold physical; exact (by fun_prop : Continuous _).intervalIntegrable _ _)]
  simp [holdEffort]

theorem bookCost_hold (p h s : ℝ) (w : Input) (x : ℝ → State) :
    bookCost p h x (physical s w) = holdEffort h s w + p * terminalDistance (x h) := by
  rw [bookCost, holdEffort_eq_integral]

end

end Examples.Robot
