module

public import Examples.Unicycle
public import ILeanSafeAutonomyCBF.Learning.StateLabels
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The two-disk robot of §5.2.6

Use (x,y,θ,v) as in (5.13) and Euclidean effort on (turn,acceleration).
The map, bounds and sample time follow §§5.1.5 and 5.2.6. Unit linear
gains, the axial tracking penalty and both starts are project choices.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.Learning

namespace Examples.RobotDisks

@[expose] public noncomputable section

abbrev State := ℝ × ℝ × ℝ × ℝ
abbrev Input := EuclideanSpace ℝ (Fin 2)

def box : InputBox Input (Fin 2) := InputBox.euclidean ![-0.2, -0.5] ![0.2, 0.5]

def S : ControlAffineSystem State Input where
  f z := (z.2.2.2 * Real.cos z.2.2.1, z.2.2.2 * Real.sin z.2.2.1, 0, 0)
  g _ := ContinuousLinearMap.prod 0 <| ContinuousLinearMap.prod 0 <|
    (EuclideanSpace.proj 0).prod (EuclideanSpace.proj 1)
  inputs := box.inputs
  closed_inputs := box.isClosed_inputs
  drift_lip := by
    apply ContDiff.locallyLipschitz (𝕂 := ℝ)
    fun_prop
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def flow (z : State) (u : Input) : State :=
  (z.2.2.2 * Real.cos z.2.2.1, z.2.2.2 * Real.sin z.2.2.1, u 0, u 1)

theorem dynamics (z : State) (u : Input) : S.f z + S.g z u = flow z u := by
  simp [S, flow]

theorem inputs (u : Input) : u ∈ S.inputs ↔
    (-0.2 ≤ u 0 ∧ u 0 ≤ 0.2) ∧ (-0.5 ≤ u 1 ∧ u 1 ≤ 0.5) := by
  refine ⟨fun h ↦ ⟨h 0, h 1⟩, fun h i ↦ ?_⟩
  fin_cases i
  · exact h.1
  · exact h.2

theorem norm_sq (u : Input) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

def center (j : Bool) : ℝ × ℝ := if j then (31, 19) else (22, 28)
def geo (j : Bool) (w : ℝ) (z : State) : Unicycle.State :=
  (z.1 - (center j).1, z.2.1 - (center j).2, z.2.2.2, z.2.2.1, w)
def b (j : Bool) (z : State) := Unicycle.margin 7 (geo j 0 z)

def axis (x v : ℝ) : State := (x, 28, 0, v)
def good := axis 1 1.5
def bad := axis 12.5 1.5
def straight (t : ℝ) := axis (1 + 1.5 * t) 1.5
def cruise : Trial State Input := ⟨straight, fun _ ↦ 0⟩

def Safe (z : State) : Prop := (∀ j, 0 ≤ b j z) ∧ z.2.2.2 ∈ Icc 0 2

/-- Feasibility of the physical finite-horizon problem. The destination
has a terminal penalty, so arrival is tested separately. -/
def FeasibleStart (z : State) : Prop :=
  ∃ (x : ℝ → State) (u : ℝ → Input), x 0 = z ∧
    IsSolutionOn (S.closedLoop fun p ↦ u p.1) x (Icc 0 6) ∧
    ∀ t ∈ Icc (0 : ℝ) 6, u t ∈ S.inputs ∧ Safe (x t)

theorem safe_axis (x v : ℝ) (hx : x ≤ 15) (hv : v ∈ Icc (0 : ℝ) 2) :
    Safe (axis x v) := by
  refine ⟨fun j ↦ ?_, hv⟩
  simp only [b, Unicycle.margin, Unicycle.radius, Unicycle.X, Unicycle.Y, geo, axis,
    sub_nonneg, ← sq]
  apply Real.le_sqrt_of_sq_le
  cases j <;> norm_num [center] <;> nlinarith [sq_nonneg (x - 15), sq_nonneg (x - 31)]

def O : Online Unit State Input Bool where
  S := S
  τ := SampledData.Schedule.periodic 0 0.1 (by norm_num)
  steps := 60
  initial := good
  b j := b j ∘ Prod.snd
  Family := Unit
  kind _ := ()
  order _ := 2
  scale _ _ _ := 1
  exponent _ _ _ := 1
  V z := z.2.2.1 ^ 2 + (z.2.2.2 - 1.5) ^ 2
  rate := 10
  C d := d ^ 2
  weight := 1
  weight_nonneg := zero_le_one

theorem tick (n : ℕ) : O.τ.tick n = (n : ℝ) / 10 := by
  simp [O, SampledData.Schedule.periodic]
  ring

theorem clf_axis (x v : ℝ) (u : Input) :
    S.clfValue O.V O.rate (axis x v) u = 2 * (v - 1.5) * u 1 + 10 * (v - 1.5) ^ 2 := by
  have hd (w : State) :
      fderiv ℝ O.V (axis x v) w = 2 * (v - 1.5) * w.2.2.2 := by
    have h := hasFDerivAt_snd (𝕜 := ℝ) (p := axis x v)
    have he := (h.snd.fst.pow 2).add ((h.snd.snd.sub_const 1.5).pow 2)
    erw [he.fderiv]
    simp [axis]
  rw [clfValue, lieF, lieG, ContinuousLinearMap.comp_apply, hd, hd]
  change 2 * (v - 1.5) * 0 + 2 * (v - 1.5) * u 1 +
    10 * (0 ^ 2 + (v - 1.5) ^ 2) = _
  ring

theorem quadratic (t : ℝ) (z : State) :
    (O.problem () (t, z)).IsQuadraticProgram ((Fin 2 × Bool) ⊕ Option Bool) :=
  Online.isQP_box box rfl isQuadraticObjective_norm_sq

end

end Examples.RobotDisks
