module

public import ILeanSafeAutonomyCBF.EventDriven.Hold
public import ILeanSafeAutonomyCBF.Robust.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

set_option linter.style.header false

@[expose] public noncomputable section

open Set SafeAutonomyCBF.ModelMatching

namespace SafeAutonomyCBF.EventDriven

variable {E U ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Geometry and output of the safe search domain in (7.12)–(7.15). -/
structure Cell (E ι : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  c : ι → E →L[ℝ] ℝ
  X : Set E
  center : E
  w : ι → ℝ
  v : ι → ℝ
  s : ι → ℝ
  b : E → ℝ

/-- Entries are the model state, state error and velocity error, in that order. -/
def Cell.points (C : Cell E ι) : Set (E × E × E) :=
  {p | p.1 ∈ modelBox C.c C.X C.center C.s ∧ (∀ i, |C.c i p.2.1| ≤ C.w i) ∧
    0 ≤ C.b (p.1 + p.2.1) ∧ ∀ i, |C.c i p.2.2| ≤ C.v i}

def Cell.drift (C : Cell E ι) (A : ControlAffineSystem E U) (p : E × E × E) : ℝ :=
  fderiv ℝ C.b (p.1 + p.2.1) (A.f p.1)

def Cell.comparison (C : Cell E ι) (α : ℝ → ℝ) (p : E × E × E) : ℝ :=
  α (C.b (p.1 + p.2.1))

def Cell.noise (C : Cell E ι) (p : E × E × E) : ℝ :=
  fderiv ℝ C.b (p.1 + p.2.1) p.2.2

def Cell.col (C : Cell E ι) (A : ControlAffineSystem E U) (z : U) (p : E × E × E) : ℝ :=
  fderiv ℝ C.b (p.1 + p.2.1) (A.g p.1 z)

/-- A numerical certificate, with both sign branches available before the QP. -/
structure Envelope (κ : Type*) where
  f : ℝ
  k : ℝ
  d : ℝ
  lo : κ → ℝ
  hi : κ → ℝ

/-- Left hand side of (7.16). -/
def Envelope.row [Fintype κ] (R : Envelope κ) (u : κ → ℝ) : ℝ :=
  Robust.robustRow (R.f + R.k + R.d) R.lo R.hi u

/-- Attainment is part of the specification. Empty domains have no exact extrema. -/
structure Exact (C : Cell E ι) (A : ControlAffineSystem E U) (α : ℝ → ℝ)
    (dir : κ → U) (R : Envelope κ) : Prop where
  drift : IsLeast (C.drift A '' C.points) R.f
  comparison : IsLeast (C.comparison α '' C.points) R.k
  noise : IsLeast (C.noise '' C.points) R.d
  lo : ∀ i, IsLeast (C.col A (dir i) '' C.points) (R.lo i)
  hi : ∀ i, IsGreatest (C.col A (dir i) '' C.points) (R.hi i)

/-- Reconstruct the held input from the coordinates used by the robust row. -/
def command [Fintype κ] (dir : κ → U) (u : κ → ℝ) : U := ∑ i, u i • dir i

/-- The three input-independent terms optimized together in Remark 7.1. -/
def Cell.base (C : Cell E ι) (A : ControlAffineSystem E U) (α : ℝ → ℝ) (p : E × E × E) : ℝ :=
  C.drift A p + C.comparison α p + C.noise p

end SafeAutonomyCBF.EventDriven
