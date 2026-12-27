module

public import ILeanSafeAutonomyCBF.EventDriven.Envelope
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod

set_option linter.style.header false

@[expose] public noncomputable section

open Set SafeAutonomyCBF.ModelMatching

namespace SafeAutonomyCBF.EventDriven

variable {E U ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Model state and the independent errors of orders 0 through m-1.
The highest error derivative is a separate input to this system. -/
abbrev Jet (E : Type*) (m : ℕ) := E × (Fin m → E)

/-- Data for a fixed event. The proposed levels must be checked against
the reconstructed output and the lower differential relations. -/
structure HighData (E U ι κ : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] (m : ℕ) where
  A : ControlAffineSystem E U
  b : E → ℝ
  α : ℕ → ℝ → ℝ
  dir : κ → U
  c : ι → E →L[ℝ] ℝ
  X : Set E
  center : E
  w : ι → ℝ
  v : ℕ → ι → ℝ
  s : ι → ℝ
  level : ℕ → Jet E m → ℝ

variable {m : ℕ}

/-- A segment uses only derivatives within its time domain. -/
def jetAt (m : ℕ) (x y : ℝ → E) (T : Set ℝ) (t : ℝ) : Jet E m :=
  (y t, fun i ↦ iteratedDerivWithin i.val (stateError x y) T t)

/-- Read out e even when a zero-length array is supplied. All safety
results below require positive order. -/
def errorZero (z : Jet E m) : E := if h : 0 < m then z.2 ⟨0, h⟩ else 0

/-- Insert a candidate highest derivative into the last velocity slot. -/
def injectLast (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) :
    E →L[ℝ] Jet E m :=
  (0 : E →L[ℝ] E).prod (ContinuousLinearMap.pi fun i : Fin m ↦
    if i.val + 1 < m then 0 else ContinuousLinearMap.id ℝ E)

namespace HighData

variable (P : HighData E U ι κ m)

/-- Model drift and the shift of the lower error derivatives. -/
def driftVec (z : Jet E m) : Jet E m :=
  (P.A.f z.1, fun i ↦ if h : i.val + 1 < m then z.2 ⟨i.val + 1, h⟩ else 0)

def inputVec (z : Jet E m) (u : U) : Jet E m := (P.A.g z.1 u, 0)

def velocity (z : Jet E m) (u : U) (d : E) : Jet E m :=
  P.driftVec z + P.inputVec z u + injectLast E m d

/-- The (7.23) intersection expressed in the reconstructed constrained levels. -/
def Safe (z : Jet E m) : Prop := ∀ i < m, 0 ≤ P.level i z

/-- The box keeps every derivative order distinct. Membership is never
inferred from triggering alone. -/
def points : Set (Jet E m × E) :=
  {p | p.1.1 ∈ modelBox P.c P.X P.center P.s ∧
    (∀ i, |P.c i (errorZero p.1)| ≤ P.w i) ∧
    (∀ k : Fin m, 0 < k.val → ∀ i, |P.c i (p.1.2 k)| ≤ P.v k.val i) ∧
    P.Safe p.1 ∧ ∀ i, |P.c i p.2| ≤ P.v m i}

/-- This check is local to a state, command and highest derivative.
Below the final order one must check all contributions, including the
effect of evaluating the model input field at a different state. -/
structure Consistent (z : Jet E m) (u : U) (d : E) : Prop where
  root : P.level 0 z = P.b (z.1 + errorZero z)
  smooth : ∀ i < m, DifferentiableAt ℝ (P.level i) z
  lower : ∀ i, i + 1 < m →
    P.level (i + 1) z = fderiv ℝ (P.level i) z (P.velocity z u d) + P.α i (P.level i z)

def grad (z : Jet E m) := fderiv ℝ (P.level (m - 1)) z

/-- Coefficient of the highest error derivative. -/
def highest (z : Jet E m) : E →L[ℝ] ℝ := (P.grad z).comp (injectLast E m)

/-- Frozen-error drift as in (7.24), differentiated only in the model state. -/
def drift (p : Jet E m × E) : ℝ :=
  P.A.iteratedLieF (fun y ↦ P.b (y + errorZero p.1)) m p.1.1

def comparison (p : Jet E m × E) : ℝ := P.α (m - 1) (P.level (m - 1) p.1)

def noise (p : Jet E m × E) : ℝ := P.highest p.1 p.2

/-- Remainder after the frozen drift. This includes all shifted lower
derivatives. No contribution of the current input is hidden here. -/
def remainder (p : Jet E m × E) : ℝ := P.grad p.1 (P.driftVec p.1) - P.drift p

def col (i : κ) (p : Jet E m × E) : ℝ := P.grad p.1 (P.inputVec p.1 (P.dir i))

/-- The actual last HOCBF expression in the lifted system. -/
def terminal (z : Jet E m) (u : U) (d : E) : ℝ :=
  P.grad z (P.velocity z u d) + P.α (m - 1) (P.level (m - 1) z)

end HighData

/-- Four scalar minima and both extrema of each input column, (7.24)–(7.28). -/
structure HighExact (P : HighData E U ι κ m) (R : Envelope κ) (r : ℝ) : Prop where
  drift : IsLeast (P.drift '' P.points) R.f
  comparison : IsLeast (P.comparison '' P.points) R.k
  noise : IsLeast (P.noise '' P.points) R.d
  remainder : IsLeast (P.remainder '' P.points) r
  lo : ∀ i, IsLeast (P.col i '' P.points) (R.lo i)
  hi : ∀ i, IsGreatest (P.col i '' P.points) (R.hi i)

/-- Fold the extra constant of (7.27) into the existing event program. -/
def Envelope.withRemainder (R : Envelope κ) (r : ℝ) : Envelope κ := { R with f := R.f + r }

end SafeAutonomyCBF.EventDriven
