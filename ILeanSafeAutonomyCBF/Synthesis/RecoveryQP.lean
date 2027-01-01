module

public import ILeanSafeAutonomyCBF.Synthesis.OCBF
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-! # First-order recovery decisions (8.37)–(8.38)

Only the violated row is replaced. The box, the remaining hard rows and the
soft tracking inequality still use the same input. The book asks for a
strictly positive rate. This need not define a closed feasible set.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF

namespace Recovery

structure Program (U : Type*) where
  base : PointProblem U
  rate : U → ℝ
  K : ℝ

namespace Program

variable {U : Type*} (Q : Program U)

def Feasible (z : (U × ℝ) × ℝ) : Prop :=
  Q.base.Feasible z.1 ∧ 0 < z.2 ∧ z.2 ≤ Q.rate z.1.1

def cost (z : (U × ℝ) × ℝ) : ℝ := Q.base.cost z.1 - Q.K * z.2

def IsOptimal (z : (U × ℝ) × ℝ) : Prop :=
  Q.Feasible z ∧ ∀ y, Q.Feasible y → Q.cost z ≤ Q.cost y

def positive : Set U := {u ∈ Q.base.hard | 0 < Q.rate u}

def canonical (u : U) : (U × ℝ) × ℝ := ((u, Q.base.bestSlack u), Q.rate u)

def reduced (u : U) : ℝ := Q.base.reducedCost u - Q.K * Q.rate u

theorem canonical_iff (u : U) : Q.Feasible (Q.canonical u) ↔ u ∈ Q.positive :=
  ⟨fun h ↦ ⟨h.1.1, h.2.1⟩, fun h ↦ ⟨⟨h.1, le_max_right _ _⟩, h.2, le_rfl⟩⟩

theorem feasible_iff : (∃ z, Q.Feasible z) ↔ Q.positive.Nonempty :=
  ⟨fun ⟨z, h⟩ ↦ ⟨z.1.1, h.1.1, h.2.1.trans_le h.2.2⟩,
    fun ⟨u, h⟩ ↦ ⟨_, (Q.canonical_iff u).mpr h⟩⟩

end Program

end Recovery

namespace FreeOCP.Tracking

variable {E U ι κ σ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {P : FreeOCP E U ι κ σ}
  (D : P.Tracking) (C : OCBFSpec E σ κ) (j : HardRow σ κ) (K t : ℝ) (x : E)

/-- Use for a first-order barrier j. Start a new problem at the violation
time. No disturbance bound is implicitly subtracted from the nominal rate. -/
def recoveryQP : Recovery.Program U where
  base := { D.ocbf C t x with
    hard := {u ∈ P.sys.inputs | ∀ i, i ≠ j → u ∈ (hardRow P C t x i).inputs} }
  rate u := fderiv ℝ (P.hardBarrier j) x (P.sys.f x + P.sys.g x u)
  K := K

theorem recovery_feasible_iff (u : U) (δ c : ℝ) :
    (D.recoveryQP C j K t x).Feasible ((u, δ), c) ↔
      (u ∈ P.sys.inputs ∧ ∀ i, i ≠ j → u ∈ (hardRow P C t x i).inputs) ∧
      (D.ocbf C t x).residual u ≤ δ ∧ 0 < c ∧ c ≤ (D.recoveryQP C j K t x).rate u := by
  unfold Recovery.Program.Feasible PointProblem.Feasible
  exact and_assoc

end FreeOCP.Tracking

end SafeAutonomyCBF
