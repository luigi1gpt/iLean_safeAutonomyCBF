module

public import Examples.PACBFACC
public import ILeanSafeAutonomyCBF.Adaptive.RelaxationGap
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Frozen RACBF cruise controller, §6.3.3

Use the two scalar controls (force, ν), one auxiliary CLF slack and one speed
CLF slack. The nonnegative scalar field of Program stores the first slack.
Both tracking inequalities can always be met. The numerical scales are not
hard bounds on the decision variables.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.PACBF
open Examples.ACC (gap rel)
open Examples.ACCResistance (table desired rate)

namespace Examples.RACBFACC

@[expose] public noncomputable section

abbrev Cmd := Choice (ℝ × ℝ) 1

/-- The two occurrences of Pᵣ in (6.33) are charged separately. -/
def cost (η P : ℝ) (z : Cmd) :=
  (η * (z.1.1 / table.mass) ^ 2 + P * z.1.2 ^ 2 + P * z.2.1 ^ 2 +
    η * z.2.2 0 ^ 2) / PACBFACC.scale

/-- Error q + κ(r − target) in (6.31), differentiated along (q, ν). -/
def tracking (target κ r q ν : ℝ) :=
  2 * (q + κ * (r - target)) * (ν + κ * q) + rate * (q + κ * (r - target)) ^ 2

def hardAt (k : ℝ) (B : ForceBounds) (t ρ σ : ℝ) (x : ℝ × ℝ) (r q : ℝ) : Set (ℝ × ℝ) :=
  {w | w.1 ∈ (B.box.atTime t).inputs ∧
    0 ≤ RACBF.Gap.aux (1/10) 1 1 r q w.2 ∧
    0 ≤ RACBF.Gap.main k 1 ρ σ (gap table.l₀ x) (rel table.vp x) r q
      (table.acceleration x.1 w.1) w.2}

def hard := hardAt (1/10)

/-- The first main gain may be adjusted for a larger disturbance budget.
Keep the CLF target separate from the 1 m floor. -/
def gained (k η P target κ : ℝ) (B : ForceBounds) (t ρ σ : ℝ) (x : ℝ × ℝ)
    (r q : ℝ) : Program (ℝ × ℝ) 1 where
  domain := hardAt k B t ρ σ x r q
  offset w := -tracking target κ r q w.2
  slope := 1
  soft w _ := table.soft desired rate x w.1
  cost := cost η P

def tuned := gained (1/10)

/-- The first experiment. We choose the initial r as the CLF target. -/
def point := tuned (Real.exp (-4)) (1/2) 3 (1/10)

/-- Weights of the comparison in Figs. 6.9–6.10. -/
def comparison := tuned (5/1000) (495/1000) 3 (1/10)

def command (x : ℝ × ℝ) (r q u ν : ℝ) : Cmd :=
  ((u, ν), max 0 (tracking 3 (1/10) r q ν), fun _ ↦ max 0 (table.soft desired rate x u))

theorem gained_command_iff (k η P : ℝ) (B : ForceBounds) (t ρ σ : ℝ) (x : ℝ × ℝ) (r q u ν : ℝ) :
    (gained k η P 3 (1/10) B t ρ σ x r q).Feasible (command x r q u ν) ↔
      u ∈ (B.box.atTime t).inputs ∧ 0 ≤ RACBF.Gap.aux (1/10) 1 1 r q ν ∧
      0 ≤ RACBF.Gap.main k 1 ρ σ (gap table.l₀ x) (rel table.vp x) r q
        (table.acceleration x.1 u) ν := by
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, le_max_left _ _, ?_, fun _ ↦ le_max_right _ _⟩⟩
  change 0 ≤ -tracking 3 (1/10) r q ν + max 0 (tracking 3 (1/10) r q ν) * 1
  rw [mul_one]
  rw [add_comm, ← sub_eq_add_neg]
  exact sub_nonneg.mpr (le_max_right _ _)

theorem command_iff (B : ForceBounds) (t ρ σ : ℝ) (x : ℝ × ℝ) (r q u ν : ℝ) :
    (point B t ρ σ x r q).Feasible (command x r q u ν) ↔
      u ∈ (B.box.atTime t).inputs ∧ 0 ≤ RACBF.Gap.aux (1/10) 1 1 r q ν ∧
      0 ≤ RACBF.Gap.main (1/10) 1 ρ σ (gap table.l₀ x) (rel table.vp x) r q
        (table.acceleration x.1 u) ν :=
  gained_command_iff (1/10) (Real.exp (-4)) (1/2) B t ρ σ x r q u ν

theorem quadratic (η P : ℝ) : IsQuadraticObjective (cost η P) := by
  let L := ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × (Fin 1 → ℝ))
  let R := ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × (Fin 1 → ℝ))
  let u := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp L
  let ν := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp L
  let δ := (ContinuousLinearMap.fst ℝ ℝ _).comp R
  let d := (ContinuousLinearMap.proj 0 : (Fin 1 → ℝ) →L[ℝ] ℝ).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp R)
  refine ⟨PACBFACC.scale⁻¹ • ((η / table.mass ^ 2) • u.smulRight u +
    P • ν.smulRight ν + P • δ.smulRight δ + η • d.smulRight d), 0, 0, fun z ↦ ?_⟩
  simp [cost, u, ν, δ, d, L, R, div_eq_mul_inv]
  ring

end
end Examples.RACBFACC
