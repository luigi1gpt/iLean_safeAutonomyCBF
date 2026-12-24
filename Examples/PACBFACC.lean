module

public import Examples.PACBFForce
public import Examples.PACBFVehicle
public import Examples.ACCQP
public import ILeanSafeAutonomyCBF.Synthesis.DisturbedHold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # ACC in §6.2.3: a frozen robust program

The physical effort is squared force per mass. The control cost and the
ACC tracking relaxation use the same small coefficient η. The final
scale is assigned to p₂, which is the decision in (6.22). These are
explicit modelling choices in interpreting the numerical paragraph.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.PACBF
open Examples.ACC (gap rel)
open Examples.ACCResistance (table desired rate)
open Examples.PACBFVehicle (S A D State)

namespace Examples.PACBFACC

@[expose] public noncomputable section

abbrev Cmd := Choice (ℝ × ℝ) 2

def scale := (table.ca * table.gravity) ^ 2

/-- All terms have the same denominator for the scales in this example.
Slack zero tracks the auxiliary weight. Slack one tracks the speed. -/
def cost (η : ℝ) (z : Cmd) :=
  (η * (z.1.1 / table.mass) ^ 2 + 2 * η * z.1.2 + 1 / 2 * z.2.2 0 ^ 2 +
    η * z.2.2 1 ^ 2 + 1 / 2 * (z.2.1 - 1) ^ 2) / scale

def soft (x : ℝ × ℝ) (p : ℝ) (w : ℝ × ℝ) (i : Fin 2) :=
  if i = 0 then 2 * (p - 1 / 10) * w.2 + rate * (p - 1 / 10) ^ 2
  else table.soft desired rate x w.1

/-- Frozen force limits, tightened or not, and two free tracking slacks. -/
def point (B : ForceBounds) (t ρ σ η : ℝ) (x : ℝ × ℝ) (p : ℝ) : Program (ℝ × ℝ) 2 :=
  RobustGap.program ρ σ (gap table.l₀ x) (rel table.vp x) p (B.lower t) (B.upper t)
    (table.acceleration x.1) (soft x p) (cost η)

theorem quadratic (η : ℝ) : IsQuadraticObjective (cost η) := by
  let L := ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × (Fin 2 → ℝ))
  let R := ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × (Fin 2 → ℝ))
  let u := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp L
  let ν := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp L
  let r := (ContinuousLinearMap.fst ℝ ℝ _).comp R
  let d (i : Fin 2) := (ContinuousLinearMap.proj i : (Fin 2 → ℝ) →L[ℝ] ℝ).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp R)
  refine ⟨scale⁻¹ • ((η / table.mass ^ 2) • u.smulRight u +
    (1 / 2 : ℝ) • (d 0).smulRight (d 0) + η • (d 1).smulRight (d 1) +
    (1 / 2 : ℝ) • r.smulRight r),
    scale⁻¹ • ((2 * η) • ν - r), (1 / 2) / scale, fun z ↦ ?_⟩
  simp [cost, u, ν, r, d, L, R, div_eq_mul_inv]
  ring

theorem point_iff (B : ForceBounds) (t ρ σ η : ℝ) (x : ℝ × ℝ) (p : ℝ)
    (hv : 0 < x.1) (z : Cmd) :
    (point B t ρ σ η x p).Feasible z ↔
    z.1.1 ∈ (B.box.atTime t).inputs ∧ z.1 ∈ decisions S A D t p ∧ 0 ≤ z.2.1 ∧
    σ + (p + z.2.1) * ρ ≤ value S A D (x, p) z.2.1 z.1 ∧
    ∀ i, soft x p z.1 i ≤ z.2.2 i := by
  rw [point, RobustGap.feasible_iff, B.mem_iff, PACBFVehicle.decisions_iff,
    RobustGap.row_eq, PACBFVehicle.exact_value _ _ _ hv, sub_nonneg]

/-- Force and both soft slacks eliminated. The third branch is the
physical braking test after also setting ν = -p and r = 0. -/
theorem feasible_iff (B : ForceBounds) (t ρ σ η : ℝ) (x : ℝ × ℝ) (p : ℝ) :
    (point B t ρ σ η x p).IsFeasible ↔
      0 < gap table.l₀ x ∨ 0 < RobustGap.level ρ (gap table.l₀ x) (rel table.vp x) p ∨
      0 ≤ RobustGap.row ρ σ (gap table.l₀ x) (rel table.vp x) p
        (table.acceleration x.1 (B.lower t)) (-p) 0 := by
  have hm : Monotone (table.acceleration x.1) :=
    fun _ _ h ↦ div_le_div_of_nonneg_right (sub_le_sub h le_rfl)
      table.mass_pos.le
  have h := (B.mem_iff t 0).mp (B.zero_mem t)
  rw [point, RobustGap.isFeasible_iff _ _ _ _ _ _ _ _ _ _ hm, and_iff_right (h.1.trans h.2)]

/-- The lower force bound, taken with the actual acceleration drag,
is the best choice on the joint boundary b = H = 0. -/
theorem boundary_iff (B : ForceBounds) (t ρ σ η p : ℝ) (x : ℝ × ℝ)
    (hb : gap table.l₀ x = 0) (hs : rel table.vp x = ρ) :
    (point B t ρ σ η x p).IsFeasible ↔ table.acceleration x.1 (B.lower t) ≤ -σ := by
  rw [feasible_iff, hb, hs]
  simp only [RobustGap.row, RobustGap.level, sub_self, mul_zero, add_zero,
    lt_self_iff_false, false_or]
  constructor <;> intro h <;> linarith

/-- Track the speed and the auxiliary target using explicit feasible slacks. -/
def command (x : ℝ × ℝ) (u : ℝ) : Cmd :=
  ((u, 0), 1, soft x (1/10) (u, 0))

theorem command_iff (B : ForceBounds) (t η : ℝ) (x : ℝ × ℝ) (u : ℝ) :
    (point B t 2 (9/20) η x (1/10)).Feasible (command x u) ↔
      u ∈ (B.box.atTime t).inputs ∧
      0 ≤ RobustGap.row 2 (9/20) (gap table.l₀ x) (rel table.vp x) (1/10)
        (table.acceleration x.1 u) 0 1 := by
  rw [point, RobustGap.feasible_iff, B.mem_iff]
  norm_num [command]

end

end Examples.PACBFACC
