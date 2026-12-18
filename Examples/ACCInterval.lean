module

public import Examples.ACCMatrix
public import ILeanSafeAutonomyCBF.Optimization.RelaxedInterval
import Mathlib.Tactic.Ring

/-! # Feasibility and optimization of (4.36)

No speed hypothesis is needed for the interval calculation. Interpretation
as the Lie rows of the moving model uses positive speed in ACCQP.
-/

open Set SafeAutonomyCBF

namespace Examples.ACCResistance.Model

@[expose] public noncomputable section

variable (A : Model) (p q vd ε w : ℝ) (hw : 0 ≤ w) (x : ℝ × ℝ)

/-- More restrictive of the two force ceilings before actuator limits. -/
def ceiling :=
  min (A.cap p q x * A.mass)
    ((ratio p q * (A.resistance x.1 / A.mass) + A.candidate p q x) / ratio p q * A.mass)

theorem ceiling_iff (hp : 0 < p) (hq : 0 < q) (u : ℝ) :
    u ≤ A.ceiling p q x ↔ u / A.mass ≤ A.cap p q x ∧
      ratio p q * (u / A.mass) ≤ ratio p q * (A.resistance x.1 / A.mass) + A.candidate p q x := by
  rw [ceiling, le_min_iff, ← div_le_iff₀ A.mass_pos, ← div_le_iff₀ A.mass_pos,
    le_div_iff₀ (ratio_pos hp hq), mul_comm (u / A.mass)]

/-- In the printed system every hard row is an upper bound and the
CLF can take arbitrary slack. No infeasible point problem remains. -/
theorem printed_always (hp : 0 < p) (hq : 0 < q) :
    ∃ z, A.matrixRows p q vd ε x .printed z := by
  let u := min A.lower (A.ceiling p q x)
  refine ⟨(u, A.soft vd ε x u), ?_⟩
  rw [A.matrix_iff, A.printed_iff]
  exact ⟨min_le_left _ _, le_rfl, (A.ceiling_iff p q x hp hq u).mp (min_le_right _ _)⟩

theorem hard_interval (hp : 0 < p) (hq : 0 < q) :
    (A.program p q vd ε w hw x).hard = Icc A.lower (min A.upper (A.ceiling p q x)) := by
  ext u
  change ((A.lower ≤ u ∧ u ≤ A.upper) ∧ _ ∧ _) ↔ _
  rw [mem_Icc, le_min_iff, A.ceiling_iff p q x hp hq, and_assoc]

/-- Admissibility of maximum braking is an exact test, even outside (4.35). -/
theorem feasible_iff_lower (hp : 0 < p) (hq : 0 < q) :
    (A.program p q vd ε w hw x).IsFeasible ↔ A.Hard p q x A.lower := by
  rw [PointProblem.isFeasible_iff, A.hard_interval p q vd ε w hw x hp hq, nonempty_Icc,
    le_min_iff, and_iff_right A.ordered, A.ceiling_iff p q x hp hq, Hard,
    and_iff_right (show A.lower ∈ A.system.inputs from ⟨le_rfl, A.ordered⟩)]

theorem soft_affine (u : ℝ) :
    (A.program p q vd ε w hw x).residual u =
    (2 * (x.1 - vd) / A.mass) * u + A.soft vd ε x 0 := by
  change A.soft vd ε x u = _
  unfold soft acceleration
  ring

theorem quadratic (hp : 0 < p) (hq : 0 < q) :
    (A.program p q vd ε w hw x).IsQuadraticProgram (Option Bool) :=
  PointProblem.isQuadraticProgram_relaxed_Icc (r := A.resistance x.1) (m := A.mass)
    (A.hard_interval p q vd ε w hw x hp hq) (fun _ ↦ rfl) (A.soft_affine p q vd ε w hw x)

theorem optimum_iff (hp : 0 < p) (hq : 0 < q) :
    (A.program p q vd ε w hw x).HasOptimum ↔ (A.program p q vd ε w hw x).IsFeasible := by
  have hd := A.hard_interval p q vd ε w hw x hp hq
  rw [PointProblem.isFeasible_iff, hd, nonempty_Icc]
  exact PointProblem.hasOptimum_iff_relaxed_Icc (r := A.resistance x.1) (m := A.mass)
    hd (fun _ ↦ rfl) (A.soft_affine p q vd ε w hw x)

/-- Both directions concern the complete decision, not just the force. -/
theorem unique_iff (hp : 0 < p) (hq : 0 < q) :
    (A.program p q vd ε w hw x).HasUniqueOptimum ↔
      0 < w ∧ (A.program p q vd ε w hw x).IsFeasible := by
  have hd := A.hard_interval p q vd ε w hw x hp hq
  constructor
  · intro h
    exact ⟨h.weight_pos, (A.optimum_iff p q vd ε w hw x hp hq).mp h.exists⟩
  · rintro ⟨hw', hf⟩
    rw [PointProblem.isFeasible_iff, hd, nonempty_Icc] at hf
    exact (PointProblem.hasUniqueOptimum_iff_relaxed_Icc (r := A.resistance x.1)
      hd (fun _ ↦ rfl) (A.soft_affine p q vd ε w hw x) A.mass_pos hw').mpr hf

end
end Examples.ACCResistance.Model
