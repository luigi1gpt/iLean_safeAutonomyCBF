module

import all Tests.Counterexamples.AuxiliaryBounds
import ILeanSafeAutonomyCBF.Dynamics.Boundedness
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! # A bounded state can still violate a physical input limit

For the same feedback as in counterexample 42, energy bounds every solution
even for initial states that fail the higher-order initialization test.
-/

open Set SafeAutonomyCBF Examples.DoubleIntegrator AuxiliaryBoundsCounterexample

namespace StateBoundednessTests

noncomputable section

def energy (x : ℝ × ℝ) := x.1 ^ 2 + x.2 ^ 2

theorem bounded_sublevel (c : ℝ) : Bornology.IsBounded {x | energy x ≤ c} := by
  refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt c, ?_⟩
  intro x hx
  change x.1 ^ 2 + x.2 ^ 2 ≤ c at hx
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  constructor <;> apply Real.le_sqrt_of_sq_le <;> rw [sq_abs] <;>
    nlinarith [sq_nonneg x.1, sq_nonneg x.2]

variable {y : ℝ → ℝ × ℝ} {a : ℝ}

theorem energy_deriv (hy : IsSolutionFrom (integrator.closedLoop feedback) y a)
    (t : ℝ) (ht : a ≤ t) :
    HasDerivWithinAt (energy ∘ y) (-4 * (y t).2 ^ 2) (Ici a) t := by
  have hz : HasDerivWithinAt (fun s ↦ (y s).1) (y t).2 (Ici a) t := by
    simpa [ControlAffineSystem.closedLoop, integrator] using!
      (hasFDerivAt_fst (𝕜 := ℝ) (p := y t)).comp_hasDerivWithinAt t (hy t ht)
  have hw : HasDerivWithinAt (fun s ↦ (y s).2) (-2 * (y t).2 - (y t).1) (Ici a) t := by
    simpa [ControlAffineSystem.closedLoop, integrator, feedback] using!
      (hasFDerivAt_snd (𝕜 := ℝ) (p := y t)).comp_hasDerivWithinAt t (hy t ht)
  convert! (hz.fun_pow 2).add (hw.fun_pow 2) using 1
  ring

theorem bounded (hy : IsSolutionFrom (integrator.closedLoop feedback) y a) :
    IsStateBoundedFrom y a :=
  isStateBoundedFrom_of_sublevel (bounded_sublevel (energy (y a))) le_rfl
    (energy_deriv hy) (fun t _ _ ↦ mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))

theorem bounded_but_exits : IsStateBoundedFrom path 0 ∧ path 0 ∈ B.box ∧ path 1 ∉ B.box :=
  ⟨bounded solution, fun _ ↦ ⟨interior.1.le, interior.2.le⟩, exit⟩

example : Bornology.IsBounded (path '' Ici 0) :=
  isStateBoundedFrom_iff_isBounded_image.mp bounded_but_exits.1

example {z : ℝ → ℝ} (hz : ∀ t ≥ a, z t ∈ Icc (0 : ℝ) 2) : IsStateBoundedFrom z a :=
  isStateBoundedFrom_of_compact isCompact_Icc hz

end
end StateBoundednessTests
