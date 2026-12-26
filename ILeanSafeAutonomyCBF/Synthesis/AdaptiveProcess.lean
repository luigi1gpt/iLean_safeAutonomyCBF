module

public import ILeanSafeAutonomyCBF.Synthesis.AdaptiveQP

set_option linter.style.header false

/-! # Physical projection of a PACBF process (§6.2.2)

Join the two actual solutions on their common closed interval. Safety follows
from execution of the design's constraints independently of the objective.
-/

@[expose] public noncomputable section

open Set SafeAutonomyCBF.ControlAffineSystem

namespace SafeAutonomyCBF.PACBF

variable {E Z U ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Lift the given pair of signals to a feedback ignoring the state.
This step is valid for an arbitrary hard predicate. -/
theorem TimedProblem.AugmentedFeasible.joint_solution {n : ℕ} {P : TimedProblem E Z U ι n}
    {y : ℝ → E × Z} {w : ℝ → Choice (U × (Fin n → ℝ)) n}
    (h : P.AugmentedFeasible y w) :
    IsSolutionOn ((joint P.S P.A).closedLoop (fun p ↦ (w p.1).1)) y (Icc 0 P.T) := by
  apply solutionOn_augment_iff.mpr
  refine ⟨?_, h.aux_solution⟩
  have hinput : liftedInput (ContinuousLinearMap.id ℝ U) (0 : Z →L[ℝ] U)
      (fun p ↦ (w p.1).1) y = fun p ↦ (w p.1).1.1 := by
    funext p
    simp [liftedInput]
  rw [hinput]
  exact h.solution

namespace Design

variable {D : Data E Z} (B : Design E Z U ι D)
  {y₀ : E × Z} {T : ℝ} {hT : 0 < T}
  {y : ℝ → E × Z} {w : ℝ → Choice (U × (Fin (D.m - 1) → ℝ)) (D.m - 1)}

/-- The actual pair at each time satisfies every auxiliary row and the
recursive main row with the actual terminal weight. -/
theorem inputs_of_augmented (h : (B.horizon y₀ T hT).AugmentedFeasible y w) :
    ∀ t ∈ Icc 0 T, (w t).1 ∈
      inputs B.plant B.aux D (value B.plant B.aux D) t (y t) (w t).2.1 := by
  intro t ht
  have hp := B.point_of_augmented h ht
  rw [point, atPoint_feasible_iff] at hp
  exact hp.1

/-- The pathwise argument of Theorem 6.1 needs the auxiliary certificates,
but no supremum test once an actual feasible process is given. -/
theorem safe_of_augmented
    (haux : ∀ j, j + 1 < D.m →
      B.aux.IsHOCBFWith (D.p j ∘ Prod.snd) (D.β j) (D.m - (j + 1)) 0)
    (hreg : Regular B.plant B.aux D) (hs : Signs D)
    (hinit : y₀ ∈ safe B.plant B.aux D 0)
    (h : (B.horizon y₀ T hT).AugmentedFeasible y w) :
    ∀ t ∈ Icc 0 T, y t ∈ safe B.plant B.aux D t := by
  have hstart : y 0 = y₀ := Prod.ext h.start h.aux_start
  exact hreg.safe_on_of_le (r := fun t ↦ (w t).2.1) (row := value B.plant B.aux D)
    B.order haux hs h.joint_solution (hstart.symm ▸ hinit) h.last_nonneg
    (B.inputs_of_augmented h) (fun _ _ ↦ le_rfl)

/-- Project (6.21) or (6.22) to the feasible domain of (6.16)–(6.17).
The full-domain certificate can be passed via `onSafe`. No comparison of
integral costs or transfer of optimality is asserted. -/
theorem original_of_augmented
    (hcert : IsPACBFOnSafeWith B.plant B.aux D (value B.plant B.aux D) 0)
    (hreg : Regular B.plant B.aux D) (hs : Signs D)
    (hinit : y₀ ∈ safe B.plant B.aux D 0)
    (h : (B.horizon y₀ T hT).AugmentedFeasible y w) :
    (B.horizon y₀ T hT).OriginalFeasible (fun t ↦ (y t).1) (fun t ↦ (w t).1.1) :=
  ⟨h.toAdmissible, fun t ht ↦
    (safe_outputs B.order (B.safe_of_augmented hcert.aux hreg hs hinit h t ht)).1⟩

end Design

end SafeAutonomyCBF.PACBF
