module

public import ILeanSafeAutonomyCBF.Synthesis.AdaptiveQP
public import ILeanSafeAutonomyCBF.Synthesis.RelaxationQP

set_option linter.style.header false

/-! # From executed adaptive QP rows to differential inequalities

For a general design only the square of the error needs to be differentiable
at the visited auxiliary state. Endpoints use the derivative within the
execution interval. No global regularity is imposed on the design itself.
-/

@[expose] public noncomputable section

open Set SafeAutonomyCBF.ControlAffineSystem

namespace SafeAutonomyCBF

variable {E Z U ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup U] [NormedSpace ℝ U]
  {y₀ : E × Z} {T : ℝ} {y : ℝ → E × Z}

private theorem executed_row {V : Z → ℝ} {A : ControlAffineSystem Z U}
    {x : ℝ → Z} {k : ℝ × Z → U} {t ε δ : ℝ}
    (hx : IsSolutionOn (A.closedLoop k) x (Icc 0 T)) (ht : t ∈ Icc 0 T)
    (hd : DifferentiableAt ℝ V (x t)) (hr : A.clfValue V ε (x t) (k (t, x t)) ≤ δ) :
    ∃ d, HasDerivWithinAt (fun s ↦ V (x s)) d (Icc 0 T) t ∧ d + ε * V (x t) ≤ δ :=
  ⟨_, hasDerivWithinAt_output hx ht hd, hr⟩

/-- For each actual channel (6.20) bounds the derivative along the
augmented process. The slack is the one in that very decision. -/
theorem PACBF.Design.tracking_of_augmented {D : PACBF.Data E Z}
    (B : PACBF.Design E Z U ι D) {hT : 0 < T}
    {w : ℝ → PACBF.Choice (U × (Fin (D.m - 1) → ℝ)) (D.m - 1)}
    (h : (B.horizon y₀ T hT).AugmentedFeasible y w) (i : Fin (D.m - 1))
    {t : ℝ} (ht : t ∈ Icc 0 T)
    (hd : DifferentiableAt ℝ (PACBF.trackingCLF (B.error i)) (y t).2) :
    ∃ d, HasDerivWithinAt (fun s ↦ B.error i (y s).2 ^ 2) d (Icc 0 T) t ∧
      d + B.rate i * B.error i (y t).2 ^ 2 ≤ (w t).2.2 i :=
  executed_row (ε := B.rate i) h.aux_solution ht hd ((B.point_of_augmented h ht).2.2.2 i)

/-- Project the joint solution and execute (6.32) with its actual slack.
Feasibility gives the algebraic row, while smoothness of V supplies the chain rule. -/
theorem RACBF.Design.FeasibleOn.tracking {D : RACBF.Data E Z} {B : RACBF.Design E Z U ι D}
    {w : ℝ → (U × ℝ) × ℝ} (h : B.FeasibleOn y₀ T y w) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hd : DifferentiableAt ℝ (fun z ↦ B.error z ^ 2) (y t).2) :
    ∃ d, HasDerivWithinAt (fun s ↦ B.error (y s).2 ^ 2) d (Icc 0 T) t ∧
      d + B.rate * B.error (y t).2 ^ 2 ≤ (w t).2 :=
  executed_row (ε := B.rate) (solutionOn_augment_snd h.trajectory) ht hd (h.rows t ht).2

end SafeAutonomyCBF
