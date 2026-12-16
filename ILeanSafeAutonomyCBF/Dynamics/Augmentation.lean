module

public import ILeanSafeAutonomyCBF.Dynamics.ControlAffine
public import ILeanSafeAutonomyCBF.Dynamics.Trajectory
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.Prod

set_option linter.style.header false

/-!
# Dynamic extension of control inputs (§3.4)

In (3.15), `Z` collects all auxiliary states and `V` all auxiliary controls.
The linear maps `R` and `J` put the direct controls and the selected components
of the auxiliary states back in the original channel order. Bounds on state
components must be established separately from bounds on the decision variables.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.ControlAffineSystem

variable {E U Z V N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup N] [NormedSpace ℝ N]

private theorem solutionOn_prod_iff {F : ℝ × (E × Z) → E × Z}
    {G : ℝ × E → E} {H : ℝ × Z → Z} {y : ℝ → E × Z} {T : Set ℝ}
    (h : ∀ t, F (t, y t) = (G (t, (y t).1), H (t, (y t).2))) :
    IsSolutionOn F y T ↔
      IsSolutionOn G (fun t ↦ (y t).1) T ∧ IsSolutionOn H (fun t ↦ (y t).2) T := by
  constructor
  · intro hy
    have hp (t : ℝ) (ht : t ∈ T) := hy t ht
    simp_rw [h] at hp
    constructor
    · intro t ht
      have h₁ := (hasFDerivAt_fst (𝕜 := ℝ) (p := y t)).comp_hasDerivWithinAt t (hp t ht)
      exact h₁
    · intro t ht
      have h₂ := (hasFDerivAt_snd (𝕜 := ℝ) (p := y t)).comp_hasDerivWithinAt t (hp t ht)
      exact h₂
  · rintro ⟨hx, hz⟩ t ht
    rw [h]
    exact (hx t ht).prodMk (hz t ht)

/-- Combine (2.11) and (3.15). The direct input set `Un` is closed.
The full admissible set may also impose state-dependent inequalities. -/
def augment (S : ControlAffineSystem E U) (A : ControlAffineSystem Z V)
    (R : N →L[ℝ] U) (J : Z →L[ℝ] U) (Un : Set N) (hUn : IsClosed Un) :
    ControlAffineSystem (E × Z) (N × V) where
  f := fun p ↦ (S.f p.1 + S.g p.1 (J p.2), A.f p.2)
  g := fun p ↦ ((S.g p.1).comp R).prodMap (A.g p.2)
  inputs := Un ×ˢ A.inputs
  closed_inputs := hUn.prod A.closed_inputs
  drift_lip := by
    have hx : LocallyLipschitz (@Prod.fst E Z) := LipschitzWith.prod_fst.locallyLipschitz
    have hz : LocallyLipschitz (@Prod.snd E Z) := LipschitzWith.prod_snd.locallyLipschitz
    have heval : LocallyLipschitz (fun p : (U →L[ℝ] E) × U ↦ p.1 p.2) :=
      fun p ↦ (isBoundedBilinearMap_apply.hasStrictFDerivAt p).exists_lipschitzOnWith
    exact ((S.drift_lip.comp hx).add
      (heval.comp ((S.gain_lip.comp hx).prodMk (J.lipschitzWith.locallyLipschitz.comp hz)))).prodMk
      (A.drift_lip.comp hz)
  gain_lip := by
    have hx : LocallyLipschitz (@Prod.fst E Z) := LipschitzWith.prod_fst.locallyLipschitz
    have hz : LocallyLipschitz (@Prod.snd E Z) := LipschitzWith.prod_snd.locallyLipschitz
    have hc := ((ContinuousLinearMap.compL ℝ N U E).flip R).lipschitzWith.locallyLipschitz
    have hp := (ContinuousLinearMap.prodMapL ℝ N E V Z).lipschitzWith.locallyLipschitz.comp
      ((hc.comp (S.gain_lip.comp hx)).prodMk (A.gain_lip.comp hz))
    simpa only [Function.comp_def, ContinuousLinearMap.prodMapL_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply] using hp

/-- Input to the original plant when the auxiliary state is read from `y`. -/
def liftedInput (R : N →L[ℝ] U) (J : Z →L[ℝ] U) (k : ℝ × (E × Z) → N × V)
    (y : ℝ → E × Z) (p : ℝ × E) : U :=
  R (k (p.1, p.2, (y p.1).2)).1 + J (y p.1).2

/-- Auxiliary controller when the original state is read from `y`. -/
def auxFeedback (k : ℝ × (E × Z) → N × V) (y : ℝ → E × Z) (p : ℝ × Z) : V :=
  (k (p.1, (y p.1).1, p.2)).2

variable {S : ControlAffineSystem E U} {A : ControlAffineSystem Z V}
  {R : N →L[ℝ] U} {J : Z →L[ℝ] U} {Un : Set N} {hUn : IsClosed Un}
  {k : ℝ × (E × Z) → N × V} {y : ℝ → E × Z} {T : Set ℝ}

/-- For a given pair of curves, the joint equation is equivalent to both
component equations driven by the same controller. This does not construct
an auxiliary solution from a plant initial condition. -/
theorem solutionOn_augment_iff :
    IsSolutionOn ((S.augment A R J Un hUn).closedLoop k) y T ↔
      IsSolutionOn (S.closedLoop (liftedInput R J k y)) (fun t ↦ (y t).1) T ∧
      IsSolutionOn (A.closedLoop (auxFeedback k y)) (fun t ↦ (y t).2) T := by
  apply solutionOn_prod_iff
  intro t
  refine Prod.ext ?_ rfl
  change S.f (y t).1 + S.g (y t).1 (J (y t).2) + S.g (y t).1 (R (k (t, y t)).1) =
    S.f (y t).1 + S.g (y t).1 (R (k (t, y t)).1 + J (y t).2)
  rw [map_add, add_assoc, add_comm (S.g _ (J _))]

/-- Project a joint solution to (2.11), including endpoints of the time set. -/
theorem solutionOn_augment_fst (hy : IsSolutionOn ((S.augment A R J Un hUn).closedLoop k) y T) :
    IsSolutionOn (S.closedLoop (liftedInput R J k y)) (fun t ↦ (y t).1) T :=
  (solutionOn_augment_iff.mp hy).1

/-- Project a joint solution to the auxiliary dynamics (3.15). -/
theorem solutionOn_augment_snd (hy : IsSolutionOn ((S.augment A R J Un hUn).closedLoop k) y T) :
    IsSolutionOn (A.closedLoop (auxFeedback k y)) (fun t ↦ (y t).2) T :=
  (solutionOn_augment_iff.mp hy).2

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- A bound on the auxiliary state and a direct input constraint imply
admissibility in the original plant, given the channel reconstruction rule. -/
theorem liftedInput_mem {D : Set Z} {t : ℝ}
    (h : ∀ n ∈ Un, ∀ z ∈ D, R n + J z ∈ S.inputs)
    (hn : (k (t, y t)).1 ∈ Un) (hz : (y t).2 ∈ D) :
    liftedInput R J k y (t, (y t).1) ∈ S.inputs :=
  h _ hn _ hz

/-- Remark 3.4, equation (3.21). The entire old input becomes state.
The plant field `F` may be nonlinear in that input. -/
def augmentNonAffine (F : E × Z → E) (hF : LocallyLipschitz F)
    (A : ControlAffineSystem Z V) : ControlAffineSystem (E × Z) V where
  f := fun p ↦ (F p, A.f p.2)
  g := fun p ↦ (ContinuousLinearMap.inr ℝ E Z).comp (A.g p.2)
  inputs := A.inputs
  closed_inputs := A.closed_inputs
  drift_lip := hF.prodMk (A.drift_lip.comp LipschitzWith.prod_snd.locallyLipschitz)
  gain_lip := by
    have hc := (ContinuousLinearMap.compL ℝ V Z (E × Z)
      (ContinuousLinearMap.inr ℝ E Z)).lipschitzWith.locallyLipschitz
    exact hc.comp (A.gain_lip.comp LipschitzWith.prod_snd.locallyLipschitz)

/-- A solution of (3.21) gives a solution of (2.7) driven by the second
component. Conversely, compatible component solutions form a joint solution. -/
theorem solutionOn_augmentNonAffine_iff {F : E × Z → E} {hF : LocallyLipschitz F}
    {v : ℝ × (E × Z) → V} :
    IsSolutionOn ((augmentNonAffine F hF A).closedLoop v) y T ↔
      IsSolutionOn (fun p ↦ F (p.2, (y p.1).2)) (fun t ↦ (y t).1) T ∧
      IsSolutionOn (A.closedLoop (fun p ↦ v (p.1, (y p.1).1, p.2))) (fun t ↦ (y t).2) T := by
  apply solutionOn_prod_iff
  intro t
  exact Prod.ext (add_zero (F (y t))) rfl

end SafeAutonomyCBF.ControlAffineSystem
