module

public import Examples.EscapeChain
public import ILeanSafeAutonomyCBF.Dynamics.GlobalExistence
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.Linarith

/-! # A complete comparison system

Keep q′ = v, v′ = −q − 2v and the same two constraints as EscapeChain.
Only r′ changes, to zero. Global existence follows from a uniform Lipschitz
bound. The finite-segment comparison uses just the first two components.
-/

open Set SafeAutonomyCBF Examples.EscapeChain

namespace Examples.CompleteChain

@[expose] public noncomputable section

def F (w : ℝ × X) : X := ((w.2.1.2, k w), 0)

/-- The dynamics of the observed pair agree for every state and time. -/
theorem same_observed (w : ℝ × X) : (F w).1 = (S.closedLoop k w).1 := by
  rw [closed]
  rfl

/-- The uniform Lipschitz constant can be taken to be the operator norm
of the state map. This gives existence at every prescribed time and state. -/
theorem complete (a : ℝ) : IsForwardCompleteFrom F a := by
  let P := ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ
  let q := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp P
  let v := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp P
  let A : X →L[ℝ] X := (v.prod (-q - (2 : ℝ) • v)).prod 0
  refine isForwardCompleteFrom_of_lipschitz (fun _ _ ↦ A.lipschitzWith) ?_
  intro z
  change ContinuousOn (fun _ : ℝ ↦ F (a, z)) (Ici a)
  exact continuousOn_const

/-- For each given segment use (v + q)′ = −(v + q), then q′ = (v + q) − q. -/
theorem segment {a d : ℝ} {x : ℝ → X} (_had : a ≤ d)
    (hx : IsSolutionOn F x (Icc a d)) (ha : x a ∈ region a) :
    ∀ t ∈ Icc a d, x t ∈ region t := by
  let q := fun t ↦ (x t).1.1
  let v := fun t ↦ (x t).1.2
  have hq (t) (ht : t ∈ Icc a d) : HasDerivWithinAt q (v t) (Icc a d) t :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := x t)).fst.comp_hasDerivWithinAt t (hx t ht)
  have hv (t) (ht : t ∈ Icc a d) :
      HasDerivWithinAt v (-q t - 2 * v t) (Icc a d) t :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := x t)).snd.comp_hasDerivWithinAt t (hx t ht)
  obtain ⟨h₀, h₁⟩ := mem_region.mp ha
  have hsum : ∀ t ∈ Icc a d, 0 ≤ v t + q t :=
    nonneg_of_deriv_nonneg_of_neg_on (y := fun t ↦ v t + q t)
      (dy := fun t ↦ -q t - 2 * v t + v t) h₁
      (fun t ht ↦ (hv t ht).add (hq t ht)) (fun t _ hn ↦ by linarith)
  have hpos := nonneg_of_deriv_nonneg_of_neg_on (y := q) (dy := v)
    h₀ hq (fun t ht hn ↦ by linarith [hsum t ht])
  exact fun t ht ↦ mem_region.mpr ⟨hpos t ht, hsum t ht⟩

theorem invariant (a : ℝ) : IsTimeVaryingInvariantFrom F region a := by
  intro x hx ha d had
  exact segment had (isSolutionFrom_iff_forall_on.mp hx d had) ha d (right_mem_Icc.mpr had)

end
end Examples.CompleteChain
