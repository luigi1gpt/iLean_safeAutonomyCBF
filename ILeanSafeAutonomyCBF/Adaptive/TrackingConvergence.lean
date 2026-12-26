module

public import ILeanSafeAutonomyCBF.Adaptive.RelaxationTracking
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-! # Tracking an internal block in (6.19)–(6.20) and (6.31)–(6.32)

Separate the decay of a scalar error from stability of its lower dynamics.
The two designs share the same error in normal coordinates. Only four
observed coordinates are controlled here, even for a larger state space.
-/

@[expose] public noncomputable section

open Set Filter Topology SafeAutonomyCBF.ControlAffineSystem

namespace SafeAutonomyCBF.PACBF

variable {Z U : Type*} {t₀ a b c pStar ε : ℝ} {x : ℝ → Z} {δ : ℝ → ℝ}

/-- The executed soft row and vanishing slack imply error decay on a ray.
Only the square needs to be differentiable at each visited state. -/
theorem trackingError_tendsto_of_row [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {A : ControlAffineSystem Z U}
    {k : ℝ × Z → U} {e : Z → ℝ} (hε : 0 < ε)
    (hx : IsSolutionOn (A.closedLoop k) x (Ici t₀))
    (hd : ∀ t ≥ t₀, DifferentiableAt ℝ (trackingCLF e) (x t))
    (hr : ∀ t ≥ t₀, A.clfValue (trackingCLF e) ε (x t) (k (t, x t)) ≤ δ t)
    (hs : Tendsto δ atTop (𝓝 0)) : Tendsto (fun t ↦ e (x t)) atTop (𝓝 0) := by
  refine tracking_tendsto_of_value (a := t₀) (v := trackingCLF e ∘ x)
    zero_lt_one (fun _ _ ↦ by simp [trackingCLF]) ?_
  exact tendsto_zero_of_relaxed_deriv (a := t₀)
    (v' := fun t ↦ A.lieF (trackingCLF e) (x t) + A.lieG (trackingCLF e) (x t) (k (t, x t)))
    hε (fun t ht ↦ hasDerivWithinAt_output hx ht (hd t ht)) hr (fun _ _ ↦ sq_nonneg _) hs

/-- Gains in ascending order for (λ+a)(λ+b)(λ+c). -/
def fourthGains (a b c : ℝ) : Fin 3 → ℝ := ![a * b * c, a * b + a * c + b * c, a + b + c]

variable {π : Fin 4 → Z → ℝ}

/-- The moving error for the factored cubic, in the book's coordinate order. -/
theorem trackingError_fourth (π : Fin 4 → Z → ℝ) (a b c pStar : ℝ) (z : Z) :
    trackingError π (fourthGains a b c) pStar z = π 3 z + (a + b + c) * π 2 z +
      (a * b + a * c + b * c) * π 1 z + a * b * c * (π 0 z - pStar) := by
  change RACBF.error π _ _ _ = _
  rw [RACBF.error_eq (by decide : 0 < 3), Fin.sum_univ_three]
  change π 3 z + (a * b * c * (π 0 z - pStar) +
    (a * b + a * c + b * c) * (π 1 z - 0) + (a + b + c) * (π 2 z - 0)) = _
  ring

/-- Positive real filter rates suffice. The kinematic identities may hold
along just this trajectory, even in the presence of other input channels. -/
theorem fourth_tendsto_of_error (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : ∀ (j : Fin 3), ∀ t ≥ t₀, HasDerivWithinAt (fun s ↦ π j.castSucc (x s))
      (π j.succ (x t)) (Ici t₀) t)
    (he : Tendsto (fun t ↦ trackingError π (fourthGains a b c) pStar (x t)) atTop (𝓝 0)) :
    Tendsto (fun t ↦ π 0 (x t)) atTop (𝓝 pStar) ∧
    Tendsto (fun t ↦ π 1 (x t)) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ π 2 (x t)) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ π 3 (x t)) atTop (𝓝 0) := by
  let u := fun t ↦ π 0 (x t) - pStar
  let v := fun t ↦ π 1 (x t) + a * u t
  let w := fun t ↦ π 2 (x t) + (a + b) * π 1 (x t) + a * b * u t
  have du (t) (ht : t₀ ≤ t) : HasDerivWithinAt u (π 1 (x t)) (Ici t₀) t :=
    HasDerivWithinAt.sub_const pStar (hd 0 t ht)
  have d₁ (t) (ht : t₀ ≤ t) :
      HasDerivWithinAt (fun s ↦ π 1 (x s)) (π 2 (x t)) (Ici t₀) t := hd 1 t ht
  have d₂ (t) (ht : t₀ ≤ t) :
      HasDerivWithinAt (fun s ↦ π 2 (x s)) (π 3 (x t)) (Ici t₀) t := hd 2 t ht
  have hw : Tendsto w atTop (𝓝 0) := by
    refine RACBF.filter_tendsto (a := t₀) hc (fun t ht ↦ ?_) he
    convert! ((d₂ t ht).add ((d₁ t ht).const_mul (a + b))).add
      ((du t ht).const_mul (a * b)) using 1
    rw [trackingError_fourth]
    dsimp only [w, u]
    ring
  have hv : Tendsto v atTop (𝓝 0) := by
    refine RACBF.filter_tendsto (a := t₀) hb (fun t ht ↦ ?_) hw
    convert! (d₁ t ht).add ((du t ht).const_mul a) using 1
    dsimp only [w, v]
    ring
  have hu : Tendsto u atTop (𝓝 0) := by
    refine RACBF.filter_tendsto (a := t₀) ha (fun t ht ↦ ?_) hv
    simpa [v] using du t ht
  have h₁ : Tendsto (fun t ↦ π 1 (x t)) atTop (𝓝 0) := by
    simpa [v] using hv.sub (hu.const_mul a)
  have h₂ : Tendsto (fun t ↦ π 2 (x t)) atTop (𝓝 0) := by
    simpa [w] using (hw.sub (hu.const_mul (a * b))).sub (h₁.const_mul (a + b))
  refine ⟨by simpa [u] using hu.add_const pStar, h₁, h₂, ?_⟩
  simpa [trackingError_fourth, u] using
    ((he.sub (hu.const_mul (a * b * c))).sub
      (h₁.const_mul (a * b + a * c + b * c))).sub (h₂.const_mul (a + b + c))

/-- In a scalar normal block, actual execution with vanishing slack supplies
both the forcing limit and all derivative identities for the preceding result. -/
theorem fourth_tendsto_of_row [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {A : ControlAffineSystem Z ℝ} {k : ℝ × Z → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hε : 0 < ε)
    (hx : IsSolutionOn (A.closedLoop k) x (Ici t₀))
    (hn : ∀ t ≥ t₀, RACBF.NormalAt A π (x t))
    (hr : ∀ t ≥ t₀, A.clfValue (trackingCLF (trackingError π (fourthGains a b c) pStar))
      ε (x t) (k (t, x t)) ≤ δ t) (hs : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun t ↦ π 0 (x t)) atTop (𝓝 pStar) ∧
    Tendsto (fun t ↦ π 1 (x t)) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ π 2 (x t)) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ π 3 (x t)) atTop (𝓝 0) := by
  refine fourth_tendsto_of_error ha hb hc (t₀ := t₀) ?_
    (trackingError_tendsto_of_row hε hx (fun t ht ↦ ?_) hr hs)
  · intro j t ht
    rw [← (hn t ht).lower j (k (t, x t))]
    exact ((hn t ht).smooth j.castSucc).hasFDerivAt.comp_hasDerivWithinAt t (hx t ht)
  · exact (differentiableAt_trackingError (hn t ht).smooth _ _).pow 2

end SafeAutonomyCBF.PACBF
