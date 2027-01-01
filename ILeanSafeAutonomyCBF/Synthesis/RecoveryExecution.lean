module

public import ILeanSafeAutonomyCBF.Recovery.Deadline
public import ILeanSafeAutonomyCBF.Recovery.Robust
public import ILeanSafeAutonomyCBF.Synthesis.RecoveryCost
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-! # From a recovery decision to the actual crossing and a safe restart

Bounds must hold along the *executed* recovery segment. They may be
certified even without a bound on the full disturbance if the signed
projection is known. No solution or post-switch controller is presumed
to exist merely because a point program was solvable.
-/

@[expose] public noncomputable section

open Set MeasureTheory

namespace SafeAutonomyCBF.FreeOCP.Tracking

open Recovery

variable {E U ι κ σ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {P : FreeOCP E U ι κ σ}
  {D : P.Tracking} {C : OCBFSpec E σ κ} {j : HardRow σ κ} {K ε : ℝ}
  {p : Plan E U} {δ c : ℝ → ℝ}

namespace ValidRecovery

variable (h : D.ValidRecovery C j K p δ c)

include h

theorem evolves :
    Evolves (P.hardBarrier j ∘ p.x)
      (fun t ↦ actual P.sys (P.hardBarrier j) (p.x t) (p.u t) (D.w t)) P.t₀ p.T :=
  actual_deriv (k := fun q ↦ p.u q.1) (w := D.w) h.execution.solution
    (fun _ _ ↦ P.hardBarrier_differentiable j _)

theorem projected_lower (t : ℝ) (ht : t ∈ Icc P.t₀ p.T) :
    c t + fderiv ℝ (P.hardBarrier j) (p.x t) (D.w t) ≤
      actual P.sys (P.hardBarrier j) (p.x t) (p.u t) (D.w t) :=
  add_le_add_left (h.rows t ht).2.2 _

/-- A signed lower bound on the perturbation is needed only before the
first hit. The budget need not have a uniform positive derivative. -/
theorem hit_of_integral {r : ℝ → ℝ} {t : ℝ} (h₀ : P.hardBarrier j (p.x P.t₀) < 0)
    (hi : IntervalIntegrable (fun s ↦ fderiv ℝ (P.hardBarrier j) (p.x s) (D.w s))
      volume P.t₀ p.T)
    (hr : IntervalIntegrable r volume P.t₀ p.T)
    (hl : ∀ s ∈ Icc P.t₀ p.T, P.hardBarrier j (p.x s) < 0 →
      r s ≤ c s + fderiv ℝ (P.hardBarrier j) (p.x s) (D.w s))
    (ht : t ∈ Icc P.t₀ p.T) (hb : -P.hardBarrier j (p.x P.t₀) ≤ ∫ s in P.t₀..t, r s) :
    ∃ s ∈ Icc P.t₀ t, P.hardBarrier j (p.x s) = 0 ∧
      ∀ u ∈ Ico P.t₀ s, P.hardBarrier j (p.x u) < 0 := by
  have hm := h.nominal
  rw [← h.execution.horizon] at hm
  exact h.evolves.hit_of_budget h₀ (hm.add hi) hr
    (fun u hu hn ↦ (hl u hu hn).trans (h.projected_lower u hu)) ht hb

theorem hit_of_net_rate (hε : 0 < ε) (h₀ : P.hardBarrier j (p.x P.t₀) < 0)
    (hr : ∀ t ∈ Icc P.t₀ p.T, P.hardBarrier j (p.x t) < 0 →
      ε ≤ c t + fderiv ℝ (P.hardBarrier j) (p.x t) (D.w t))
    (hd : P.t₀ + (-P.hardBarrier j (p.x P.t₀)) / ε ≤ p.T) :
    ∃ s ∈ Icc P.t₀ (P.t₀ + (-P.hardBarrier j (p.x P.t₀)) / ε),
      P.hardBarrier j (p.x s) = 0 ∧ ∀ t ∈ Ico P.t₀ s, P.hardBarrier j (p.x t) < 0 :=
  h.evolves.hit_of_rate hε h₀ (fun t ht hn ↦
    (hr t ht hn).trans (h.projected_lower t ht)) hd

theorem crossing_of_ball {W : ℝ → ℝ} (hε : 0 < ε) (h₀ : P.hardBarrier j (p.x P.t₀) < 0)
    (hw : ∀ t ∈ Icc P.t₀ p.T, ‖D.w t‖ ≤ W t)
    (hr : ∀ t ∈ Icc P.t₀ p.T,
      ε + ‖fderiv ℝ (P.hardBarrier j) (p.x t)‖ * W t ≤ c t)
    (hd : P.t₀ + (-P.hardBarrier j (p.x P.t₀)) / ε ≤ p.T) :
    ∃ s ∈ Icc P.t₀ (P.t₀ + (-P.hardBarrier j (p.x P.t₀)) / ε),
      P.hardBarrier j (p.x s) = 0 ∧ (∀ t ∈ Ico P.t₀ s, P.hardBarrier j (p.x t) < 0) ∧
      ∀ t ∈ Ioc s p.T, 0 < P.hardBarrier j (p.x t) := by
  apply h.evolves.crossing hε h₀ _ hd
  intro t ht
  have hl := (robustLower_ball_iff P.sys (P.hardBarrier j) (p.x t) (p.u t) ε
    ((norm_nonneg _).trans (hw t ht))).mpr ((hr t ht).trans (h.rows t ht).2.2)
  exact hl _ (hw t ht)

/-- Once the accumulated deficit has been covered by uniform growth,
a second solution may start from the terminal state. Only one-sided
solutions are required, even if the input jumps at the restart. -/
theorem safe_after {T : ℝ} {z v : ℝ → E} {k : ℝ × E → U} {α : ℝ → ℝ} {W : ℝ → Set E}
    (hε : 0 < ε) (h₀ : P.hardBarrier j (p.x P.t₀) < 0)
    (hr : ∀ t ∈ Icc P.t₀ p.T,
      ε ≤ c t + fderiv ℝ (P.hardBarrier j) (p.x t) (D.w t))
    (hd : P.t₀ + (-P.hardBarrier j (p.x P.t₀)) / ε ≤ p.T)
    (hz : IsSolutionOn (fun q ↦ P.sys.closedLoop k q + v q.1) z (Icc p.T T))
    (hj : z p.T = p.x p.T) (hα : ∀ y < (0 : ℝ), α y ≤ 0)
    (hw : ∀ t ∈ Icc p.T T, v t ∈ W t)
    (hs : ∀ t ∈ Icc p.T T, RobustLower P.sys (P.hardBarrier j) (z t)
      (k (t, z t)) (W t) (-α (P.hardBarrier j (z t)))) :
    ∀ t ∈ Icc p.T T, 0 ≤ P.hardBarrier j (z t) := by
  have hn := actual_deriv (b := P.hardBarrier j) (k := k) (w := v) hz
    (fun _ _ ↦ P.hardBarrier_differentiable j _)
  exact h.evolves.switch_safe (z := P.hardBarrier j ∘ z) hε h₀
    (fun t ht ↦ (hr t ht).trans (h.projected_lower t ht)) hd hn
    (congrArg (P.hardBarrier j) hj)
    (fun t ht hneg ↦ (neg_nonneg.mpr (hα _ hneg)).trans (hs t ht _ (hw t ht)))

end ValidRecovery

end SafeAutonomyCBF.FreeOCP.Tracking
