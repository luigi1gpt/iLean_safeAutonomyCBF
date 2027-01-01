module

public import ILeanSafeAutonomyCBF.Synthesis.RecoveryQP
public import ILeanSafeAutonomyCBF.Synthesis.OCBFContinuous
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-! # The integral reward in (8.38)

The restart is the initial time of this problem. The reference is fixed
but is evaluated at the state of each competitor. A pointwise maximizer
at one state is not by itself an integral comparison.
-/

@[expose] public noncomputable section

open Set MeasureTheory

namespace SafeAutonomyCBF.FreeOCP.Tracking

variable {E U ι κ σ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {P : FreeOCP E U ι κ σ}
  (D : P.Tracking) (C : OCBFSpec E σ κ) (j : HardRow σ κ) (K : ℝ)
  (p : Plan E U) (δ c : ℝ → ℝ)

def recoveryCost : ℝ := D.jointCost C p δ - K * ∫ t in P.t₀..D.plan.T, c t

/-- A valid competitor on one recovery phase. Integrability of the nominal
rate also permits substitution of that rate for the decision c. -/
structure ValidRecovery : Prop where
  execution : D.Execution p
  domain : ∀ t ∈ Icc P.t₀ p.T, p.x t ∈ P.X
  rows : ∀ t ∈ Icc P.t₀ p.T,
    (D.recoveryQP C j K t (p.x t)).Feasible ((p.u t, δ t), c t)
  tracking : D.CostIntegrable p
  slack : IntervalIntegrable (fun t ↦ δ t ^ 2) volume P.t₀ D.plan.T
  growth : IntervalIntegrable c volume P.t₀ D.plan.T
  nominal : IntervalIntegrable (fun t ↦ (D.recoveryQP C j K t (p.x t)).rate (p.u t))
    volume P.t₀ D.plan.T

def RecoveryOptimal : Prop :=
  D.ValidRecovery C j K p δ c ∧ ∀ q η r, D.ValidRecovery C j K q η r →
    D.recoveryCost C K p δ c ≤ D.recoveryCost C K q η r

variable {D C j K p δ c}

theorem ValidRecovery.integral (h : D.ValidRecovery C j K p δ c) :
    D.recoveryCost C K p δ c =
    ∫ t in P.t₀..D.plan.T, (D.recoveryQP C j K t (p.x t)).cost ((p.u t, δ t), c t) := by
  change _ = ∫ t in P.t₀..D.plan.T, (‖D.error p t‖ ^ 2 + C.weight * δ t ^ 2) - K * c t
  rw [intervalIntegral.integral_sub (h.tracking.add (h.slack.const_mul C.weight))
    (h.growth.const_mul K), intervalIntegral.integral_const_mul]
  rfl

theorem ValidRecovery.nominal_upper (h : D.ValidRecovery C j K p δ c) :
    (∫ t in P.t₀..D.plan.T, c t) ≤
    ∫ t in P.t₀..D.plan.T, (D.recoveryQP C j K t (p.x t)).rate (p.u t) :=
  intervalIntegral.integral_mono_on D.time.le h.growth h.nominal
    fun t ht ↦ (h.rows t (h.execution.horizon.symm ▸ ht)).2.2

theorem ValidRecovery.optimal_iff_cost_gap (h : D.ValidRecovery C j K p δ c) :
    D.RecoveryOptimal C j K p δ c ↔ ∀ q η r, D.ValidRecovery C j K q η r →
      K * ((∫ t in P.t₀..D.plan.T, r t) - (∫ t in P.t₀..D.plan.T, c t)) ≤
        D.jointCost C q η - D.jointCost C p δ := by
  rw [RecoveryOptimal, and_iff_right h]
  refine forall_congr' fun q ↦ forall_congr' fun η ↦ forall_congr' fun r ↦
    forall_congr' fun _ ↦ ?_
  unfold recoveryCost
  rw [mul_sub]
  constructor <;> intro he <;> linarith only [he]

/-- A zero tracking and slack cost and maximal cumulative growth together
suffice for global optimality across different state trajectories. -/
theorem ValidRecovery.optimal_of_max_growth (h : D.ValidRecovery C j K p δ c)
    (hk : 0 < K) (hz : D.jointCost C p δ = 0)
    (hm : ∀ q η r, D.ValidRecovery C j K q η r →
      (∫ t in P.t₀..D.plan.T, r t) ≤ ∫ t in P.t₀..D.plan.T, c t) :
    D.RecoveryOptimal C j K p δ c := by
  apply h.optimal_iff_cost_gap.mpr
  intro q η r hq
  rw [hz, sub_zero]
  exact (mul_nonpos_of_nonneg_of_nonpos hk.le (sub_nonpos.mpr (hm q η r hq))).trans
    (D.jointCost_nonneg C q η)

end SafeAutonomyCBF.FreeOCP.Tracking
