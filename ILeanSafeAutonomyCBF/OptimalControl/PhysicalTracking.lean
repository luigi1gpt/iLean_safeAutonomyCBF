module

public import ILeanSafeAutonomyCBF.OptimalControl.ReferenceTracking

set_option linter.style.header false

/-! # Fixed-horizon tracking before imposing controller rows (8.15)–(8.16)

The planned terminal time is fixed. Each input is compared with the reference
evaluated on its own state. Path constraints are imposed on actual executions.
Neither CLF rows nor the planning target equality are imposed by (8.15).
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.FreeOCP.Tracking

variable {E U ι κ σ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {P : FreeOCP E U ι κ σ}
  (D : P.Tracking) (p : Plan E U)

/-- The disturbed trajectory alone. Bounds are not assumed when proving estimates. -/
structure Execution : Prop where
  horizon : p.T = D.plan.T
  start : p.x P.t₀ = P.initial
  solution : IsSolutionOn (D.field p.u) p.x (Icc P.t₀ p.T)

/-- The physical domain of (8.15) with the model domain X made explicit. -/
structure Physical : Prop extends D.Execution p where
  inputs : ∀ t ∈ Icc P.t₀ p.T, p.u t ∈ P.sys.inputs
  domain : ∀ t ∈ Icc P.t₀ p.T, p.x t ∈ P.X
  state : ∀ t ∈ Icc P.t₀ p.T, p.x t ∈ P.states.inputs
  safe : ∀ j, ∀ t ∈ Icc P.t₀ p.T, 0 ≤ P.b j (p.x t)

/-- Minimize the same integral as in (8.8), here over the physical domain only. -/
def PhysicalOptimum : Prop :=
  D.Physical p ∧ D.CostIntegrable p ∧
    ∀ q, D.Physical q → D.CostIntegrable q → D.cost p ≤ D.cost q

variable {D p} {q : Plan E U}

/-- Feasibility for supplied rows is evidence of an execution even without row soundness. -/
theorem Feasible.execution (hp : D.Feasible p) : D.Execution p :=
  ⟨hp.horizon, hp.start, hp.solution⟩

theorem Feasible.physical_iff (hp : D.Feasible p) :
    D.Physical p ↔ ∀ j, ∀ t ∈ Icc P.t₀ p.T, 0 ≤ P.b j (p.x t) :=
  ⟨fun h ↦ h.safe, fun h ↦ ⟨hp.execution, hp.inputs, hp.domain, hp.state, h⟩⟩

/-- Under sound rows, an accepted physical minimizer minimizes over those rows too. -/
theorem PhysicalOptimum.restrict (hp : D.PhysicalOptimum p)
    (hs : ∀ r, D.Feasible r → D.Physical r) (ha : D.Feasible p) : D.IsOptimal p :=
  ⟨ha, hp.2.1, fun r hr ↦ hp.2.2 r (hs r hr)⟩

/-- To transfer a row optimum back, one accepted physical optimum suffices. -/
theorem IsOptimal.physical_iff (hp : D.IsOptimal p) (hq : D.PhysicalOptimum q)
    (ha : D.Feasible q) : D.PhysicalOptimum p ↔ D.Physical p :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, hp.2.1, fun r hr hi ↦
    (hp.2.2 q ha hq.2.1).trans (hq.2.2 r hr hi)⟩⟩

/-- With a physical zero-cost witness, a continuous input error is globally
optimal exactly when the feedback reference is matched everywhere. -/
theorem Physical.optimal_iff_exact (hp : D.Physical p) (hi : D.CostIntegrable p)
    (hc : ContinuousOn (D.error p) (Icc P.t₀ D.plan.T)) (hq : D.Physical q)
    (hi' : D.CostIntegrable q) (hz : D.cost q = 0) :
    D.PhysicalOptimum p ↔ ∀ t ∈ Icc P.t₀ D.plan.T, p.u t = D.reference t (p.x t) := by
  rw [← cost_eq_zero_iff hc]
  exact ⟨fun h ↦ le_antisymm ((h.2.2 q hq hi').trans hz.le) (D.cost_nonneg p),
    fun h ↦ ⟨hp, hi, fun r _ _ ↦ h.le.trans (D.cost_nonneg r)⟩⟩

end SafeAutonomyCBF.FreeOCP.Tracking
