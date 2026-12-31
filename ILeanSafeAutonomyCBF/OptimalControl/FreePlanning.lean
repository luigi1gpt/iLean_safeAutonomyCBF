module

public import ILeanSafeAutonomyCBF.OptimalControl.Reference
public import Mathlib.Topology.Order.Compact

set_option linter.style.header false

/-! # Comparing free-time plans and interpreting necessary tests -/

@[expose] public noncomputable section

open Set MeasureTheory

namespace SafeAutonomyCBF.FreeOCP

variable {E U ι κ σ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {P : FreeOCP E U ι κ σ}
  {p : Plan E U} {β : ℝ}

/-- Equation (8.1). Splitting off time requires an integrable running cost. -/
theorem cost_eq_integral (hp : P.CostIntegrable p) (β : ℝ) :
    P.cost β p = ∫ t in P.t₀..p.T, β + P.C (p.x t) (p.u t) t := by
  rw [intervalIntegral.integral_add intervalIntegrable_const hp,
    intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rfl

/-- A lower bound on the actual objective for every admissible duration. -/
theorem Admissible.time_cost_le (hp : P.Admissible p) (β : ℝ) :
    β * (p.T - P.t₀) ≤ P.cost β p :=
  le_add_of_nonneg_right
    (intervalIntegral.integral_nonneg_of_forall hp.time.le fun _ ↦ P.nonneg _ _ _)

/-- On the hard domain every terminal penalty vanishes. -/
theorem Feasible.softCost_eq (hp : P.Feasible p) (β w : ℝ) :
    P.softCost β w p = P.cost β p := by
  simp [softCost, hp.terminal]

/-- A soft optimum solves the hard problem exactly when it hits the target. -/
theorem SoftOptimal.hard_iff {w : ℝ} (h : P.SoftOptimal β w p) :
    P.IsOptimal β p ↔ p.x p.T = P.target := by
  refine ⟨fun hp ↦ hp.1.1.terminal, fun ht ↦ ?_⟩
  have hf : P.Feasible p := ⟨h.1, ht⟩
  refine ⟨⟨hf, h.2.1⟩, fun q hq ↦ ?_⟩
  rw [← hf.softCost_eq β w, ← hq.1.softCost_eq β w]
  exact h.2.2 q hq.1.toAdmissible hq.2

/-- A free-time optimum must win comparisons within its own duration and across
all other durations. The second conjunct does not require slice optima to exist. -/
theorem optimal_iff_same_and_other_times :
    P.IsOptimal β p ↔
      (P.Valid p ∧ ∀ q, P.Valid q → q.T = p.T → P.effort p ≤ P.effort q) ∧
      ∀ q, P.Valid q → q.T ≠ p.T → P.cost β p ≤ P.cost β q := by
  constructor
  · intro h
    refine ⟨⟨h.1, fun q hq he ↦ ?_⟩, fun q hq _ ↦ h.2 q hq⟩
    simpa only [cost, he, add_le_add_iff_left] using h.2 q hq
  · rintro ⟨⟨hp, hs⟩, ho⟩
    refine ⟨hp, fun q hq ↦ ?_⟩
    by_cases he : q.T = p.T
    · simp only [cost, he, add_le_add_iff_left]
      exact hs q hq he
    exact ho q hq he

/-- Compactness of the *attained* cost set suffices. It is not inferred from an
input box or from feasibility of a single trajectory. -/
theorem hasOptimum_of_compact_costs (h : ∃ p, P.Valid p)
    (hc : IsCompact (P.cost β '' {p | P.Valid p})) : P.HasOptimum β := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨_, ⟨q, hq, rfl⟩, hmin⟩ := hc.exists_isLeast ⟨_, p, hp, rfl⟩
  exact ⟨q, hq, fun r hr ↦ hmin ⟨r, hr, rfl⟩⟩

/-- Reducing a search to necessary candidates is sound given attainment and a
comparison against *all* valid candidates passing the test. -/
theorem Necessary.optimal_iff {test : Plan E U → Prop} (hn : P.Necessary β test)
    (ha : P.HasOptimum β) :
    P.IsOptimal β p ↔ P.Valid p ∧ test p ∧
      ∀ q, P.Valid q → test q → P.cost β p ≤ P.cost β q := by
  refine ⟨fun h ↦ ⟨h.1, hn p h, fun q hq _ ↦ h.2 q hq⟩, ?_⟩
  rintro ⟨hp, _, h⟩
  obtain ⟨q, hq⟩ := ha
  exact ⟨hp, fun r hr ↦ (h q hq.1 (hn q hq)).trans (hq.2 r hr)⟩

end SafeAutonomyCBF.FreeOCP
