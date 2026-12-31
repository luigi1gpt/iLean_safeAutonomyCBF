module

public import ILeanSafeAutonomyCBF.OptimalControl.Reference
public import ILeanSafeAutonomyCBF.HOCBF.AlongSolution
import ILeanSafeAutonomyCBF.OptimalControl.SquaredEffort

set_option linter.style.header false

/-! # Execution of a supplied reference (Section 8.1, pp. 111–112)

Equation (8.7) uses a fixed disturbance signal for all competing executions.
Equation (8.8) compares the inputs on the reference horizon. The reference
map is evaluated on each candidate's actual state. The HOCBF and optional
CLF rows are supplied as sets of accepted inputs. Physical safety requires
a separate argument, and hard target attainment belongs to the planning OCP.
-/

@[expose] public noncomputable section

open Set MeasureTheory

namespace SafeAutonomyCBF.FreeOCP

variable {E U ι κ σ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] (P : FreeOCP E U ι κ σ)

/-- Data for Step 2. The defaults use the planned input directly and omit the CLF row.
The plan may have been obtained from a simplified system. -/
structure Tracking where
  plan : Plan E U
  time : P.t₀ < plan.T
  w : ℝ → E := 0
  h : U → E → E → U := fun u _ _ ↦ u
  high : σ → ℝ → E → Set U
  clf : ℝ → E → Set U := fun _ _ ↦ univ

namespace Tracking

variable {P} (D : P.Tracking)

/-- Equation (8.7) after substitution of the physical input signal. -/
def field (u : ℝ → U) (q : ℝ × E) : E :=
  P.sys.closedLoop (fun z ↦ u z.1) q + D.w q.1

/-- The feedback option immediately before (8.8). -/
def reference (t : ℝ) (x : E) : U := D.h (D.plan.u t) (D.plan.x t) x

def error (p : Plan E U) (t : ℝ) : U := p.u t - D.reference t (p.x t)

def cost (p : Plan E U) : ℝ := ∫ t in P.t₀..D.plan.T, ‖D.error p t‖ ^ 2

def CostIntegrable (p : Plan E U) : Prop :=
  IntervalIntegrable (fun t ↦ ‖D.error p t‖ ^ 2) volume P.t₀ D.plan.T

/-- All rows use the same applied input on the entire closed interval. -/
structure Feasible (p : Plan E U) : Prop where
  horizon : p.T = D.plan.T
  start : p.x P.t₀ = P.initial
  solution : IsSolutionOn (D.field p.u) p.x (Icc P.t₀ p.T)
  inputs : ∀ t ∈ Icc P.t₀ p.T, p.u t ∈ P.sys.inputs
  domain : ∀ t ∈ Icc P.t₀ p.T, p.x t ∈ P.X
  state : ∀ t ∈ Icc P.t₀ p.T, p.x t ∈ P.states.inputs
  high : ∀ j, ∀ t ∈ Icc P.t₀ p.T, p.u t ∈ D.high j t (p.x t)
  clf : ∀ t ∈ Icc P.t₀ p.T, p.u t ∈ D.clf t (p.x t)

/-- Global attainment of (8.8) on the integrable execution domain. -/
def IsOptimal (p : Plan E U) : Prop :=
  D.Feasible p ∧ D.CostIntegrable p ∧
    ∀ q, D.Feasible q → D.CostIntegrable q → D.cost p ≤ D.cost q

variable {D} {p q : Plan E U}

/-- With the same state and physical input, even the one-sided endpoint derivatives
force the disturbance to vanish if both equations of motion hold. -/
theorem Feasible.nominal_iff (hp : D.Feasible p) :
    IsSolutionOn (P.sys.closedLoop fun z ↦ p.u z.1) p.x (Icc P.t₀ p.T) ↔
      ∀ t ∈ Icc P.t₀ p.T, D.w t = 0 := by
  constructor
  · intro hn t ht
    have hu := uniqueDiffOn_Icc (hp.horizon.symm ▸ D.time : P.t₀ < p.T) t ht
    have he := ((hp.solution t ht).derivWithin hu).symm.trans ((hn t ht).derivWithin hu)
    exact add_eq_left.mp he
  · intro hw t ht
    simpa only [field, hw t ht, add_zero] using hp.solution t ht

/-- Precisely the additional tests needed to use an execution as a competitor in (8.1). -/
theorem Feasible.valid_iff (hp : D.Feasible p) :
    P.Valid p ↔ (∀ t ∈ Icc P.t₀ p.T, D.w t = 0) ∧
      (∀ j, ∀ t ∈ Icc P.t₀ p.T, 0 ≤ P.b j (p.x t)) ∧
      p.x p.T = P.target ∧ P.CostIntegrable p := by
  constructor
  · rintro ⟨h, hi⟩
    exact ⟨hp.nominal_iff.mp h.solution, h.safe, h.terminal, hi⟩
  · rintro ⟨hw, hs, ht, hi⟩
    exact ⟨⟨⟨hp.horizon.symm ▸ D.time, hp.start, hp.nominal_iff.mpr hw,
      hp.inputs, hp.domain, hp.state, hs⟩, ht⟩, hi⟩

/-- A matched disturbance can be absorbed into an effective input if the supplied
row maps into the actual HOCBF input set. For zero disturbance one can use the
identity map. The initial intersection and the comparison tests remain necessary
hypotheses of this certificate. -/
theorem Feasible.safe_of_hocbf (hp : D.Feasible p) (j : σ) {m : ℕ} (hm : 0 < m)
    (α : ℕ → ℝ → ℝ) (v : ℝ → U → U)
    (he : ∀ t ∈ Icc P.t₀ p.T, P.sys.g (p.x t) (v t (p.u t)) =
      P.sys.g (p.x t) (p.u t) + D.w t)
    (hr : ∀ t ∈ Icc P.t₀ p.T, MapsTo (v t) (D.high j t (p.x t))
      (P.sys.hocbfInputs (P.b j ∘ Prod.snd) α m (t, p.x t)))
    (hi : P.initial ∈ P.sys.hocbfRegion (P.b j ∘ Prod.snd) α m P.t₀)
    (hd : ∀ i < m, ∀ t ∈ Icc P.t₀ p.T,
      DifferentiableAt ℝ (P.sys.hocbfPsi (P.b j ∘ Prod.snd) α i) (t, p.x t))
    (hl : ∀ i, i + 1 < m → ∀ t ∈ Icc P.t₀ p.T,
      P.sys.timeLieG (P.sys.hocbfPsi (P.b j ∘ Prod.snd) α i) (t, p.x t) = 0)
    (hs : ∀ i < m, ∀ r < (0 : ℝ), α i r ≤ 0) :
    ∀ t ∈ Icc P.t₀ p.T, 0 ≤ P.b j (p.x t) := by
  have hx : IsSolutionOn (P.sys.closedLoop fun z ↦ v z.1 (p.u z.1)) p.x (Icc P.t₀ p.T) := by
    intro t ht
    simpa only [field, ControlAffineSystem.closedLoop, he t ht, add_assoc] using hp.solution t ht
  rw [← hp.start] at hi
  have hmem := ControlAffineSystem.hocbf_mem_on_of_sign hx hi hd hl hs
    (fun t ht ↦ hr t ht (hp.high j t ht))
  exact fun t ht ↦ ControlAffineSystem.mem_hocbfRegion_iff.mp (hmem t ht) 0 hm

/-- A planning optimum has already been certified for the supplied reference.
At its horizon only the integrated running costs remain to be compared. -/
theorem Feasible.planning_optimal_iff (hp : D.Feasible p) {β : ℝ}
    (hr : P.IsOptimal β D.plan) :
    P.IsOptimal β p ↔ P.Valid p ∧ P.effort p = P.effort D.plan := by
  constructor
  · intro h
    have he := le_antisymm (h.2 D.plan hr.1) (hr.2 p h.1)
    rw [FreeOCP.cost, FreeOCP.cost, hp.horizon] at he
    exact ⟨h.1, add_left_cancel he⟩
  · rintro ⟨hv, he⟩
    refine ⟨hv, fun q hq ↦ ?_⟩
    rw [FreeOCP.cost, hp.horizon, he]
    exact hr.2 q hq

/-- Nonnegativity on the common horizon. Cost comparisons also check integrability. -/
theorem cost_nonneg (D : P.Tracking) (p : Plan E U) : 0 ≤ D.cost p :=
  OptimalControl.integral_sq_nonneg D.time.le (fun t ↦ ‖D.error p t‖)

/-- Continuity upgrades a zero integral to exact tracking including the endpoints. -/
theorem cost_eq_zero_iff (hc : ContinuousOn (D.error p) (Icc P.t₀ D.plan.T)) :
    D.cost p = 0 ↔ ∀ t ∈ Icc P.t₀ D.plan.T, p.u t = D.reference t (p.x t) := by
  simpa only [cost, error, norm_eq_zero, sub_eq_zero] using
    OptimalControl.integral_sq_eq_zero_iff D.time hc.norm

/-- A pointwise exact feasible execution attains (8.8), even for irregular inputs. -/
theorem Feasible.optimal_of_exact (hp : D.Feasible p)
    (he : ∀ t ∈ Icc P.t₀ D.plan.T, p.u t = D.reference t (p.x t)) :
    D.cost p = 0 ∧ D.IsOptimal p := by
  have hc : ContinuousOn (D.error p) (Icc P.t₀ D.plan.T) :=
    (continuousOn_const (c := (0 : U))).congr fun t ht ↦ sub_eq_zero.mpr (he t ht)
  have hz := (cost_eq_zero_iff hc).mpr he
  exact ⟨hz, hp, OptimalControl.sq_intervalIntegrable D.time.le hc.norm,
    fun q _ _ ↦ hz.le.trans (D.cost_nonneg q)⟩

/-- With an exact competitor, every optimal continuous error vanishes identically. -/
theorem IsOptimal.exact_of_continuous (hp : D.IsOptimal p)
    (hc : ContinuousOn (D.error p) (Icc P.t₀ D.plan.T)) (hq : D.Feasible q)
    (he : ∀ t ∈ Icc P.t₀ D.plan.T, q.u t = D.reference t (q.x t)) :
    ∀ t ∈ Icc P.t₀ D.plan.T, p.u t = D.reference t (p.x t) := by
  obtain ⟨hz, ho⟩ := hq.optimal_of_exact he
  exact (cost_eq_zero_iff hc).mp (le_antisymm ((hp.2.2 q hq ho.2.1).trans hz.le)
    (D.cost_nonneg p))

/-- A nominally admissible plan can itself attain (8.8) if the reference map fixes
the plan, the disturbance vanishes and all execution rows accept it. -/
theorem optimal_replay (D : P.Tracking) (hp : P.Admissible D.plan)
    (hw : ∀ t ∈ Icc P.t₀ D.plan.T, D.w t = 0)
    (hh : ∀ t ∈ Icc P.t₀ D.plan.T, D.reference t (D.plan.x t) = D.plan.u t)
    (hr : ∀ j, ∀ t ∈ Icc P.t₀ D.plan.T, D.plan.u t ∈ D.high j t (D.plan.x t))
    (hl : ∀ t ∈ Icc P.t₀ D.plan.T, D.plan.u t ∈ D.clf t (D.plan.x t)) :
    D.cost D.plan = 0 ∧ D.IsOptimal D.plan := by
  refine Feasible.optimal_of_exact ⟨rfl, hp.start, ?_, hp.inputs, hp.domain, hp.state,
    hr, hl⟩ (fun t ht ↦ (hh t ht).symm)
  intro t ht
  simpa only [field, hw t ht, add_zero] using hp.solution t ht

end Tracking
end SafeAutonomyCBF.FreeOCP
