module

public import ILeanSafeAutonomyCBF.Synthesis.OCBF
import ILeanSafeAutonomyCBF.OptimalControl.SquaredEffort
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-! # Fixed-horizon joint optimization (8.27)

Each competitor uses its own state, hence its own reference and row set.
The two squared signals must be integrable even when the slack weight is zero.
Pointwise minima at different states need a separate comparison.
-/

@[expose] public noncomputable section

open Set MeasureTheory

namespace SafeAutonomyCBF.FreeOCP.Tracking

variable {E U ι κ σ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {P : FreeOCP E U ι κ σ}
  (D : P.Tracking) (C : OCBFSpec E σ κ) (p : Plan E U) (δ : ℝ → ℝ)

/-- Continuous-time row feasibility, without assuming the desired physical bounds. -/
structure Joint : Prop where
  execution : D.Execution p
  domain : ∀ t ∈ Icc P.t₀ p.T, p.x t ∈ P.X
  rows : ∀ t ∈ Icc P.t₀ p.T, (D.ocbf C t (p.x t)).Feasible (p.u t, δ t)

def jointCost : ℝ :=
  ∫ t in P.t₀..D.plan.T, ‖p.u t - D.reference t (p.x t)‖ ^ 2 + C.weight * δ t ^ 2

def ValidJoint : Prop :=
  D.Joint C p δ ∧ D.CostIntegrable p ∧
    IntervalIntegrable (fun t ↦ δ t ^ 2) volume P.t₀ D.plan.T

def JointOptimal : Prop :=
  D.ValidJoint C p δ ∧ ∀ q η, D.ValidJoint C q η → D.jointCost C p δ ≤ D.jointCost C q η

theorem jointCost_nonneg : 0 ≤ D.jointCost C p δ :=
  intervalIntegral.integral_nonneg_of_forall D.time.le fun _ ↦
    add_nonneg (sq_nonneg _) (mul_nonneg C.nonneg (sq_nonneg _))

/-- Direct reference with zero slack is a global optimum if it is executable
and satisfies all rows along its own trajectory. -/
theorem jointOptimal_exact (hp : D.Execution p)
    (hd : ∀ t ∈ Icc P.t₀ p.T, p.x t ∈ P.X)
    (he : ∀ t ∈ Icc P.t₀ p.T, p.u t = D.reference t (p.x t))
    (hf : ∀ t ∈ Icc P.t₀ p.T, (D.ocbf C t (p.x t)).Feasible (p.u t, 0)) :
    D.JointOptimal C p 0 ∧ D.jointCost C p 0 = 0 := by
  rw [hp.horizon] at he
  have hc : ContinuousOn (D.error p) (Icc P.t₀ D.plan.T) :=
    (continuousOn_const (c := (0 : U))).congr fun t ht ↦ sub_eq_zero.mpr (he t ht)
  have hi := OptimalControl.sq_intervalIntegrable D.time.le hc.norm
  have hz : D.jointCost C p 0 = 0 := by
    simpa only [jointCost, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero, cost, error] using (cost_eq_zero_iff hc).mpr he
  exact ⟨⟨⟨⟨hp, hd, hf⟩, hi, intervalIntegrable_const (c := (0 : ℝ)^2)⟩, fun q η _ ↦
    hz.le.trans (D.jointCost_nonneg C q η)⟩, hz⟩

variable {D C p δ} {q : Plan E U} {η : ℝ → ℝ}

theorem Joint.physical (h : D.Joint C p δ) (hc : P.HardChainOn C.rows p)
    (hl : P.LowerProjections C.rows p D.w)
    (hw : ∀ t ∈ Icc P.t₀ p.T, ‖D.w t‖ ≤ C.hardBudget t) : D.Physical p :=
  h.execution.physical_of_hardInputs hc h.domain hl hw fun t ht ↦
    ((D.ocbf_feasible_iff C t _ _ _).mp (h.rows t ht)).1

/-- Exact difference between the objectives at a common valid candidate. -/
theorem ValidJoint.cost_split (h : D.ValidJoint C p δ) :
    D.jointCost C p δ = D.cost p + C.weight * ∫ t in P.t₀..D.plan.T, δ t ^ 2 := by
  change (∫ t in P.t₀..D.plan.T, ‖D.error p t‖ ^ 2 + C.weight * δ t ^ 2) = _
  rw [intervalIntegral.integral_add h.2.1 (h.2.2.const_mul C.weight),
    intervalIntegral.integral_const_mul]
  rfl

/-- Which physical optimum survives the new objective and the new domain? -/
theorem ValidJoint.optimal_iff (h : D.ValidJoint C p δ) :
    D.JointOptimal C p δ ↔ ∀ q η, D.ValidJoint C q η →
      C.weight * ((∫ t in P.t₀..D.plan.T, δ t ^ 2) - (∫ t in P.t₀..D.plan.T, η t ^ 2)) ≤
        D.cost q - D.cost p := by
  rw [JointOptimal, and_iff_right h]
  refine forall_congr' fun q ↦ forall_congr' fun η ↦ forall_congr' fun hq ↦ ?_
  rw [h.cost_split, hq.cost_split, mul_sub]
  constructor <;> intro he <;> linarith only [he]

/-- The physical optimum transfers when its slack is zero and every competing
joint execution is physically feasible. -/
theorem PhysicalOptimum.joint_of_zero (h : D.PhysicalOptimum p) (hj : D.Joint C p 0)
    (hs : ∀ q η, D.ValidJoint C q η → D.Physical q) : D.JointOptimal C p 0 := by
  have hv : D.ValidJoint C p 0 := ⟨hj, h.2.1, intervalIntegrable_const (c := (0 : ℝ)^2)⟩
  apply hv.optimal_iff.mpr
  intro q η hq
  have hn := mul_nonneg C.nonneg (OptimalControl.integral_sq_nonneg D.time.le η)
  have he := h.2.2 q (hs q η hq) hq.2.1
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    intervalIntegral.integral_zero, zero_sub, mul_neg]
  exact (neg_nonpos.mpr hn).trans (sub_nonneg.mpr he)

private theorem integrable_cost (h : D.ValidJoint C p δ) :
    IntervalIntegrable (fun t ↦ (D.ocbf C t (p.x t)).cost (p.u t, δ t)) volume P.t₀ D.plan.T :=
  h.2.1.add (h.2.2.const_mul _)

/-- An optimal point decision on one state graph suffices for the integral
comparison if every rival admits a decision on that graph at no higher cost. -/
theorem ValidJoint.optimal_of_pointwise (hp : D.ValidJoint C p δ)
    (ho : ∀ t ∈ Icc P.t₀ D.plan.T, (D.ocbf C t (p.x t)).IsOptimal (p.u t, δ t))
    (hc : ∀ q η, D.ValidJoint C q η → ∀ t ∈ Icc P.t₀ D.plan.T, ∃ z,
      (D.ocbf C t (p.x t)).Feasible z ∧
      (D.ocbf C t (p.x t)).cost z ≤ (D.ocbf C t (q.x t)).cost (q.u t, η t)) :
    D.JointOptimal C p δ := by
  refine ⟨hp, fun q η hq ↦ intervalIntegral.integral_mono_on D.time.le
    (integrable_cost hp) (integrable_cost hq) ?_⟩
  intro t ht
  obtain ⟨z, hz, hc'⟩ := hc q η hq t ht
  exact ((ho t ht).2 z hz).trans hc'

end SafeAutonomyCBF.FreeOCP.Tracking
