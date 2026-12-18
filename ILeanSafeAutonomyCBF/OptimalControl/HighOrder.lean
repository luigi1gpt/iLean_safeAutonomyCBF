module

public import ILeanSafeAutonomyCBF.OptimalControl.CBF
public import ILeanSafeAutonomyCBF.Feasibility.HighOrderControl

set_option linter.style.header false

/-! # High-order trajectory constraints and the objective in (4.27)

Use the dynamics, initial state, CLF and cost of (2.20). The gain sequence
α replaces the scalar CBF gain D.α. The order is n + 1. An empty family
of extra rows is the unaugmented high-order problem. A singleton expresses
either branch of (4.27). All rows share the same physical signal.
-/

@[expose] public noncomputable section

open Set SafeAutonomyCBF.ControlAffineSystem

namespace SafeAutonomyCBF.OCP.CBFData

variable {E U ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {P : OCP E U ι}
  (D : P.CBFData) (α : ℕ → ℝ → ℝ) (n : ℕ) (R : E → κ → AffineConstraint U)

/-- The original first-order hard row is replaced, not retained. -/
structure HighFeasible (y : ℝ → E) (u : ℝ → U) (δ : ℝ → ℝ) : Prop
    extends P.Admissible y u where
  high : ∀ t ∈ Icc 0 P.T, u t ∈ P.sys.hocbfInputs (P.b ∘ Prod.snd) α (n + 1) (t, y t)
  extra : ∀ t ∈ Icc 0 P.T, ∀ i, u t ∈ (R (y t) i).inputs
  relaxed : ∀ t ∈ Icc 0 P.T, P.sys.clfValue D.V D.ε (y t) (u t) ≤ δ t

/-- Attainment of the integral minimum, with squared input effort
and the same free quadratic CLF slack as in the preceding section. -/
def HighOptimal (y : ℝ → E) (u : ℝ → U) (δ : ℝ → ℝ) : Prop :=
  (∀ v : U, P.running ‖v‖ = ‖v‖ ^ 2) ∧
  D.HighFeasible α n R y u δ ∧ D.CostIntegrable u δ ∧
    ∀ z v η, D.HighFeasible α n R z v η → D.CostIntegrable v η →
      D.cost u δ ≤ D.cost v η

/-- Fixed state and control paths admit a free slack precisely when
the common hard constraints hold on an admissible trajectory. -/
theorem exists_highSlack_iff {y : ℝ → E} {u : ℝ → U} :
    (∃ δ, D.HighFeasible α n R y u δ) ↔ P.Admissible y u ∧
      ∀ t ∈ Icc 0 P.T, u t ∈ P.sys.hocbfInputs (P.b ∘ Prod.snd) α (n + 1) (t, y t) ∧
        ∀ i, u t ∈ (R (y t) i).inputs := by
  constructor
  · rintro ⟨δ, h⟩
    exact ⟨h.toAdmissible, fun t ht ↦ ⟨h.high t ht, h.extra t ht⟩⟩
  · rintro ⟨ha, hr⟩
    exact ⟨fun t ↦ P.sys.clfValue D.V D.ε (y t) (u t), ha,
      fun t ht ↦ (hr t ht).1, fun t ht ↦ (hr t ht).2, fun _ _ ↦ le_rfl⟩

variable {D α n R} {y : ℝ → E} {u : ℝ → U} {δ : ℝ → ℝ}

/-- The unaugmented first-order case agrees with the original (2.20). -/
theorem highFeasible_one_iff (hα : α 0 = D.α) :
    D.HighFeasible α 0 (fun _ (i : Empty) ↦ nomatch i) y u δ ↔ D.Feasible y u δ := by
  constructor
  · intro h
    refine ⟨h.toAdmissible, fun t ht ↦ ?_, h.relaxed⟩
    have hi := h.high t ht
    rw [hocbfInputs_eq_safeInputs_last, hα] at hi
    exact hi.2
  · intro h
    refine ⟨h.toAdmissible, fun t ht ↦ ?_, (fun _ _ i ↦ nomatch i), h.relaxed⟩
    rw [hocbfInputs_eq_safeInputs_last, hα]
    exact ⟨h.inputs t ht, h.barrier t ht⟩

/-- With the entire initial intersection and comparison hypotheses,
trajectory feasibility implies safety for the original OCP. -/
theorem HighFeasible.safe (h : D.HighFeasible α n R y u δ)
    (hc : P.sys.HasHOCBFChain (P.b ∘ Prod.snd) α (n + 1) 0)
    (hi : P.initial ∈ P.sys.hocbfRegion (P.b ∘ Prod.snd) α (n + 1) 0)
    (hs : ∀ i < n + 1, ∀ r < (0 : ℝ), α i r ≤ 0) :
    P.Feasible y u ∧ ∀ t ∈ Icc 0 P.T, y t ∈ P.sys.hocbfRegion (P.b ∘ Prod.snd) α (n + 1) t := by
  rw [← h.start] at hi
  have hmem := hc.region_and_output_on h.solution hi hs h.high
  exact ⟨⟨h.toAdmissible, fun t ht ↦ (hmem t ht).2⟩, fun t ht ↦ (hmem t ht).1⟩

end SafeAutonomyCBF.OCP.CBFData
