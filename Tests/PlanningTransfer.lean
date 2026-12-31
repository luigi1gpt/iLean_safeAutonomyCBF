module

import ILeanSafeAutonomyCBF.OptimalControl.PlanningTransfer
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A change of drift, a missing input bound and free-time comparisons -/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

namespace PlanningTransfer

noncomputable section

/-- Move from zero to one with velocity a + u and 0 ≤ u ≤ c. -/
def system (a c : ℝ) : ControlAffineSystem ℝ ℝ where
  f _ := a
  g _ := ContinuousLinearMap.id ℝ ℝ
  inputs := (InputBox.scalar 0 c).inputs
  closed_inputs := InputBox.isClosed_inputs _
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def problem (a c : ℝ) : FreeOCP ℝ ℝ Unit Unit Unit where
  sys := system a c
  box := InputBox.scalar 0 c
  inputs_eq := rfl
  states := InputBox.scalar 0 1
  X := Icc 0 1
  t₀ := 0
  initial := 0
  target := 1
  b _ := id
  smooth _ := contDiff_id
  C _ _ _ := 0
  nonneg _ _ _ := le_rfl

def line (T v : ℝ) : Plan ℝ ℝ := ⟨T, fun t ↦ v * t, fun _ ↦ v⟩

variable {a c β : ℝ} {p : Plan ℝ ℝ}

theorem cost : (problem a c).cost β p = β * p.T := by
  simp [FreeOCP.cost, FreeOCP.effort, problem]

theorem straight {T v : ℝ} (ht : 0 < T) (hv : v ∈ Icc (0 : ℝ) c) (he : v * T = 1) :
    (problem 0 c).Valid (line T v) := by
  have hx (t : ℝ) (h : t ∈ Icc 0 T) : v * t ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hv.1 h.1, (mul_le_mul_of_nonneg_left h.2 hv.1).trans_eq he⟩
  refine ⟨⟨⟨ht, mul_zero _, ?_, fun _ _ ↦ InputBox.mem_scalar.mpr hv, hx,
    fun t h ↦ InputBox.mem_scalar.mpr (hx t h), fun _ t h ↦ (hx t h).1⟩, he⟩,
    intervalIntegrable_const (c := (0 : ℝ))⟩
  intro t _
  simpa [problem, system, closedLoop, line] using
    ((hasDerivAt_id' t).const_mul v).hasDerivWithinAt (s := Icc 0 T)

/-- The speed bound applies even to nonconstant controls. -/
theorem travel (h : (problem a c).Feasible p) : 1 ≤ (a + c) * p.T := by
  have ht : 0 < p.T := h.time
  have hd (t : ℝ) (hₜ : t ∈ Icc 0 p.T) :
      HasDerivWithinAt p.x (a + p.u t) (Icc 0 p.T) t := by
    simpa [problem, system, closedLoop] using h.solution t hₜ
  obtain ⟨t, hₜ, he⟩ := exists_hasDerivAt_eq_slope p.x (fun t ↦ a + p.u t) ht
    (fun s hs ↦ (hd s hs).continuousWithinAt)
    (fun s hs ↦ (hd s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
  have hu : a + p.u t ≤ a + c := add_le_add_right (h.inputs t (Ioo_subset_Icc_self hₜ) ()).2 _
  rw [he, h.terminal, show p.x 0 = 0 from h.start, sub_zero, sub_zero, div_le_iff₀ ht] at hu
  exact hu

theorem cover (q : Plan ℝ ℝ) (h : (problem 0 1).Valid q) : q.T ∈ Ici (1 : ℝ) := by
  simpa using travel h.1

theorem profile : (problem 0 1).TimeProfile β (Ici 1) (fun T ↦ β * T) := by
  refine ⟨cover, fun _ _ ↦ cost.ge, ?_⟩
  intro T hT
  have ht : 0 < T := one_pos.trans_le hT
  have hv : 1 / T ∈ Icc (0 : ℝ) 1 := ⟨(one_div_pos.mpr ht).le, by
    rw [div_le_iff₀ ht, one_mul]; exact hT⟩
  exact ⟨_, straight ht hv (one_div_mul_cancel ht.ne'), rfl, cost⟩

theorem valid : (problem 0 1).Valid (line 1 1) :=
  straight one_pos (by norm_num) (one_mul _)

/-- A boundary optimum need not have zero time derivative. -/
theorem boundary : (problem 0 1).IsOptimal 1 (line 1 1) ∧ HasDerivAt id (1 : ℝ) 1 := by
  refine ⟨FreeOCP.optimal_of_convex_minorant valid (convexOn_id (convex_Ici 1)) cover
    (fun q _ ↦ ?_) ?_ (hasDerivAt_id _) (fun q h ↦ ?_), hasDerivAt_id _⟩
  · simp [cost]
  · simp [cost]
  · rw [one_mul]
    exact sub_nonneg.mpr (cover q h)

/-- At an interior time, a flat profile verifies both directions. -/
theorem interior_time : (problem 0 1).IsOptimal 0 (line 2 (1/2)) := by
  have hv : (problem 0 1).Valid (line 2 (1/2)) :=
    straight (by norm_num) (by norm_num) (by norm_num)
  have h : (problem 0 1).TimeProfile 0 (Ici 1) (fun _ ↦ 0) := by
    simpa only [zero_mul] using (profile (β := 0))
  rw [h.optimal_iff_stationary hv (convexOn_const 0 (convex_Ici 1))
    (by norm_num [line, interior_Ici]) (hasDerivAt_const _ _)]
  exact ⟨by simp [cost], rfl⟩

/-- The attainable times coincide for the flat and the pure time objectives.
The zero derivative argument uses an actual interior point. -/
theorem derivatives :
    IsMinOn (fun t ↦ (1 : ℝ) * t) (Ici 1) (1 : ℝ) ∧
      ∀ d, HasDerivAt (fun t ↦ (0 : ℝ) * t) d (2 : ℝ) → d = 0 := by
  refine ⟨((profile.optimal_iff valid).mp boundary.1).2, fun d hd ↦ ?_⟩
  exact profile.deriv_eq_zero interior_time (by norm_num [line, interior_Ici]) hd

theorem relaxation : (problem 0 1).Relaxation (problem 0 2) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, Subset.rfl, Subset.rfl, fun _ _ h ↦ h⟩
  intro u hu
  exact InputBox.mem_scalar.mpr ⟨(hu ()).1, (hu ()).2.trans (by norm_num : (1 : ℝ) ≤ 2)⟩

theorem retained : (problem 0 1).IsOptimal 0 (line 1 1) := by
  have h : (problem 0 2).IsOptimal 0 (line 1 1) := by
    refine ⟨⟨relaxation.feasible valid.1, valid.2⟩, ?_⟩
    intro q _
    simp [cost]
  exact (relaxation.optimal_iff_feasible h).mpr valid.1

/-- Dropping the old upper bound produces a strictly faster, inadmissible minimizer. -/
theorem rejected : (problem 0 2).IsOptimal 1 (line (1/2) 2) ∧
    ¬ (problem 0 1).Feasible (line (1/2) 2) := by
  constructor
  · refine ⟨straight (by norm_num) (by norm_num) (by norm_num), fun q h ↦ ?_⟩
    rw [cost, cost]
    dsimp [line]
    linarith only [travel h.1]
  · intro h
    have ht := travel h
    norm_num [line] at ht

/-- An exact representation of all original competitors after changing the drift. -/
def shift (p : Plan ℝ ℝ) : Plan ℝ ℝ := { p with u := fun t ↦ p.u t + 1 }

theorem lift_valid (q : Plan ℝ ℝ) (hq : (problem 0 1).Valid q) :
    (problem (-1) 2).Valid (shift q) := by
  obtain ⟨h, hi⟩ := hq
  refine ⟨⟨⟨h.time, h.start, ?_, ?_, h.domain, h.state, h.safe⟩, h.terminal⟩, hi⟩
  · intro t ht
    simpa [problem, system, closedLoop, shift, add_comm (q.u t) (1 : ℝ)] using h.solution t ht
  · intro t ht
    have hu : 0 ≤ q.u t ∧ q.u t ≤ 1 := h.inputs t ht ()
    exact InputBox.mem_scalar.mpr ⟨add_nonneg hu.1 zero_le_one, by
      change q.u t + 1 ≤ 2
      linarith only [hu.2]⟩

theorem shifted : (problem 0 1).IsOptimal 1 (line 1 1) := by
  have ho : (problem (-1) 2).IsOptimal 1 (shift (line 1 1)) := by
    refine ⟨lift_valid _ valid, fun q h ↦ ?_⟩
    rw [cost, cost]
    dsimp [shift, line]
    linarith only [travel h.1]
  apply FreeOCP.IsOptimal.transfer (φ := shift) ho valid lift_valid
  intro q r _ _ h
  simpa [cost, shift] using h

/-- The very same valid domain with a flat objective loses strict comparisons. -/
theorem lost_order : (problem 0 1).IsOptimal 0 (line 2 (1/2)) ∧
    ¬ (problem 0 1).IsOptimal 1 (line 2 (1/2)) := by
  refine ⟨interior_time, fun h ↦ ?_⟩
  have hle := h.2 _ valid
  norm_num [line, cost] at hle

end

end PlanningTransfer
