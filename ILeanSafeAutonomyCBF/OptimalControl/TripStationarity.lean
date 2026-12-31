module

public import ILeanSafeAutonomyCBF.OptimalControl.Hamiltonian
public import ILeanSafeAutonomyCBF.OptimalControl.PlanningTransfer
public import ILeanSafeAutonomyCBF.OptimalControl.QuadraticTrip
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-! # Necessary conditions for the quadratic unit trip

The perturbation changes the horizon and recomputes the whole input. At a
strictly admissible mean speed the family is valid on both sides. We derive
the costate and terminal equation from optimality, without a PMP axiom.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace SafeAutonomyCBF.QuadraticTrip

variable {r : ℝ → ℝ} {hr : ∀ t, 0 ≤ r t} {cap β T : ℝ} {p : Plan ℝ ℝ}

theorem linear (r : ℝ → ℝ) (hr : ∀ t, 0 ≤ r t) (cap : ℝ) :
    (P r hr cap).LinearModel 0 (ContinuousLinearMap.id ℝ ℝ) :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

theorem inactive_trip (hr : ∀ t, 0 ≤ r t) (ht : 0 < T) (hu : 1 / T < cap) :
    ∀ t ∈ Icc 0 T, (P r hr cap).Inactive ((trip T).x t) ((trip T).u t) := by
  intro t h
  have hv := one_div_pos.mpr ht
  have lo := mul_nonneg hv.le h.1
  have hi := (mul_le_mul_of_nonneg_left h.2 hv.le).trans_eq (one_div_mul_cancel ht.ne')
  refine ⟨fun _ ↦ ⟨(neg_neg_of_pos (hv.trans hu)).trans hv, hu⟩, fun _ ↦ ⟨?_, ?_⟩, fun _ ↦ ?_⟩
  · exact lt_of_lt_of_le (by norm_num : (-2 : ℝ) < 0) lo
  · exact lt_of_le_of_lt hi (by norm_num : (1 : ℝ) < 2)
  · exact add_pos_of_nonneg_of_pos lo one_pos

/-- Every attainable time is represented, with no restriction to constant
inputs in the lower-bound claim. -/
theorem profile (hr : ∀ t, 0 ≤ r t) (hc : Continuous r) (cap β : ℝ) :
    (P r hr cap).TimeProfile β {T | 0 < T ∧ 1 / T ≤ cap} (value r β) :=
  ⟨fun _ h ↦ ⟨h.1.time, mean_le_cap h.1⟩, fun _ h ↦ value_le h hc β,
    fun T h ↦ ⟨trip T, valid_trip hr hc h.1 h.2, rfl, cost_trip hr hc cap β h.1⟩⟩

theorem hasDerivAt_value (hc : Continuous r) (β : ℝ) (ht : 0 < T) :
    HasDerivAt (value r β) (β + r T - (1 / T) ^ 2) T := by
  have hi := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 T)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have h := ((hasDerivAt_id' T).const_mul β).fun_add
    (((hasDerivAt_id' T).inv ht.ne').fun_add hi)
  unfold value
  simpa [neg_div, one_div, inv_pow, sub_eq_add_neg, add_comm, add_assoc, add_left_comm] using h

private theorem slice_eq (hp : (P r hr cap).TimeLocal β p) (hc : Continuous r) :
    (P r hr cap).cost β p = value r β p.T := by
  have ht : 0 < p.T := hp.1.1.time
  exact le_antisymm ((hp.sameTime (valid_trip hr hc ht (mean_le_cap hp.1.1)) rfl).trans_eq
    (cost_trip hr hc cap β ht)) (value_le hp.1 hc β)

/-- Two-sided feasible variations in terminal time imply (8.12) after
the energy reduction. This does not postulate transversality. -/
theorem time_balance (hp : (P r hr cap).TimeLocal β p) (hc : Continuous r)
    (hu : 1 / p.T < cap) : β + r p.T = (1 / p.T) ^ 2 := by
  have ht : 0 < p.T := hp.1.1.time
  have hpos := lt_mem_nhds ht
  have hdiv : ContinuousAt (fun T : ℝ ↦ 1 / T) p.T :=
    continuousAt_const.div continuousAt_id ht.ne'
  have hvalid : ∀ᶠ T in 𝓝 p.T, (P r hr cap).Valid (trip T) := by
    filter_upwards [hpos, hdiv.eventually (gt_mem_nhds hu)] with T hT hv
    exact valid_trip hr hc hT hv.le
  have hd : HasDerivAt (fun T ↦ (P r hr cap).cost β (trip T))
      (β + r p.T - (1 / p.T) ^ 2) p.T := by
    apply (hasDerivAt_value hc β ht).congr_of_eventuallyEq
    filter_upwards [hpos] with T hT using cost_trip hr hc cap β hT
  exact sub_eq_zero.mp (hp.variation_zero trip rfl
    ((cost_trip hr hc cap β ht).trans (slice_eq hp hc).symm) continuousAt_id hvalid hd)

private theorem extremal_of_speed (hr : ∀ t, 0 ≤ r t) (cap β : ℝ)
    (hu : ∀ t ∈ Icc 0 p.T, p.u t = 1 / p.T) (hend : p.u p.T = 1 / p.T)
    (he : β + r p.T = (1 / p.T) ^ 2) :
    (P r hr cap).Extremal 0 (ContinuousLinearMap.id ℝ ℝ) β p
      (fun _ ↦ FreeOCP.price (-2 * (1 / p.T))) (FreeOCP.price (-2 * (1 / p.T))) := by
  apply FreeOCP.integrator_extremal
  · exact fun t _ ↦ hasDerivAt_const _ _
  · intro t h
    change HasDerivAt (fun u : ℝ ↦ u ^ 2 + r t) _ (p.u t)
    have hd := ((hasDerivAt_id' (p.u t)).pow 2).add_const (r t)
    simpa [hu t h] using hd
  · change p.u p.T ^ 2 + r p.T + -2 * (1 / p.T) * p.u p.T + β = 0
    rw [hend]
    linarith only [he]

/-- A balanced constant-speed trip solves the reduced equations. This test
alone contains no domain or global comparison requirement. -/
theorem extremal_trip (hr : ∀ t, 0 ≤ r t) (cap β T : ℝ) (he : β + r T = (1 / T) ^ 2) :
    (P r hr cap).Extremal 0 (ContinuousLinearMap.id ℝ ℝ) β (trip T)
      (fun _ ↦ FreeOCP.price (-2 * (1 / T))) (FreeOCP.price (-2 * (1 / T))) :=
  extremal_of_speed (p := trip T) hr cap β (fun _ _ ↦ rfl) rfl he

/-- All four equations hold on the actual optimal process, not only on
a chosen representative of its optimal value. -/
theorem timeLocal_extremal (hp : (P r hr cap).TimeLocal β p) (hc : Continuous r)
    (hu : 1 / p.T < cap) :
    (P r hr cap).Extremal 0 (ContinuousLinearMap.id ℝ ℝ) β p
      (fun _ ↦ FreeOCP.price (-2 * (1 / p.T))) (FreeOCP.price (-2 * (1 / p.T))) :=
  extremal_of_speed hr cap β (fun t h ↦ (timeLocal_path hp hc t h).2)
    (timeLocal_path hp hc _ (right_mem_Icc.mpr hp.1.1.time.le)).2 (time_balance hp hc hu)

/-- The global necessary test includes an alternative for the active input cap. -/
theorem necessary (hr : ∀ t, 0 ≤ r t) (hc : Continuous r) (cap β : ℝ) :
    (P r hr cap).Necessary β (fun p ↦ 1 / p.T = cap ∨
      (P r hr cap).Extremal 0 (ContinuousLinearMap.id ℝ ℝ) β p
        (fun _ ↦ FreeOCP.price (-2 * (1 / p.T))) (FreeOCP.price (-2 * (1 / p.T)))) := by
  intro p hp
  rcases (mean_le_cap hp.1.1).eq_or_lt with he | hl
  · exact Or.inl he
  · exact Or.inr (timeLocal_extremal hp.timeLocal hc hl)

theorem unit_optimal (h : 1 ≤ cap) :
    (P (fun _ ↦ 0) (fun _ ↦ le_rfl) cap).IsOptimal 1 (trip 1) := by
  have hr : ∀ _ : ℝ, (0 : ℝ) ≤ 0 := fun _ ↦ le_rfl
  refine ⟨valid_trip hr continuous_const one_pos (by simpa using h), fun q hq ↦ ?_⟩
  have ht : 0 < q.T := hq.1.time
  rw [cost_trip hr continuous_const cap 1 one_pos]
  apply le_trans _ (value_le hq continuous_const 1)
  simp only [value, intervalIntegral.integral_zero, add_zero, one_mul, div_one]
  field_simp
  nlinarith only [sq_nonneg (q.T - 1)]

end SafeAutonomyCBF.QuadraticTrip
