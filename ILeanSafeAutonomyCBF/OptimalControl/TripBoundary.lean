module

public import ILeanSafeAutonomyCBF.OptimalControl.TripStationarity
public import ILeanSafeAutonomyCBF.OptimalControl.HamiltonianRows
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-! # One-sided times and normal multipliers on a saturated unit trip

The right-hand time variation remains feasible at the earliest arrival.
This supplies the sign of the upper input price rather than assuming it.
There are no state boundary arcs in this model.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace SafeAutonomyCBF.QuadraticTrip

open FreeOCP

variable {r : ℝ → ℝ} {hr : ∀ t, 0 ≤ r t} {cap β : ℝ} {p : Plan ℝ ℝ}

/-- Right variations are possible at every admissible horizon. -/
theorem right_balance (hp : (P r hr cap).TimeLocal β p) (hc : Continuous r) :
    0 ≤ β + r p.T - (1 / p.T) ^ 2 := by
  have ht : 0 < p.T := hp.1.1.time
  have hd := (hasDerivAt_iff_tendsto_slope_left_right.mp (hasDerivAt_value hc β ht)).2
  obtain ⟨ε, he, hm⟩ := hp.2
  apply ge_of_tendsto hd
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds p.T he)] with s hs hb
  have hlt : p.T < s := hs
  have hs0 := ht.trans hlt
  have hv := valid_trip hr hc hs0
    ((one_div_le_one_div_of_le ht hlt.le).trans (mean_le_cap hp.1.1))
  have hle := hm (trip s) hv (by simpa only [Metric.mem_ball, Real.dist_eq, trip] using hb)
  rw [cost_trip hr hc cap β hs0] at hle
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr ((value_le hp.1 hc β).trans hle)) (sub_nonneg.mpr hlt.le)

/-- The upper control multiplier associated to a horizon. -/
def upperPrice (r : ℝ → ℝ) (β T : ℝ) : ℝ := (β + r T - (1 / T) ^ 2) * T

def prices (m : ℝ) : Multipliers Unit Unit Unit :=
  ⟨fun _ ↦ m, 0, 0, 0, 0⟩

/-- Complementarity follows from the one- and two-sided time variations. -/
theorem upper_slack (hp : (P r hr cap).TimeLocal β p) (hc : Continuous r) :
    SlackPair (upperPrice r β p.T) (1 / p.T - cap) := by
  have hu := mean_le_cap hp.1.1
  refine ⟨sub_nonpos.mpr hu, mul_nonneg (right_balance hp hc) hp.1.1.time.le, ?_⟩
  rcases hu.eq_or_lt with h | h
  · rw [h, sub_self, mul_zero]
  · rw [upperPrice, time_balance hp hc h, sub_self, zero_mul, zero_mul]

private theorem rows (hp : (P r hr cap).TimeLocal β p) (hc : Continuous r)
    {t : ℝ} (h : t ∈ Icc 0 p.T) :
    (P r hr cap).Complementary (p.x t) (p.u t) (prices (upperPrice r β p.T)) := by
  have hz := (zero_complementary_iff (P := P r hr cap)).mpr
    ⟨hp.1.1.inputs t h, hp.1.1.state t h, fun j ↦ hp.1.1.safe j t h⟩
  refine ⟨fun _ ↦ ?_, hz.lowerU, hz.upperX, hz.lowerX, hz.safety⟩
  change SlackPair (upperPrice r β p.T) (p.u t - cap)
  rw [(timeLocal_path hp hc t h).2]
  exact upper_slack hp hc

private theorem formula (r : ℝ → ℝ) (hr : ∀ t, 0 ≤ r t) (cap β t x u l m : ℝ) :
    (P r hr cap).augmented 0 (ContinuousLinearMap.id ℝ ℝ) β t x u (price l) (prices m) =
      u ^ 2 + r t + l * u + β + m * (u - cap) := by
  simp [augmented, hamiltonian, P, price, prices, InputBox.scalar]

/-- The full input-bound certificate on the entire closed interval. The
costate is constant with terminal multiplier l, and the state partial is zero.
The upper input multiplier may vanish even on a saturated arc. -/
theorem timeLocal_augmented (hp : (P r hr cap).TimeLocal β p) (hc : Continuous r) :
    let m := upperPrice r β p.T
    let l := -2 * (1 / p.T) - m
    let H := fun t x u ↦ (P r hr cap).augmented 0 (ContinuousLinearMap.id ℝ ℝ)
      β t x u (price l) (prices m)
    H p.T (p.x p.T) (p.u p.T) = 0 ∧
    ∀ t ∈ Icc 0 p.T, (P r hr cap).Complementary (p.x t) (p.u t) (prices m) ∧
      HasDerivWithinAt (fun _ : ℝ ↦ price l) 0 (Icc 0 p.T) t ∧
      HasDerivAt (fun x ↦ H t x (p.u t)) 0 (p.x t) ∧
      HasDerivAt (fun u ↦ H t (p.x t) u) 0 (p.u t) := by
  have ht : 0 < p.T := hp.1.1.time
  have hmul : upperPrice r β p.T * (1 / p.T) = β + r p.T - (1 / p.T) ^ 2 := by
    rw [upperPrice, mul_assoc, mul_one_div_cancel ht.ne', mul_one]
  let m := upperPrice r β p.T
  let l := -2 * (1 / p.T) - m
  constructor
  · dsimp only
    rw [formula, (timeLocal_path hp hc _ (right_mem_Icc.mpr ht.le)).2,
      (upper_slack hp hc).2.2]
    linarith only [hmul]
  intro t h
  refine ⟨rows hp hc h, (hasDerivAt_const t (price l)).hasDerivWithinAt, ?_, ?_⟩
  · simp_rw [formula]
    exact hasDerivAt_const _ _
  · simp_rw [formula]
    have d := hasDerivAt_id' (p.u t)
    have hd := ((((d.pow 2).add_const (r t)).fun_add (d.const_mul l)).add_const β).fun_add
      ((d.sub_const cap).const_mul m)
    convert hd using 1
    simp only [l, (timeLocal_path hp hc t h).2]
    ring

end SafeAutonomyCBF.QuadraticTrip
