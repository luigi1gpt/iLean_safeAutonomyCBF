module

public import ILeanSafeAutonomyCBF.OptimalControl.Piecewise
public import ILeanSafeAutonomyCBF.SampledData.PrefixIntegral

set_option linter.style.header false

/-! # Costs of finite piecewise executions in Equations (2.17) and (2.20)

The active input and slack at a switch can differ from the preceding endpoint
values. Equality on open segments suffices for integration against volume.
No global classical solution or feasibility of the constraint rows is required.
-/

public section

open Set MeasureTheory SafeAutonomyCBF.SampledData

namespace SafeAutonomyCBF.OCP.PiecewiseAdmissible

variable {τ : Schedule} {N : ℕ}

private theorem stitch_open (g : ℕ → ℝ → ℝ) {i : ℕ} (hi : i ≤ N) :
    EqOn (τ.prefixStitch N g) (g i) (uIoo (τ.tick i) (τ.tick (i + 1))) := by
  rw [uIoo_of_le (τ.strict i.lt_succ_self).le]
  exact fun _ ht ↦ τ.prefixStitch_eq hi (Ioo_subset_Ico_self ht)

private theorem integrable_stitch_iff (g : ℕ → ℝ → ℝ) :
    IntervalIntegrable (τ.prefixStitch N g) volume (τ.tick 0) (τ.tick (N + 1)) ↔
      ∀ i ≤ N, IntervalIntegrable (g i) volume (τ.tick i) (τ.tick (i + 1)) := by
  rw [τ.integrable_prefix_iff]
  exact forall_congr' fun _ ↦ forall_congr' fun hi ↦
    intervalIntegrable_congr_uIoo (stitch_open g hi)

private theorem integral_stitch_sum (g : ℕ → ℝ → ℝ)
    (hI : ∀ i ≤ N, IntervalIntegrable (g i) volume (τ.tick i) (τ.tick (i + 1))) :
    (∫ t in (τ.tick 0)..(τ.tick (N + 1)), τ.prefixStitch N g t) =
      ∑ i ∈ Finset.range (N + 1), ∫ t in (τ.tick i)..(τ.tick (i + 1)), g i t := by
  rw [τ.integral_prefix_sum (N := N) (g := τ.prefixStitch N g)
    (fun i hi ↦ (hI i hi).congr_uIoo (stitch_open g hi).symm)]
  exact Finset.sum_congr rfl fun i hi ↦ intervalIntegral.integral_congr_uIoo
    (stitch_open g (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))

variable {E U ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {P : OCP E U ι}
  {x : ℕ → ℝ → E} {u : ℕ → ℝ → U}

/-- Integrability of the running cost in (2.17) is checked on the executed pieces. -/
theorem costIntegrable_iff (h : P.PiecewiseAdmissible τ N x u) :
    P.CostIntegrable (τ.prefixStitch N u) ↔
      ∀ i ≤ N, IntervalIntegrable (fun t ↦ P.running ‖u i t‖) volume
        (τ.tick i) (τ.tick (i + 1)) := by
  rw [CostIntegrable, ← h.zero, ← h.finish]
  exact integrable_stitch_iff (τ := τ) (N := N) (fun i t ↦ P.running ‖u i t‖)

/-- Sum the running costs in (2.17) and charge the final state exactly once. -/
theorem cost_eq_sum (h : P.PiecewiseAdmissible τ N x u)
    (hI : ∀ i ≤ N, IntervalIntegrable (fun t ↦ P.running ‖u i t‖) volume
      (τ.tick i) (τ.tick (i + 1))) :
    P.cost (τ.prefixStitch N x) (τ.prefixStitch N u) =
      (∑ i ∈ Finset.range (N + 1), ∫ t in (τ.tick i)..(τ.tick (i + 1)), P.running ‖u i t‖) +
        P.weight * ‖x N P.T - P.target‖ ^ 2 := by
  rw [cost, ← h.zero, ← h.finish, τ.prefixStitch_end]
  exact congrArg (· + _) (integral_stitch_sum (τ := τ) (fun i t ↦ P.running ‖u i t‖) hI)

/-- For (2.20), integrability concerns the combined control and slack penalty. -/
theorem cbfCostIntegrable_iff (h : P.PiecewiseAdmissible τ N x u)
    (D : P.CBFData) (δ : ℕ → ℝ → ℝ) :
    D.CostIntegrable (τ.prefixStitch N u) (τ.prefixStitch N δ) ↔
      ∀ i ≤ N, IntervalIntegrable (fun t ↦ P.running ‖u i t‖ + P.weight * δ i t ^ 2)
        volume (τ.tick i) (τ.tick (i + 1)) := by
  rw [CBFData.CostIntegrable, ← h.zero, ← h.finish]
  exact integrable_stitch_iff (τ := τ) (N := N)
    (fun i t ↦ P.running ‖u i t‖ + P.weight * δ i t ^ 2)

/-- Equation (2.20) sums the running costs with no terminal term. -/
theorem cbfCost_eq_sum (h : P.PiecewiseAdmissible τ N x u)
    (D : P.CBFData) (δ : ℕ → ℝ → ℝ)
    (hI : ∀ i ≤ N, IntervalIntegrable (fun t ↦ P.running ‖u i t‖ + P.weight * δ i t ^ 2)
      volume (τ.tick i) (τ.tick (i + 1))) :
    D.cost (τ.prefixStitch N u) (τ.prefixStitch N δ) =
      ∑ i ∈ Finset.range (N + 1),
        ∫ t in (τ.tick i)..(τ.tick (i + 1)), P.running ‖u i t‖ + P.weight * δ i t ^ 2 := by
  rw [CBFData.cost, ← h.zero, ← h.finish]
  exact integral_stitch_sum (τ := τ)
    (fun i t ↦ P.running ‖u i t‖ + P.weight * δ i t ^ 2) hI

end SafeAutonomyCBF.OCP.PiecewiseAdmissible
