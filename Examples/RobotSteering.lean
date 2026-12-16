module

public import Examples.RobotQP
public import Examples.RobotCost
import Mathlib.Tactic.NormNum

/-! # Section 3.5. When does an optimum have zero angular acceleration?

The obstacle row alone cannot answer this question. The following results
use the other hard rows, the soft row, and the effort in the point program.
-/

open Set SafeAutonomyCBF Examples.Unicycle

namespace Examples.Robot

@[expose] public noncomputable section

/-- At a fixed second component, deleting nonzero steering strictly saves cost. -/
def PenalizesSteering (f : Input → ℝ) : Prop :=
  ∀ w v : ℝ, w ≠ 0 → f (0, v) < f (w, v)

theorem rate_penalizes : PenalizesSteering rateEffort := by
  intro w v hw
  simpa [rateEffort] using sq_pos_of_ne_zero hw

theorem raw_penalizes (s : ℝ) : PenalizesSteering (rawEffort s) := by
  intro w v hw
  simpa [rawEffort] using sq_pos_of_ne_zero hw

theorem hold_penalizes (h s : ℝ) (hh : 0 < h) : PenalizesSteering (holdEffort h s) := by
  intro w v hw
  simp only [holdEffort, zero_pow (by decide : 2 ≠ 0), zero_add, add_lt_add_iff_right]
  exact mul_lt_mul_of_pos_left (lt_add_of_pos_left _ (sq_pos_of_ne_zero hw)) hh

variable {soft : AffineConstraint Input} {effort : Input → ℝ} {z : State}
  {t w s ν δ : ℝ}

private theorem soft_unchanged (hs : soft.linear (1, 0) = 0) (w v : ℝ) :
    soft.linear (w, v) = soft.linear (0, v) := by
  have he : (w, v) = w • ((1, 0) : Input) + (0, v) := by ext <;> simp
  rw [he, map_add, map_smul, hs, smul_zero, zero_add]

private theorem zero_optimal {P : PointProblem Input} {v : ℝ}
    (he : PenalizesSteering P.effort) (ho : P.IsOptimal ((w, v), δ))
    (hf : P.Feasible ((0, v), δ)) : w = 0 := by
  by_contra hw
  exact (not_lt_of_ge (ho.2 _ hf)) (add_lt_add_left (he w v hw) _)

/-- The ordinary obstacle constraint is invariant under deleting steering. -/
theorem ordinary_zero_steering (hr : radius z ≠ 0) (hy : yaw z ∈ Icc (-yawMax) yawMax)
    (hs : soft.linear (1, 0) = 0) (he : PenalizesSteering effort)
    (ho : (ordinaryQP t z soft effort).IsOptimal ((w, s), δ)) : w = 0 := by
  apply zero_optimal (P := ordinaryQP t z soft effort) he ho
  obtain ⟨hb, hu, _, hv, hδ⟩ := (ordinary_iff t soft effort hr w s δ).mp ho.1
  rw [ordinary_iff t soft effort hr, zero_add, ← soft_unchanged hs w]
  exact ⟨hb, ⟨by norm_num [angularMax], hu.2⟩, hy, hv, hδ⟩

/-- For the lifted row, the same argument works on the degeneracy set.
In particular this includes the initial rest point. -/
theorem integral_zero_steering (hr : radius z ≠ 0) (hy : yaw z ∈ Icc (-yawMax) yawMax)
    (hk : V z * K z = 0) (hs : soft.linear (1, 0) = 0) (he : PenalizesSteering effort)
    (ho : (integralQP t (z, s) soft effort).IsOptimal ((w, ν), δ)) : w = 0 := by
  apply zero_optimal (P := integralQP t (z, s) soft effort) he ho
  obtain ⟨hu, hb, _, _, hv, hδ⟩ := (integral_iff t soft effort hr s w ν δ).mp ho.1
  rw [integral_iff t soft effort hr, zero_add, ← soft_unchanged hs w]
  refine ⟨hu, ?_, by norm_num [angularMax], hy, hv, hδ⟩
  simpa only [printed, hk, zero_mul] using hb

end
end Examples.Robot
