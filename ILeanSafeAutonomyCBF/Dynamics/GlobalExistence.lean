module

public import ILeanSafeAutonomyCBF.Dynamics.Continuation
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.ODE.ExistUnique

set_option linter.style.header false

/-!
# Global existence for a uniformly Lipschitz time-dependent field

The state radius of each Picard–Lindelöf problem may depend on its
initial conditions. The time step depends only on the Lipschitz constant.
-/

public section

open Set Metric
open scoped NNReal

namespace SafeAutonomyCBF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {F : ℝ × E → E} {a : ℝ} {K : ℝ≥0}

/-- A global state Lipschitz constant, uniform in time on the ray, and
continuity in time at each fixed state suffice for forward completeness.
No bound on the field over the whole ray or the whole state space is needed. -/
theorem isForwardCompleteFrom_of_lipschitz
    (hL : ∀ t ≥ a, LipschitzWith K (fun z ↦ F (t, z)))
    (hcont : ∀ z, ContinuousOn (fun t ↦ F (t, z)) (Ici a)) :
    IsForwardCompleteFrom F a := by
  let δ : ℝ := ((K : ℝ) + 1)⁻¹
  have hK : 0 < (K : ℝ) + 1 := add_pos_of_nonneg_of_pos K.coe_nonneg one_pos
  have hδ : 0 < δ := inv_pos.mpr hK
  apply isForwardCompleteFrom_of_uniform_step hδ
  intro t ht z
  have hsub : Icc t (t + δ) ⊆ Ici a := fun _ hs ↦ ht.trans hs.1
  have ht₀ : t ∈ Icc t (t + δ) := left_mem_Icc.mpr (le_add_of_nonneg_right hδ.le)
  obtain ⟨m, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t, ht₀⟩ ((hcont z).mono hsub).norm
  let R : ℝ≥0 := ‖F (m, z)‖₊ + 1
  have hp : IsPicardLindelof (fun s y ↦ F (s, y)) ⟨t, ht₀⟩ z R 0 ((K + 1) * R) K := by
    refine ⟨fun s hs ↦ (hL s (hsub hs)).lipschitzOnWith,
      fun y _ ↦ (hcont y).mono hsub, ?_, ?_⟩
    · intro s hs y hy
      have hb : ‖F (s, z)‖ ≤ R :=
        (isMaxOn_iff.mp hmax s hs).trans (le_add_of_nonneg_right zero_le_one)
      have hd : dist (F (s, y)) (F (s, z)) ≤ K * (R : ℝ) :=
        ((hL s (hsub hs)).dist_le_mul y z).trans
          (mul_le_mul_of_nonneg_left (mem_closedBall.mp hy) K.coe_nonneg)
      rw [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one, add_mul, one_mul, add_comm]
      exact (norm_le_norm_add_const_of_dist_le hd).trans (add_le_add_left hb _)
    · change (↑((K + 1) * R) : ℝ) * max (t + δ - t) (t - t) ≤ (R : ℝ) - ↑(0 : ℝ≥0)
      rw [add_sub_cancel_left, sub_self, max_eq_left hδ.le, NNReal.coe_zero, sub_zero,
        NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one, mul_right_comm,
        mul_inv_cancel₀ hK.ne', one_mul]
  obtain ⟨x, hx, hsol⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨x, hsol, hx⟩

end SafeAutonomyCBF
