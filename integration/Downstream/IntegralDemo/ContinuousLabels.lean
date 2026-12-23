module

import all IntegralDemo.SecondOrderRestarts
import IntegralDemo.PositivePlant
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.DenselyOrdered

/-! # Realizability of exact labels for a physical restart problem

Use the second-order OCP for every positive planning horizon. Its feasible
starts are exactly the states with nonnegative position. We compare several
observations of the same physical state, keeping the labels fixed.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.Learning
open IntegralDemo.PositivePlant IntegralDemo.SecondOrderRestarts

namespace IntegralDemo.ContinuousLabels

noncomputable section

variable (T : ℝ) (hT : 0 < T)

theorem closed_starts : IsClosed (problem T hT).feasibleStarts :=
  regular.isClosed_of_exact (exact_region T hT)

/-- Full-state scores exist by the closed-set criterion. -/
theorem full_state :
    ∃ G : State → ℝ, Continuous G ∧ FitsStates id G (· ∈ (problem T hT).feasibleStarts) univ :=
  exists_continuous_fitsStates_id_iff.mpr (closed_starts T hT)

/-- The position alone retains the entire physical label. -/
theorem position :
    FitsStates Prod.fst id (· ∈ (problem T hT).feasibleStarts) univ :=
  fun x _ ↦ (feasible_iff T hT x).symm

/-- Every continuous exact position score vanishes at the physical boundary. -/
theorem boundary {G : ℝ → ℝ} (hc : Continuous G)
    (hf : FitsStates Prod.fst G (· ∈ (problem T hT).feasibleStarts) univ) :
    G 0 = 0 := by
  have eq (q : ℝ) : 0 ≤ G q ↔ 0 ≤ q :=
    (hf (q, 0) (mem_univ _)).trans (feasible_iff T hT _)
  have hsub : Iio 0 ⊆ {q | G q ≤ 0} :=
    fun x hx ↦ (lt_of_not_ge (fun h ↦ (not_le.mpr hx) ((eq x).mp h))).le
  have h := closure_minimal hsub (isClosed_le hc continuous_const)
  rw [closure_Iio] at h
  exact le_antisymm (h self_mem_Iic) ((eq 0).mpr le_rfl)

/-- Transfer the closure condition on position features to a Lipschitz
score and recover its value at the threshold. -/
theorem position_lipschitz :
    ∃ G, LipschitzWith 1 G ∧ FitsStates Prod.fst G (· ∈ (problem T hT).feasibleStarts) univ ∧
      G 0 = 0 := by
  have fit : ∃ G, Continuous G ∧
      FitsStates Prod.fst G (· ∈ (problem T hT).feasibleStarts) univ :=
    ⟨id, continuous_id, position T hT⟩
  obtain ⟨G, hG, h⟩ := exists_lipschitz_fitsStates_iff.mpr
    (exists_continuous_fitsStates_iff.mp fit)
  exact ⟨G, hG, h, boundary T hT hG.continuous h⟩

/-- A velocity-only observation loses the sign of the position. Even a
discontinuous classifier cannot distinguish the two starts. -/
theorem velocity_fails :
    ¬ ∃ G, FitsStates Prod.snd G (· ∈ (problem T hT).feasibleStarts) univ := by
  intro h
  have he := exists_fitsStates_iff.mp h (0, 0) (mem_univ _) (-1, 0) (mem_univ _) rfl
  have hn := (feasible_iff T hT _).mp (he.mp ((feasible_iff T hT _).mpr le_rfl))
  exact (not_le.mpr (neg_lt_zero.mpr zero_lt_one)) hn

/-- These smooth features separate the classes but send a negative state
to a limit of positive features. -/
def feature (z : State) : State :=
  ((z.1 + 1) * Real.exp z.2, z.1 * (z.1 + 1))

theorem smooth_feature : ContDiff ℝ ⊤ feature := by
  unfold feature
  fun_prop

theorem exact_feature :
    ∃ G, FitsStates feature G (· ∈ (problem T hT).feasibleStarts) univ := by
  refine ⟨fun w ↦ if 0 < w.1 ∧ 0 ≤ w.2 then 1 else -1, ?_⟩
  intro x _
  dsimp only
  rw [feasible_iff]
  have crit : 0 < (feature x).1 ∧ 0 ≤ (feature x).2 ↔ 0 ≤ x.1 := by
    change 0 < (x.1 + 1) * Real.exp x.2 ∧ 0 ≤ x.1 * (x.1 + 1) ↔ _
    rw [mul_pos_iff_of_pos_right (Real.exp_pos _)]
    exact ⟨fun h ↦ nonneg_of_mul_nonneg_left h.2 h.1, fun h ↦
      ⟨add_pos_of_nonneg_of_pos h one_pos, mul_nonneg h (add_nonneg h zero_le_one)⟩⟩
  rw [← crit]
  split
  · exact iff_of_true zero_le_one ‹_›
  · exact iff_of_false (not_le.mpr (neg_lt_zero.mpr zero_lt_one)) ‹_›

/-- Every (r,0), r > 0, comes from (0, log r). Their limit (0,0) is
also the feature of (-1,0), whose physical label is negative. -/
theorem feature_limit :
    feature (-1, 0) ∈
      closure (feature '' {x ∈ univ | x ∈ (problem T hT).feasibleStarts}) := by
  have hm : MapsTo (fun r : ℝ ↦ (r, (0 : ℝ))) (Ioi 0)
      (feature '' {x ∈ univ | x ∈ (problem T hT).feasibleStarts}) := by
    intro r hr
    refine ⟨(0, Real.log r), ⟨mem_univ _, (feasible_iff T hT _).mpr le_rfl⟩, ?_⟩
    simp [feature, Real.exp_log (show 0 < r from hr)]
  have hc := hm.closure (continuous_id.prodMk continuous_const)
  rw [closure_Ioi] at hc
  simpa [feature] using hc self_mem_Ici

theorem no_continuous_feature :
    ¬ ∃ G, Continuous G ∧ FitsStates feature G (· ∈ (problem T hT).feasibleStarts) univ := by
  intro fit
  have hp := exists_continuous_fitsStates_iff.mp fit (-1, 0) (mem_univ _) (feature_limit T hT)
  exact (not_le.mpr (neg_lt_zero.mpr zero_lt_one)) ((feasible_iff T hT _).mp hp)

/-- The state target is closed and the smooth features determine its label.
The obstruction is in the topology of feature space. -/
theorem obstruction :
    IsClosed (problem T hT).feasibleStarts ∧ ContDiff ℝ ⊤ feature ∧
    (∃ G, FitsStates feature G (· ∈ (problem T hT).feasibleStarts) univ) ∧
    ¬ ∃ G, Continuous G ∧ FitsStates feature G (· ∈ (problem T hT).feasibleStarts) univ :=
  ⟨closed_starts T hT, smooth_feature, exact_feature T hT, no_continuous_feature T hT⟩

/-- In the half-open example the identity score works on x < 1. The same
target cannot be realized continuously when testing all real states. -/
theorem restricted :
    FitsStates id id (· ∈ Ico (0 : ℝ) 1) (Iio 1) ∧
    IsClosed ((Subtype.val : Iio (1 : ℝ) → ℝ) ⁻¹' Ico 0 1) ∧
    ¬ ∃ G, Continuous G ∧ FitsStates id G (· ∈ Ico (0 : ℝ) 1) univ := by
  have fit : FitsStates id id (· ∈ Ico (0 : ℝ) 1) (Iio 1) :=
    fun _ hx ↦ ⟨fun h ↦ ⟨h, hx⟩, fun h ↦ h.1⟩
  refine ⟨fit, exists_continuous_fitsStates_id_on_iff.mp ⟨id, continuous_id, fit⟩, ?_⟩
  intro hall
  exact (not_le.mpr zero_lt_one) (isClosed_Ico_iff.mp (exists_continuous_fitsStates_id_iff.mp hall))

end
end IntegralDemo.ContinuousLabels
