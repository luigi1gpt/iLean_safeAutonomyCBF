module

import all Tests.Counterexamples.HalfOpenOCP
import ILeanSafeAutonomyCBF.Learning.ClosedRegion
import ILeanSafeAutonomyCBF.Learning.ContinuousLabels
import Mathlib.Topology.Order.DenselyOrdered

/-! # Counterexample 110. Feasible labels without a continuous exact score

The physical feasible set is computed in HalfOpenOCP. Its right endpoint
is infeasible, but every continuous score accepting all feasible states
also accepts that endpoint. No choice of features can fix this while
keeping the composite continuous on the entire comparison interval.
-/

open Set Filter SafeAutonomyCBF SafeAutonomyCBF.Learning HalfOpenOCP
open scoped Topology

namespace ContinuousClassifierTests

noncomputable section

theorem not_closed : ¬ IsClosed P.feasibleStarts := by
  rw [starts, isClosed_Ico_iff]
  exact not_le.mpr zero_lt_one

/-- Identity observations distinguish every pair of different states. -/
theorem separable : ∃ H : ℝ → ℝ, FitsStates id H (· ∈ P.feasibleStarts) univ := by
  apply exists_fitsStates_iff.mpr
  intro x _ y _ he
  exact iff_of_eq (congrArg (· ∈ P.feasibleStarts) (show x = y from he))

theorem no_continuous :
    ¬ ∃ H : ℝ → ℝ, Continuous H ∧ FitsStates id H (· ∈ P.feasibleStarts) univ :=
  fun h ↦ not_closed (exists_continuous_fitsStates_id_iff.mp h)

theorem no_differentiable :
    ¬ ∃ H : ℝ → ℝ, Differentiable ℝ H ∧ FitsStates id H (· ∈ P.feasibleStarts) univ := by
  rintro ⟨H, hd, hf⟩
  exact no_continuous ⟨H, hd.continuous, hf⟩

/-- The obstruction includes arbitrary families of regular classification rows. -/
theorem no_regular {J : Type*} (C : StateClassifier ℝ J) (hr : C.Regular S) :
    ¬ C.Exact P.feasibleStarts :=
  fun he ↦ not_closed (hr.isClosed_of_exact he)

/-- Even if only completeness is asked for, continuity up to the pole
forces a false positive at the single excluded endpoint. -/
theorem accepts_one {Z : Type*} {z : ℝ → Z} {H : Z → ℝ}
    (hc : ContinuousOn (H ∘ z) (Icc 0 1))
    (hp : ∀ x ∈ P.feasibleStarts, 0 ≤ H (z x)) : 0 ≤ H (z 1) := by
  have sub : Ico (0 : ℝ) 1 ⊆ {x ∈ Icc (0 : ℝ) 1 | 0 ≤ (H ∘ z) x} :=
    fun x hx ↦ ⟨Ico_subset_Icc_self hx, hp x (feasible_iff.mpr hx)⟩
  have h := closure_minimal sub (isClosed_Icc.isClosed_le continuousOn_const hc)
  rw [closure_Ico zero_ne_one] at h
  exact (h (right_mem_Icc.mpr zero_le_one)).2

theorem no_composite {Z : Type*} {z : ℝ → Z} {H : Z → ℝ} {Ω : Set ℝ}
    (hΩ : Icc 0 1 ⊆ Ω) (hc : ContinuousOn (H ∘ z) Ω) :
    ¬ FitsStates z H (· ∈ P.feasibleStarts) Ω := by
  intro fit
  have hp := accepts_one (hc.mono hΩ) (fun x hx ↦
    (fit x (hΩ (Ico_subset_Icc_self (feasible_iff.mp hx)))).mpr hx)
  have h1 := (fit 1 (hΩ (right_mem_Icc.mpr zero_le_one))).mp hp
  exact (lt_irrefl (1 : ℝ)) (feasible_iff.mp h1).2

/-- The physical trajectory can be checked up to, but not at, the pole.
The OCP still requires a plan on a closed time interval. -/
theorem pole {z : ℝ} (hz : 0 < z) :
    path z 0 = z ∧ IsSolutionOn (S.closedLoop fun _ ↦ 0) (path z) (Ico 0 (1 / z)) ∧
      Tendsto (path z) (𝓝[<] (1 / z)) atTop ∧
      ¬ ∃ x u : ℝ → ℝ, IsSolutionOn (S.closedLoop fun p ↦ u p.1) x (Icc 0 (1 / z)) ∧
        x 0 = z ∧ ∀ t ∈ Icc 0 (1 / z), 0 ≤ u t := by
  refine ⟨initial z, solution (fun _ ht ↦ (lt_div_iff₀' hz).mp ht.2), escape hz, ?_⟩
  rintro ⟨x, u, hx, rfl, hu⟩
  exact (lt_irrefl _) (deadline (div_pos one_pos hz).le hz hx hu)

/-- 110. The labels of this fixed, nonempty OCP can be realized by a
function, but not by a continuous or differentiable one. -/
theorem counterexample :
    P.feasibleStarts = Ico (0 : ℝ) 1 ∧
    (0 : ℝ) ∈ P.feasibleStarts ∧ (1 : ℝ) ∉ P.feasibleStarts ∧
    (∃ H : ℝ → ℝ, FitsStates id H (· ∈ P.feasibleStarts) univ) ∧
    (¬ ∃ H : ℝ → ℝ, Continuous H ∧ FitsStates id H (· ∈ P.feasibleStarts) univ) ∧
    (¬ ∃ H : ℝ → ℝ, Differentiable ℝ H ∧ FitsStates id H (· ∈ P.feasibleStarts) univ) ∧
    (∀ (J : Type) (C : StateClassifier ℝ J), C.Regular S → ¬ C.Exact P.feasibleStarts) ∧
    IsSolutionOn (S.closedLoop fun _ ↦ 0) (path 1) (Ico 0 1) ∧
    Tendsto (path 1) (𝓝[<] 1) atTop :=
  ⟨starts, feasible_iff.mpr ⟨le_rfl, zero_lt_one⟩,
    fun h ↦ (lt_irrefl (1 : ℝ)) (feasible_iff.mp h).2, separable,
    no_continuous, no_differentiable, fun _ C ↦ no_regular C,
    by simpa using (pole zero_lt_one).2.1, by simpa using (pole zero_lt_one).2.2.1⟩

end
end ContinuousClassifierTests
