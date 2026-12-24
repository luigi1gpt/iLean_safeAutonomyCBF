module

import ILeanSafeAutonomyCBF.Adaptive.Objective
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Calibration and quadraticity checks for (6.16)–(6.22) -/

open Set SafeAutonomyCBF SafeAutonomyCBF.PACBF

namespace PACBFObjective

noncomputable section

private def D : Objective 1 :=
  ⟨fun s ↦ s ^ 2, 1, 1 / 4, fun _ ↦ 1 / 4, fun _ ↦ 1 / 4, 1 / 4, 1, fun _ ↦ 1, fun _ ↦ 1, 1⟩

private theorem valid : D.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha b _ hab
    exact sq_lt_sq' (by linarith [show 0 ≤ a from ha]) hab
  all_goals norm_num [D, Fin.sum_univ_one]

private theorem calibrated : D.CorrectScale (Icc (0 : ℝ) 1) := by
  apply IsGreatest.isLUB
  refine ⟨⟨1, by norm_num, by norm_num [D]⟩, ?_⟩
  rintro _ ⟨x, ⟨h₀, h₁⟩, rfl⟩
  simp only [D, Real.norm_eq_abs, sq_abs]
  nlinarith

example {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : D.C ‖u‖ / D.effortScale ≤ 1 :=
  D.effort_le_one valid calibrated hu

private abbrev Point := (ℝ × (Fin 1 → ℝ)) × ℝ × (Fin 1 → ℝ)

private def raw (z : Point) := D.raw z.1.1 z.1.2 z.2.2 z.2.1

private def scaled (z : Point) := D.normalized z.1.1 z.1.2 z.2.2 z.2.1

private def feasible : Set Point :=
  {z | z.1.1 ∈ Icc (0 : ℝ) 1 ∧ z.2.1 ∈ Icc 0 z.1.1 ∧ 0 ≤ z.1.2 0}

private def diagonal (x : ℝ) : Point := ((x, 0), x, 0)

example : IsQuadraticObjective raw ∧ IsQuadraticObjective scaled :=
  ⟨D.quadratic_raw isQuadraticObjective_norm_sq,
    D.quadratic_normalized isQuadraticObjective_norm_sq⟩

/-- Unit scales and weights summing to one need not preserve minimizers:
the raw effort coefficient is 1, the normalized coefficient is 1 / 4. -/
theorem different_minima :
    diagonal (1 / 5) ∈ feasible ∧ diagonal (1 / 2) ∈ feasible ∧
    IsMinOn raw feasible (diagonal (1 / 5)) ∧ IsMinOn scaled feasible (diagonal (1 / 2)) ∧
    raw (diagonal (1 / 5)) < raw (diagonal (1 / 2)) ∧
    scaled (diagonal (1 / 2)) < scaled (diagonal (1 / 5)) := by
  refine ⟨?_, ?_, isMinOn_iff.mpr ?_, isMinOn_iff.mpr ?_, ?_, ?_⟩
  · norm_num [feasible, diagonal]
  · norm_num [feasible, diagonal]
  · rintro ⟨⟨u, v⟩, r, d⟩ ⟨⟨hu, _⟩, ⟨hr, hru⟩, hv⟩
    norm_num [raw, D, Objective.raw, diagonal, Fin.sum_univ_one, Real.norm_eq_abs]
    nlinarith [sq_nonneg (r - 1 / 5), sq_nonneg (d 0), mul_nonneg (sub_nonneg.mpr hru)
      (add_nonneg hu hr)]
  · rintro ⟨⟨u, v⟩, r, d⟩ ⟨⟨hu, _⟩, ⟨hr, hru⟩, hv⟩
    norm_num [scaled, D, Objective.normalized, diagonal, Fin.sum_univ_one, Real.norm_eq_abs]
    nlinarith [sq_nonneg (r - 1 / 2), sq_nonneg (d 0), mul_nonneg (sub_nonneg.mpr hru)
      (add_nonneg hu hr)]
  · norm_num [raw, D, Objective.raw, diagonal, Fin.sum_univ_one, Real.norm_eq_abs]
  · norm_num [scaled, D, Objective.normalized, diagonal, Fin.sum_univ_one, Real.norm_eq_abs]

private theorem restored : D.compensate.Valid ∧ D.Matches D.compensate D.mass⁻¹ :=
  D.compensate_spec valid.increasing valid.target_pos valid.W_pos valid.P_pos valid.Q_nonneg
    valid.effort_pos valid.ν_pos valid.δ_pos valid.r_pos

example : IsMinOn (fun z ↦ D.compensate.normalized z.1.1 z.1.2 z.2.2 z.2.1)
    feasible (diagonal (1 / 5)) :=
  (restored.2.isMinOn_iff feasible _).mpr different_minima.2.2.1

example (P : TimedProblem ℝ ℝ ℝ Unit 1) (x : ℝ → ℝ × ℝ) (w : ℝ → Point) :
    P.IsOptimal D.compensate.normalized x w ↔ P.IsOptimal D.raw x w :=
  P.optimal_normalized_iff restored.2 x w

/-- Actual integrators x' = u and z' = ν, with upper limit t + 1 / 2.
The following example tests just the cost comparison on a common domain. -/
private def problem : TimedProblem ℝ ℝ ℝ Unit 1 where
  S := ⟨fun _ ↦ 0, fun _ ↦ ContinuousLinearMap.id ℝ ℝ, univ, isClosed_univ,
    (LipschitzWith.const _).locallyLipschitz, (LipschitzWith.const _).locallyLipschitz⟩
  A := ⟨fun _ ↦ 0, fun _ ↦ ContinuousLinearMap.proj (0 : Fin 1), univ, isClosed_univ,
    (LipschitzWith.const _).locallyLipschitz, (LipschitzWith.const _).locallyLipschitz⟩
  box := ⟨fun _ ↦ ContinuousLinearMap.id ℝ ℝ, fun _ _ ↦ 0, fun t _ ↦ t + 1 / 2,
    fun _ ↦ ⟨_, LipschitzWith.const _⟩,
    fun _ ↦ ⟨_, LipschitzWith.id.add (LipschitzWith.const _)⟩⟩
  T := 1 / 2
  T_pos := by norm_num
  initial := (0, 0)
  b := id
  hard := fun _ _ z ↦ z ∈ feasible

private def path (a t : ℝ) : ℝ × ℝ := (t * a, 0)

private theorem attained (a : ℝ) (ha : a ≤ 1 / 2) (hf : diagonal a ∈ feasible)
    (f : ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ → ℝ)
    (hm : IsMinOn (fun z ↦ f z.1.1 z.1.2 z.2.2 z.2.1) feasible (diagonal a)) :
    problem.IsOptimal f (path a) (fun _ ↦ diagonal a) := by
  refine ⟨⟨⟨zero_mul _, ?_, ?_⟩, rfl, ?_, fun _ _ ↦ mem_univ _, fun _ _ ↦ hf.1.1,
    fun _ _ ↦ hf⟩, intervalIntegrable_const, ?_⟩
  · intro t _
    change HasDerivWithinAt (fun s ↦ s * a) (0 + a) _ _
    simpa using ((hasDerivAt_id' t).mul_const a).hasDerivWithinAt (s := Icc 0 problem.T)
  · intro t ht
    refine ⟨mem_univ _, fun _ ↦ ⟨hf.1.1, ?_⟩⟩
    exact ha.trans (le_add_of_nonneg_left ht.1)
  · intro t _
    change HasDerivWithinAt (fun _ ↦ (0 : ℝ)) (0 + 0) _ _
    rw [zero_add]
    exact hasDerivWithinAt_const _ _ _
  · intro x v hv hi
    exact intervalIntegral.integral_mono_on problem.T_pos.le intervalIntegrable_const hi
      fun t ht ↦ isMinOn_iff.mp hm (v t) (hv.rows t ht)

/-- The difference persists for finite-horizon optima over integrable processes,
including competitors with time-varying controls. -/
theorem integral_minima :
    problem.IsOptimal D.raw (path (1 / 5)) (fun _ ↦ diagonal (1 / 5)) ∧
    problem.IsOptimal D.normalized (path (1 / 2)) (fun _ ↦ diagonal (1 / 2)) ∧
    problem.IsOptimal D.compensate.normalized (path (1 / 5)) (fun _ ↦ diagonal (1 / 5)) ∧
    problem.cost D.raw (fun _ ↦ diagonal (1 / 5)) <
      problem.cost D.raw (fun _ ↦ diagonal (1 / 2)) ∧
    problem.cost D.normalized (fun _ ↦ diagonal (1 / 2)) <
      problem.cost D.normalized (fun _ ↦ diagonal (1 / 5)) := by
  have hold := attained _ (by norm_num) different_minima.1 D.raw different_minima.2.2.1
  refine ⟨hold, attained _ le_rfl different_minima.2.1 D.normalized different_minima.2.2.2.1,
    (problem.optimal_normalized_iff restored.2 _ _).mpr hold, ?_, ?_⟩
  all_goals simp only [TimedProblem.cost, TimedProblem.running, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, mul_lt_mul_iff_right₀ problem.T_pos]
  · exact different_minima.2.2.2.2.1
  · exact different_minima.2.2.2.2.2

end

end PACBFObjective
