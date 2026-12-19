module

import IntegralDemo.Model
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Which successors require a new decision?

For x' = u in [0,1] and b(x) = 1 - x, solve at multiples of two.
The first command is zero. Later commands may use any input satisfying
the row at the sample. The terminal state can therefore be infeasible
even when every scheduled decision inside the horizon is feasible.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.SampledData

namespace IntegralDemo.FiniteHorizon

noncomputable section

def clock := Schedule.periodic 0 2 zero_lt_two

def b (x : ℝ) := 1 - x

def feasible (x : ℝ) := (plant.safeInputs b id x).Nonempty

theorem row (x u : ℝ) : plant.cbfValue b id x u = 1 - x - u := by
  have hd : HasFDerivAt b (-(ContinuousLinearMap.id ℝ ℝ)) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).const_sub 1
  rw [cbfValue, lieF, lieG, hd.fderiv]
  simp [plant, b]
  linarith

theorem feasible_iff (x : ℝ) : feasible x ↔ 0 ≤ b x := by
  constructor
  · rintro ⟨u, hu, hr⟩
    rw [row] at hr
    exact hu.1.trans (sub_nonneg.mp hr)
  · exact fun hx ↦ ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa [row, b] using hx⟩

def allowed (i : ℕ) (x z : ℝ) : Prop :=
  ∃ u ∈ plant.safeInputs b id x, (i = 0 → u = 0) ∧ z = x + 2 * u

theorem stay (i : ℕ) (x : ℝ) (hb : 0 ≤ b x) : allowed i x x :=
  ⟨0, ⟨⟨le_rfl, zero_le_one⟩, by simpa [row, b] using hb⟩, fun _ ↦ rfl, by simp⟩

theorem first {x z : ℝ} (h : allowed 0 x z) : z = x := by
  obtain ⟨u, _, hu, rfl⟩ := h
  simp [hu rfl]

/-- The first interval has a feasible successor. At the second solve both a
feasible successor and an infeasible successor can be selected. -/
theorem branches :
    allowed 0 0 0 ∧ allowed 1 0 0 ∧ feasible 0 ∧ allowed 1 0 2 ∧ ¬ feasible 2 := by
  have hb : 0 ≤ b 0 := by norm_num [b]
  refine ⟨stay _ _ hb, stay _ _ hb, (feasible_iff _).mpr hb, ?_, ?_⟩
  · exact ⟨1, ⟨⟨zero_le_one, le_rfl⟩, by norm_num [row]⟩, by simp, by norm_num⟩
  · norm_num [feasible_iff, b]

/-- The branch (0, 0, 2) comes from actual holds with matching values at time two. -/
theorem segments :
    IsSolutionOn (plant.closedLoop fun _ ↦ 0) (fun _ ↦ 0) (Icc 0 2) ∧
    IsSolutionOn (plant.closedLoop fun _ ↦ 1) (fun t ↦ t - 2) (Icc 2 4) ∧
    (2 : ℝ) - 2 = 0 ∧ (4 : ℝ) - 2 = 2 := by
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · intro t _
    simpa [closedLoop, plant] using
      (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt (s := Icc 0 2)
  · intro t _
    simpa [closedLoop, plant] using
      ((hasDerivAt_id' t).sub_const 2).hasDerivWithinAt (s := Icc 2 4)

theorem at_four (T : ℝ) : clock.HasNextSolve T 1 ↔ 4 < T := by
  norm_num [Schedule.HasNextSolve, clock, Schedule.periodic]

/-- An extra half second suffices to require the solve at four. -/
theorem clipped :
    ¬ clock.HasNextSolve 4 1 ∧ clock.HasNextSolve (9 / 2) 1 ∧
      (Ico (clock.tick 2) (min (clock.tick 3) (9 / 2))).Nonempty := by
  have h : clock.HasNextSolve (9 / 2) 1 := (at_four _).mpr (by norm_num)
  exact ⟨by simp [at_four], h, (clock.hasNextSolve_iff_nonempty h.1).mp h⟩

theorem first_only {T : ℝ} {i : ℕ} (ht : T ≤ 4) (hi : clock.HasNextSolve T i) :
    i = 0 := by
  have h : clock.tick 2 = 4 := by norm_num [clock, Schedule.periodic]
  have he : clock.HasNextSolve (clock.tick 2) i := ⟨hi.1, hi.2.trans_le (ht.trans_eq h.symm)⟩
  have hz : 0 ≤ clock.tick 0 := by norm_num [clock, Schedule.periodic]
  have := (clock.hasNextSolve_tick_iff hz i 2).mp he
  omega

/-- When time four is internal, allowing one good branch does not excuse the bad one. -/
theorem threshold (T : ℝ) :
    clock.IsFeasibilityConstraintUntil T univ feasible allowed b ↔ T ≤ 4 := by
  constructor
  · intro h
    apply le_of_not_gt
    intro ht
    have hs := h 1 ((at_four T).mpr ht) 0 (mem_univ _) branches.2.2.1 (by norm_num [b])
    exact branches.2.2.2.2 (hs.2 2 branches.2.2.2.1)
  · intro ht i hi x _ hf hb
    obtain rfl := first_only ht hi
    exact ⟨⟨x, stay 0 x hb⟩, fun z hz ↦ (first hz).symm ▸ hf⟩

/-- Removing every branch at the required transition also fails. -/
theorem blocked :
    ¬ clock.IsFeasibilityConstraintUntil (9 / 2) univ feasible
      (fun i x z ↦ i = 0 ∧ allowed i x z) b := by
  intro h
  obtain ⟨z, he, _⟩ := (h 1 clipped.2.1 0 (mem_univ _) branches.2.2.1 (by norm_num [b])).1
  exact Nat.one_ne_zero he

/-- The row is imposed at sampling times only. The held unit command fails
immediately after the switch, and even a fresh solve fails after time three. -/
theorem sample_only (t : ℝ) (ht : t ∈ Ioc 2 4) :
    1 ∉ plant.safeInputs b id (t - 2) ∧ (feasible (t - 2) ↔ t ≤ 3) := by
  constructor
  · intro hu
    have hr := hu.2
    rw [row] at hr
    linarith only [hr, ht.1]
  · rw [feasible_iff, b]
    constructor <;> intro h <;> linarith only [h]

def samples (i : ℕ) : ℝ := if i < 2 then 0 else 2

/-- Every solve strictly before T = 4 is feasible on the bad branch.
The sample taken at T itself is infeasible. -/
theorem sample_prefix :
    (∀ i, clock.tick i < 4 → feasible (samples i)) ∧
    clock.tick 2 = 4 ∧ ¬ feasible (samples 2) := by
  have h := (threshold 4).mpr le_rfl
  refine ⟨?_, by norm_num [clock, Schedule.periodic], branches.2.2.2.2⟩
  intro i hi
  have hz : 0 ≤ clock.tick 0 := by norm_num [clock, Schedule.periodic]
  have hc : ∀ j, clock.HasNextSolve 4 j → allowed j (samples j) (samples (j + 1)) := by
    intro j hj
    obtain rfl := first_only le_rfl hj
    exact branches.1
  refine (h.along hz ?_ hc (mem_univ _) branches.2.2.1 (by norm_num [samples, b]) i hi).2.1
  intro j hj x _ _ hb z hs
  obtain rfl := first_only le_rfl hj
  exact ⟨mem_univ _, by rwa [first hs]⟩

/-- Restricting to the zero command restores feasibility for every horizon. -/
theorem zero_policy (T : ℝ) :
    clock.IsFeasibilityConstraintUntil T univ feasible (fun _ ↦ allowed 0) b := by
  rw [clock.isFeasibilityConstraintUntil_const_iff]
  intro _ x _ hf hb
  exact ⟨⟨x, stay 0 x hb⟩, fun z hz ↦ (first hz).symm ▸ hf⟩

/-- The same positive example uses the original relation on index-state pairs. -/
theorem zero_clock (T : ℝ) :
    IsFeasibilityConstraintOn {p : ℕ × ℝ | clock.HasNextSolve T p.1 ∧ p.2 ∈ univ}
      (fun p ↦ feasible p.2) (fun p q ↦ q.1 = p.1 + 1 ∧ allowed 0 p.2 q.2)
      (fun p ↦ b p.2) :=
  clock.isFeasibilityConstraintUntil_iff_clock.mp (zero_policy T)

end

end IntegralDemo.FiniteHorizon
