module

import Examples.PACBFSaturation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Counterexample 135. Persistent optimal saturation and a failed successor

The first executed row binds for both targets at time zero. The larger
target keeps its unique optimal input on the lower bound forever. The
smaller one reaches an infeasible state after one second of holding.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.PACBF PACBFSaturation

namespace Counterexamples.PACBFSaturation

noncomputable section

theorem regular : Regular S A D := by
  constructor
  · intro j hj
    change j < 1 at hj
    obtain rfl : j = 0 := by omega
    exact differentiable_fst.fst
  · intro j hj
    change j + 1 < 1 at hj
    omega

theorem signs : Signs D :=
  ⟨fun _ _ _ h ↦ h.le, fun j hj ↦ by change j + 1 < 1 at hj; omega⟩

theorem initial : start ∈ safe S A D 0 := by
  constructor
  · intro j hj
    change j < 1 at hj
    obtain rfl : j = 0 := by omega
    exact zero_le_one
  · intro j hj
    change j + 1 < 1 at hj
    omega

/-- An interior physical command exists exactly off the binding edge
of the feasible region. The target affects neither test. -/
theorem interior_iff (q t : ℝ) (z : State) :
    (∃ w : Cmd, (point q t z).Feasible w ∧ w.1.1 ∈ Ioo 0 1) ↔
      0 < z.1.1 ∨ z.1.2 < 0 := by
  constructor
  · rintro ⟨w, hw, _, hu⟩
    obtain ⟨_, hr, hv⟩ := (feasible _ _ _ _).mp hw
    exact or_iff_not_imp_left.mpr fun hx ↦ by
      linarith [mul_nonpos_of_nonneg_of_nonpos hr (le_of_not_gt hx)]
  · rintro (hx | hy)
    · let c := max 0 (1 / 2 + 2 * z.1.2)
      refine ⟨cmd (1 / 2) (c / z.1.1), (feasible _ _ _ _).mpr ?_, ?_⟩
      · simp only [cmd]
        refine ⟨by norm_num [mem_Icc], div_nonneg (le_max_left _ _) hx.le, ?_⟩
        rw [div_mul_cancel₀ _ hx.ne']
        have h : 1 / 2 + 2 * z.1.2 ≤ c := le_max_right _ _
        linarith
      · norm_num [cmd, mem_Ioo]
    · let u := max (1 / 2) (1 + 2 * z.1.2)
      have h : 1 / 2 ≤ u := le_max_left _ _
      have hu : u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, max_lt (by norm_num) (by linarith)⟩
      refine ⟨cmd u 0, (feasible _ _ _ _).mpr ⟨⟨hu.1.le, hu.2.le⟩, le_rfl, ?_⟩, hu⟩
      simp only [cmd]
      have hl : 1 + 2 * z.1.2 ≤ u := le_max_right _ _
      linarith

theorem frozen_iff (q t : ℝ) (z : State) :
    (point q t z).IsFeasible ↔ 0 < z.1.1 ∨ z.1.2 ≤ 0 := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨hu, hr, hv⟩ := (feasible _ _ _ _).mp hw
    exact or_iff_not_imp_left.mpr fun hx ↦ by
      linarith [hu.2, mul_nonpos_of_nonneg_of_nonpos hr (le_of_not_gt hx)]
  · rintro (hx | hy)
    · obtain ⟨w, hw, _⟩ := (interior_iff q t z).mpr (.inl hx)
      exact ⟨w, hw⟩
    · refine ⟨cmd 1 0, (feasible _ _ _ _).mpr ⟨⟨zero_le_one, le_rfl⟩, le_rfl, ?_⟩⟩
      simp only [cmd]
      linarith

/-- Requiring every feasible command to be a bound is strictly stronger
than requiring this of every optimizer. Include feasibility to avoid vacuity. -/
theorem forced_saturation_iff (q t : ℝ) (z : State) :
    ((point q t z).IsFeasible ∧
      ∀ w : Cmd, (point q t z).Feasible w → w.1.1 = 0 ∨ w.1.1 = 1) ↔
      z.1.1 ≤ 0 ∧ z.1.2 = 0 := by
  constructor
  · rintro ⟨hf, hforce⟩
    have hno : ¬ (0 < z.1.1 ∨ z.1.2 < 0) := by
      intro h
      obtain ⟨w, hw, hl, hu⟩ := (interior_iff q t z).mpr h
      exact (hforce w hw).elim hl.ne' hu.ne
    have hx := le_of_not_gt fun h ↦ hno (.inl h)
    have hy := ((frozen_iff q t z).mp hf).resolve_left (not_lt_of_ge hx)
    exact ⟨hx, hy.antisymm (le_of_not_gt fun h ↦ hno (.inr h))⟩
  · rintro ⟨hx, hy⟩
    refine ⟨(frozen_iff q t z).mpr (.inr hy.le), fun w hw ↦ .inr ?_⟩
    obtain ⟨hu, hr, hv⟩ := (feasible _ _ _ _).mp hw
    exact hu.2.antisymm (by linarith [mul_nonpos_of_nonneg_of_nonpos hr hx])

/-- An executed equality at the first solve, with no earlier time on the ray. -/
def FirstSolve (q u r : ℝ) : Prop :=
  (obj q).Valid ∧ (obj q).CorrectScale (Icc (0 : ℝ) 1) ∧
  (point q 0 start).IsOptimal (cmd u r) ∧
  (∀ w, (point q 0 start).IsOptimal w → w = cmd u r) ∧
  FirstActive (fun t ↦ (point q t (path u t)).Active 0 (cmd u r)) 0 ∧
  path u 0 = start ∧
  IsSolutionFrom ((joint S A).closedLoop (fun _ ↦ (cmd u r).1)) (path u) 0

theorem first_solve {a : ℝ} (ha : a ∈ Ico (0 : ℝ) (1 / 2)) :
    FirstSolve (target a) a (1 - a) := by
  have hp : 0 < target a := by unfold target; linarith [ha.2]
  refine ⟨valid hp, scale _, optimal ha, unique ha, ⟨⟨le_rfl, ?_⟩, fun _ h ↦ h.1⟩,
    path_zero a, solution a⟩
  dsimp only
  erw [path_zero]
  exact active ha

theorem first_large : FirstSolve 1 0 1 := by
  simpa [target] using first_solve (a := 0) (by norm_num [mem_Ico])

theorem first_small : FirstSolve (1 / 2) (1 / 4) (3 / 4) := by
  have h := first_solve (a := 1 / 4) (by norm_num [mem_Ico])
  norm_num [target] at h
  exact h

/-- Both targets allow interior physical inputs along the larger target's
path. The bound is compulsory for optimality, not for feasibility. -/
theorem persistent (t : ℝ) (ht : 0 ≤ t) :
    3 / 4 ≤ D.b (path 0 t).1 ∧
    value S A D (path 0 t) 1 (cmd 0 1).1 = t + t ^ 2 ∧
    (point 1 t (path 0 t)).cost (cmd 0 1) = 0 ∧
    (point 1 t (path 0 t)).IsOptimal (cmd 0 1) ∧
    (∀ w, (point 1 t (path 0 t)).IsOptimal w →
      w = cmd 0 1 ∧ w.1.1 = bounds.lower t ()) ∧
    (∀ q, (point q t (path 0 t)).Feasible (cmd (1 / 2) 1)) :=
  ⟨large_safe t, large_value t, large_cost t, large_optimal t ht,
    fun w hw ↦ ⟨large_unique t ht w hw, by rw [large_unique t ht w hw]; rfl⟩,
    fun q ↦ interior q t ht⟩

theorem negative (t : ℝ) (ht : 0 < t) :
    value S A D (path (1 / 4) t) (3 / 4) (cmd (1 / 4) (3 / 4)).1 < 0 := by
  rw [small_value]
  linarith [sq_nonneg t]

/-- A safe physical first segment does not imply another feasible solve.
At the endpoint the loss of feasibility is independent of the target. -/
theorem counterexample :
    IsPACBFWith S A D (value S A D) 0 ∧ IsBookPACBFWith S A D 0 0 ∧
    Regular S A D ∧ Signs D ∧ start ∈ safe S A D 0 ∧
    FirstSolve 1 0 1 ∧ FirstSolve (1 / 2) (1 / 4) (3 / 4) ∧
    (∀ t ≥ 0, (point 1 t (path 0 t)).IsOptimal (cmd 0 1) ∧
      (∀ w, (point 1 t (path 0 t)).IsOptimal w → w = cmd 0 1 ∧ w.1.1 = bounds.lower t ()) ∧
      3 / 4 ≤ D.b (path 0 t).1 ∧ (point 1 t (path 0 t)).cost (cmd 0 1) = 0 ∧
      (point 1 t (path 0 t)).Feasible (cmd (1 / 2) 1)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, 1 / 4 ∈ (bounds.atTime t).inputs ∧ 0 ≤ D.b (path (1 / 4) t).1) ∧
    (∀ t > 0, value S A D (path (1 / 4) t) (3 / 4) (cmd (1 / 4) (3 / 4)).1 < 0) ∧
    path (1 / 4) 1 = ((0, 1 / 4), 0) ∧
    (∀ w : Cmd, w.1.1 ≤ 1 → value S A D (path (1 / 4) 1) w.2.1 w.1 ≤ -1 / 2) ∧
    ∀ q, ¬ (point q 1 (path (1 / 4) 1)).IsFeasible := by
  refine ⟨certificate, printed_certificate, regular, signs, initial, first_large, first_small,
    ?_, fun t ht ↦ ⟨?_, small_safe ht⟩, negative, endpoint, upper, failed⟩
  · intro t ht
    obtain ⟨hx, _, hc, ho, hu, hi⟩ := persistent t ht
    exact ⟨ho, hu, hx, hc, hi 1⟩
  · intro i
    change (1 / 4 : ℝ) ∈ Icc 0 1
    norm_num [mem_Icc]

end

end Counterexamples.PACBFSaturation
