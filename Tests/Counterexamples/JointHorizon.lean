module

import all Tests.Counterexamples.JointLabels
import ILeanSafeAutonomyCBF.Feasibility.Family
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Counterexample 111. A shared physical plan has a horizon-dependent threshold

Use the plant, classifiers and online problem of counterexample 91 unchanged.
The sum of the two state coordinates loses two units per unit of time under
every control. One instantaneous joint QP uses the original unit gains.
Its threshold coincides with that of a joint physical plan only for T = 1.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.Learning JointLabels

namespace JointHorizon

noncomputable section

variable {z : State} {T t : ℝ} {x : ℝ → State} {u : ℝ → ℝ}

theorem accepted_iff : z ∈ C.accepted ↔ 0 ≤ z.1 ∧ 0 ≤ z.2 := by
  refine ⟨fun h ↦ ⟨h true, h false⟩, ?_⟩
  rintro ⟨hx, hy⟩ (_ | _)
  · exact hy
  · exact hx

/-- The label here refers to the original one-step QP, including its relaxed CLF. -/
theorem one_qp_iff (j : Bool) :
    ((O.isolated j).problem () (0, z)).IsFeasible ↔ 0 ≤ H j z := by
  have h := exact_labels j z (mem_univ _)
  rw [Online.hasQPPath_one_iff] at h
  simpa [O, Online.isolated, C, SampledData.Schedule.periodic] using h.symm

theorem qp_iff :
    (O.problem () (0, z)).IsFeasible ↔ z ∈ C.accepted ∧ 2 ≤ z.1 + z.2 := by
  constructor
  · intro hj
    obtain ⟨v, hv, hr⟩ := Online.isFeasible_iff.mp hj
    have hz : z ∈ C.accepted := fun j ↦
      (one_qp_iff j).mp (Online.isolated_feasible_iff.mpr ⟨v, hv, hr j⟩)
    exact ⟨hz, (joint_iff z hz).mp hj⟩
  · exact fun h ↦ (joint_iff z h.1).mpr h.2

def line (z : State) (c t : ℝ) : State :=
  (z.1 + (-1 + c) * t, z.2 + (-1 + -c) * t)

theorem start (z : State) (c : ℝ) : line z c 0 = z := by simp [line]

theorem solution (z : State) (c : ℝ) (T : ℝ) :
    IsSolutionOn (O.S.closedLoop fun _ ↦ c) (line z c) (Icc 0 T) := by
  intro t _
  have dx := ((hasDerivAt_id' t).const_mul (-1 + c)).const_add z.1
  have dy := ((hasDerivAt_id' t).const_mul (-1 + -c)).const_add z.2
  change HasDerivWithinAt _ (-1 + c, -1 + -c) _ _
  rw [mul_one] at dx dy
  exact (dx.prodMk dy).hasDerivWithinAt

/-- For either individual physical constraint, choose its own extremal input. -/
theorem one_physical_iff (hT : 0 ≤ T) (j : Bool) :
    O.S.RowsFeasible (fun _ : Unit ↦ H j) T z ↔ 0 ≤ H j z := by
  constructor
  · rintro ⟨w, _, he, _, hp⟩
    rw [← he]
    exact (hp 0 (left_mem_Icc.mpr hT)).2 ()
  · intro h
    let c : ℝ := if j then 1 else -1
    refine ⟨line z c, fun _ ↦ c, start _ _, solution _ _ _, fun t _ ↦ ⟨?_, ?_⟩⟩
    · change c ∈ Icc (-1 : ℝ) 1
      cases j <;> norm_num [c]
    · intro _
      cases j <;> simpa [H, line, c] using h

/-- Physical and QP labels agree for each individual row at every start. -/
theorem individual_iff (hT : 0 ≤ T) (j : Bool) :
    O.S.RowsFeasible (fun _ : Unit ↦ H j) T z ↔
      ((O.isolated j).problem () (0, z)).IsFeasible :=
  (one_physical_iff hT j).trans (one_qp_iff j).symm

/-- Control cancels in the sum, even if the control varies in time. -/
theorem sum_law
    (hx : IsSolutionOn (O.S.closedLoop fun p ↦ u p.1) x (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    (x t).1 + (x t).2 = (x 0).1 + (x 0).2 - 2 * t := by
  rcases ht.1.eq_or_lt with h | h
  · rw [← h, mul_zero, sub_zero]
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) :
      HasDerivWithinAt (fun v ↦ (x v).1 + (x v).2) (-2) (Icc 0 t) s := by
    have hv := hx.mono (Icc_subset_Icc le_rfl ht.2) s hs
    have dx : HasDerivWithinAt (fun v ↦ (x v).1) (-1 + u s) (Icc 0 t) s :=
      (hasFDerivAt_fst (𝕜 := ℝ) (p := x s)).comp_hasDerivWithinAt s hv
    have dy : HasDerivWithinAt (fun v ↦ (x v).2) (-1 + -u s) (Icc 0 t) s :=
      (hasFDerivAt_snd (𝕜 := ℝ) (p := x s)).comp_hasDerivWithinAt s hv
    rw [show (-2 : ℝ) = (-1 + u s) + (-1 + -u s) by linarith]
    exact dx.add dy
  obtain ⟨_, _, he⟩ := exists_hasDerivAt_eq_slope (fun s ↦ (x s).1 + (x s).2) (fun _ ↦ -2)
    h (fun s hs ↦ (hd s hs).continuousWithinAt)
    (fun s hs ↦ (hd s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
  linarith [(div_eq_iff (sub_pos.mpr h).ne').mp he.symm]

/-- Normalize the two reserves by T to select a constant feasible input.
The actual QP at the unscaled state has not been assumed feasible. -/
theorem constant_plan (hT : 0 < T) (hz : z ∈ C.accepted) (hs : 2 * T ≤ z.1 + z.2) :
    ∃ c, O.S.RowsPlan H T z (line z c) (fun _ ↦ c) := by
  obtain ⟨hx, hy⟩ := accepted_iff.mp hz
  have hp : (O.problem () (0, (z.1 / T, z.2 / T))).IsFeasible := by
    apply qp_iff.mpr
    refine ⟨accepted_iff.mpr ⟨div_nonneg hx hT.le, div_nonneg hy hT.le⟩, ?_⟩
    dsimp
    rw [← add_div, le_div_iff₀ hT]
    exact hs
  obtain ⟨c, hc, hr⟩ := Online.isFeasible_iff.mp hp
  have hrx := hr true
  have hry := hr false
  rw [row] at hrx hry
  change 0 ≤ -1 + z.1 / T + c at hrx
  change 0 ≤ -1 + z.2 / T + -c at hry
  have hcx : (1 - c) * T ≤ z.1 := (le_div_iff₀ hT).mp (by linarith)
  have hcy : (1 + c) * T ≤ z.2 := (le_div_iff₀ hT).mp (by linarith)
  refine ⟨c, start _ _, solution _ _ _, fun s ht ↦ ⟨hc, ?_⟩⟩
  change -1 ≤ c ∧ c ≤ 1 at hc
  rintro (_ | _)
  · change 0 ≤ z.2 + (-1 + -c) * s
    linarith [(mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ 1 + c by linarith [hc.1])).trans hcy]
  · change 0 ≤ z.1 + (-1 + c) * s
    linarith [(mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.mpr hc.2)).trans hcx]

theorem physical_iff (hT : 0 < T) :
    O.S.RowsFeasible H T z ↔ z ∈ C.accepted ∧ 2 * T ≤ z.1 + z.2 := by
  constructor
  · rintro ⟨w, v, he, hx, hp⟩
    have h := sum_law (u := v) hx (right_mem_Icc.mpr hT.le)
    rw [he] at h
    have hz : z ∈ C.accepted := by
      rw [← he]
      exact (hp 0 (left_mem_Icc.mpr hT.le)).2
    have hend := (hp T (right_mem_Icc.mpr hT.le)).2
    exact ⟨hz, by linarith [show 0 ≤ (w T).1 from hend true, show 0 ≤ (w T).2 from hend false]⟩
  · rintro ⟨hz, hs⟩
    obtain ⟨c, hc⟩ := constant_plan hT hz hs
    exact ⟨_, _, hc⟩

theorem unit_iff (z : State) :
    O.S.RowsFeasible H 1 z ↔ (O.problem () (0, z)).IsFeasible := by
  rw [physical_iff zero_lt_one, qp_iff, mul_one]

/-- A new horizon R starts at the observed state. Its input is arbitrary. -/
theorem restart_iff (hp : O.S.RowsPlan H T z x u) (ht : t ∈ Icc 0 T)
    {R : ℝ} (hR : 0 < R) :
    O.S.RowsFeasible H R (x t) ↔ 2 * (t + R) ≤ z.1 + z.2 := by
  rw [physical_iff hR, and_iff_right (show x t ∈ C.accepted from (hp.2.2 t ht).2)]
  have h := sum_law (u := u) hp.2.1 ht
  rw [hp.1] at h
  constructor <;> intro <;> linarith

theorem all_restarts_iff (hp : O.S.RowsPlan H T z x u) (hT : 0 < T) :
    (∀ t ∈ Icc (0 : ℝ) T, O.S.RowsFeasible H T (x t)) ↔ 4 * T ≤ z.1 + z.2 := by
  constructor
  · intro h
    have ht : T ∈ Icc (0 : ℝ) T := right_mem_Icc.mpr hT.le
    linarith [(restart_iff hp ht hT).mp (h T ht)]
  · intro h s hs
    exact (restart_iff hp hs hT).mpr (by linarith [hs.2])

def half : State := (1 / 2, 1 / 2)

theorem half_accepted : half ∈ C.accepted := accepted_iff.mpr (by norm_num [half])

theorem half_plan : O.S.RowsPlan H (1 / 2) half (line half 0) (fun _ ↦ 0) := by
  refine ⟨start _ _, solution _ _ _, fun t ht ↦ ⟨?_, ?_⟩⟩
  · change (0 : ℝ) ∈ Icc (-1 : ℝ) 1
    norm_num
  · rintro (_ | _) <;> simp [line, half, H] <;> linarith [ht.2]

theorem half_endpoint : line half 0 (1 / 2) = 0 := by
  ext <;> norm_num [line, half]

/-- Every safe plan from the threshold loses the ability to restart at any
positive time. This is stronger than the specific zero-input example. -/
theorem lost_restart (hp : O.S.RowsPlan H (1 / 2) half x u)
    (ht : t ∈ Ioc (0 : ℝ) (1 / 2)) :
    ¬ O.S.RowsFeasible H (1 / 2) (x t) := by
  rw [restart_iff hp ⟨ht.1.le, ht.2⟩ (by norm_num)]
  dsimp [half]
  linarith [ht.1]

theorem suffix_only (hp : O.S.RowsPlan H (1 / 2) half x u)
    (ht : t ∈ Ioc (0 : ℝ) (1 / 2)) :
    O.S.RowsPlan H (1 / 2 - t) (x t) (fun s ↦ x (t + s)) (fun s ↦ u (t + s)) ∧
      ¬ O.S.RowsFeasible H (1 / 2) (x t) :=
  ⟨hp.suffix ⟨ht.1.le, ht.2⟩, lost_restart hp ht⟩

/-- Every global solution from this start loses half-unit restart feasibility.
This argument uses only the differential equation and imposes no input bound. -/
theorem loss_on_ray {k : ℝ × State → ℝ} (hx : IsSolution (O.S.closedLoop k) x)
    (hz : x 0 = half) (ht : 0 < t) : ¬ O.S.RowsFeasible H (1 / 2) (x t) := by
  have hp : IsSolutionOn (O.S.closedLoop fun p ↦ k (p.1, x p.1)) x (Icc 0 t) :=
    fun s hs ↦ (hx s hs.1).mono Icc_subset_Ici_self
  have h := sum_law (u := fun s ↦ k (s, x s)) hp (right_mem_Icc.mpr ht.le)
  rw [hz] at h
  dsimp [half] at h
  intro hr
  linarith [((physical_iff (by norm_num)).mp hr).2]

theorem zero_ray : IsSolution (O.S.closedLoop fun _ ↦ 0) (line half 0) :=
  isSolutionFrom_iff_forall_on.mpr (fun d _ ↦ solution half 0 d)

/-- The global solution makes the failure of Definition 5.2 nonvacuous. -/
theorem not_invariant :
    ¬ IsFeasibilityForwardInvariant (O.S.closedLoop fun _ ↦ 0)
      {w | O.S.RowsFeasible H (1 / 2) w} := by
  intro h
  have hz : O.S.RowsFeasible H (1 / 2) (line half 0 0) := by
    rw [start]
    exact ⟨_, _, half_plan⟩
  exact loss_on_ray zero_ray (start _ _) (t := 1 / 2) (by norm_num)
    (h _ zero_ray hz _ (by norm_num))

theorem reverse_gap :
    (O.problem () (0, (1, 1))).IsFeasible ∧ ¬ O.S.RowsFeasible H 2 (1, 1) := by
  rw [qp_iff, physical_iff zero_lt_two, accepted_iff]
  norm_num

/-- 111. Individual physical and QP labels are exact. The same initial
state admits a common physical plan but no joint QP and no full restart
after any positive time. A longer horizon witnesses the converse gap. -/
theorem counterexample111 :
    (∀ j, FitsStates id (C.H j) ((O.isolated j).HasQPPath () 1) univ) ∧
    (∀ j, O.S.RowsFeasible (fun _ : Unit ↦ H j) (1 / 2) half ∧
      ((O.isolated j).problem () (0, half)).IsFeasible) ∧
    ¬ (O.problem () (0, half)).IsFeasible ∧
    O.S.RowsPlan H (1 / 2) half (line half 0) (fun _ ↦ 0) ∧
    line half 0 (1 / 2) = 0 ∧
    (∀ t ∈ Ioc (0 : ℝ) (1 / 2), ¬ O.S.RowsFeasible H (1 / 2) (line half 0 t)) ∧
    ¬ IsFeasibilityForwardInvariant (O.S.closedLoop fun _ ↦ 0)
      {w | O.S.RowsFeasible H (1 / 2) w} ∧
    (O.problem () (0, (1, 1))).IsFeasible ∧ ¬ O.S.RowsFeasible H 2 (1, 1) := by
  refine ⟨exact_labels, fun j ↦ ⟨(one_physical_iff (by norm_num) j).mpr (half_accepted j),
    (one_qp_iff j).mpr (half_accepted j)⟩, ?_, half_plan, half_endpoint,
    fun _ ht ↦ lost_restart half_plan ht, not_invariant, reverse_gap⟩
  rw [joint_iff _ half_accepted]
  norm_num [half]

end
end JointHorizon
