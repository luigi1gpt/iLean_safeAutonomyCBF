module

import Examples.ACCSampled
import Examples.ACCTable
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A nonblocking ACC policy with a 0.1 s period

Use Table 4.1, the initial condition in that table and the gains of Fig. 4.5.
Balancing drag at 6 m/s witnesses feasibility. No optimality is claimed.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.SampledData
open Examples.ACC (gap rel)
open Examples.ACCResistance

namespace ACCSampledTests

noncomputable section

def X : Set (ℝ × ℝ) := {x | x.1 = 6 ∧ 100 ≤ x.2}
def force : ℝ := 391 / 10
def Q := table.program 1 2 desired rate penalty positive.2.2.1.le
def select (_ : ℝ × ℝ) (u : ℝ) := u = force
def next := table.holdStep select step
def path (z t : ℝ) : ℝ × ℝ := (6, z + 789 / 100 * t)
def clock := Schedule.periodic 0 step positive.2.2.2

theorem drag : table.resistance 6 = force := by
  norm_num [force, table, Model.resistance, Real.sign_of_pos]

theorem legal : force ∈ table.system.inputs := by
  change table.lower ≤ force ∧ force ≤ table.upper
  norm_num [force, limits.1, limits.2]

theorem solution (z a b : ℝ) :
    IsSolutionOn (table.system.closedLoop fun _ ↦ force) (path z) (Icc a b) := by
  intro t _
  rw [closedLoop, table.dynamics (x := path z t) (by norm_num [path]), Model.acceleration,
    show (path z t).1 = 6 from rfl, drag, sub_self, zero_div,
    show rel table.vp (path z t) = 789 / 100 by norm_num [rel, table, path]]
  have hv := hasDerivAt_const t (6 : ℝ)
  have hz := ((hasDerivAt_id' t).const_mul (789 / 100)).const_add z
  unfold path
  simpa only [mul_one] using (hv.prodMk hz).hasDerivWithinAt (s := Icc a b)

theorem domain : X ⊆ table.sampleDomain 1 := by
  intro x hx
  have hz := hx.2
  norm_num [Model.sampleDomain, rel, gap, table, hx.1]
  constructor <;> linarith

theorem cap {x : ℝ × ℝ} (hx : x ∈ X) : 0 ≤ table.candidate 1 2 x := by
  norm_num [Model.candidate, ratio, rel, table, hx.1]

theorem reserve {x : ℝ × ℝ} (hx : x ∈ X) : table.HoldCheck 1 2 x force 1 step := by
  refine ⟨legal, ?_, ?_, ?_, ?_⟩
  · rw [Model.acceleration, hx.1, drag]; norm_num
  · norm_num [hx.1, step]
  · norm_num [Model.distanceFloor, Model.resistance, Real.sign_of_pos, table,
      force, step, hx.1, max_def]
    linarith only [hx.2]
  · norm_num [Model.resistance, Real.sign_of_pos, table, force, step, hx.1, ratio]

theorem live {x : ℝ × ℝ} (hx : x ∈ X) : next x (path x.2 step) := by
  refine ⟨positive.2.2.2, force, legal, rfl, path x.2, ?_, rfl, solution _ _ _, ?_⟩
  · exact Prod.ext hx.1.symm (by simp [path])
  · intro t _
    norm_num [path]

/-- Definition 4.1 on a nonempty set, for all physical successors. -/
theorem progress :
    IsFeasibilityConstraintOn X (fun x ↦ (Q x).IsFeasible) next (table.candidate 1 2) := by
  refine table.recursive_of_check 1 2 desired rate penalty positive.2.2.1.le
    one_pos zero_lt_two domain (fun _ hx _ _ ↦ ⟨_, live hx⟩) ?_
  intro _ hx _ _ _ _ hu
  rw [show _ = force from hu]
  exact ⟨1, reserve hx⟩

theorem closed {x z : ℝ × ℝ} (hx : x ∈ X) (h : next x z) : z ∈ X := by
  obtain ⟨_, u, _, hu, y, rfl, rfl, hy, hpos⟩ := h
  change u = force at hu
  subst u
  have tmem := right_mem_Icc.mpr positive.2.2.2.le
  have hc := reserve hx
  have hb := table.hold_bounds (u := force) hy hc.rate
    (by rw [sub_zero]; exact hc.moving) step tmem
  have hd (s : ℝ) (hs : s ∈ Icc 0 step) :
      HasDerivWithinAt (fun t ↦ (y t).1) (table.acceleration (y s).1 force) (Icc 0 step) s := by
    have ht := hy s hs
    rw [closedLoop, table.dynamics (x := y s) (hpos s hs)] at ht
    exact (hasFDerivAt_fst (𝕜 := ℝ) (p := y s)).comp_hasDerivWithinAt s ht
  constructor
  · apply le_antisymm
    · refine sub_nonneg.mp (nonneg_of_deriv_nonneg_of_neg
        (y := fun t ↦ 6 - (y t).1) (dy := fun t ↦ -table.acceleration (y t).1 force)
        (by rw [hx.1, sub_self]) (fun t ht ↦ (hd t ht).const_sub 6) ?_ step tmem)
      intro t _ hneg
      rw [neg_nonneg, Model.acceleration, ← drag]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
        (table.resistance_mono (by norm_num) (sub_neg.mp hneg).le)) table.mass_pos.le
    · refine sub_nonneg.mp (nonneg_of_deriv_nonneg_of_neg
        (y := fun t ↦ (y t).1 - 6) (dy := fun t ↦ table.acceleration (y t).1 force)
        (by rw [hx.1, sub_self]) (fun t ht ↦ (hd t ht).sub_const 6) ?_ step tmem)
      intro t ht hneg
      rw [Model.acceleration, ← drag]
      exact div_nonneg (sub_nonneg.mpr
        (table.resistance_mono (hpos t ht) (sub_neg.mp hneg).le)) table.mass_pos.le
  · refine hx.2.trans (le_trans ?_ hb.2.2)
    norm_num [Model.distanceFloor, step, hx.1, table, max_def]

theorem start : (Q initial).IsFeasible := by
  rw [Q, table.program_iff _ _ _ _ _ _ one_pos zero_lt_two (by norm_num [initial])
    (by norm_num [initial, Model.speedLimit, table])]
  norm_num [initial, Model.margin, Model.cap, rel, gap, table, Model.resistance, Real.sign_of_pos]

/-- The implication is nonvacuous at every step by live and closed. -/
theorem every_tick {y : ℕ → ℝ × ℝ} (hi : y 0 = initial)
    (h : ∀ n, next (y n) (y (n + 1))) :
    ∀ n, y n ∈ X ∧ (Q (y n)).IsFeasible ∧ 0 ≤ table.candidate 1 2 (y n) := by
  have hx : y 0 ∈ X := by rw [hi]; exact ⟨rfl, le_rfl⟩
  exact progress.along (fun _ hh _ _ _ hz ↦ ⟨closed hh hz, cap (closed hh hz)⟩)
    h hx (hi.symm ▸ start) (cap hx)

/-- Continuous coverage through any final tick via the actual joined holds. -/
theorem every_prefix (N : ℕ) :
    ∀ t ∈ Icc (clock.tick 0) (clock.tick (N + 1)), path 100 t ∈ table.sampleDomain 1 ∧
      0 ≤ table.candidate 1 2 (path 100 t) ∧ (Q (path 100 t)).IsFeasible := by
  have he : path 100 (clock.tick 0) = initial := by simp [clock, Schedule.periodic, path, initial]
  have hx : initial ∈ X := ⟨rfl, le_rfl⟩
  refine table.checked_prefix 1 2 desired rate penalty positive.2.2.1.le one_pos zero_lt_two
    (τ := clock) (N := N) (r := fun _ ↦ path 100) (f := fun _ ↦ force)
    (by simp [clock, Schedule.periodic]) (fun _ _ ↦ solution _ _ _) (fun _ _ ↦ rfl)
    (by rw [he]; exact domain hx) (by rw [he]; exact cap hx) (by rw [he]; exact start) ?_
  intro i _ _ _ _
  have hp : path 100 (clock.tick i) ∈ X := by
    refine ⟨rfl, le_add_of_nonneg_right (mul_nonneg (by norm_num) ?_)⟩
    simpa [clock, Schedule.periodic] using clock.strict.monotone (Nat.zero_le i)
  refine ⟨1, ?_⟩
  rw [show clock.tick (i + 1) - clock.tick i = step by
    simp [clock, Schedule.periodic, add_mul]]
  exact reserve hp

/-- Coverage uses divergence of the periodic clock. No assumptions about
the safety of an unexecuted continuation are needed. -/
theorem all_time (t : ℝ) (ht : 0 ≤ t) :
    path 100 t ∈ table.sampleDomain 1 ∧ 0 ≤ table.candidate 1 2 (path 100 t) ∧
      (Q (path 100 t)).IsFeasible := by
  have h₀ : clock.tick 0 ≤ t := by simpa [clock, Schedule.periodic] using ht
  obtain ⟨n, hn⟩ := clock.covers_of_tendsto
    (Schedule.periodic_tendsto 0 step positive.2.2.2) t h₀
  exact every_prefix n t ⟨h₀, hn.2⟩

end
end ACCSampledTests
