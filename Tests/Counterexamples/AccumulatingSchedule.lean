module

import ILeanSafeAutonomyCBF.SampledData.Coverage
import ILeanSafeAutonomyCBF.SampledData.IntervalSafety
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum

/-! # Counterexample 53: finite accumulation leaves the limiting time uncovered

The clock has ticks 1 - (1/2)^n. All holds solve x' = u with u = 0 and x = 1.
Only the values of trace zero *outside its segment* depend on a parameter.
At the limiting time, the fallback in `Schedule.index` reads this arbitrary value.
-/

open Set Filter SafeAutonomyCBF SafeAutonomyCBF.SampledData
open scoped Topology

namespace AccumulatingSchedule

noncomputable section

def clock : Schedule where
  tick n := 1 - (1 / 2 : ℝ) ^ n
  strict := by
    apply strictMono_nat_of_lt_succ
    intro n
    apply sub_lt_sub_left
    rw [pow_succ]
    exact mul_lt_of_lt_one_right (pow_pos (by norm_num) n) (by norm_num)

theorem start : clock.tick 0 = 0 := by simp [clock]

theorem below (n : ℕ) : clock.tick n < 1 :=
  sub_lt_self _ (pow_pos (by norm_num) n)

theorem limit : Tendsto clock.tick atTop (𝓝 1) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ (1 / 2 : ℝ) by norm_num) (by norm_num)
  simpa only [sub_zero, clock] using hp.const_sub 1

/-- The active half-open intervals cover exactly [0,1). -/
theorem active_iff (t : ℝ) :
    (∃ n, t ∈ Ico (clock.tick n) (clock.tick (n + 1))) ↔ t ∈ Ico 0 1 := by
  constructor
  · rintro ⟨n, hl, hr⟩
    exact ⟨start ▸ (clock.strict.monotone (Nat.zero_le n)).trans hl, hr.trans (below _)⟩
  · intro ht
    obtain ⟨k, hk⟩ := (limit.eventually (lt_mem_nhds ht.2)).exists
    obtain ⟨n, _, hn⟩ := clock.cover_prefix k (t := t)
      ⟨start.symm ▸ ht.1, (hk.trans (clock.strict k.lt_succ_self)).le⟩
    rcases hn.2.eq_or_lt with he | hl
    · exact ⟨n + 1, he.ge, he.trans_lt (clock.strict (n + 1).lt_succ_self)⟩
    · exact ⟨n, hn.1, hl⟩

/-- Including all the right endpoints still does not add the limit. -/
theorem covers_iff {I : Set ℝ} : clock.Covers I ↔ I ⊆ Ico 0 1 := by
  constructor
  · intro hc t ht
    obtain ⟨n, hl, hr⟩ := hc t ht
    exact ⟨start ▸ (clock.strict.monotone (Nat.zero_le n)).trans hl, hr.trans_lt (below _)⟩
  · intro h t ht
    obtain ⟨n, hn⟩ := (active_iff t).mpr (h ht)
    exact ⟨n, Ico_subset_Icc_self hn⟩

theorem misses_limit :
    ¬ clock.Covers (Icc 0 1) ∧ ¬ clock.Covers (Ici 0) ∧
      ¬ ∃ n, (1 : ℝ) ∈ Ico (clock.tick n) (clock.tick (n + 1)) := by
  refine ⟨fun h ↦ lt_irrefl _ ((covers_iff.mp h) (right_mem_Icc.mpr zero_le_one)).2,
    fun h ↦ lt_irrefl _ ((covers_iff.mp h) (mem_Ici.mpr zero_le_one)).2, ?_⟩
  rw [active_iff]
  simp

theorem fallback : clock.index 1 = 0 := by
  classical
  have h : ¬ ∃ n, 1 < clock.tick (n + 1) := fun ⟨n, hn⟩ ↦ (below _).not_ge hn.le
  rw [Schedule.index, dite_eq_right h]

def plant : ControlAffineSystem ℝ ℝ where
  f := fun _ ↦ 0
  g := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  inputs := {0}
  closed_inputs := isClosed_singleton
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def trace (c : ℝ) (n : ℕ) (t : ℝ) : ℝ := if n = 0 ∧ 1 ≤ t then c else 1

theorem on_piece (c : ℝ) (n : ℕ) :
    EqOn (trace c n) (fun _ ↦ 1) (Icc (clock.tick n) (clock.tick (n + 1))) := by
  intro t ht
  exact ite_eq_right fun h ↦ (below _).not_ge (h.2.trans ht.2)

theorem held (c : ℝ) : IsHeldExecution clock plant (fun _ ↦ 0) (trace c) := by
  refine ⟨fun _ ↦ rfl, ⟨?_, ?_⟩⟩
  · intro n t ht
    have hd := hasDerivWithinAt_const (x := t)
      (s := Icc (clock.tick n) (clock.tick (n + 1))) (1 : ℝ)
    simpa [ControlAffineSystem.closedLoop, plant] using
      hd.congr (on_piece c n) (on_piece c n ht)
  · intro n
    exact (on_piece c n (right_mem_Icc.mpr (clock.strict n.lt_succ_self).le)).trans
      (on_piece c (n + 1) (left_mem_Icc.mpr (clock.strict (n + 1).lt_succ_self).le)).symm

theorem covered_state (c : ℝ) : EqOn (clock.stitch (trace c)) (fun _ ↦ 1) (Ico 0 1) := by
  have hc : clock.Covers (Ico 0 1) := covers_iff.mpr Subset.rfl
  exact hc.stitch_eqOn (y := fun _ _ ↦ 1) (on_piece c)

theorem at_limit (c : ℝ) : clock.stitch (trace c) 1 = c := by
  simp [Schedule.stitch, fallback, trace]

/-- Identical solutions on every executed piece give opposite answers to the
test x ≥ 0 at the uncovered limit. Neither value there is certified by a hold. -/
theorem counterexample :
    IsHeldExecution clock plant (fun _ ↦ 0) (trace 1) ∧
    IsHeldExecution clock plant (fun _ ↦ 0) (trace (-1)) ∧
    (∀ n, EqOn (trace 1 n) (trace (-1) n) (Icc (clock.tick n) (clock.tick (n + 1)))) ∧
    (∀ t ∈ Ico (0 : ℝ) 1, clock.stitch (trace 1) t = 1 ∧ clock.stitch (trace (-1)) t = 1) ∧
    ¬ clock.Covers (Icc 0 1) ∧ 0 < clock.stitch (trace 1) 1 ∧ clock.stitch (trace (-1)) 1 < 0 :=
  ⟨held _, held _, fun n ↦ (on_piece _ n).trans (on_piece _ n).symm,
    fun _ ht ↦ ⟨covered_state _ ht, covered_state _ ht⟩, misses_limit.1,
    by rw [at_limit]; exact zero_lt_one, by rw [at_limit]; exact neg_neg_of_pos zero_lt_one⟩

/-- The actual clock makes the abstract independence test exact. -/
theorem independent_iff {I : Set ℝ} :
    (∀ x y : ℕ → ℝ → ℝ,
      (∀ n, EqOn (x n) (y n) (Icc (clock.tick n) (clock.tick (n + 1)))) →
      EqOn (clock.stitch x) (clock.stitch y) I) ↔ I ⊆ Ico 0 1 :=
  Schedule.covers_iff_stitch_eqOn.symm.trans covers_iff

/-- A fixed positive period covers the whole ray, including the time 1. -/
theorem periodic (h : ℝ) (hh : 0 < h) : (Schedule.periodic 0 h hh).Covers (Ici 0) := by
  simpa [Schedule.periodic] using
    (Schedule.periodic 0 h hh).covers_of_tendsto (Schedule.periodic_tendsto 0 h hh)

end
end AccumulatingSchedule
