module

import ILeanSafeAutonomyCBF.EventDriven.Dwell
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Dwell times for a harmonic clock and a negative high-order contact

These examples test monitor and schedule statements. They do not assume
that the monitors arise from a particular closed-loop QP solution.
-/

open Set Filter SafeAutonomyCBF.EventDriven SafeAutonomyCBF.SampledData
open scoped Topology

namespace EventDwellTests

noncomputable section

def duration (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

theorem duration_pos (n : ℕ) : 0 < duration n := by
  unfold duration
  positivity

theorem duration_le_one (n : ℕ) : duration n ≤ 1 := by
  rw [duration, div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)]
  simp

def harmonic : Schedule where
  tick n := ∑ i ∈ Finset.range n, duration i
  strict := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    rw [Finset.sum_range_succ]
    exact lt_add_of_pos_right _ (duration_pos n)

theorem gap (n : ℕ) : harmonic.tick (n + 1) - harmonic.tick n = duration n := by
  simp [harmonic, Finset.sum_range_succ]

/-- All thresholds stay fixed. The derivative channel starts successively
closer to its positive face, with unit slope on every segment. -/
def observations (n : ℕ) : Monitor Unit where
  e _ _ := 0
  de t _ := 1 - duration n + (t - harmonic.tick n)
  shift _ _ := 0
  w _ := 1
  v _ := 1
  s _ := 1

theorem cert (n : ℕ) :
    (observations n).Dwell (harmonic.tick n) (harmonic.tick (n + 1)) (duration n) 1 := by
  have hz : FaceDwell (fun _ ↦ 0) 1 (harmonic.tick n) (harmonic.tick (n+1)) (duration n) 1 := by
    refine ⟨by simpa using duration_le_one n, fun t ht ↦ ?_⟩
    simpa using sub_nonneg.mpr ht.1
  refine ⟨fun _ ↦ hz, fun _ ↦ ⟨?_, fun t ht ↦ ?_⟩, fun _ ↦ hz⟩
  · simp [observations, abs_of_nonneg (sub_nonneg.mpr (duration_le_one n))]
  · simp [observations, abs_of_nonneg (sub_nonneg.mpr ht.1)]

theorem first (n : ℕ) :
    FirstAfter (observations n).Hit (harmonic.tick n) (harmonic.tick (n + 1)) := by
  refine ⟨harmonic.strict n.lt_succ_self, Or.inr (Or.inl ⟨(), ?_⟩), ?_⟩
  · simp [observations, gap]
  · intro t ht
    apply Monitor.Inside.not_hit
    have h : 0 ≤ 1 - duration n + (t - harmonic.tick n) :=
      add_nonneg (sub_nonneg.mpr (duration_le_one n)) (sub_nonneg.mpr ht.1.le)
    simp [Monitor.Inside, observations, abs_of_nonneg h]
    linarith [ht.2, gap n]

/-- The step bound is tight and nonsummable, despite convergence to zero. -/
theorem harmonic_covers :
    harmonic.Covers (Ici (harmonic.tick 0)) ∧
    Tendsto (fun n ↦ harmonic.tick (n + 1) - harmonic.tick n) atTop (𝓝 0) ∧
    ¬ ∃ δ > 0, ∀ n, δ ≤ harmonic.tick (n + 1) - harmonic.tick n := by
  have hs : Tendsto (fun n ↦ harmonic.tick (n + 1) - harmonic.tick n) atTop (𝓝 0) := by
    simp_rw [gap]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨?_, hs, ?_⟩
  · have hd : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, duration n / 1) atTop atTop := by
      simp only [div_one]
      exact Real.tendsto_sum_range_one_div_nat_succ_atTop
    exact (Monitor.inside_and_covers (τ := harmonic) (M := observations) (margin := duration)
      (speed := fun _ ↦ 1) cert first duration_pos (fun _ ↦ zero_lt_one) hd).2
  · rintro ⟨δ, hd, hl⟩
    exact hd.not_ge (ge_of_tendsto hs (Eventually.of_forall hl))

/-- A negative highest derivative is the only channel to touch. -/
def high : HighMonitor Unit 2 where
  e t _ := -(t ^ 3) / 3
  de k t _ := if k = 1 then -(t ^ 2) else -(2 * t)
  shift _ _ := 0
  w _ := 1
  v _ _ := 1
  s _ := 1

theorem high_cert : high.Dwell 0 (1 / 2) 1 2 := by
  refine ⟨fun _ ↦ ⟨by norm_num [high], ?_⟩, ?_, fun _ ↦ ⟨by norm_num [high], ?_⟩⟩
  · intro t ht
    have ht0 := ht.1
    have h : t ^ 2 ≤ 1 := by nlinarith [ht.2]
    have h3 : 0 ≤ t ^ 3 := by positivity
    norm_num [high, abs_div, abs_of_nonneg h3]
    nlinarith [mul_le_mul_of_nonneg_right h ht0]
  · intro k hk hk' _
    refine ⟨by simp [high], fun t ht ↦ ?_⟩
    have ht0 := ht.1
    by_cases he : k = 1
    · norm_num [high, he, abs_of_nonneg (sq_nonneg t)]
      nlinarith [ht.2]
    · norm_num [high, he, abs_of_nonneg ht0]
  · intro t ht
    norm_num [high, ht.1]

theorem high_first : FirstAfter high.Hit 0 (1 / 2) := by
  refine ⟨by norm_num, Or.inr (Or.inl ⟨2, by decide, le_rfl, (), by norm_num [high]⟩), ?_⟩
  intro t ht hh
  have hb : t ∈ Icc (0 : ℝ) (1 / 2) := ⟨ht.1.le, ht.2.le⟩
  have h {f : ℝ → ℝ} {r : ℝ} (hd : FaceDwell f r 0 (1 / 2) 1 2) (he : |f t| = r) : False := by
    have hd' : FaceDwell f r 0 t 1 2 :=
      ⟨hd.margin, fun s hs ↦ hd.growth s ⟨hs.1, hs.2.trans hb.2⟩⟩
    linarith [hd'.dwell_le (by norm_num) hb.1 he, ht.2]
  rcases hh with ⟨i, hi⟩ | ⟨k, hk, hm, i, hi⟩ | ⟨i, hi⟩
  · exact h (high_cert.1 i) hi
  · exact h (high_cert.2.1 k hk hm i) hi
  · exact h (high_cert.2.2 i) hi

theorem high_start_and_duration : high.Inside 0 ∧ 1 / 2 ≤ 1 / 2 - (0 : ℝ) :=
  ⟨high_cert.inside zero_lt_one, high_cert.dwell_le (by norm_num) high_first⟩

end

end EventDwellTests
