module

public import Examples.ACCOptimalLevels
public import Examples.ACCOptimalMargin
public import Examples.ACCOptimalSpeed
public import Examples.ACCHoldExistence
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Recursively feasible optimal holds for the data of Table 4.1

Only the force of the unique minimizer of the physical QP is held.
The distance levels, speed cap and exact margin are propagated on the
whole interval. They permit a fresh solve at its end, without requiring
the old force to satisfy both derivative inequalities between updates.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.SampledData
open Examples.ACC (gap rel)

namespace Examples.ACCResistance.Optimal

@[expose] public noncomputable section

/-- One range covering all five gain pairs of Figs. 4.5–4.8. -/
structure Gains (p q : ℝ) : Prop where
  half : 1 / 2 ≤ p
  p_le : p ≤ 4
  one : 1 ≤ q
  q_le : q ≤ 4

/-- Closed under optimal holds of duration 0.1 s. -/
structure Good (p q : ℝ) (z : ℝ × ℝ) : Prop where
  slow : 6 ≤ z.1
  fast : z.1 < 24
  distance : table.l₀ ≤ z.2
  first : 0 ≤ level p z
  cap : 0 ≤ table.candidate p q z
  margin : 0 ≤ table.margin p q z

variable {p q : ℝ} {z w d : ℝ × ℝ} {x : ℝ → ℝ × ℝ} {a b : ℝ}

theorem Gains.pos (hg : Gains p q) : 0 < p := lt_of_lt_of_le (by norm_num) hg.half

theorem Gains.qpos (hg : Gains p q) : 0 < q := zero_lt_one.trans_le hg.one

theorem initial_good (hg : Gains p q) : Good p q initial := by
  have hr : 0 ≤ rel table.vp initial := by norm_num [table, rel, initial]
  have hz : table.l₀ ≤ initial.2 := by norm_num [table, initial]
  have hb : 0 ≤ gap table.l₀ initial := sub_nonneg.mpr hz
  have hv : 0 < initial.1 := by norm_num [initial]
  have hd := (mul_pos table.cd_pos table.gravity_pos).le
  refine ⟨le_rfl, by norm_num [initial], hz, add_nonneg hr (mul_nonneg hg.pos.le hb),
    add_nonneg (mul_nonneg (ratio_pos hg.pos hg.qpos).le hr) hd, ?_⟩
  exact add_nonneg (add_nonneg (add_nonneg
    (div_nonneg (table.resistance_pos hv).le table.mass_pos.le)
    (mul_nonneg (add_pos hg.pos hg.qpos).le hr))
    (mul_nonneg (mul_pos hg.pos hg.qpos).le hb)) hd

theorem Good.feasible (hz : Good p q z) (hg : Gains p q) : (qp p q z).IsFeasible :=
  (table.program_iff p q desired rate penalty positive.2.2.1.le hg.pos hg.qpos
    (lt_of_lt_of_le (by norm_num) hz.slow) ((table.speed_iff p q hg.pos hg.qpos).mp hz.cap)).mpr
    hz.margin

theorem Good.unique (hz : Good p q z) (hg : Gains p q) : (qp p q z).HasUniqueOptimum :=
  (table.unique_iff p q desired rate penalty positive.2.2.1.le z hg.pos hg.qpos).mpr
    ⟨positive.2.2.1, hz.feasible hg⟩

/-- Works for every solution from the current state, including both endpoints. -/
theorem segment (hg : Gains p q) (hΔ : b - a = step)
    (hy : IsSolutionOn (table.system.closedLoop fun _ ↦ d.1) x (Icc a b))
    (hz : Good p q (x a)) (hd : (qp p q (x a)).IsOptimal d) (t : ℝ) (ht : t ∈ Icc a b) :
    Good p q (x t) ∧ (24 - (x a).1) / 2 ≤ 24 - (x t).1 := by
  have hh : table.Hard p q (x a) d.1 := hd.1.1
  have ha := accel_lt hz.slow hz.fast hh.1
  have speed := speed_on hg.pos hg.qpos hy hΔ hz.slow hz.fast hz.distance hz.cap hd
  have hneg : table.acceleration (x a).1 d.1 < 0 → table.vp < (x a).1 :=
    fun h ↦ lt_of_not_ge (fun he ↦ h.not_ge (accel_nonneg hg.pos hg.qpos hz.slow he hz.distance hd))
  have m := margin_on hg.pos hg.qpos (by linarith only [hg.half, hg.one])
    (add_le_add hg.p_le hg.q_le |>.trans (by norm_num)) hy hΔ
    (fun s hs ↦ ⟨(speed s hs).1, (speed s hs).2.1⟩)
    (fun s hs ↦ (speed s hs).2.2.1) hh hneg (accel_bounds hy hΔ hz.slow hz.fast ha) t ht
  have l := levels_on hg.half hg.p_le hg.q_le hy hΔ hz.slow hz.fast hz.distance hz.first hh ha t ht
  obtain ⟨hl, hu, hc, he⟩ := speed t ht
  exact ⟨⟨hl, hu, l.1, (mul_nonneg (by norm_num) hz.first).trans l.2, hc, m⟩, he⟩

/-- A force is selected at an update together with its optimal slack. -/
def select (p q : ℝ) (z : ℝ × ℝ) (u : ℝ) := ∃ δ, (qp p q z).IsOptimal (u, δ)

theorem successor (hg : Gains p q) (hz : Good p q z)
    (hs : table.holdStep (select p q) step z w) : Good p q w := by
  obtain ⟨_, u, _, ⟨δ, hd⟩, y, rfl, rfl, hy, _⟩ := hs
  exact (segment (d := (u, δ)) hg (sub_zero step) hy hz hd step
    (right_mem_Icc.mpr positive.2.2.2.le)).1

theorem live (hg : Gains p q) (hz : Good p q z) :
    ∃ w, table.holdStep (select p q) step z w := by
  obtain ⟨d, hd⟩ := (hz.unique hg).exists
  have hu : d.1 ∈ table.system.inputs := hd.1.1.1
  obtain ⟨y, he, hy, hp⟩ := table.hold_exists positive.2.2.2 (accel_lt hz.slow hz.fast hu)
    (by unfold step; linarith only [hz.slow])
  exact ⟨y step, positive.2.2.2, d.1, hu, ⟨d.2, hd⟩, y, he, rfl, hy, hp⟩

/-- Definition 4.1 with actual optimal holds on the invariant operating domain. -/
theorem recursive (hg : Gains p q) :
    IsFeasibilityConstraintOn {z | Good p q z} (fun z ↦ (qp p q z).IsFeasible)
      (table.holdStep (select p q) step) (table.candidate p q) := by
  intro z hz _ _
  exact ⟨live hg hz, fun _ hs ↦ (successor hg hz hs).feasible hg⟩

def clock := Schedule.periodic 0 step positive.2.2.2

theorem tick_step (n : ℕ) : clock.tick (n + 1) - clock.tick n = step := by
  simp [clock, Schedule.periodic, add_mul]

/-- One optimal decision per tick. No domain or safety assertion is assumed. -/
structure Run (p q : ℝ) (dec : ℕ → ℝ × ℝ) (r : ℕ → ℝ → ℝ × ℝ) : Prop where
  start : r 0 (clock.tick 0) = initial
  held : IsHeldExecution clock table.system (fun i ↦ (dec i).1) r
  optimal : ∀ i, (qp p q (r i (clock.tick i))).IsOptimal (dec i)

/-- Translate a local autonomous hold to the actual clock interval. -/
private theorem shift {u : ℝ} (hΔ : b - a = step)
    (hy : IsSolutionOn (table.system.closedLoop fun _ ↦ u) x (Icc 0 step)) :
    IsSolutionOn (table.system.closedLoop fun _ ↦ u) (fun t ↦ x (t - a)) (Icc a b) := by
  let f := fun t ↦ t - a
  have hm : MapsTo f (Icc a b) (Icc 0 step) :=
    fun _ ht ↦ ⟨sub_nonneg.mpr ht.1, (sub_le_sub ht.2 le_rfl).trans_eq hΔ⟩
  intro t ht
  have hf : HasDerivWithinAt f 1 (Icc a b) t :=
    ((hasDerivAt_id' t).sub_const a).hasDerivWithinAt
  have hs := (hy _ (hm ht)).scomp t hf hm
  rw [one_smul] at hs
  exact hs

theorem exists_run (hg : Gains p q) : ∃ dec r, Run p q dec r := by
  have h := exists_heldExecution_of_step clock table.system (D := ℝ × ℝ) Prod.fst
    (fun _ y d ↦ (qp p q y).IsOptimal d) (X := {z | Good p q z}) (initial_good hg)
  suffices go : ∀ n, ∀ y ∈ {z | Good p q z}, ∃ d r, (qp p q y).IsOptimal d ∧
      d.1 ∈ table.system.inputs ∧ r (clock.tick n) = y ∧
      IsSolutionOn (table.system.closedLoop fun _ ↦ d.1) r
        (Icc (clock.tick n) (clock.tick (n + 1))) ∧ Good p q (r (clock.tick (n + 1))) by
    obtain ⟨dec, r, he, hx, hd⟩ := h go
    exact ⟨dec, r, he, hx, fun i ↦ (hd i).2⟩
  intro n z hz
  obtain ⟨w, hs⟩ := live hg hz
  have hw := successor hg hz hs
  obtain ⟨_, u, hu, ⟨δ, hd⟩, y, he, hend, hy, _⟩ := hs
  exact ⟨(u, δ), fun t ↦ y (t - clock.tick n), hd, hu, by simpa using he,
    shift (tick_step n) hy, by simpa only [tick_step, hend] using hw⟩

variable {dec : ℕ → ℝ × ℝ} {r : ℕ → ℝ → ℝ × ℝ}

theorem Run.tick (h : Run p q dec r) (hg : Gains p q) (n : ℕ) :
    Good p q (r n (clock.tick n)) := by
  induction n with
  | zero => rw [h.start]; exact initial_good hg
  | succ n ih =>
    rw [← h.held.execution.join n]
    exact (segment hg (tick_step n) (h.held.execution.solution n) ih (h.optimal n) _
      (right_mem_Icc.mpr (clock.strict n.lt_succ_self).le)).1

/-- The decision at each update minimizes the QP at the actual stitched state. -/
theorem Run.decision (h : Run p q dec r) (hg : Gains p q) (n : ℕ) (v : ℝ × ℝ) :
    (qp p q (clock.stitch r (clock.tick n))).IsOptimal v ↔ v = dec n := by
  rw [h.held.execution.stitch_eq (left_mem_Icc.mpr (clock.strict n.lt_succ_self).le)]
  exact ⟨fun hv ↦ ((h.tick hg n).unique hg).unique hv (h.optimal n),
    fun he ↦ he.symm ▸ h.optimal n⟩

/-- Every such execution is safe. At any instant a fresh decision exists;
the previous force is not required to remain a QP optimizer. -/
theorem Run.safe (h : Run p q dec r) (hg : Gains p q) (t : ℝ) (ht : 0 ≤ t) :
    Good p q (clock.stitch r t) ∧ (qp p q (clock.stitch r t)).HasUniqueOptimum := by
  have h₀ : clock.tick 0 ≤ t := by simpa [clock, Schedule.periodic] using ht
  obtain ⟨n, hn⟩ := clock.covers_of_tendsto (Schedule.periodic_tendsto 0 step positive.2.2.2) t h₀
  rw [h.held.execution.stitch_eq hn]
  have hx := (segment hg (tick_step n) (h.held.execution.solution n)
    (h.tick hg n) (h.optimal n) t hn).1
  exact ⟨hx, hx.unique hg⟩

theorem Run.error (h : Run p q dec r) (hg : Gains p q) (n : ℕ) :
    18 * (1/2 : ℝ)^n ≤ 24 - (r n (clock.tick n)).1 := by
  induction n with
  | zero => rw [h.start]; norm_num [initial]
  | succ n ih =>
    rw [← h.held.execution.join n, pow_succ]
    have he := (segment hg (tick_step n) (h.held.execution.solution n)
      (h.tick hg n) (h.optimal n) _ (right_mem_Icc.mpr (clock.strict n.lt_succ_self).le)).2
    linarith only [he, ih]

end
end Examples.ACCResistance.Optimal
