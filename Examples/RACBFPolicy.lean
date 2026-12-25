module

public import Examples.PACBFPolicy
public import Examples.RACBFACC
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Section 6.3.3: a feasible RACBF policy on time-dependent roads

Use the held physical forces of §6.2.3 with a constant auxiliary state
(r, 0), reserve 1 and both gain pairs (0.1, 1). The disturbance bounds
(2, 0.45) are half those in Fig. 6.10. No optimality claim is needed.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.PACBF
open Examples.ACC (gap rel)
open Examples.ACCResistance (table)
open Examples.PACBFNoise
open Examples.PACBFACC (Covers speeds force tick Band)
open Examples.RACBFACC (Cmd point command command_iff)

namespace Examples.RACBFPolicy

@[expose] public noncomputable section

/-- Translate the physical distance for use in the existing gap certificate.
The plant sees precisely the same speed, resistance and disturbances. -/
def shift (r : ℝ) (x : ℝ × ℝ) : ℝ × ℝ := x - (0, r)

theorem shift_gap (r : ℝ) (x : ℝ × ℝ) :
    gap table.l₀ (shift r x) = gap table.l₀ x - r := by
  change x.2 - r - table.l₀ = x.2 - table.l₀ - r
  ring

theorem shift_speed (r : ℝ) (x : ℝ × ℝ) : (shift r x).1 = x.1 := sub_zero _

theorem shift_sol {ω : Noise} {x : ℝ × ℝ} {u : ℝ} {f : ℝ → ℝ × ℝ}
    (r : ℝ) (hf : Sol ω x u f) : Sol ω (shift r x) u (fun t ↦ shift r (f t)) := by
  refine ⟨congrArg (shift r) hf.1, fun t ht ↦ ?_⟩
  rw [shift_speed]
  exact (hf.2 t ht).sub_const (0, r)

/-- Both levels of both chains, with the first main level tightened. -/
def ready (r : ℝ) (x : ℝ × ℝ) : Prop :=
  1 ≤ r ∧ 0 ≤ (1 / 10) * (r - 1) ∧ r ≤ gap table.l₀ x ∧
    0 ≤ rel table.vp x - 2 + (1 / 10) * (gap table.l₀ x - r)

theorem ready_iff (r : ℝ) (x : ℝ × ℝ) :
    ready r x ↔ 1 ≤ r ∧ PACBFACC.gapOK (shift r x) := by
  unfold ready PACBFACC.gapOK RobustGap.level rel
  rw [shift_gap, shift_speed, sub_nonneg]
  constructor
  · exact fun h ↦ ⟨h.1, h.2.2⟩
  · exact fun h ↦ ⟨h.1, mul_nonneg (by norm_num) (sub_nonneg.mpr h.1), h.2⟩

/-- Exact interval for initialization in this family of constant auxiliary states. -/
theorem initial_iff (r : ℝ) :
    ready r PACBFForce.start ↔ r ∈ Icc 1 (89 / 10) := by
  norm_num [ready, PACBFForce.start, gap, rel, table, mem_Icc]
  intro _
  constructor
  · rintro ⟨_, h₂⟩
    linarith
  · intro h₂
    constructor <;> linarith

theorem ready_on {k : ℕ} {r : ℝ} {x : ℝ × ℝ} {ω : Noise} {f : ℝ → ℝ × ℝ}
    (hv : speeds k x.1) (hr : ready r x) (hf : Sol ω x (force k x.1) f) :
    ∀ t ∈ Icc (0 : ℝ) (1 / 10), ready r (f t) := by
  obtain ⟨hr₀, hg⟩ := (ready_iff r x).mp hr
  have hd := shift_sol r hf
  have hs : speeds k (shift r x).1 := by rwa [shift_speed]
  rw [← shift_speed r x] at hd
  exact fun t ht ↦ (ready_iff r (f t)).mpr ⟨hr₀, PACBFACC.gap_on hs hg hd t ht⟩

/-- A zero auxiliary acceleration keeps the second row nonnegative.
The remaining hard row is exactly the shifted PACBF residual. -/
theorem held {B : ForceBounds} {t r u : ℝ} {x : ℝ × ℝ}
    (hr : ready r x) (hb : Band u x.1) (hu : u ∈ (B.box.atTime t).inputs) :
    (point B t 2 (9 / 20) x r 0).Feasible (command x r 0 u 0) := by
  refine (command_iff _ _ _ _ _ _ _ _ _).mpr ⟨hu, ?_, ?_⟩
  · unfold RACBF.Gap.aux
    linarith [hr.1]
  · have hb' : Band u (shift r x).1 := by rwa [shift_speed]
    have h := PACBFACC.selected_row hb' ((ready_iff r x).mp hr).2
    unfold PACBFACC.residual rel at h
    rw [RobustGap.row_eq, shift_speed, shift_gap] at h
    unfold RACBF.Gap.main rel
    linarith only [h]

def stages (B : ForceBounds) (r : ℝ) (k : ℕ) (x : ℝ × ℝ) :=
  point B (tick k) 2 (9 / 20) x r 0

def policy (r : ℝ) (k : ℕ) (x : ℝ × ℝ) := command x r 0 (force k x.1) 0

def flow (_ : ℕ) (x : ℝ × ℝ) (z : Cmd) (ω : Noise) (f : ℝ → ℝ × ℝ) :=
  Sol ω x z.1.1 f

/-- Only the force and auxiliary acceleration are held. The tracking slacks
at intermediate states witness feasibility without being integrated. -/
def good (B : ForceBounds) (r : ℝ) (k : ℕ) (z : Cmd) (t : ℝ) (x : ℝ × ℝ) : Prop :=
  x.1 ∈ Icc 3 20 ∧ ready r x ∧ z.1.1 ∈ (B.box.atTime (tick k + t)).inputs ∧
  HasDerivWithinAt (fun _ : ℝ ↦ (r, (0 : ℝ))) (0, z.1.2) (Icc 0 (1 / 10)) t ∧
  (point B (tick k + t) 2 (9 / 20) x r 0).Feasible (command x r 0 z.1.1 z.1.2)

/-- For each disturbance and every solution of the held physical system,
the controller preserves both chains, force limits and terminal feasibility. -/
theorem all_steps (B : ForceBounds) (h : Covers B) {r : ℝ}
    (hr : r ∈ Icc 1 (89 / 10)) (N : ℕ) :
    Program.RobustRun (stages B r) (policy r) flow (good B r) (1 / 10) N 0 PACBFForce.start := by
  let tube (k : ℕ) := {x : ℝ × ℝ | speeds k x.1 ∧ ready r x}
  have initial : PACBFForce.start ∈ tube 0 :=
    ⟨PACBFACC.initial.1, (initial_iff r).mpr hr⟩
  refine Program.robustRun_of_tube _ _ _ _ _ tube ?_ ?_ ?_ N initial
  · intro k x hx
    exact held hx.2 (PACBFACC.start_band hx.1) (PACBFACC.legal h _ k x.1)
  · intro k x hx ω
    exact exists_sol ω x _ (PACBFACC.speed_range hx.1) (PACBFACC.force_range k x.1)
  · intro k x hx ω f hf
    change Sol ω x (force k x.1) f at hf
    have hs := ready_on hx.1 hx.2 hf
    refine ⟨hf.1, ?_, PACBFACC.speed_next hx.1 hf, hs _ (right_mem_Icc.mpr (by norm_num))⟩
    intro t ht
    have hb := PACBFACC.band_on hx.1 hf t ht
    have hu := PACBFACC.legal h (tick k + t) k x.1
    exact ⟨hb.1, hs t ht, hu, hasDerivWithinAt_const _ _ _, held (hs t ht) hb hu⟩

/-- At the book's auxiliary initial state (3, 0), 300 holds of 0.1 seconds
give a path with a physical clearance of at least 3 m above the minimum.
The final QP is still feasible after the last disturbance. -/
theorem physical_paths (B : ForceBounds) (h : Covers B) (ω : ℕ → Noise) :
    ∃ (x : ℕ → ℝ × ℝ) (f : ℕ → ℝ → ℝ × ℝ), x 0 = PACBFForce.start ∧
      (∀ i < 300, let z := policy 3 i (x i)
        (stages B 3 i (x i)).Feasible z ∧ Sol (ω i) (x i) z.1.1 (f i) ∧
        f i 0 = x i ∧ f i (1 / 10) = x (i + 1) ∧
        ∀ t ∈ Icc (0 : ℝ) (1 / 10), 3 ≤ gap table.l₀ (f i t) ∧ good B 3 i z t (f i t)) ∧
      (stages B 3 300 (x 300)).IsFeasible := by
  have hr : (3 : ℝ) ∈ Icc 1 (89 / 10) := by norm_num
  obtain ⟨x, f, hx, hh, he⟩ := Program.RobustRun.paths (stages B 3) (policy 3) flow
    (good B 3) (1 / 10) (N := 300) (k := 0) (y := PACBFForce.start) (all_steps B h hr 300) ω
  refine ⟨x, f, hx, ?_, he⟩
  intro i hi
  have hs := hh i hi
  rw [Nat.zero_add] at hs
  obtain ⟨hz, hf, h₀, h₁, hg⟩ := hs
  exact ⟨hz, hf, h₀, h₁, fun t ht ↦ ⟨(hg t ht).2.1.2.2.1, hg t ht⟩⟩

end

end Examples.RACBFPolicy
