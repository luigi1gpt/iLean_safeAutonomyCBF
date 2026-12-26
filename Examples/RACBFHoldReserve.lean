module

public import Examples.RACBFHoldJoint
public import Examples.RACBFHoldEndpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A two-row reserve for the first full-noise RACBF hold

Bound the drag loss and both physical increments using the actual segment.
The certificate applies to a family of braking commands. The tightened
program is solved only at the initial time.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.PACBF
open Examples.ACC (gap rel)
open Examples.ACCResistance (table Model)
open Examples.PACBFForce (start)
open Examples.PACBFACC (noisyRoad)
open Examples.RACBFOptimalRun Examples.RACBFACC
open Examples.RACBFFull (Noise)

namespace Examples.RACBFHold

@[expose] public noncomputable section

variable {z : Cmd} {ω : Noise} {f : ℝ → State}

private theorem drag_loss (hu : z.1.1 ∈ Icc (-32373 / 10) uStar) (hf : Flow init z ω f)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 10)) :
    table.acceleration (f t).1.1 z.1.1 ≤
      table.acceleration start.1 z.1.1 + 3 / 110 * t := by
  have hv := (speed_on hu hf t ht).1
  rw [Model.acceleration, Model.acceleration,
    ← table.moving_eq (by linarith [ht.2] : 0 < (f t).1.1),
    ← table.moving_eq (by norm_num [start] : 0 < start.1)]
  simp only [table, Model.movingResistance, start]
  linarith only [hv, sq_nonneg ((f t).1.1 - 20)]

/-- While q and r are nonincreasing, both help the main row.
The speed drop offsets part of the worst loss of distance. -/
theorem main_lower (hu : z.1.1 ∈ Icc (-32373 / 10) uStar) (hn : z.1.2 ≤ 0)
    (hf : Flow init z ω f) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 10)) :
    mainRow z init - 69 / 100 * t ≤ mainRow z (f t) := by
  have hv := (speed_on hu hf t ht).2
  have hd := (distance_on hu hf t ht).1
  have ha := drag_loss hu hf t ht
  have hq := mul_nonpos_of_nonpos_of_nonneg hn ht.1
  have hr := mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg t)
  simp only [mainRow, init, aux_on hf t ht, RACBF.Gap.main, k, gap, rel, start] at *
  linarith only [hv, hd, ha, hq, hr, ht.1]

theorem force_on (hu : z.1.1 ∈ Icc (-32373 / 10) uStar) (t : ℝ) :
    z.1.1 ∈ (noisyRoad.box.atTime t).inputs := by
  rw [ForceBounds.mem_iff]
  norm_num [ForceBounds.lower, ForceBounds.upper, noisyRoad, PACBFForce.limits, table]
  have h := hu.2
  unfold uStar at h
  constructor <;> linarith [hu.1]

theorem held_of_reserves (hu : z.1.1 ∈ Icc (-32373 / 10) uStar)
    (hn : z.1.2 ∈ Icc (-(400 / 2221)) 0) (hm : 7 / 100 ≤ mainRow z init)
    (hf : Flow init z ω f) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 10)) :
    Held k noisyRoad t z (f t) ∧ 1 / 1000 ≤ mainRow z (f t) := by
  have hv := speed_on hu hf t ht
  have hr : 1 / 1000 ≤ mainRow z (f t) := by
    linarith only [main_lower hu hn.2 hf t ht, hm, ht.2]
  refine ⟨⟨?_, force_on hu t, (aux_exact hf).mpr hn.1 t ht, le_trans (by norm_num) hr⟩, hr⟩
  constructor <;> linarith [hv.1, hv.2, ht.1, ht.2]

/-- Sufficient region for simultaneous execution of the two tightened
rows at the initial optimizer, with the original rows on the segment. -/
theorem robust_best {b m : ℝ} (hb : b ∈ Icc (221 / 11105) (1 / 5)) (hm : 7 / 100 ≤ m)
    (hbox : -32373 / 10 ≤ uStar - 1650 * (b + m)) :
    (tightened b m).IsOptimal (best b m) ∧
    (∀ z, (tightened b m).IsOptimal z → z = best b m) ∧
    ∀ ω : Noise, (∃ f, Flow init (best b m) ω f) ∧
      ∀ f, Flow init (best b m) ω f → ∀ t ∈ Icc (0 : ℝ) (1 / 10),
        Held k noisyRoad t (best b m) (f t) ∧ 1 / 1000 ≤ mainRow (best b m) (f t) ∧
        Good k noisyRoad t (best b m) (f t) ∧
        ∃ z, (program k noisyRoad t (f t)).IsOptimal z := by
  have hb₀ : 0 ≤ b := by linarith [hb.1]
  have hm₀ : 0 ≤ m := by linarith
  have hbox' : noisyRoad.lower 0 ≤ uStar - 1650 * (b + m) := by
    norm_num [noisyRoad, PACBFForce.limits, ForceBounds.lower, table]
    linarith
  have hu : (best b m).1.1 ∈ Icc (-32373 / 10) uStar :=
    ⟨hbox, by simp only [best]; linarith⟩
  have hn : (best b m).1.2 ∈ Icc (-(400 / 2221)) 0 := by
    simp only [best, nuStar]
    constructor <;> linarith [hb.1, hb.2]
  have hi : 7 / 100 ≤ mainRow (best b m) init := by
    rw [mainRow, init]
    simp only [main_initial, best]
    linarith
  refine ⟨optimal hb₀ hm₀ hbox', unique hb₀ hm₀ hbox', fun ω ↦
    ⟨exists_flow hu ω, fun f hf t ht ↦ ?_⟩⟩
  have H := held_of_reserves hu hn hi hf
  have hg := guarded (by norm_num [k]) ready hf
    (fun s hs ↦ by rw [zero_add]; exact (H s hs).1) t ht
  rw [zero_add] at hg
  exact ⟨(H t ht).1, (H t ht).2, hg, optimum hg.1⟩

end

end Examples.RACBFHold
