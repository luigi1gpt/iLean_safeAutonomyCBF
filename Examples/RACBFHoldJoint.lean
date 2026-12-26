module

public import Examples.RACBFHoldFlow
public import Examples.RACBFHoldOptimum
public import ILeanSafeAutonomyCBF.Adaptive.RelaxationHold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # RACBF auxiliary failure and exact tests on a physical hold

Only the algebraic slacks may be refreshed. The position and velocity
of the auxiliary integrator are recovered from the actual solution.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.PACBF
open Examples.ACC (gap rel)
open Examples.ACCResistance (table)
open Examples.PACBFACC (noisyRoad)
open Examples.RACBFOptimalRun Examples.RACBFACC
open Examples.RACBFFull (Noise)

namespace Examples.RACBFHold

@[expose] public noncomputable section

def auxRow (z : Cmd) (y : State) :=
  RACBF.Gap.aux (1 / 10) 1 1 y.2.1 y.2.2 z.1.2

def mainRow (z : Cmd) (y : State) :=
  RACBF.Gap.main k 1 4 (9 / 10) (gap table.l₀ y.1) (rel table.vp y.1) y.2.1 y.2.2
    (table.acceleration y.1.1 z.1.1) z.1.2

def ceilingAt (z : Cmd) (y : State) (t : ℝ) :=
  RACBF.Gap.upperAt k 1 4 (9 / 10) 3 0 (gap table.l₀ y.1) (rel table.vp y.1)
    (table.acceleration y.1.1 z.1.1) t

theorem star_force : zStar.1.1 ∈ Icc (-32373 / 10) uStar := by
  norm_num [mem_Icc, zStar, uStar]

theorem floor_value :
    RACBF.Gap.lowerAt (1 / 10) 1 1 3 0 (1 / 10) = -(400 / 2221) := by
  norm_num [RACBF.Gap.lowerAt, RACBF.Gap.aux, RACBF.Gap.response]

variable {z : Cmd} {ω : Noise} {f : ℝ → State}

theorem aux_formula (hf : Flow init z ω f) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 10)) :
    auxRow z (f t) = 1 / 5 + z.1.2 * (1 + 11 / 10 * t + t ^ 2 / 20) := by
  rw [auxRow, aux_on hf t ht]
  simp only [RACBF.Gap.aux]
  ring

theorem aux_exact (hf : Flow init z ω f) :
    (∀ t ∈ Icc (0 : ℝ) (1 / 10), 0 ≤ auxRow z (f t)) ↔ -(400 / 2221) ≤ z.1.2 := by
  rw [← floor_value, ← RACBF.Gap.aux_on_iff (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  exact forall_congr' fun t ↦ forall_congr' fun ht ↦ by rw [auxRow, aux_on hf t ht]

/-- Simultaneous force, auxiliary and main conditions. Physical paths
must correspond to the chosen force. Bounds are on the original rows. -/
theorem held_iff (B : ForceBounds) (hf : Flow init z ω f) :
    (∀ t ∈ Icc (0 : ℝ) (1 / 10), Held k B t z (f t)) ↔
      -(400 / 2221) ≤ z.1.2 ∧ ∀ t ∈ Icc (0 : ℝ) (1 / 10),
        (f t).1.1 ∈ Ioc 0 30 ∧ z.1.1 ∈ (B.box.atTime t).inputs ∧
          z.1.2 ≤ ceilingAt z (f t) t := by
  have he (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 10)) :
      0 ≤ mainRow z (f t) ↔ z.1.2 ≤ ceilingAt z (f t) t := by
    rw [mainRow, aux_on hf t ht]
    unfold ceilingAt
    simpa only [zero_mul, zero_add, add_zero] using
      RACBF.Gap.main_hold_iff (by norm_num [k] : 0 ≤ k) zero_le_one ht.1
        4 (9 / 10) 3 0 (gap table.l₀ (f t).1) (rel table.vp (f t).1)
        (table.acceleration (f t).1.1 z.1.1) z.1.2
  constructor
  · intro H
    exact ⟨(aux_exact hf).mp fun t ht ↦ (H t ht).2.2.1, fun t ht ↦
      ⟨(H t ht).1, (H t ht).2.1, (he t ht).mp (H t ht).2.2.2⟩⟩
  · rintro ⟨ha, H⟩ t ht
    exact ⟨(H t ht).1, (H t ht).2.1, (aux_exact hf).mpr ha t ht,
      (he t ht).mpr (H t ht).2.2⟩

theorem star_row (hf : Flow init zStar ω f) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 10)) :
    auxRow zStar (f t) = -(22 / 100) * t - t ^ 2 / 100 := by
  rw [aux_formula hf t ht]
  simp only [zStar, nuStar]
  ring

theorem failure (hf : Flow init zStar ω f) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) (1 / 10)) :
    auxRow zStar (f t) < 0 ∧ ¬Held k noisyRoad t zStar (f t) ∧
      ∀ δ d, ¬(program k noisyRoad t (f t)).Feasible (zStar.1, δ, d) := by
  have hn : auxRow zStar (f t) < 0 := by
    rw [star_row hf t ⟨ht.1.le, ht.2⟩]
    linarith [ht.1, sq_nonneg t]
  exact ⟨hn, fun h ↦ hn.not_ge h.2.2.1, fun _ _ h ↦ hn.not_ge h.1.2.1⟩

end

end Examples.RACBFHold
