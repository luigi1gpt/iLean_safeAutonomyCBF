module

public import Examples.RACBFHoldFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Reoptimization along the first RACBF hold in §6.3.3

Reoptimizing can change both components of the input pair. We bound the
projected margin throughout the first interval, independently of whether
the initially chosen pair remains admissible there.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.PACBF
open Examples.ACC (gap rel)
open Examples.ACCResistance (table Model)
open Examples.PACBFACC (noisyRoad)
open Examples.RACBFACC (Cmd margin)
open Examples.RACBFFull (Noise)
open Examples.RACBFOptimalRun

namespace Examples.RACBFHold

@[expose] public noncomputable section

variable {ω : Noise} {z : Cmd} {f : ℝ → State}

/-- Bounds for the entire rectangle of braking and auxiliary commands.
The margin is for reselecting the pair under the actual force limit. -/
theorem ready_with_margin (hu : z.1.1 ∈ Icc (-32373 / 10) uStar)
    (hν : z.1.2 ∈ Icc nuStar 0) (hf : Flow init z ω f)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 10)) :
    Ready k noisyRoad t (f t) ∧
    7 / 10 ≤ margin k noisyRoad t 4 (9 / 10) (f t).1 (f t).2.1 (f t).2.2 := by
  obtain ⟨hv, hv'⟩ := speed_on hu hf t ht
  have hd := (distance_on hu hf t ht).1
  have ht₀ := ht.1
  have ht₁ := ht.2
  have hr : (f t).2.1 ∈ Icc (2999 / 1000) 3 := by
    rw [aux_on hf t ht]
    have h₁ := mul_le_mul_of_nonneg_right hν.1 (sq_nonneg t)
    unfold nuStar at h₁
    have h₂ := mul_nonpos_of_nonpos_of_nonneg hν.2 (sq_nonneg t)
    have h₃ := pow_le_pow_left₀ ht₀ ht₁ 2
    constructor <;> dsimp <;> linarith
  have hq : (f t).2.2 ∈ Icc (-(1 / 50)) 0 := by
    rw [aux_on hf t ht]
    have h₁ := mul_le_mul_of_nonneg_right hν.1 ht₀
    unfold nuStar at h₁
    exact ⟨by dsimp; linarith, mul_nonpos_of_nonpos_of_nonneg hν.2 ht₀⟩
  have hv₀ : 197 / 10 ≤ (f t).1.1 := by linarith
  have hsq : (197 / 10) ^ 2 ≤ (f t).1.1 ^ 2 := pow_le_pow_left₀ (by norm_num) hv₀ 2
  have hp : 0 < (f t).1.1 := by linarith
  have hm : 7 / 10 ≤ margin k noisyRoad t 4 (9 / 10) (f t).1 (f t).2.1 (f t).2.2 := by
    rw [margin, Model.acceleration, ← table.moving_eq hp]
    simp only [RACBF.Gap.cap, k, gap, rel, Model.movingResistance, ForceBounds.lower,
      noisyRoad, PACBFForce.limits, table]
    linarith [hr.2, hq.2]
  refine ⟨⟨⟨hp, by linarith⟩, ?_, ?_, ?_, ?_, le_trans (by norm_num) hm⟩, hm⟩
  · simp only [gap, table]
    linarith [hr.2]
  · simp only [RACBF.Gap.level, k, gap, rel, table]
    linarith [hr.2, hq.2]
  · linarith [hr.1]
  · linarith [hr.1, hq.1]

theorem ready_on (hf : Flow init zStar ω f) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 10)) :
    Ready k noisyRoad t (f t) :=
  (ready_with_margin (z := zStar) (by norm_num [mem_Icc, zStar, uStar])
    (by norm_num [mem_Icc, zStar, nuStar]) hf t ht).1

theorem physical_safe_on (hf : Flow init zStar ω f) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 10)) :
    1 ≤ gap table.l₀ (f t).1 ∧
    ∀ w ∈ Icc (-4 : ℝ) 4,
      0 ≤ rel table.vp (f t).1 + w - (f t).2.2 + k * (gap table.l₀ (f t).1 - (f t).2.1) := by
  have h := ready_on hf t ht
  exact ⟨h.2.2.2.1.trans h.2.1, (RACBF.Gap.level_iff (by norm_num) _ _ _ _ _).mp h.2.2.1⟩

theorem optimum_on (hf : Flow init zStar ω f) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 10)) :
    ∃ w, (program k noisyRoad t (f t)).IsOptimal w :=
  optimum (ready_on hf t ht)

end

end Examples.RACBFHold
