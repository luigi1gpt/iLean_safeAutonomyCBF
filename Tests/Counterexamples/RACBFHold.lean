module

import Examples.RACBFHoldJoint
import Examples.RACBFHoldEndpoint
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 132. The unique RACBF optimum loses its auxiliary row

For every admissible disturbance and every actual augmented solution,
the held auxiliary row fails at every positive time of the first sample.
Even the endpoint still admits an optimizer when both inputs may change.
The one-step run fails because it requires the held pair to stay feasible.
-/

open Set Examples.RACBFHold Examples.RACBFOptimalRun
open Examples.ACC (gap rel)
open Examples.ACCResistance (table)
open Examples.PACBFACC (noisyRoad tick)
open Examples.RACBFACC (margin)
open Examples.RACBFFull (Noise)

namespace Counterexamples.RACBFHold

noncomputable section

private theorem not_run : ¬ Run k noisyRoad 1 0 init := by
  intro h
  rw [Run] at h
  let ω : Noise := ⟨fun _ ↦ 0, fun _ ↦ 0, continuous_const, continuous_const,
    fun _ _ ↦ by norm_num [mem_Icc], fun _ _ ↦ by norm_num [mem_Icc]⟩
  have hz : (program k noisyRoad (tick 0) init).IsOptimal zStar := by
    simpa only [tick, Nat.cast_zero, zero_div, Q] using initial_optimal
  obtain ⟨⟨f, hf⟩, hg⟩ := h.2 zStar hz ω
  have he : Good k noisyRoad (1 / 10) zStar (f (1 / 10)) := by
    simpa only [tick, Nat.cast_zero, zero_div, zero_add] using
      (hg f hf).1 (1 / 10) (right_mem_Icc.mpr (by norm_num))
  exact (failure hf _ (right_mem_Ioc.mpr (by norm_num))).2.2 _ _ he.2.2.2.1

theorem counterexample132 :
    Ready k noisyRoad 0 init ∧ Q.IsOptimal zStar ∧ (∀ z, Q.IsOptimal z → z = zStar) ∧
    Held k noisyRoad 0 zStar init ∧ auxRow zStar init = 0 ∧ mainRow zStar init = 0 ∧
    (∀ ω : Noise, ∃ f, Flow init zStar ω f) ∧
    (∀ (ω : Noise) f, Flow init zStar ω f →
      (∀ t ∈ Icc (0 : ℝ) (1 / 10),
        (f t).2 = (3 - t ^ 2 / 10, -t / 5) ∧
        auxRow zStar (f t) = -(22 / 100) * t - t ^ 2 / 100 ∧
        Ready k noisyRoad t (f t) ∧
        7 / 10 ≤ margin k noisyRoad t 4 (9 / 10) (f t).1 (f t).2.1 (f t).2.2 ∧
        (∃ z, (program k noisyRoad t (f t)).IsOptimal z) ∧
        1 ≤ gap table.l₀ (f t).1 ∧
        ∀ w ∈ Icc (-4 : ℝ) 4,
          0 ≤ rel table.vp (f t).1 + w - (f t).2.2 + k * (gap table.l₀ (f t).1 - (f t).2.1)) ∧
      ∀ t ∈ Ioc (0 : ℝ) (1 / 10), auxRow zStar (f t) < 0 ∧
        ¬Held k noisyRoad t zStar (f t) ∧
        ∀ δ d, ¬(program k noisyRoad t (f t)).Feasible (zStar.1, δ, d)) ∧
    ¬Run k noisyRoad 1 0 init := by
  refine ⟨ready, initial_optimal, initial_unique, ⟨ready.1, initial_feasible.1⟩,
    ?_, ?_, exists_flow star_force, ?_, not_run⟩
  · exact (aux_initial nuStar).trans (sub_self _)
  · exact (main_initial uStar nuStar).trans (by simp)
  · intro ω f hf
    refine ⟨?_, failure hf⟩
    intro t ht
    obtain ⟨hr, hm⟩ := ready_with_margin star_force (by norm_num [zStar, nuStar, mem_Icc]) hf t ht
    refine ⟨?_, star_row hf t ht, hr, hm, optimum_on hf t ht, physical_safe_on hf t ht⟩
    rw [aux_on hf t ht]
    simp only [zStar, nuStar, Prod.mk.injEq]
    constructor <;> ring

end

end Counterexamples.RACBFHold
