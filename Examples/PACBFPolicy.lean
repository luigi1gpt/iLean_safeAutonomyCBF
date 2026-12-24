module

public import Examples.PACBFTube
import ILeanSafeAutonomyCBF.Foundations.Nonnegative
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Robust feedback for the physical ACC model in §6.2.3

The issued command holds u, ν and r. Slacks are algebraic witnesses at each
state. We show existence of solutions and guard every solution, not just a
particular simulation. -/

open Set SafeAutonomyCBF SafeAutonomyCBF.PACBF
open Examples.ACC (gap rel)
open Examples.ACCResistance (table)
open Examples.PACBFNoise

namespace Examples.PACBFACC

@[expose] public noncomputable section

theorem gap_on {k : ℕ} {x : ℝ × ℝ} {ω : Noise} {f : ℝ → ℝ × ℝ}
    (h : speeds k x.1) (hg : gapOK x) (hf : Sol ω x (force k x.1) f) :
    ∀ t ∈ Icc (0 : ℝ) (1 / 10), gapOK (f t) := by
  let b := fun t ↦ gap table.l₀ (f t)
  let s := fun t ↦ rel table.vp (f t)
  let u := force k x.1
  let acc := fun t ↦ table.acceleration (f t).1 u
  have h₀ : gapOK (f 0) := by rw [hf.1]; exact hg
  have db (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 10)) :
      HasDerivWithinAt b (s t + ω.w t) (Icc (0 : ℝ) (1 / 10)) t :=
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := f t)).comp_hasDerivWithinAt t (hf.2 t ht)).sub_const _
  have ds (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 10)) :
      HasDerivWithinAt s (-acc t - ω.e t) (Icc (0 : ℝ) (1 / 10)) t := by
    rw [show -acc t - ω.e t = -(acc t + ω.e t) by linarith]
    exact ((hasFDerivAt_fst (𝕜 := ℝ) (p := f t)).comp_hasDerivWithinAt t
      (hf.2 t ht)).const_sub table.vp
  -- A zero comparison gain during braking breaks the dependence on the
  -- unknown sign of the evolving first level. The issued r remains 1.
  let r : ℝ → ℝ := fun _ ↦ if u ≤ 0 then 0 else 1
  have hr : ∀ t ∈ Icc (0 : ℝ) (1 / 10), 0 ≤ r t := by
    intro t _
    unfold r
    split <;> norm_num
  have hu : ∀ t ∈ Icc (0 : ℝ) (1 / 10), 0 ≤ residual (f t) u (r t) := by
    intro t ht
    unfold r
    split
    · exact braking_row (band_on h hf t ht) (by assumption)
    · next hpos =>
        apply driving_row (band_on h hf t ht) (lt_of_not_ge hpos)
        refine nonneg_of_deriv_nonneg_of_neg_on (y := b) (a := 0) h₀.1 db ?_ t ht
        intro τ hτ _
        have hv : (f τ).1 ≤ 31 / 5 := by
          have hb : Band u (f τ).1 := band_on h hf τ hτ
          rcases hb.2 with h' | h' | h' <;> linarith
        change 0 ≤ 1389 / 100 - (f τ).1 + ω.w τ
        linarith [(ω.hw τ hτ).1]
  have hs := RobustGap.safe_on (b := b) (s := s) (acc := acc)
    (p := fun _ ↦ 1 / 10) (ν := fun _ ↦ 0) (r := r)
    (ρ := 2) (σ := 9 / 20) (by norm_num) (by norm_num) h₀.1 (by norm_num) h₀.2
    db ds (fun t _ ↦ hasDerivWithinAt_const _ _ _) ω.hw ω.he
    (fun _ _ ↦ by norm_num) hr hu
  exact fun t ht ↦ ⟨(hs t ht).1, (hs t ht).2.2.1⟩

def tube (k : ℕ) : Set (ℝ × ℝ) := {x | speeds k x.1 ∧ gapOK x}

theorem initial : PACBFForce.start ∈ tube 0 := by
  norm_num [tube, speeds, gapOK, PACBFForce.start, gap, rel, table, RobustGap.level]

def tick (k : ℕ) : ℝ := k / 10

theorem next_tick (k : ℕ) : tick (k + 1) = tick k + 1 / 10 := by
  rw [tick, tick, Nat.cast_add, Nat.cast_one, add_div]

def stages (B : ForceBounds) (η : ℝ) (k : ℕ) (x : ℝ × ℝ) :=
  point B (tick k) 2 (9 / 20) η x (1 / 10)

def policy (k : ℕ) (x : ℝ × ℝ) := command x (force k x.1)

def flow (_ : ℕ) (x : ℝ × ℝ) (z : Cmd) (ω : Noise) (f : ℝ → ℝ × ℝ) :=
  Sol ω x z.1.1 f

def good (B : ForceBounds) (η : ℝ) (k : ℕ) (z : Cmd) (t : ℝ) (x : ℝ × ℝ) : Prop :=
  x.1 ∈ Icc 3 20 ∧ gapOK x ∧ z.1.1 ∈ (B.box.atTime (tick k + t)).inputs ∧
  (point B (tick k + t) 2 (9 / 20) η x (1 / 10)).Feasible (command x z.1.1) ∧
  ∀ w ∈ Icc (-2 : ℝ) 2, 0 ≤ rel table.vp x + w + 1 / 10 * gap table.l₀ x

/-- The same causal policy works for every finite horizon and every
admissible disturbance on every segment, including a 300-step rollout. -/
theorem all_steps (B : ForceBounds) (h : Covers B) (η : ℝ) (N : ℕ) :
    Program.RobustRun (stages B η) policy flow (good B η) (1 / 10) N 0 PACBFForce.start := by
  refine Program.robustRun_of_tube _ _ _ _ _ tube ?_ ?_ ?_ N initial
  · intro k x hx
    exact (command_iff _ _ _ _ _).mpr
      ⟨legal h _ _ _, selected_row (start_band hx.1) hx.2⟩
  · intro k x hx ω
    exact exists_sol ω x _ (speed_range hx.1) (force_range _ _)
  · intro k x hx ω f hf
    change Sol ω x (force k x.1) f at hf
    have hs := gap_on hx.1 hx.2 hf
    refine ⟨hf.1, ?_, speed_next hx.1 hf, hs _ (right_mem_Icc.mpr (by norm_num))⟩
    intro t ht
    have hb := band_on hx.1 hf t ht
    have hu := legal h (tick k + t) k x.1
    exact ⟨hb.1, hs t ht, hu, (command_iff _ _ _ _ _).mpr
      ⟨hu, selected_row hb (hs t ht)⟩, (RobustGap.level_iff (by norm_num) _ _ _).mp (hs t ht).2⟩

end

end Examples.PACBFACC
