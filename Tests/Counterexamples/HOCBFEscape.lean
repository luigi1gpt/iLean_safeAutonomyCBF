module

import Examples.EscapeChain
import ILeanSafeAutonomyCBF.Dynamics.Continuation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Counterexample 49. Finite escape outside the measured coordinates

The feedback satisfies the second-order row everywhere. The third coordinate
sets a sharp upper bound on every solution interval, independently of q and v.
The formula for the path is used only before the first pole.
-/

open Set Filter Real SafeAutonomyCBF Examples.EscapeChain
open scoped Topology

namespace HOCBFEscape

noncomputable section

/-- Explicit solution from a general state z at time a, up to the first pole. -/
def pathFrom (a : ℝ) (z : X) (t : ℝ) : X :=
  let s := t - a
  let c := z.1.1 + z.1.2
  (((z.1.1 + c * s) * exp (-s), (z.1.2 - c * s) * exp (-s)), tan (arctan z.2 + s))

theorem initial_from (a : ℝ) (z : X) : pathFrom a z a = z := by
  simp [pathFrom]

theorem solution_from (a : ℝ) (z : X) :
    IsSolutionOn (S.closedLoop k) (pathFrom a z) (Ico a (a + (π / 2 - arctan z.2))) := by
  intro t ht
  rw [closed]
  let c := z.1.1 + z.1.2
  have ds := (hasDerivAt_id' t).sub_const a
  have dcs := ds.const_mul c
  have de := ds.neg.exp
  have dq := (dcs.const_add z.1.1).mul de
  have dv := (dcs.const_sub z.1.2).mul de
  have hcos : cos (arctan z.2 + (t - a)) ≠ 0 := by
    apply (cos_pos_of_mem_Ioo _).ne'
    exact ⟨by linarith [ht.1, neg_pi_div_two_lt_arctan z.2], by linarith [ht.2]⟩
  have dtan := hasDerivAt_tan hcos
  rw [one_div, ← inv_one_add_tan_sq hcos, inv_inv] at dtan
  have dr := dtan.comp t (ds.const_add (arctan z.2))
  have hd := ((dq.prodMk dv).prodMk dr).hasDerivWithinAt
    (s := Ico a (a + (π / 2 - arctan z.2)))
  convert! hd using 1
  ext <;> dsimp [pathFrom, c] <;> ring

/-- Every solution, not only the explicit path, has this arctangent increment. -/
theorem arctan_eq {a d : ℝ} {x : ℝ → X} (had : a ≤ d)
    (hx : IsSolutionOn (S.closedLoop k) x (Icc a d)) :
    arctan (x d).2 - arctan (x a).2 = d - a := by
  rcases had.eq_or_lt with rfl | hlt
  · simp
  have hd (t : ℝ) (ht : t ∈ Icc a d) :
      HasDerivWithinAt (fun u ↦ arctan (x u).2) 1 (Icc a d) t := by
    have hs := hx t ht
    rw [closed] at hs
    have hr : HasDerivWithinAt (fun u ↦ (x u).2) (1 + (x t).2 ^ 2) (Icc a d) t :=
      (hasFDerivAt_snd (𝕜 := ℝ) (p := x t)).comp_hasDerivWithinAt t hs
    have hp : 0 < 1 + (x t).2 ^ 2 := add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)
    simpa only [one_div, inv_mul_cancel₀ hp.ne'] using hr.arctan
  obtain ⟨_, _, hs⟩ := exists_hasDerivAt_eq_slope (fun t ↦ arctan (x t).2) (fun _ ↦ 1)
    hlt (fun t ht ↦ (hd t ht).continuousWithinAt)
    (fun t ht ↦ (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  simpa only [one_mul] using (div_eq_iff (sub_pos.mpr hlt).ne').mp hs.symm

theorem lifespan {a d : ℝ} {x : ℝ → X} (had : a ≤ d)
    (hx : IsSolutionOn (S.closedLoop k) x (Icc a d)) :
    d - a < π / 2 - arctan (x a).2 := by
  rw [← arctan_eq had hx]
  exact sub_lt_sub_right (arctan_lt_pi_div_two _) _

/-- Exact criterion, including the degenerate interval and the excluded endpoint. -/
theorem exists_segment_iff {a d : ℝ} (had : a ≤ d) (z : X) :
    (∃ x, IsSolutionOn (S.closedLoop k) x (Icc a d) ∧ x a = z) ↔
      d - a < π / 2 - arctan z.2 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact lifespan had hx
  · intro h
    exact ⟨pathFrom a z, (solution_from a z).mono
      (fun _ ht ↦ ⟨ht.1, ht.2.trans_lt (by linarith)⟩), initial_from a z⟩

/-- No ray solution exists, even if its initial state can be chosen freely. -/
theorem no_global (a : ℝ) (x : ℝ → X) : ¬ IsSolutionFrom (S.closedLoop k) x a := by
  intro hx
  let d := a + (π / 2 - arctan (x a).2)
  have had : a ≤ d := le_add_of_nonneg_right (sub_nonneg.mpr (arctan_lt_pi_div_two _).le)
  have h := lifespan had (IsSolutionOn.mono (T := Ici a) hx Icc_subset_Ici_self)
  exact h.ne (add_sub_cancel_left _ _)

/-- The audit's initial state gives q = (1+t) exp(-t), v = -t exp(-t), r = tan t. -/
def path (t : ℝ) : X := (((1 + t) * exp (-t), -t * exp (-t)), tan t)

theorem initial : path 0 = z₀ := by
  simp [path, z₀]

theorem solution : IsSolutionOn (S.closedLoop k) path (Ico 0 (π / 2)) := by
  have h : pathFrom 0 z₀ = path := by
    funext t
    simp [pathFrom, path, z₀]
  rw [← h]
  simpa only [z₀, arctan_zero, sub_zero, zero_add] using solution_from 0 z₀

theorem positive {t : ℝ} (ht : t ∈ Ico (0 : ℝ) (π / 2)) : 0 < b (t, path t) :=
  mul_pos (add_pos_of_pos_of_nonneg one_pos ht.1) (exp_pos _)

theorem escape : Tendsto (fun t ↦ (path t).2) (𝓝[<] (π / 2)) atTop :=
  tendsto_tan_pi_div_two

theorem safe_prefix {d : ℝ} (hd : d ∈ Ico (0 : ℝ) (π / 2)) :
    IsSolutionOn (S.closedLoop k) path (Icc 0 d) ∧ ∀ t ∈ Icc 0 d, path t ∈ region t := by
  have hs := solution.mono (show Icc 0 d ⊆ Ico 0 (π / 2) from
    fun _ ht ↦ ⟨ht.1, ht.2.trans_lt hd.2⟩)
  exact ⟨hs, segment hd.1 hs (initial.symm ▸ Examples.EscapeChain.initial 0)⟩

theorem no_at_escape :
    ¬ ∃ x, IsSolutionOn (S.closedLoop k) x (Icc 0 (π / 2)) ∧ x 0 = z₀ := by
  rw [exists_segment_iff pi_div_two_pos.le]
  simp [z₀]

/-- Both constrained levels are strictly positive right up to the pole. -/
theorem strict_levels {t : ℝ} (ht : t ∈ Ico (0 : ℝ) (π / 2)) :
    0 < b (t, path t) ∧ 0 < S.hocbfPsi b gains 1 (t, path t) := by
  refine ⟨positive ht, ?_⟩
  rw [Examples.EscapeChain.first]
  change 0 < -t * exp (-t) + (1 + t) * exp (-t)
  rw [← add_mul, show -t + (1 + t) = 1 by ring, one_mul]
  exact exp_pos _

/-- The feedback itself is globally Lipschitz, even jointly in time and state. -/
theorem feedback_lipschitz : ∃ K, LipschitzWith K k := by
  let p := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).comp (ContinuousLinearMap.snd ℝ ℝ X)
  let q := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp p
  let v := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp p
  exact ⟨_, (-q - (2 : ℝ) • v).lipschitzWith⟩

/-- The half-line implication holds, with a genuinely safe prescribed
initial state and an everywhere-admissible control, but no ray trajectory. -/
theorem invariant_no_solution :
    S.IsHOCBFWith b gains 2 0 ∧ (∃ K, LipschitzWith K k) ∧
    IsTimeVaryingInvariantFrom (S.closedLoop k) region 0 ∧ z₀ ∈ region 0 ∧
    (∀ w, k w ∈ S.hocbfInputs b gains 2 w ∧ S.hocbfValue b gains 2 w (k w) = 0) ∧
    ¬ ∃ x, IsSolutionFrom (S.closedLoop k) x 0 ∧ x 0 = z₀ := by
  refine ⟨certificate 0, feedback_lipschitz, invariant 0, Examples.EscapeChain.initial 0,
    fun w ↦ ⟨selected w, row_zero w⟩, ?_⟩
  rintro ⟨x, hx, _⟩
  exact no_global 0 x hx

/-- Even a genuinely safe prefix, including the singleton at the start,
fails the endpoint criterion for extension to an entire ray. -/
theorem no_restart {d : ℝ} (hd : d ∈ Ico (0 : ℝ) (π / 2)) :
    path d ∈ region d ∧ ¬ HasSolutionFrom (S.closedLoop k) d (path d) ∧
      ¬ ∃ y, IsSolutionFrom (S.closedLoop k) y 0 ∧ EqOn path y (Icc 0 d) := by
  obtain ⟨hx, hs⟩ := safe_prefix hd
  have hn : ¬ HasSolutionFrom (S.closedLoop k) d (path d) := by
    rintro ⟨y, hy, _⟩
    exact no_global d y hy
  exact ⟨hs d (right_mem_Icc.mpr hd.1), hn, fun h ↦ hn ((hx.exists_extension_iff hd.1).mp h)⟩

end
end HOCBFEscape
