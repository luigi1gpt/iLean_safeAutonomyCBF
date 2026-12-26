module

import Examples.PACBFSaturation
import ILeanSafeAutonomyCBF.Synthesis.AdaptiveRetarget
import ILeanSafeAutonomyCBF.Dynamics.ConstantInput
import Mathlib.Tactic.NormNum

/-! # Actual sampled recursion in counterexample 135

At the larger target every optimizer and every solution of its hold lead
to the reference state. At the smaller target a single actual one-second
hold rules out recursion, independently of any terminal retargeting.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.PACBF SafeAutonomyCBF.ControlAffineSystem

namespace PACBFSaturation

noncomputable section

abbrev frozen (q : ℝ) (τ : ℕ → ℝ) (k : ℕ) (z : State) : Program (ℝ × EmptyBlock) 0 :=
  point q (τ k) z

abbrev move (τ : ℕ → ℝ) := holdStep S A τ (n := 0)

variable {τ : ℕ → ℝ}

/-- The actual solution, without an assumed endpoint or assumed safety,
is unique throughout each hold. -/
theorem hold_eq {a d : ℝ} (ha : 0 ≤ a) {u r : ℝ} {p : ℝ → State}
    (h : IsHold S A a d (path u a) (cmd u r).1 p) :
    EqOn p (path u) (Icc a d) :=
  constantInput_unique h.2 (IsSolutionOn.mono (T := Ici 0) (solution u)
    (fun _ ht ↦ ha.trans ht.1)) h.1

theorem large_next (hτ : StrictMono τ) (h₀ : τ 0 = 0) (i : ℕ) :
    Program.CanAdvance (frozen 1 τ) (move τ) i (path 0 (τ i)) ∧
    Program.Next (frozen 1 τ) (move τ) i (path 0 (τ i)) = {path 0 (τ (i + 1))} := by
  have ht : 0 ≤ τ i := h₀ ▸ hτ.monotone (Nat.zero_le i)
  have opt := large_optimal (τ i) ht
  have hs : move τ i (path 0 (τ i)) (cmd 0 1) (path 0 (τ (i + 1))) :=
    ⟨path 0, ⟨rfl, IsSolutionOn.mono (T := Ici 0) (solution 0)
      (fun _ h ↦ ht.trans h.1)⟩, rfl⟩
  refine ⟨⟨⟨_, opt⟩, fun w hw ↦ ?_⟩, Set.Subset.antisymm ?_ ?_⟩
  · rw [large_unique _ ht w hw]
    exact ⟨_, hs⟩
  · rintro z ⟨w, hw, p, hp, rfl⟩
    rw [large_unique _ ht w hw] at hp
    exact hold_eq ht hp (right_mem_Icc.mpr (hτ.monotone (Nat.le_succ i)))
  · rintro z (rfl : z = _)
    exact ⟨_, opt, hs⟩

/-- No upper bound on the interval lengths, nor any non-Zeno assumption,
is needed for a statement about every finite prefix. -/
theorem large_recursive (hτ : StrictMono τ) (h₀ : τ 0 = 0) (N : ℕ) :
    Program.Recursive (frozen 1 τ) (move τ) N 0 start := by
  suffices ∀ i, Program.Recursive (frozen 1 τ) (move τ) N i (path 0 (τ i)) by
    simpa only [h₀, path_zero] using this 0
  induction N with
  | zero =>
    intro i
    exact ⟨_, (large_optimal (τ i) (h₀ ▸ hτ.monotone (Nat.zero_le i))).1⟩
  | succ N ih =>
    intro i
    obtain ⟨h, hs⟩ := large_next hτ h₀ i
    rw [Program.recursive_succ_iff_next, hs]
    exact ⟨h, singleton_subset_iff.mpr (ih (i + 1))⟩

abbrev clock (i : ℕ) := (i : ℝ)

theorem small_move :
    move clock 0 start (cmd (1 / 4) (3 / 4)) (path (1 / 4) 1) := by
  refine ⟨path (1 / 4), ⟨?_, ?_⟩, ?_⟩
  · simp [clock, path_zero]
  · exact IsSolutionOn.mono (T := Ici 0) (solution (1 / 4))
      (fun _ ht ↦ by simpa [clock] using ht.1)
  · norm_num [clock]

theorem small_not_recursive :
    ¬ Program.Recursive (frozen (1 / 2) clock) (move clock) 1 0 start := by
  apply Program.not_recursive_one _ _ _ small_move
  · simpa [frozen, clock] using! failed (1 / 2)
  · simpa [frozen, clock] using! small_optimal

/-- This rules out both proposed transfer tests on the counterexample.
The failure of common continuation follows even for a single transition. -/
theorem no_transfer :
    (∀ N, Program.Recursive (frozen 1 clock) (move clock) N 0 start) ∧
    ¬ Program.Recursive (frozen (1 / 2) clock) (move clock) 1 0 start ∧
    ¬ Program.Next (frozen (1 / 2) clock) (move clock) 0 start ⊆
      Program.Next (frozen 1 clock) (move clock) 0 start ∧
    ¬ Program.Switching (frozen 1 clock) (frozen (1 / 2) clock) (move clock) 1 0 start := by
  have all := large_recursive (τ := clock) (fun _ _ h ↦ Nat.cast_lt.mpr h) Nat.cast_zero
  refine ⟨all, small_not_recursive, ?_, fun h ↦ small_not_recursive h.recursive_both.2⟩
  intro sub
  have opt : (frozen (1 / 2) clock 0 start).IsOptimal (cmd (1 / 4) (3 / 4)) := by
    simpa [frozen, clock] using! small_optimal
  have hf := (Program.recursive_succ_iff_next.mp (all 1)).2 (sub ⟨_, opt, small_move⟩)
  have hx : (frozen 1 clock (0 + 1) (path (1 / 4) 1)).IsFeasible := hf
  exact failed 1 (by simpa [frozen, clock] using! hx)

end

end PACBFSaturation
