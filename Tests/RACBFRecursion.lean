module

import all Tests.Counterexamples.RACBFHorizon
import ILeanSafeAutonomyCBF.Synthesis.RelaxationFeasibility
import ILeanSafeAutonomyCBF.Synthesis.HOCBFMargin
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Sharp grid horizon for counterexample 126

Any finite grid ending by time 3/4 has a buffer certificate for each hold.
Past that time, the held optimizer violates the moving upper bound.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.RACBF
open Counterexamples.RACBFHorizon
open Tests.RACBFSelection (A data scalar_certificate aux_row row)

namespace Tests.RACBFRecursion

noncomputable section

def stationary (_ : ℝ) : State := (1, 1)

theorem zero_dynamics (t : ℝ) (y : State) :
    (joint B.plant B.aux).closedLoop (fun _ ↦ 0) (t, y) = 0 :=
  dynamics t y (fun _ ↦ 0)

theorem idle (s d : ℝ) : B.Hold s d (1, 1) 0 stationary := by
  refine ⟨rfl, fun t _ ↦ ?_⟩
  rw [zero_dynamics]
  exact hasDerivWithinAt_const _ _ _

/-- Holding the optimizer gives this state on *every* solution. -/
theorem fixed {s d : ℝ} {p : ℝ → State} (h : B.Hold s d (1, 1) 0 p)
    (t : ℝ) (ht : t ∈ Icc s d) : p t = (1, 1) := by
  have hd (v : ℝ) (hv : v ∈ Icc s d) : HasDerivWithinAt p 0 (Icc s d) v := by
    have h' := h.2 v hv
    rw [zero_dynamics] at h'
    exact h'
  have hl := (convex_Icc s d).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ ↦ (0 : State)) (C := 0) hd (fun _ _ ↦ (norm_zero).le)
    (left_mem_Icc.mpr (ht.1.trans ht.2)) ht
  rw [zero_mul, h.1] at hl
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hl (norm_nonneg _)))

theorem main_margin (t : ℝ) : B.margin 0 none t (1, 1) = 0 := by
  change ((joint A A).hocbfRow (data 1).margin (data 1).α 1 (t, (1, 1))).slack (0, 0) = 0
  rw [hocbfRow_slack]
  change value A A (data 1) t (1, 1) (0, 0) = 0
  rw [row, Examples.SingleIntegrator.value]
  norm_num

theorem aux_margin (t : ℝ) : B.margin 0 (some none) t (1, 1) = 1 := by
  change (A.hocbfRow ((data 1).r ∘ Prod.snd) (data 1).β 1 (t, 1)).slack 0 = 1
  rw [hocbfRow_slack, aux_row]
  norm_num

theorem lower_margin (t : ℝ) : B.margin 0 (some (some ((), false))) t (1, 1) = 3 := by
  simp [Design.margin, Design.hardRows, B, bounds]

theorem upper_margin (t : ℝ) :
    B.margin 0 (some (some ((), true))) t (1, 1) = 6 - 8 * t := by
  simp [Design.margin, Design.hardRows, B, bounds]

/-- Main, auxiliary and lower margins are constant. Only the upper row
loses margin, at rate eight. -/
theorem buffered {s d : ℝ} {p : ℝ → State} (hd : d ≤ 3 / 4)
    (h : B.Hold s d (1, 1) 0 p) : B.Buffered s d 0 p := by
  rintro (_ | _ | ⟨⟨⟩, _ | _⟩)
  · refine ⟨0, le_rfl, ?_, fun t ht ↦ ?_⟩
    · rw [h.1, main_margin, zero_mul]
    · rw [h.1, fixed h t ht, main_margin, main_margin, zero_mul, sub_self]
  · refine ⟨0, le_rfl, ?_, fun t ht ↦ ?_⟩
    · rw [h.1, aux_margin, zero_mul]
      exact zero_le_one
    · rw [h.1, fixed h t ht, aux_margin, aux_margin, zero_mul, sub_self]
  · refine ⟨0, le_rfl, ?_, fun t ht ↦ ?_⟩
    · rw [h.1, lower_margin, zero_mul]
      norm_num
    · rw [h.1, fixed h t ht, lower_margin, lower_margin, zero_mul, sub_self]
  · refine ⟨8, by norm_num, ?_, fun t ht ↦ ?_⟩
    · rw [h.1, upper_margin]
      linarith
    · rw [h.1, fixed h t ht, upper_margin, upper_margin]
      linarith

theorem compact (s : ℝ) : IsCompact (B.plant.inputs ∩ (B.bounds.atTime s).inputs) := by
  have he : B.plant.inputs ∩ (B.bounds.atTime s).inputs = Icc (-3 : ℝ) (6 - 8 * s) := by
    ext u
    exact ⟨fun h ↦ h.2 (), fun h ↦ ⟨mem_univ _, fun _ ↦ h⟩⟩
  rw [he]
  exact isCompact_Icc

theorem by_buffer (τ : ℕ → ℝ) (h₀ : τ 0 = 0) (hm : StrictMono τ)
    (N : ℕ) (ht : τ N ≤ 3 / 4) : B.Recursive τ N 0 (1, 1) := by
  have hstart : τ 0 ≤ 3 / 4 := h₀.le.trans (by norm_num)
  have hh (j : ℕ) (hj : j < N) : τ j ≤ 3 / 4 := (hm hj).le.trans ht
  refine B.recursive_of_buffered τ (scalar_certificate zero_lt_one) signs h₀.ge hm
    (continuous_norm.pow 2) (T := N) (fun j _ ↦ compact (τ j))
    (fun _ ↦ {(1, 1)}) ?_ ?_ (by omega) ?_ rfl ⟨0, ((idle_optimal _ hstart 0).mpr rfl).1⟩
  · intro j hj z hz _ v hv
    obtain rfl : z = (1, 1) := hz
    obtain rfl := (idle_optimal _ (hh j hj) v).mp hv
    exact ⟨stationary, idle _ _⟩
  · intro j hj z hz _ v hv
    obtain rfl : z = (1, 1) := hz
    obtain rfl := (idle_optimal _ (hh j hj) v).mp hv
    intro p hp
    exact ⟨buffered ((hm.monotone hj).trans ht) hp,
      fixed hp _ (right_mem_Icc.mpr (hm (Nat.lt_succ_self j)).le)⟩
  · rw [h₀]
    exact start_safe

/-- For this example recursive feasibility forces a grid to stop before
the upper bound becomes strictly negative. -/
theorem horizon {τ : ℕ → ℝ} (hm : StrictMono τ) {N k : ℕ} (hk : τ k ≤ 3 / 4)
    (h : B.Recursive τ N k (1, 1)) : τ (k + N) ≤ 3 / 4 := by
  induction N generalizing k with
  | zero => exact hk
  | succ N ih =>
    rw [Design.Recursive] at h
    obtain ⟨hh, hr⟩ := (h.2 0 ((idle_optimal _ hk 0).mpr rfl)).2 stationary (idle _ _)
    have hu : 0 ≤ 6 - 8 * τ (k + 1) :=
      (hh _ (right_mem_Icc.mpr (hm (Nat.lt_succ_self k)).le)).2.2 () |>.2
    rw [show k + (N + 1) = k + 1 + N by omega]
    exact ih (by linarith) hr

theorem recursive_iff (τ : ℕ → ℝ) (h₀ : τ 0 = 0) (hm : StrictMono τ) (N : ℕ) :
    B.Recursive τ N 0 (1, 1) ↔ τ N ≤ 3 / 4 := by
  refine ⟨fun h ↦ ?_, by_buffer τ h₀ hm N⟩
  simpa using horizon hm (h₀.le.trans (by norm_num)) h

/-- Three equally spaced holds, with saturation of the last bound. -/
theorem three_steps : B.Recursive (fun k ↦ (k : ℝ) / 4) 3 0 (1, 1) := by
  refine by_buffer _ (by norm_num) ?_ _ (by norm_num)
  intro i j hij
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (by norm_num)

/-- First hold up to 3/4, second hold up to 1. -/
def grid (k : ℕ) : ℝ := if k = 0 then 0 else (k + 2 : ℝ) / 4

theorem two_steps :
    B.Recursive grid 1 0 (1, 1) ∧ ¬ B.Recursive grid 2 0 (1, 1) ∧
    (B.point 0 (1, 1)).IsOptimal 0 ∧ B.Hold 0 (3 / 4) (1, 1) 0 stationary ∧
    (B.point (3 / 4) (1, 1)).IsOptimal 0 ∧ B.Hold (3 / 4) 1 (1, 1) 0 stationary ∧
    ¬ B.Buffered (3 / 4) 1 0 stationary ∧
    (∀ t ∈ Ioc (3 / 4 : ℝ) 1, (0 : ℝ × ℝ) ∉ (B.point t (stationary t)).hard) ∧
    ¬ (B.point 1 (stationary 1)).IsFeasible := by
  have hm : StrictMono grid := by
    apply strictMono_nat_of_lt_succ
    intro i
    cases i with
    | zero => norm_num [grid]
    | succ i => simp [grid]; linarith
  refine ⟨(recursive_iff grid rfl hm 1).mpr (by norm_num [grid]),
    mt (recursive_iff grid rfl hm 2).mp (by norm_num [grid]),
    (idle_optimal _ (by norm_num) 0).mpr rfl, idle _ _,
    (idle_optimal _ le_rfl 0).mpr rfl, idle _ _, ?_, ?_, ?_⟩
  · intro hb
    obtain ⟨L, hL, hmrg, hd⟩ := hb (some (some ((), true)))
    have ht := hd 1 (right_mem_Icc.mpr (by norm_num))
    simp only [stationary, upper_margin] at hmrg ht
    linarith
  · intro t ht hw
    have hu : 0 ≤ 6 - 8 * t := (hw.2 ()).2
    linarith [ht.1]
  · rintro ⟨z, hz⟩
    obtain ⟨⟨_, hu⟩, ha, hp, _⟩ := (feasible _ _ _).mp hz
    unfold stationary at hp
    change z.1.2 + 1 ≤ z.1.1 + 1 at hp
    change 0 ≤ z.1.2 + 1 at ha
    linarith

end

end Tests.RACBFRecursion
