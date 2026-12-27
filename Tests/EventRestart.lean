module

import ILeanSafeAutonomyCBF.EventDriven.Restart
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Restart checks for event-driven systems

A synchronized second-order example has zero state and rate errors at
restart but can touch the second-error-derivative threshold immediately.
The scalar switch below isolates the need to link the physical levels.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven

namespace EventRestartTests

noncomputable section

abbrev E := ℝ × ℝ × ℝ

def system (c : ℝ) : ControlAffineSystem E ℝ where
  f z := (z.2.1, c * z.2.2, 1)
  g _ := (ContinuousLinearMap.id ℝ ℝ).smulRight (0, 1, 1)
  inputs := univ
  closed_inputs := isClosed_univ
  drift_lip := by
    apply ContDiff.locallyLipschitz (𝕂 := ℝ)
    fun_prop
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def coord : Option Bool → E →L[ℝ] ℝ
  | none => ContinuousLinearMap.fst ℝ _ _
  | some false => (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  | some true => (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)

theorem degree (c : ℝ) : (system c).HasRelativeDegreeOn (coord none) univ 2 := by
  have hv : (system c).lieF (coord none) = ⇑(coord (some false)) := by
    funext z
    rw [lieF, (coord none).hasFDerivAt.fderiv]
    rfl
  refine ⟨univ_nonempty, by decide, ?_, ?_, ?_⟩
  · intro i hi z _
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact (coord none).differentiableAt
    · change DifferentiableAt ℝ ((system c).lieF (coord none)) z
      rw [hv]
      exact (coord (some false)).differentiableAt
  · intro i hi z _
    obtain rfl : i = 0 := by omega
    rw [iteratedLieF_zero, lieG, (coord none).hasFDerivAt.fderiv]
    apply ContinuousLinearMap.ext
    intro u
    simp [coord, system]
  · intro z _
    change (system c).lieG ((system c).lieF (coord none)) z ≠ 0
    rw [hv, lieG, (coord (some false)).hasFDerivAt.fderiv]
    intro h
    have hh := DFunLike.congr_fun h 1
    norm_num [coord, system] at hh

theorem matched : MatchesOutput (field (system 2)) (system 0) (coord none) univ univ 2 :=
  ⟨hasInputDegreeOn_field_iff.mpr (degree 2), degree 0⟩

def x (t : ℝ) : E := (t ^ 3 / 3, t ^ 2, t)
def y (t : ℝ) : E := (0, 0, t)

theorem run : IsJointRunOn (field (system 2)) (system 0) (fun _ ↦ 0) x y (Ici 0) := by
  refine ⟨fun _ _ ↦ mem_univ _, ?_, ?_⟩
  · intro t _
    have h₀ : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (t ^ 2) t := by
      convert ((hasDerivAt_id' t).pow 3).div_const 3 using 1
      ring
    have h₁ : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using! (hasDerivAt_id' t).pow 2
    change HasDerivWithinAt x (field (system 2) (x t) 0) _ t
    rw [show field (system 2) (x t) 0 = (t ^ 2, 2 * t, 1) by simp [field, system, x]]
    exact (h₀.prodMk (h₁.prodMk (hasDerivAt_id' t))).hasDerivWithinAt
  · intro t _
    change HasDerivWithinAt y (field (system 0) (y t) 0) _ t
    rw [show field (system 0) (y t) 0 = (0, 0, 1) by simp [field, system, y]]
    have hc := hasDerivAt_const t (0 : ℝ)
    exact (hc.prodMk (hc.prodMk (hasDerivAt_id' t))).hasDerivWithinAt

theorem reset : IsModelReset (system 0) (system 0) (x 0) 0 (y 0) 0 := by
  constructor <;> norm_num [x, y, system]

theorem rate_error (t : ℝ) :
    errorRate (field (system 2)) (system 0) (x t) (y t) 0 = (t ^ 2, 2 * t, 0) := by
  simp [errorRate, field, system, x, y]

theorem acceleration :
    iteratedDerivWithin 2 (stateError x y) (Ici 0) 0 = (0, 2, 0) := by
  have he : EqOn (derivWithin (stateError x y) (Ici 0))
      (fun t ↦ (t ^ 2, 2 * t, 0)) (Ici 0) := by
    intro t ht
    exact (derivWithin_stateError run (uniqueDiffOn_Ici _) ht).trans (rate_error t)
  rw [show 2 = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one,
    derivWithin_congr he (he self_mem_Ici)]
  have h : HasDerivAt (fun s : ℝ ↦ s ^ 2) 0 0 := by simpa using! (hasDerivAt_id' (0 : ℝ)).pow 2
  have h' : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 0 := by
    simpa using! (hasDerivAt_id' (0 : ℝ)).const_mul 2
  exact ((h.prodMk (h'.prodMk (hasDerivAt_const 0 (0 : ℝ)))).hasDerivWithinAt).derivWithin
    ((uniqueDiffOn_Ici _) _ self_mem_Ici)

def radius (r : ℝ) (k : ℕ) (_ : Option Bool) : ℝ := if k = 2 then r else 1

def M (r : ℝ) := highObserve (m := 2) coord x y (Ici 0) 0 (fun _ ↦ 1) (radius r) (fun _ ↦ 1)

theorem strict_iff (r : ℝ) : (M r).Inside 0 ↔ 2 < r := by
  rw [M, high_inside_reset_iff (by decide) reset run (uniqueDiffOn_Ici _) self_mem_Ici
    (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one)]
  constructor
  · intro h
    have he := h.2 2 le_rfl le_rfl (some false)
    norm_num [acceleration, radius, coord] at he
    exact he
  · intro hr
    constructor
    · intro i
      rw [rate_error]
      norm_num [radius, show ((0 : ℝ), 0, 0) = (0 : E) from rfl]
    · intro k hk hi
      obtain rfl := le_antisymm hi hk
      rintro (_ | _ | _) <;> norm_num [acceleration, radius, coord] <;> linarith

/-- Equality at the restart itself invalidates the strict interior test.
This is not a claim of a positive-delay first event. -/
theorem at_threshold :
    stateError x y 0 = 0 ∧ derivWithin (stateError x y) (Ici 0) 0 = 0 ∧
      (M 2).Hit 0 ∧ ¬ (M 2).Inside 0 ∧ (∀ r > 2, (M r).Inside 0) := by
  refine ⟨reset.zero_error, ?_, ?_, (strict_iff _).not.mpr (lt_irrefl _),
    fun r hr ↦ (strict_iff r).mpr hr⟩
  · rw [derivWithin_stateError run (uniqueDiffOn_Ici _) self_mem_Ici]
    norm_num [rate_error]
  · refine Or.inr (Or.inl ⟨2, by decide, le_rfl, some false, ?_⟩)
    norm_num [M, highObserve, acceleration, radius, coord]

namespace Switch

/-- A first-order plant with a continuous state and two different one-sided
velocities. The attempted extra constrained level depends on the command. -/
def z (t : ℝ) := 1 + min t (-2 * t)

def F (_ u : ℝ) := u

def α (_ : ℕ) := id (α := ℝ)

theorem old : IsSolutionOn (fun p ↦ F p.2 1) z (Iic 0) := by
  have eq : EqOn z (fun t ↦ 1 + t) (Iic 0) := by
    intro t ht
    exact congrArg (1 + ·) (min_eq_left (by linarith [show t ≤ 0 from ht]))
  intro t ht
  have hd : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id' t).const_add 1
  exact hd.hasDerivWithinAt.congr eq (eq ht)

theorem new : IsSolutionOn (fun p ↦ F p.2 (-2)) z (Ici 0) := by
  have eq : EqOn z (fun t ↦ 1 + -2 * t) (Ici 0) := by
    intro t ht
    exact congrArg (1 + ·) (min_eq_right (by linarith [show 0 ≤ t from ht]))
  intro t ht
  have hv : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
    simpa using! (hasDerivAt_id' t).const_mul (-2)
  have hd : HasDerivAt (fun s : ℝ ↦ 1 + -2 * s) (-2) t := hv.const_add 1
  exact hd.hasDerivWithinAt.congr eq (eq ht)

theorem broken_link :
    Continuous z ∧ z 0 = 1 ∧
    physicalLevel z α (Iic 0) 1 0 = 2 ∧ physicalLevel z α (Ici 0) 1 0 = -1 ∧
    ¬ LayerLink z α 2 (Iic 0) (Ici 0) 0 ∧ z 1 < 0 := by
  have hl : derivWithin z (Iic 0) 0 = 1 :=
    (old 0 self_mem_Iic).derivWithin (uniqueDiffOn_Iic _ _ self_mem_Iic)
  have hr : derivWithin z (Ici 0) 0 = -2 :=
    (new 0 self_mem_Ici).derivWithin (uniqueDiffOn_Ici _ _ self_mem_Ici)
  have hz : z 0 = 1 := by norm_num [z]
  have h₁ : physicalLevel z α (Iic 0) 1 0 = 2 := by norm_num [physicalLevel, hl, hz, α]
  have h₂ : physicalLevel z α (Ici 0) 1 0 = -1 := by norm_num [physicalLevel, hr, hz, α]
  refine ⟨?_, hz, h₁, h₂, ?_, by norm_num [z]⟩
  · unfold z
    fun_prop
  · intro link
    linarith [link 1 (by decide)]

theorem no_state_layers :
    ¬ ∃ ψ, StateLayers F id α 2 univ ψ := by
  rintro ⟨ψ, hψ⟩
  have hp := hψ.lower 0 (by decide) 1 (mem_univ _) 1
  have hn := hψ.lower 0 (by decide) 1 (mem_univ _) (-2)
  simp only [hψ.root, rate, fderiv_id, F, α, id_eq, ContinuousLinearMap.id_apply] at hp hn
  linarith

end Switch

end

end EventRestartTests
