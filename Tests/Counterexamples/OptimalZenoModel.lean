module

import all Tests.Counterexamples.AccumulatingSchedule
import ILeanSafeAutonomyCBF.EventDriven.Program
import ILeanSafeAutonomyCBF.EventDriven.Reset
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The clock and varying-gain model of counterexample 154

On each hold the model gain is a fixed function of state. It is changed
between holds, in addition to the prescribed cumulative drift correction.
The CLF will use the Euclidean norm on the two-dimensional state space.
-/

open Set Filter SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven SafeAutonomyCBF.SampledData
open scoped Topology

namespace Counterexamples.OptimalZeno

noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 2)
abbrev τ := AccumulatingSchedule.clock
abbrev a (n : ℕ) := τ.tick n

def gap (n : ℕ) := (1 - a n) / 2
def seg (n : ℕ) := Icc (a n) (a (n + 1))

theorem first_zero : a 0 = 0 := AccumulatingSchedule.start

theorem tick_bounds (n : ℕ) : 0 ≤ a n ∧ a n < 1 :=
  ⟨first_zero ▸ τ.strict.monotone (Nat.zero_le n), AccumulatingSchedule.below n⟩

theorem gap_bounds (n : ℕ) : 0 < gap n ∧ gap n ≤ 1 / 2 := by
  obtain ⟨h₀, h₁⟩ := tick_bounds n
  unfold gap
  constructor <;> linarith

theorem next (n : ℕ) : a (n + 1) = a n + gap n := by
  simp only [gap, a, τ, AccumulatingSchedule.clock, pow_succ]
  ring

def σ (n : ℕ) : ℝ := if n % 4 = 0 ∨ n % 4 = 3 then 1 else -1
def c (n : ℕ) : ℝ := if n % 4 = 1 ∨ n % 4 = 2 then 1 else 0

theorem sign_cases (n : ℕ) : σ n = 1 ∨ σ n = -1 := by
  unfold σ
  split <;> simp

theorem sign_abs (n : ℕ) : |σ n| = 1 := by
  rcases sign_cases n with h | h <;> simp [h]

theorem c_bounds (n : ℕ) : 0 ≤ c n ∧ c n ≤ 1 := by
  unfold c
  split <;> norm_num

/-- The second difference of the drift is exactly the next innovation. -/
theorem periodic_step (n : ℕ) : c (n + 2) - c (n + 1) =
    c (n + 1) - c n + σ (n + 1) := by
  have h : (n % 4 = 0 ∧ (n + 1) % 4 = 1 ∧ (n + 2) % 4 = 2) ∨
      (n % 4 = 1 ∧ (n + 1) % 4 = 2 ∧ (n + 2) % 4 = 3) ∨
      (n % 4 = 2 ∧ (n + 1) % 4 = 3 ∧ (n + 2) % 4 = 0) ∨
      (n % 4 = 3 ∧ (n + 1) % 4 = 0 ∧ (n + 2) % 4 = 1) := by omega
  rcases h with ⟨h₀, h₁, h₂⟩ | ⟨h₀, h₁, h₂⟩ | ⟨h₀, h₁, h₂⟩ | ⟨h₀, h₁, h₂⟩ <;>
    norm_num [c, σ, h₀, h₁, h₂]

def vec (s t : ℝ) : E := WithLp.toLp 2 ![s, t]
def coord (i : Fin 2) : E →L[ℝ] ℝ := EuclideanSpace.proj i
def box := InputBox.scalar 1 2
def D : Set E := {z | z 1 ∈ Icc (0 : ℝ) 1}

theorem ext₂ {z w : E} (h₀ : z 0 = w 0) (h₁ : z 1 = w 1) : z = w := by
  ext i
  fin_cases i
  · exact h₀
  · exact h₁

@[simp] theorem vec₀ (s t : ℝ) : vec s t 0 = s := rfl
@[simp] theorem vec₁ (s t : ℝ) : vec s t 1 = t := rfl

def plant : ControlAffineSystem E ℝ where
  f _ := 0
  g _ := (ContinuousLinearMap.id ℝ ℝ).smulRight (vec 4 1)
  inputs := box.inputs
  closed_inputs := box.isClosed_inputs
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def gain (n : ℕ) (t : ℝ) := 4 - c n - σ n * (1 + t - a (n + 1))

theorem gain_ge (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 1 ≤ gain n t := by
  obtain ⟨h, h'⟩ := tick_bounds (n + 1)
  have hc := (c_bounds n).2
  unfold gain
  rcases sign_cases n with hs | hs <;> rw [hs] <;> linarith [ht.1, ht.2]

def model (n : ℕ) : ControlAffineSystem E ℝ where
  f _ := vec (c n) 0
  g z := (ContinuousLinearMap.id ℝ ℝ).smulRight (vec (gain n (z 1)) 1)
  inputs := box.inputs
  closed_inputs := box.isClosed_inputs
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := by
    have h : ContDiff ℝ 1 (fun z : E ↦ vec (gain n (z 1)) 1) := by
      rw [contDiff_piLp]
      intro i
      fin_cases i
      · change ContDiff ℝ 1 (fun z : E ↦ 4 - c n - σ n * (1 + coord 1 z - a (n + 1)))
        fun_prop
      · exact contDiff_const
    let L := ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ E (ContinuousLinearMap.id ℝ ℝ)
    exact (L.contDiff.comp h).locallyLipschitz

theorem plant_one (z : E) : field plant z 1 = vec 4 1 := by
  change (0 : E) + (1 : ℝ) • vec 4 1 = _
  rw [zero_add, one_smul]

theorem model_one (n : ℕ) (z : E) :
    field (model n) z 1 = vec (4 - σ n * (1 + z 1 - a (n + 1))) 1 := by
  change vec (c n) 0 + (1 : ℝ) • vec (gain n (z 1)) 1 = _
  rw [one_smul]
  apply ext₂
  · change c n + gain n (z 1) = _
    rw [gain, vec₀]
    ring
  · exact zero_add _

theorem coordinates (n : ℕ) :
    CoordinatesMatch (field plant) (model n) coord univ D (fun _ ↦ 1) := by
  refine ⟨⟨inferInstance, inferInstance, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro z w h
    exact ext₂ (congrFun h 0) (congrFun h 1)
  · intro w
    exact ⟨WithLp.toLp 2 w, rfl⟩
  · intro i
    refine hasInputDegreeOn_field_iff.mpr (hasRelativeDegreeOn_one_iff.mpr
      ⟨univ_nonempty, fun z _ ↦ (coord i).differentiableAt, ?_⟩)
    intro z _ h
    rw [lieG, (coord i).hasFDerivAt.fderiv] at h
    have he := DFunLike.congr_fun h 1
    change ((1 : ℝ) • vec 4 1) i = 0 at he
    rw [one_smul] at he
    fin_cases i
    · exact (by norm_num : (4 : ℝ) ≠ 0) he
    · exact one_ne_zero he
  · intro i
    refine hasRelativeDegreeOn_one_iff.mpr
      ⟨⟨0, le_rfl, zero_le_one⟩, fun z _ ↦ (coord i).differentiableAt, ?_⟩
    intro z hz h
    rw [lieG, (coord i).hasFDerivAt.fderiv] at h
    have he := DFunLike.congr_fun h 1
    change ((1 : ℝ) • vec (gain n (z 1)) 1) i = 0 at he
    rw [one_smul] at he
    fin_cases i
    · exact (one_pos.trans_le (gain_ge n hz)).ne' he
    · exact one_ne_zero he

def x (t : ℝ) := vec (4 * t) t

def C (n : ℕ) : Cell E (Fin 2) :=
  ⟨coord, D, x (a n), fun _ ↦ 4, fun _ ↦ 1, fun _ ↦ 4, coord 1⟩

def R : Envelope Unit := ⟨0, 0, -1, fun _ ↦ 1, fun _ ↦ 1⟩
def dir (_ : Unit) : ℝ := 1

theorem applied (u : Unit → ℝ) : command dir u = u () := by simp [command, dir]

end

end Counterexamples.OptimalZeno
