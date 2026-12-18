module

import Examples.ACCResistance
import all Tests.Counterexamples.ACCCandidate
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Example 4.4: one braking feedback, two tests on a one-second horizon

From the very same initial state as counterexample 66, the feedback
u = Fᵣ(v) − 2 preserves all the required rows. A second trajectory starts
above the proposed speed limit and satisfies the hard rows throughout.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open Examples.ACC (gap rel output)
open Examples.ACCResistance
open ACCCandidate (car candidate_row aux_row φ hat aux path)

namespace ACCBraking

noncomputable section

def brake (p : ℝ × ℝ × ℝ) : ℝ := car.movingResistance p.2.1 - 2

def run (v z t : ℝ) : ℝ × ℝ := (v - 2 * t, z + (1 - v) * t + t ^ 2)

theorem feedback_regular : LocallyLipschitz brake := by
  apply ContDiff.locallyLipschitz (𝕂 := ℝ)
  unfold brake Model.movingResistance
  fun_prop

theorem solution (v z : ℝ) : IsSolutionOn (car.system.closedLoop brake) (run v z) (Icc 0 1) := by
  intro t _
  have ht := hasDerivAt_id' t
  have hv := (ht.const_mul 2).const_sub v
  have hz := ((ht.const_mul (1 - v)).const_add z).add (ht.mul ht)
  have h : car.system.closedLoop brake (t, run v z t) = (-2, 1 - (v - 2 * t)) := by
    simp [closedLoop, Model.system, brake, run, rel, car]
    ring
  rw [h]
  convert! (hv.prodMk hz).hasDerivWithinAt using 1
  · funext s
    simp [run, sq]
  · ext <;> dsimp <;> ring

variable {x : ℝ × ℝ} {t : ℝ}

theorem bounded (hv : x.1 ∈ Icc (6 : ℝ) 10) :
    brake (t, x) ∈ car.system.inputs ∧
    brake (t, x) = car.resistance x.1 - 2 ∧
    car.acceleration x.1 (brake (t, x)) = -2 := by
  have hp : 0 < x.1 := by linarith [hv.1]
  refine ⟨?_, by unfold brake; rw [car.moving_eq hp], ?_⟩
  · change car.lower ≤ brake (t, x) ∧ brake (t, x) ≤ car.upper
    norm_num [Model.lower, Model.upper, brake, Model.movingResistance, car]
    constructor <;> nlinarith [hv.1, hv.2]
  · simp [Model.acceleration, brake, car.moving_eq hp, show car.mass = 1 from rfl]

theorem row (hv : x.1 ∈ Icc (6 : ℝ) 10) :
    car.system.hocbfValue (output car.l₀) (gains 1 1) 2 (t, x) (brake (t, x)) = hat x - 2 := by
  have hp : 0 < x.1 := by linarith [hv.1]
  rw [(car.values 1 1 t hp _).1, (bounded hv).2.1]
  unfold Model.cap hat
  rw [show car.mass = 1 from rfl]
  ring

theorem region (hv : x.1 ∈ Icc (6 : ℝ) 10) (hh : 2 ≤ hat x) :
    x ∈ car.system.hocbfRegion (output car.l₀) (gains 1 1) 2 t := by
  rw [car.region_iff]
  unfold hat rel at hh
  unfold rel
  rw [show car.vp = 1 from rfl] at hh ⊢
  constructor <;> linarith [hv.1]

theorem legal (hv : x.1 ∈ Icc (6 : ℝ) 10) (hh : 2 ≤ hat x) :
    brake (t, x) ∈ car.system.hocbfInputs (output car.l₀) (gains 1 1) 2 (t, x) ∩
      car.system.bookInputs (output car.l₀) (gains 1 1) 2 (t, x) := by
  rw [car.inputs_eq 1 1 t (by linarith [hv.1]), inter_self]
  exact ⟨(bounded hv).1, by rw [row hv]; exact sub_nonneg.mpr hh⟩

/-- All the hard constraints concern one physical input at the same state. -/
structure Passes (t : ℝ) (x : ℝ × ℝ) : Prop where
  positive : 0 < x.1
  literal : brake (t, x) = car.resistance x.1 - 2
  acceleration : car.acceleration x.1 (brake (t, x)) = -2
  levels : x ∈ car.system.hocbfRegion (output car.l₀) (gains 1 1) 2 t
  high : brake (t, x) ∈ car.system.hocbfInputs (output car.l₀) (gains 1 1) 2 (t, x)
  printed : brake (t, x) ∈ car.system.bookInputs (output car.l₀) (gains 1 1) 2 (t, x)
  reduced : 0 ≤ hat x
  auxiliary : brake (t, x) ∈ car.system.safeInputs aux (fun s ↦ 2 * s) x
  candidate : brake (t, x) ∈ car.system.safeInputs φ id x

theorem passes (hv : x.1 ∈ Icc (6 : ℝ) 10) (hh : 2 ≤ hat x)
    (hr : 0 ≤ hat x - 2 + φ x) : Passes t x := by
  obtain ⟨ha, hu, he⟩ := bounded (t := t) hv
  obtain ⟨hp, hq⟩ := legal (t := t) hv hh
  refine ⟨by linarith [hv.1], hu, he, region hv hh, hp, hq, zero_le_two.trans hh,
    ⟨ha, ?_⟩, ⟨ha, ?_⟩⟩
  · rw [aux_row, brake]
    linarith
  · rw [candidate_row, brake]
    unfold φ
    linarith [hv.2]

/-- Same initial data as counterexample 66, different control. -/
theorem same_start :
    run 8 16 0 = path 0 ∧ LocallyLipschitz brake ∧
    IsSolutionOn (car.system.closedLoop brake) (run 8 16) (Icc 0 1) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, Passes t (run 8 16 t) ∧
      (run 8 16 t).1 < 9 ∧ 0 < φ (run 8 16 t) ∧
      1 ≤ car.system.hocbfValue (output car.l₀) (gains 1 1) 2 (t, run 8 16 t)
        (brake (t, run 8 16 t)) := by
  refine ⟨by norm_num [path, run], feedback_regular, solution 8 16, ?_⟩
  intro t ht
  have hv : (run 8 16 t).1 ∈ Icc (6 : ℝ) 10 := by
    dsimp [run]
    constructor <;> linarith [ht.1, ht.2]
  have hh : 3 ≤ hat (run 8 16 t) := by
    dsimp [hat, run, rel, gap, car]
    nlinarith [ht.2, sq_nonneg (t - 1)]
  have hφ : 0 < φ (run 8 16 t) := by
    dsimp [φ, run]
    linarith [ht.1]
  refine ⟨passes hv (by linarith) (by linarith), ?_, hφ, ?_⟩
  · dsimp [run]; linarith [ht.1]
  · rw [row hv]; linarith

/-- Even on a full interval the cap is not necessary for feasibility of the
original rows. The candidate row can hold when the candidate starts negative. -/
theorem above_cap :
    IsSolutionOn (car.system.closedLoop brake) (run 10 21) (Icc 0 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, Passes t (run 10 21 t)) ∧
    ∀ t ∈ Ico (0 : ℝ) (1 / 2), 9 < (run 10 21 t).1 ∧ φ (run 10 21 t) < 0 := by
  refine ⟨solution 10 21, ?_, ?_⟩
  · intro t ht
    apply passes
    · dsimp [run]
      constructor <;> linarith [ht.1, ht.2]
    · dsimp [hat, run, rel, gap, car]
      nlinarith [ht.2, sq_nonneg (t - 1)]
    · dsimp [hat, run, rel, gap, car, φ]
      nlinarith [ht.2, sq_nonneg (t - 1)]
  · intro t ht
    dsimp [run, φ]
    constructor <;> linarith [ht.2]

end

end ACCBraking
