module

import ILeanSafeAutonomyCBF.Synthesis.AdaptiveFeasibility
import ILeanSafeAutonomyCBF.Dynamics.ConstantInput
import all Tests.Counterexamples.PACBFContact
import all Tests.PACBFRemark
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A held scalar integrator with recursive feasibility

Use the order-one integrator from counterexample 119 with the extra
input box [0,1] and the normalized objective from the remark 6.3 test.
Every optimal hold is constant. Strictly positive initial data give
strict slack at every sample, even on nonuniform clocks.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.PACBF
open Counterexamples.PACBFContact (Z S A D regular signs admissible row)
open PACBFRemark (bounds obj Cmd)

namespace PACBFSampledHold

noncomputable section

abbrev State := ℝ × Z

def B : Design ℝ Z ℝ Unit D where
  order := by decide
  plant := S
  aux := A
  bounds := bounds
  error _ _ := 0
  rate _ := 1
  rate_pos _ := zero_lt_one
  objective := obj 1

theorem calibration (t : ℝ) : B.objective.Valid ∧
    B.objective.CorrectScale (B.bounds.atTime t).inputs := by
  have hb : (B.bounds.atTime t).inputs = Icc (0 : ℝ) 1 := by
    ext u
    exact ⟨fun h ↦ h (), fun h _ ↦ h⟩
  rw [hb]
  exact ⟨PACBFRemark.valid zero_lt_one, PACBFRemark.scale 1⟩

theorem safe_iff (t : ℝ) (y : State) : y ∈ safe S A D t ↔ 0 ≤ y.1 := by
  refine ⟨fun h ↦ h.1 0 Nat.one_pos, fun hx ↦ ⟨?_, ?_⟩⟩
  · intro j hj
    change j < 1 at hj
    obtain rfl : j = 0 := by omega
    exact hx
  · intro j hj
    change j + 1 < 1 at hj
    omega

def z : Cmd := ((0, 0), 1, 0)

theorem cost (t : ℝ) (y : State) (w : Cmd) :
    (B.point t y).cost w = (w.1.1 ^ 2 + (w.2.1 - 1) ^ 2) / 2 := by
  change (obj 1).normalized w.1.1 w.1.2 w.2.2 w.2.1 = _
  simp [obj, Objective.normalized, Real.norm_eq_abs]
  ring

theorem residual (t : ℝ) (y : State) :
    (B.point t y).offset z.1 + z.2.1 * (B.point t y).slope = y.1 := by
  change value S A D y 0 (0, 0) + 1 * y.1 = _
  rw [row]
  ring

theorem feasible (t : ℝ) (y : State) (hx : 0 ≤ y.1) : (B.point t y).Feasible z := by
  refine ⟨⟨admissible t y (by norm_num [z]), fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩,
    zero_le_one, ?_, fun i ↦ Fin.elim0 i⟩
  exact hx.trans (residual t y).ge

theorem optimal (t : ℝ) (y : State) (hx : 0 ≤ y.1) : (B.point t y).IsOptimal z := by
  refine ⟨feasible t y hx, fun w _ ↦ ?_⟩
  erw [cost t y z, cost t y w]
  norm_num [z]
  linarith [sq_nonneg w.1.1, sq_nonneg (w.2.1 - 1)]

theorem unique {t : ℝ} {y : State} (hx : 0 ≤ y.1) {w : Cmd}
    (hw : (B.point t y).IsOptimal w) : w = z := by
  have h := hw.2 z (feasible t y hx)
  rw [cost, cost] at h
  norm_num [z] at h
  have hu : w.1.1 ^ 2 = 0 := by linarith [sq_nonneg w.1.1, sq_nonneg (w.2.1 - 1)]
  have hr : (w.2.1 - 1) ^ 2 = 0 := by linarith [sq_nonneg (w.2.1 - 1)]
  exact Prod.ext (Prod.ext (sq_eq_zero_iff.mp hu) (Subsingleton.elim _ _))
    (Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp hr)) (Subsingleton.elim _ _))

theorem constant_hold (a d : ℝ) (y : State) : IsHold S A a d y z.1 (fun _ ↦ y) := by
  refine ⟨rfl, fun t _ ↦ ?_⟩
  change HasDerivWithinAt (fun _ ↦ y) ((0 : ℝ) + 0 + 0, (0 : Z) + 0) (Icc a d) t
  rw [zero_add, zero_add, zero_add]
  exact (hasDerivAt_const t y).hasDerivWithinAt

theorem constant_on {a d : ℝ} {y : State} {p : ℝ → State}
    (hp : IsHold S A a d y z.1 p) : EqOn p (fun _ ↦ y) (Icc a d) :=
  constantInput_unique hp.2 (constant_hold a d y).2 hp.1

/-- The passing set coincides with the entire closed interval for each
solution. In particular the actual half-open rows and closedness hold. -/
theorem execution {a d : ℝ} {y : State} (hx : 0 ≤ y.1) {p : ℝ → State}
    (hp : IsHold S A a d y z.1 p) :
    let ok := fun t ↦ z.1 ∈ inputs S A D (value S A D) t (p t) z.2.1 ∧
      z.1.1 ∈ (B.bounds.atTime t).inputs
    (∀ t ∈ Ico a d, ok t) ∧ IsClosed {t ∈ Icc a d | ok t} := by
  intro ok
  have hall (t : ℝ) (ht : t ∈ Icc a d) : ok t := by
    unfold ok
    rw [constant_on hp ht]
    refine ⟨⟨admissible t y (by norm_num [z]), ?_⟩, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
    simpa [row, z] using hx
  refine ⟨fun t ht ↦ hall t (Ico_subset_Icc_self ht), ?_⟩
  have he : {t ∈ Icc a d | ok t} = Icc a d :=
    Set.ext fun t ↦ ⟨fun h ↦ h.1, fun ht ↦ ⟨ht, hall t ht⟩⟩
  rw [he]
  exact isClosed_Icc

theorem recursive {τ : ℕ → ℝ} (ht : StrictMono τ) (N k : ℕ) (y : State) (hx : 0 ≤ y.1) :
    Program.Recursive (fun j ↦ B.point (τ j)) (holdStep S A τ) N k y := by
  refine B.recursive_of_holds ht (T := k + N) regular signs ?_ ?_ ?_ ?_ le_rfl
    ((safe_iff _ _).mpr hx) ⟨z, feasible _ _ hx⟩
  · intro j _ i hi
    change i + 1 < 1 at hi
    omega
  · intro j _ x hs _
    exact ⟨z, optimal _ _ ((safe_iff _ _).mp hs)⟩
  · intro j _ x hs w hw
    obtain rfl := unique ((safe_iff _ _).mp hs) hw
    exact ⟨_, constant_hold _ _ _⟩
  · intro j _ x hs w hw p hp
    obtain rfl := unique ((safe_iff _ _).mp hs) hw
    exact execution ((safe_iff _ _).mp hs) hp

/-- At a positive initial state neither activation predicate is needed. -/
example (N : ℕ) (y : State) (h : 0 < y.1) :
    Program.Recursive (fun j ↦ B.point j) (holdStep S A (fun j ↦ j)) N 0 y ∧
      ∀ t : ℝ, ¬(B.point t y).Active 0 z ∧
        ¬(B.point t y).SupActive (decisions (V := Z) S A D t y.2) 0 z := by
  refine ⟨recursive (τ := fun j ↦ j) Nat.strictMono_cast N 0 y h.le, fun t ↦ ?_⟩
  have hn : ¬(B.point t y).Active 0 z :=
    fun ha ↦ (ne_of_gt h) ((residual t y).symm.trans ha.2.1)
  exact ⟨hn, fun hs ↦ hn (hs.active (fun _ hw ↦ hw.1))⟩

end

end PACBFSampledHold
