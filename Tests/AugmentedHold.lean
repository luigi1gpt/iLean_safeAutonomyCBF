module

import ILeanSafeAutonomyCBF.Learning.AugmentedHold
import all Tests.Counterexamples.AugmentedHold
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Two moving optimal holds with separate physical and learned certificates

Reuse the integrator and both gains from the long-hold obstruction.
Starting at 0.08 with a 0.02 second period leaves one unit of slack in
each hard row. The second reserve is tight. A third optimal hold exists
and stays safe, even though its two held rows turn negative.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.Learning SafeAutonomyCBF.SampledData
open AugmentedHoldCounterexample
  (S C O regular core screened tick physical learned static_witness point ode decision optimal)

namespace AugmentedHoldTests

noncomputable section

private theorem period_pos : (0 : ℝ) < 0.02 := by norm_num

def A : Online Unit ℝ ℝ Unit := { O 0.08 0.02 period_pos with steps := 2 }

def r : Trial ℝ ℝ where
  x t := 0.08 - t
  z i := decision (0.08 - A.τ.tick i)

theorem clock (i : ℕ) : A.τ.tick i = (i : ℝ) * 0.02 :=
  tick 0.08 0.02 period_pos i

theorem moving : StrictAnti r.x := by
  intro a b h
  change (0.08 : ℝ) - b < 0.08 - a
  linarith

theorem samples :
    r.x (A.τ.tick 0) = 0.08 ∧ r.x (A.τ.tick 1) = 0.06 ∧ r.x (A.τ.tick 2) = 0.04 ∧
    r.z 0 = (-1, 6) ∧ r.z 1 = (-1, 3) ∧ r.z 2 = (-1, 1) := by
  norm_num [r, clock, decision]

theorem state_bound (i : ℕ) (hi : i ≤ 2) : 0.04 ≤ r.x (A.τ.tick i) := by
  change 0.04 ≤ 0.08 - A.τ.tick i
  rw [clock]
  linarith [show (i : ℝ) ≤ 2 by exact_mod_cast hi]

/-- The decisions at the two updates and at the endpoint are uniquely optimal. -/
theorem minimizers (i : ℕ) (hi : i ≤ 2) (z : ℝ × ℝ) :
    (A.augmented () C (A.τ.tick i, r.x (A.τ.tick i))).IsOptimal z ↔ z = r.z i := by
  exact optimal 0.08 0.02 period_pos (A.τ.tick i) _ (state_bound i hi) z

theorem window {n : ℕ} (hn : n ≤ 3) : A.Window () (some C) A.initial r n :=
  ⟨samples.1, fun i hi ↦ (minimizers i (by omega) _).mpr rfl,
    fun i _ ↦ ode 0.08 (A.τ.tick i) (A.τ.tick (i + 1))⟩

def residual (t : ℝ) : ℝ := 1 - 25 * t

theorem physical_trace (i : ℕ) (j : Unit) :
    (fun t ↦ A.value () j (t, r.x t) (r.z i).1) = residual := by
  cases j
  funext t
  change (O 0.08 0.02 period_pos).value () () (t, 0.08 - t) (-1) = 1 - 25 * t
  rw [physical]
  ring

theorem learned_trace (i : ℕ) (j : Unit) :
    (fun t ↦ A.S.autonomousValue (C.H j) (C.gain j) (C.order j) (r.x t) (r.z i).1) =
      residual := by
  cases j
  funext t
  change S.autonomousValue (C.H ()) (C.gain ()) (C.order ()) (0.08 - t) (-1) = 1 - 25 * t
  rw [learned]
  ring

/-- The two starting reserves are 1 and 1/2. Each hold consumes exactly 1/2. -/
theorem reserves :
    residual (A.τ.tick 0) = 1 ∧ residual (A.τ.tick 1) = 1 / 2 ∧
    residual (A.τ.tick 2) = 0 ∧ residual (A.τ.tick 3) = -1 / 2 := by
  norm_num [residual, clock]

/-- Unit speed and sensitivity 25 give the reserve 25 × 0.02 for both rows.
The same estimate works for every translate lying above the explicit trace. -/
theorem translated (i : ℕ) (hi : i < 2) (s : ℝ) (hs : 0.08 ≤ s) :
    A.HoldMargins () C i (fun t ↦ s - t) (-1) := by
  have hd : A.τ.tick (i + 1) ≤ 0.04 := by
    rw [clock, Nat.cast_succ]
    linarith [show (i : ℝ) ≤ 1 by exact_mod_cast (show i ≤ 1 by omega)]
  have dist_eq (t : ℝ) (ht : A.τ.tick i ≤ t) :
      dist (s - t) (s - A.τ.tick i) = t - A.τ.tick i := by
    rw [Real.dist_eq, abs_of_nonpos (by linarith : s - t - (s - A.τ.tick i) ≤ 0)]
    ring
  have hm : HasHoldMargin (A.τ.tick i) (A.τ.tick (i + 1)) (fun t ↦ -1 + 25 * (s - t)) := by
    refine Online.holdMargin_of_speed (x := fun t ↦ s - t) (row := fun _ y ↦ -1 + 25 * y)
      (A := 0) (B := 25) (V := 1) le_rfl (by norm_num) zero_le_one ?_ ?_ ?_
    · intro t ht
      rw [dist_eq t ht.1, one_mul]
    · intro t ht
      rw [dist_eq t ht.1]
      linarith
    · linarith
  constructor
  · rintro ⟨⟩
    change HasHoldMargin _ _ (fun t ↦ (O 0.08 0.02 period_pos).value () () (t, s - t) (-1))
    simp_rw [physical]
    exact hm
  · rintro ⟨⟩
    change HasHoldMargin _ _
      (fun t ↦ S.autonomousValue (C.H ()) (C.gain ()) (C.order ()) (s - t) (-1))
    simp_rw [learned]
    exact hm

theorem margins (i : ℕ) (hi : i < A.steps) : A.HoldMargins () C i r.x (r.z i).1 :=
  translated i hi 0.08 le_rfl

theorem margin_iff (i : ℕ) :
    HasHoldMargin (A.τ.tick i) (A.τ.tick (i + 1)) residual ↔ i < 2 := by
  constructor
  · intro h
    have hs := h.nonneg (right_mem_Icc.mpr (A.τ.strict (Nat.lt_succ_self i)).le)
    rw [residual, clock, Nat.cast_succ] at hs
    by_contra hn
    have hi : (2 : ℝ) ≤ i := by exact_mod_cast Nat.le_of_not_lt hn
    linarith
  · intro hi
    rw [← physical_trace i ()]
    exact (margins i hi).physical ()

theorem regular_trial (q : Trial ℝ ℝ) : A.Regular () q where
  scale := fun _ _ _ ↦ (by norm_num : (0 : ℝ) ≤ 25)
  diff := by
    intro j i hi _ _
    change i < 1 at hi
    obtain rfl : i = 0 := by omega
    exact differentiableAt_snd
  lower := by
    intro j i hi
    change i + 1 < 1 at hi
    omega

theorem common : A.CoreWitness () C :=
  fun i _ y hy ↦ ⟨0, static_witness 0.08 0.02 period_pos (A.τ.tick i) y hy⟩

/-- Exercise the single-step result independently of the full-horizon certificate. -/
theorem successor (i : ℕ) (hi : i < A.steps) :
    r.x (A.τ.tick (i + 1)) ∈ C.core A.S ∧
    (A.augmented () C (A.τ.tick (i + 1), r.x (A.τ.tick (i + 1)))).IsFeasible := by
  have h : A.Window () (some C) A.initial r A.steps := window (by decide)
  have hu := (Online.augmented_feasible_iff.mp (h.optimal i hi).1).2.1
  refine (margins i hi).next hi (by norm_num [clock]) ?_ regular hu (h.ode i hi) common
  apply (core _).mpr
  linarith [state_bound i hi.le]

theorem certified : A.AugmentedSafety () C r := by
  have h : A.Window () (some C) A.initial r A.steps := window (by decide)
  exact h.certify (by norm_num [clock]) (screened period_pos (by norm_num : (0 : ℝ) ≤ 0.08))
    ((core 0.08).mpr (by norm_num)) regular (regular_trial r) margins common
    isCompact_Icc (continuous_id.pow 2)

/-- Extract both continuous invariants and the new common decision at the last tick. -/
theorem checked :
    A.Safe r ∧ (∀ t ∈ Icc (A.τ.tick 0) (A.τ.tick 2), r.x t ∈ C.core A.S) ∧
    (∀ i ≤ 2, (A.augmented () C (A.τ.tick i, r.x (A.τ.tick i))).IsFeasible) ∧
    (A.augmented () C (A.τ.tick 2, r.x (A.τ.tick 2))).HasOptimum :=
  ⟨certified.safe, certified.core, certified.feasible, certified.optimum 2 le_rfl⟩

/-- A time-dependent tube, including all starting points at or above 0.08. -/
def D (i : ℕ) : Set ℝ := Ici (0.08 - A.τ.tick i)

theorem advance : A.SafeAdvance () C D := by
  intro i hi y hy _ z hz
  change i < 2 at hi
  change 0.08 - A.τ.tick i ≤ y at hy
  have ht : A.τ.tick i ≤ 0.02 := by
    rw [clock]
    linarith [show (i : ℝ) ≤ 1 by exact_mod_cast (show i ≤ 1 by omega)]
  have he := (optimal 0.08 0.02 period_pos (A.τ.tick i) y (by linarith) z).mp hz
  subst z
  refine ⟨(fun t ↦ y + A.τ.tick i - t), add_sub_cancel_right _ _, ode _ _ _,
    translated i hi (y + A.τ.tick i) (by linarith), ?_⟩
  change 0.08 - A.τ.tick (i + 1) ≤ y + A.τ.tick i - A.τ.tick (i + 1)
  linarith

/-- Reconstruct the horizon from the tube without supplying an existing window. -/
theorem reconstruct :
    ∃ q, A.Window () (some C) A.initial q A.steps ∧ A.AugmentedSafety () C q := by
  have hd : A.initial ∈ D 0 := by
    change (0.08 : ℝ) - A.τ.tick 0 ≤ 0.08
    norm_num [clock]
  exact Online.exists_augmented_safe (O := A) (D := D) (by norm_num [clock])
    (screened period_pos (by norm_num : (0 : ℝ) ≤ 0.08)) ((core 0.08).mpr (by norm_num))
    regular hd common isCompact_Icc (continuous_id.pow 2) advance (fun q _ ↦ regular_trial q)

/-- Strict failure of both held rows after the start of the third period. -/
theorem third_rows (t : ℝ) (ht : t ∈ Ioc (A.τ.tick 2) (A.τ.tick 3)) :
    A.value () () (t, r.x t) (r.z 2).1 < 0 ∧
      A.S.autonomousValue (C.H ()) (C.gain ()) (C.order ()) (r.x t) (r.z 2).1 < 0 := by
  have hlt := ht.1
  rw [clock] at hlt
  have hn : residual t < 0 := by
    unfold residual
    norm_num at hlt
    linarith
  exact ⟨(congrFun (physical_trace 2 ()) t).trans_lt hn,
    (congrFun (learned_trace 2 ()) t).trans_lt hn⟩

/-- Loss of a sufficient reserve is distinct from infeasibility or unsafe motion. -/
theorem third :
    A.Window () (some C) A.initial r 3 ∧ ¬ A.HoldMargins () C 2 r.x (r.z 2).1 ∧
    ∀ t ∈ Icc (A.τ.tick 2) (A.τ.tick 3),
      0 < r.x t ∧ (A.augmented () C (t, r.x t)).IsFeasible := by
  refine ⟨window le_rfl, ?_, ?_⟩
  · intro h
    have hm := h.learned ()
    rw [learned_trace, margin_iff] at hm
    exact (Nat.lt_irrefl _ hm).elim
  · intro t ht
    have hx : 0 < r.x t := by
      change 0 < 0.08 - t
      have hu := ht.2
      rw [clock] at hu
      norm_num at hu
      linarith
    exact ⟨hx, (point 0.08 0.02 period_pos t (r.x t)).mpr (by linarith)⟩

end
end AugmentedHoldTests
