module

import ILeanSafeAutonomyCBF
import all IntegralDemo.MultiAgent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Two ways to restart the seventh event

A zero reference on a scalar ramp, then a two-neighbour convoy with
one physical command. Change the sign guards without losing either
pair's certified safety inequality.
-/

open Set Filter SafeAutonomyCBF SafeAutonomyCBF.EventDriven
open SafeAutonomyCBF.ModelMatching IntegralDemo.MultiAgent

namespace IntegralDemo.SignPolicies

noncomputable section

def ramp (j : Bool) (t : ℝ) : ℝ := if j then 1 else t - 1
def active : Set Bool := {j | j = true}

theorem no_switch (t : ℝ) : ¬ switches (watchCols active ramp) 1 t := by
  rintro ⟨⟨j, hj⟩, h⟩
  change j = true at hj
  subst j
  exact h rfl

theorem recovery :
    FirstAfter (SignEvent.Changed (SignBand.signal 1 (ramp false) 1) 1) 1 2 ∧
    SignBand.signal 1 (ramp false) 2 = ramp false := by
  have small : |ramp false 1| < 1 := by norm_num [ramp]
  have cont : ContinuousOn (ramp false) (Icc 1 2) :=
    (continuous_id.sub continuous_const).continuousOn
  have h : FirstAfter (SignEvent.Changed (SignBand.signal 1 (ramp false) 1) 1) 1 2 := by
    apply (SignBand.first_edge small cont).mpr
    refine ⟨one_lt_two, by norm_num [ramp], ?_⟩
    intro t ht
    apply ne_of_lt
    change |t - 1| < 1
    rw [abs_of_pos (sub_pos.mpr ht.1)]
    linarith [ht.2]
  exact ⟨h, SignBand.restart small cont h rfl⟩

theorem divergence : Tendsto (fun n ↦ ∑ _ ∈ Finset.range n, (1 : ℝ) / 2 / 1) atTop atTop := by
  simpa using (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
    (show (0 : ℝ) < 1 / 2 by norm_num)

/-- Vary the watched family. At the initial hold only physical faces matter. -/
def keep (n : ℕ) : Set (Bool × Unit) := {ij | n ≠ 0 ∧ ij.1 = true}

theorem clock {J : Type} (n : ℕ) {w : J → ℝ → ℝ}
    (hn : ∀ t, ¬ switches w (τ.tick n) t) :
    FirstAfter (seven (car n) (other n) w (τ.tick n)) (τ.tick n) (τ.tick (n + 1)) := by
  have eq : seven (car n) (other n) w (τ.tick n) =
      seven (car n) (other n) (coeff n) (τ.tick n) := by
    funext t
    have h : ¬ switches (coeff n) (τ.tick n) t := no_sign n t
    simp [seven, race, hn, h]
  rw [eq]
  exact seven_first n

theorem selected :
    τ.Covers (Ici (τ.tick 0)) ∧ ∀ t ∈ Ici (τ.tick 0), ∀ i, 0 ≤ gap (pair i t) := by
  refine selected_low (τ := τ) (x := id) (y := fun i t ↦ (pair i t).2)
    (F := fun i ↦ field (S i)) (g := fun _ ↦ gap) (u := fun _ ↦ 1)
    (ego := car) (peers := other) (margin := fun _ ↦ 1 / 2) (speed := fun _ ↦ 1)
    piece (fun _ _ ↦ cmd) split_monitor ego_dwell peer_dwell
    (fun _ ↦ by norm_num) (fun _ ↦ zero_lt_one) divergence initial keep ?_ ?_
  · intro n
    exact ⟨fun j ↦ (column_dwell n).continuous j.val,
      fun j ↦ (column_dwell n).margin j.val, fun j ↦ (column_dwell n).growth j.val⟩
  · intro n
    apply clock
    rintro t ⟨j, h⟩
    exact no_sign n t ⟨j.val, h⟩

/-- The physical columns equal one, so a band of width two keeps the
protected mode active even at the competing neighbour's first contact. -/
theorem protected_convoy :
    τ.Covers (Ici (τ.tick 0)) ∧ ∀ t ∈ Ici (τ.tick 0), ∀ i, 0 ≤ gap (pair i t) := by
  refine band_low (τ := τ) (x := id) (y := fun i t ↦ (pair i t).2)
    (F := fun i ↦ field (S i)) (g := fun _ ↦ gap) (u := fun _ ↦ 1)
    (ego := car) (peers := other) (margin := fun _ ↦ 1 / 2) (speed := fun _ ↦ 1)
    piece (fun _ _ ↦ cmd) split_monitor ego_dwell peer_dwell
    (fun _ ↦ by norm_num) (fun _ ↦ zero_lt_one) divergence initial (fun _ ↦ 2)
    (fun _ ↦ by norm_num) (fun n i j ↦ (column_dwell n).continuous (i, j))
    ?_ (fun n i j ↦ (column_dwell n).growth (i, j)) ?_
  · intro n i j _
    change (1 : ℝ) / 2 ≤ 2 - |(piece n i).egoColumn j (τ.tick n)|
    rw [col_value]
    norm_num
  · intro n
    apply clock
    rintro t ⟨j, h⟩
    apply h
    change Real.sign (SignBand.signal 2 ((piece n j.1).egoColumn j.2) (τ.tick n) t) =
      Real.sign (SignBand.signal 2 ((piece n j.1).egoColumn j.2) (τ.tick n) (τ.tick n))
    simp [SignBand.signal, col_value]

end

end IntegralDemo.SignPolicies
