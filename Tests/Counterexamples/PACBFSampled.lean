module

import Examples.PACBFSampledPaths
import Examples.PACBFSampledQP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Counterexample 130: two readings of activation at the same optimal sample

Both activations occur for the first time on the grid at index one, strictly
before the last feasible physical prefix. Applying the unique optimizer then
fails for *every* positive holding time. The row already fails between the
first two samples, so this does not refute a continuously enforced claim.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.PACBF Examples.PACBFSampled

namespace Counterexamples.PACBFSampled

noncomputable section

def envelope (t r : ℝ) : EReal :=
  ⨆ w : decisions S A D t (path t).2, (printed S A D O (path t) r w : EReal)

def executed (t : ℝ) := (point t (path t)).Active aux z₀

def saturated (t : ℝ) :=
  (point t (path t)).SupActive (decisions S A D t (path t).2) aux z₀

theorem executed_iff (t : ℝ) :
    executed t ↔ value S A D (path t) 4 (0, 0) = 0 := by
  have he : (point t (path t)).offset z₀.1 + z₀.2.1 * (point t (path t)).slope =
      value S A D (path t) 4 (0, 0) := by
    simp only [point, atPoint, z₀, value, zero_mul, add_zero]
  refine ⟨fun h ↦ he.symm.trans h.2.1, fun h ↦ ⟨?_, he.trans h, fun i ↦ Fin.elim0 i⟩⟩
  apply (feasible_iff _ _ _).mpr
  exact ⟨fun _ ↦ ⟨by simp [z₀], by simp [z₀]⟩, by norm_num [z₀], h.ge⟩

theorem saturated_iff (t : ℝ) : saturated t ↔ executed t ∧ envelope t 4 = 0 :=
  supActive_atPoint_iff S A D t (path t) box 0 cost aux z₀ O (by rw [expansion]; intro; rfl)

theorem initial_rows :
    value S A D (path 0) 4 (0, 0) = 1 ∧ envelope 0 4 = ((7 : ℝ) : EReal) := by
  refine ⟨by norm_num [held_value], ?_⟩
  rw [envelope, exact_sup _ _ _ (by norm_num [path])]
  norm_num [path]

theorem boundary_sup (r : ℝ) : envelope 1 r = 0 := by
  rw [envelope, exact_sup _ _ _ (by norm_num [path])]
  norm_num [path]

theorem positive_before {t : ℝ} (ht : t < 1) : 0 < envelope t 4 := by
  have hx : 0 < (path t).1.1 := pow_pos (sub_pos.mpr ht) 3
  rw [envelope, exact_sup _ _ _ hx.le, EReal.coe_pos]
  exact mul_pos (by positivity) hx

theorem both_at_one : executed 1 ∧ saturated 1 := by
  have he := (executed_iff 1).mpr (by norm_num [held_value])
  exact ⟨he, (saturated_iff 1).mpr ⟨he, boundary_sup 4⟩⟩

/-- Continuous time is different: even the equality at 1/4 is attained
by a feasible optimizer at that state, but the supremum is positive. -/
theorem continuous_hits :
    FirstActive executed (1 / 4) ∧ FirstActive saturated 1 ∧
      (point (1 / 4) (path (1 / 4))).IsOptimal z₀ ∧ ¬saturated (1 / 4) := by
  have first : FirstActive executed (1 / 4) := by
    simpa only [FirstActive, executed_iff] using first_row_zero
  have later : ∀ t, saturated t → 1 ≤ t := by
    intro t h
    exact le_of_not_gt fun ht ↦
      (positive_before ht).ne' ((saturated_iff t).mp h).2
  exact ⟨first, ⟨⟨zero_le_one, both_at_one.2⟩, fun t h ↦ later t h.2⟩,
    optimal_of_feasible first.1.2.1, fun h ↦ (by norm_num : (1 : ℝ) / 4 < 1).not_ge (later _ h)⟩

theorem first_samples :
    FirstSampleActive (fun j ↦ executed j) 1 ∧
    FirstSampleActive (fun j ↦ saturated j) 1 := by
  have h0 : ¬executed 0 := fun h ↦
    (one_ne_zero : (1 : ℝ) ≠ 0) (initial_rows.1.symm.trans ((executed_iff 0).mp h))
  rw [firstSampleActive_iff, firstSampleActive_iff]
  simp only [Nat.cast_one, Nat.lt_one_iff, Nat.cast_zero, forall_eq, both_at_one.1, both_at_one.2]
  exact ⟨⟨trivial, h0⟩, trivial, fun h ↦ h0 ((saturated_iff 0).mp h).1⟩

def Q (k : ℕ) := point k

def step : ℕ → State → Cmd → State → Prop := holdStep S A (fun j ↦ j)

/-- A fixed zero command gives the unique physical and auxiliary successor. -/
theorem step_iff (k : ℕ) (y : State) :
    step k (path k) z₀ y ↔ y = path (↑(k + 1 : ℕ)) := by
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  constructor
  · rintro ⟨p, ⟨he, hs⟩, rfl⟩
    exact held_unique hk hs he (right_mem_Icc.mpr (by simp))
  · rintro rfl
    exact ⟨path, ⟨rfl, IsSolutionOn.mono (T := Ici 0) held_solution
      (fun _ ht ↦ hk.trans ht.1)⟩, rfl⟩

theorem unique_samples :
    ∀ k : ℕ, k ≤ 1 → (Q k (path k)).IsOptimal z₀ ∧
      (∀ w, (Q k (path k)).IsOptimal w → w = z₀) := by
  intro k hk
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · simpa [Q, path] using And.intro optimal_zero unique_zero
  · simpa [Q, path] using And.intro optimal_one unique_one

theorem failed_after {d : ℝ} (hd : 1 < d) :
    ¬ (point d (path d)).IsFeasible := by
  rw [isFeasible_iff]
  exact not_or.mpr ⟨(unsafe_after hd).not_ge, (sub_pos.mpr hd).ne'⟩

/-- Shrinking the second sampling interval alone cannot repair this example. -/
theorem forced_failure {d : ℝ} (hd : 1 < d) (z : Cmd)
    (hz : (point 1 (path 1)).IsOptimal z) :
    (∃ p, IsHold S A 1 d (path 1) z.1 p) ∧
      ∀ p, IsHold S A 1 d (path 1) z.1 p → ¬(point d (p d)).IsFeasible := by
  have hu := (unique_samples 1 le_rfl).2 z
  have he : z = z₀ := hu (by simpa [Q] using hz)
  subst z
  refine ⟨⟨path, rfl, IsSolutionOn.mono (T := Ici 0) held_solution
    (fun _ ht ↦ zero_le_one.trans ht.1)⟩, ?_⟩
  intro p hp
  rw [held_unique zero_le_one hp.2 hp.1 (right_mem_Icc.mpr hd.le)]
  exact failed_after hd

theorem reaches_one : step 0 (path 0) z₀ (path 1) := by
  simpa using (step_iff 0 (path 1)).mpr (by simp)

theorem reaches_two : step 1 (path 1) z₀ (path 2) := by
  simpa using (step_iff 1 (path 2)).mpr (by norm_num)

/-- At the failed node even the best main row is strictly negative for r ≥ 0. -/
theorem failed_sup (r : ℝ) : envelope 2 r = ((-3 - r : ℝ) : EReal) := by
  rw [envelope, expansion]
  apply le_antisymm
  · apply iSup_le
    intro w
    apply EReal.coe_le_coe_iff.mpr
    rw [exact_value]
    have hu := ((decisions_iff _ _ _).mp w.property 0).2
    norm_num [path]
    linarith
  · have hw : (0 : W) ∈ decisions S A D 2 (path 2).2 := by
      rw [decisions_iff]
      intro i
      simp
    refine le_iSup_of_le ⟨_, hw⟩ (EReal.coe_le_coe_iff.mpr ?_)
    rw [exact_value]
    norm_num [path, sub_eq_add_neg]

theorem one_from_start : Program.Recursive Q step 1 0 (path 0) := by
  have h0 : (Q 0 (path 0)).IsOptimal z₀ ∧ ∀ w, (Q 0 (path 0)).IsOptimal w → w = z₀ := by
    simpa using unique_samples 0 (by decide)
  refine ⟨⟨_, h0.1⟩, ?_⟩
  intro w hw
  obtain rfl := h0.2 w hw
  refine ⟨⟨_, reaches_one⟩, ?_⟩
  intro y hy
  have he : y = path 1 := by simpa using (step_iff 0 y).mp (by simpa using hy)
  subst y
  exact ⟨z₀, by simpa using (unique_samples 1 le_rfl).1.1⟩

theorem no_next : ¬Program.Recursive Q step 1 1 (path 1) := by
  refine Program.not_recursive_one Q step (z := z₀) ?_ reaches_two ?_
  · simpa using (unique_samples 1 le_rfl).1
  · simpa [Q] using failed_after (d := 2) (by norm_num)

theorem no_two : ¬Program.Recursive Q step 2 0 (path 0) := by
  intro h
  have h0 : (Q 0 (path 0)).IsOptimal z₀ := by simpa using (unique_samples 0 (by decide)).1
  exact no_next ((h.2 z₀ h0).2 _ reaches_one)

theorem counterexample130 :
    IsBookPACBFWith S A D O 0 ∧ Regular S A D ∧ Signs D ∧
    (path 0).1 ∈ interior {x | 0 ≤ D.b x} ∧ path 0 ∈ safe S A D 0 ∧
    obj.Valid ∧ obj.CorrectScale box ∧ LastPrefix physical 3 3 ∧
    FirstSampleActive (fun j ↦ executed j) 1 ∧
    FirstSampleActive (fun j ↦ saturated j) 1 ∧ (1 : ℝ) < 3 ∧
    (∀ k : ℕ, k ≤ 1 → (Q k (path k)).IsOptimal z₀ ∧
      ∀ w, (Q k (path k)).IsOptimal w → w = z₀) ∧
    step 0 (path 0) z₀ (path 1) ∧ step 1 (path 1) z₀ (path 2) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, path t ∈ safe S A D t) ∧
    (∀ t ∈ Ioo (1 / 4 : ℝ) 1, value S A D (path t) 4 (0, 0) < 0) ∧
    Program.Recursive Q step 1 0 (path 0) ∧
    ¬(point 2 (path 2)).IsFeasible ∧ ¬Program.Recursive Q step 1 1 (path 1) ∧
    ¬Program.Recursive Q step 2 0 (path 0) :=
  ⟨printed_certificate, regular, signs, interior_start, initial, valid, scale, last_three,
    first_samples.1, first_samples.2, by norm_num, unique_samples, reaches_one, reaches_two,
    fun t ht ↦ (path_safe_iff t).mpr ht.2, fun _ ht ↦ held_row_negative ht,
    one_from_start, failed_after (by norm_num), no_next, no_two⟩

end

end Counterexamples.PACBFSampled
