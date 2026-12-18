module

import all Tests.Counterexamples.HighOrderPlant
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.NormNum

/-! # Restricting the candidate in counterexample 65

The original candidate is y + 2. A jointly C¹ perturbation agrees with
it on y ≥ 0 and depends on the input on y < 0. The global equality in
the state branch of IsCandidateOn detects this change even on y > 0.
-/

open Set HighOrderPlant

namespace Counterexamples.RestrictedCandidate

noncomputable section

def D : Set State := {z | 0 ≤ z.2}

def Dpos : Set State := {z | 0 < z.2}

theorem nonempty : D.Nonempty := ⟨(0, 0), show (0 : ℝ) ≤ 0 from le_rfl⟩

theorem pos_nonempty : Dpos.Nonempty := ⟨(0, 1), show (0 : ℝ) < 1 from zero_lt_one⟩

theorem pos_subset : Dpos ⊆ D := fun z hz ↦ (show 0 < z.2 from hz).le

theorem pos_open : IsOpen Dpos := isOpen_lt continuous_const continuous_snd

def altered (z : State) (u : ℝ) := φ z + min z.2 0 ^ 2 * u

theorem agree (z : State) (hz : z ∈ D) (u : ℝ) : altered z u = φ z := by
  simp [altered, min_eq_right (show 0 ≤ z.2 from hz)]

theorem residual_on (z : State) (hz : z ∈ D) (u : ℝ) :
    altered z u = S.feasibilityResidual Prod.snd id (-1) αf z u :=
  (agree z hz u).trans (residual z u)

/-- The witness uses two admissible inputs at a state outside the test domain. -/
theorem outside :
    ((0, -1) : State) ∉ D ∧ (0 : ℝ) ∈ S.inputs ∧ (1 : ℝ) ∈ S.inputs ∧
      altered (0, -1) 0 ≠ altered (0, -1) 1 := by
  refine ⟨?_, zero, ⟨neg_one_lt_zero.le.trans zero_le_one, le_rfl⟩, ?_⟩ <;>
    norm_num [D, altered, φ]

theorem not_state : ¬ ∃ ψ : State → ℝ, altered = fun z _ ↦ ψ z := by
  rintro ⟨ψ, hψ⟩
  apply outside.2.2.2
  rw [hψ]

theorem conditions_on {Y : Set State} (_hs : Y ⊆ D) (hne : Y.Nonempty) :
    S.CandidateConditions Prod.snd id (-1) αf Y φ 1 :=
  ⟨fun z _ ↦ residual z, conditions.degree.mono (subset_univ _) hne,
    fun z _ ↦ conditions.drift z (mem_univ _), conditions.pos,
    fun z _ ↦ conditions.parallel z (mem_univ _), conditions.zero⟩

/-- There is no direct dependence inside Y, and no global state representation. -/
theorem rejected {Y : Set State} (hs : Y ⊆ D) (hne : Y.Nonempty) :
    ¬ S.IsCandidateOn Prod.snd id (-1) αf Y altered := by
  rintro ⟨_, hd | ⟨ψ, he, _⟩⟩
  · obtain ⟨z, hz⟩ := hne
    obtain ⟨u, v, huv⟩ := hd z hz
    exact huv ((agree z (hs hz) u).trans (agree z (hs hz) v).symm)
  · exact not_state ⟨ψ, he⟩

private theorem square_deriv (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ min y 0 ^ 2) (2 * min x 0) x := by
  have left (hx : x ≤ 0) :
      HasDerivWithinAt (fun y : ℝ ↦ min y 0 ^ 2) (2 * min x 0) (Iic 0) x := by
    rw [min_eq_left hx]
    have h : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
      simpa using! (hasDerivAt_id' x).pow 2
    exact h.hasDerivWithinAt.congr_of_mem (fun y hy ↦ by rw [min_eq_left hy]) hx
  have right (hx : 0 ≤ x) :
      HasDerivWithinAt (fun y : ℝ ↦ min y 0 ^ 2) (2 * min x 0) (Ici 0) x := by
    rw [min_eq_right hx, mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).hasDerivWithinAt.congr_of_mem
      (fun y hy ↦ by rw [min_eq_right hy]; norm_num) hx
  rcases lt_trichotomy x 0 with h | h | h
  · exact (left h.le).hasDerivAt (Iic_mem_nhds h)
  · have hu := (left h.le).union (right h.ge)
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hu
  · exact (right h.le).hasDerivAt (Ici_mem_nhds h)

theorem regular : ContDiff ℝ 1 (fun p : State × ℝ ↦ altered p.1 p.2) := by
  have h : ContDiff ℝ 1 (fun y : ℝ ↦ min y 0 ^ 2) := by
    refine contDiff_one_iff_deriv.mpr ⟨fun x ↦ (square_deriv x).differentiableAt, ?_⟩
    rw [show deriv (fun y : ℝ ↦ min y 0 ^ 2) = fun y ↦ 2 * min y 0 from
      funext fun x ↦ (square_deriv x).deriv]
    exact continuous_const.mul (continuous_id.min continuous_const)
  exact (contDiff_fst.snd.add contDiff_const).add ((h.comp contDiff_fst.snd).mul contDiff_snd)

theorem restricted65 :
    D.Nonempty ∧ Dpos.Nonempty ∧ IsOpen Dpos ∧ Dpos ⊆ D ∧
    ContDiff ℝ 1 (fun p : State × ℝ ↦ altered p.1 p.2) ∧
    (∀ z ∈ D, ∀ u, altered z u = φ z ∧
      altered z u = S.feasibilityResidual Prod.snd id (-1) αf z u) ∧
    (∃ z ∉ D, ∃ u ∈ S.inputs, ∃ v ∈ S.inputs, altered z u ≠ altered z v) ∧
    S.IsCandidateOn Prod.snd id (-1) αf D (fun z _ ↦ φ z) ∧
    ¬ S.IsCandidateOn Prod.snd id (-1) αf D altered ∧
    S.IsCandidateOn Prod.snd id (-1) αf Dpos (fun z _ ↦ φ z) ∧
    ¬ S.IsCandidateOn Prod.snd id (-1) αf Dpos altered :=
  ⟨nonempty, pos_nonempty, pos_open, pos_subset, regular,
    fun z hz u ↦ ⟨agree z hz u, residual_on z hz u⟩,
    ⟨(0, -1), outside.1, 0, outside.2.1, 1, outside.2.2⟩,
    (conditions_on Subset.rfl nonempty).candidate, rejected Subset.rfl nonempty,
    (conditions_on pos_subset pos_nonempty).candidate, rejected pos_subset pos_nonempty⟩

end

end Counterexamples.RestrictedCandidate
