module

import ILeanSafeAutonomyCBF.Learning.ParameterSearch
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A conservative classifier with a quantitative certificate and a retained optimum -/

open Set SafeAutonomyCBF SafeAutonomyCBF.Learning

namespace OfflineTests

noncomputable section

def A : Offline ℝ where
  domain := Icc 0 3
  success p := 1 ≤ p
  observe p := ⟨Icc 0 1, id, fun _ ↦ (p - 2) ^ 2⟩

def H (p : ℝ) : ℝ := p - 3 / 2

/-- The margin p−1 is one-Lipschitz. The single point 2 covers every accepted
parameter in [3/2,3], although some truly successful points are rejected. -/
theorem covered : A.Sound H := by
  refine Offline.sound_of_cover (samples := {2}) (M := fun p ↦ p - 1) (L := 1) ?_ ?_ ?_
  · exact fun _ _ h ↦ sub_nonneg.mp h
  · intro p _ s _
    rw [Real.dist_eq, one_mul]
    linarith [neg_le_abs (p - s)]
  · intro p hp hh
    refine ⟨2, rfl, ?_⟩
    rw [Real.dist_eq, one_mul, abs_le]
    unfold H at hh
    constructor <;> linarith [hp.2]

theorem measured (p : ℝ) : (A.observe p).Score ((p - 2) ^ 2) := by
  have h := (Observation.score_exists_iff (o := A.observe p)
    isCompact_Icc continuousOn_id).mpr ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  obtain ⟨_, t, ht, _⟩ := h
  exact ⟨t, ht, rfl⟩

theorem missing (d : ℝ) : ¬ (Observation.mk (Icc 0 1) (fun _ ↦ 1) id).Score d :=
  Observation.no_score (fun _ _ ↦ one_ne_zero) d

theorem retained : Offline.Best A.Verified (2, 0) := by
  have h2 : (A.observe 2).Score 0 := by simpa using measured 2
  have hdom : (2 : ℝ) ∈ A.domain := by norm_num [A]
  refine ⟨⟨hdom, by norm_num [A], h2⟩, fun y hy ↦ ?_⟩
  exact (sq_nonneg (y.1 - 2)).trans_eq ((measured y.1).unique hy.2.2)

/-- Transfer any learned minimizer using just the retained optimum at 2. -/
theorem transfer {x : ℝ × ℝ} (h : Offline.Best (A.Predicted H) x) :
    Offline.Best A.Verified x ∧ x.2 = 0 :=
  h.transfer covered retained (by norm_num [H])

theorem learned_best : Offline.Best (A.Predicted H) (2, 0) := by
  refine ⟨⟨retained.1.1, by norm_num [H], retained.1.2.2⟩, fun y hy ↦ ?_⟩
  exact retained.2 y ⟨hy.1, covered _ hy.1 hy.2.1, hy.2.2⟩

example : Offline.Best A.Verified (2, 0) := (transfer learned_best).1

/-- Search time is the parameter on [2,3]. The classifier row holds throughout. -/
theorem flow : ∀ p ∈ Icc (2 : ℝ) 3, A.success p := by
  have hf : IsParameterFlow id (fun _ ↦ 1) (2 : ℝ) 2 3 :=
    ⟨rfl, fun r _ ↦ (hasDerivAt_id r).hasDerivWithinAt⟩
  have hb : IsExtendedClassK id 4 4 :=
    ⟨by norm_num, by norm_num, strictMono_id.strictMonoOn _, rfl⟩
  refine hf.success (box := Icc (-1) 1) (by norm_num [H]) hb ?_ ?_ ?_ covered
  · intro r hr
    change -4 ≤ r - 3 / 2
    linarith [hr.1]
  · intro r hr
    have hd := (hasFDerivAt_id (𝕜 := ℝ) r).sub_const (3 / 2)
    refine ⟨by norm_num, hd.differentiableAt, ?_⟩
    unfold H
    erw [hd.fderiv]
    change 0 ≤ 1 + (r - 3 / 2)
    linarith [hr.1]
  · exact fun _ hp ↦ ⟨(by norm_num : (0 : ℝ) ≤ 2).trans hp.1, hp.2⟩

def search (g : Option (ℝ →L[ℝ] ℝ)) : Search ℝ :=
  ⟨H, id, Icc (-1) 1, 1, zero_lt_one, fun _ _ ↦ g⟩

/-- The perturbation sends 2 to 4 outside the domain. No slope can be computed. -/
theorem unavailable : (search none).UsesSecants A (fun _ : Unit ↦ 1) (fun _ ↦ 2) 1 (2, 0) := by
  rintro ⟨_, _, _, _, hv, _⟩
  have h := hv.1
  norm_num [A] at h

theorem skip : (search none).Run A 1 (2, 0) (2, 0) := by
  refine .skip ?_ (.done _)
  rintro ⟨_, _, _, he, _⟩
  cases he

theorem stationary : (search (some 0)).Run A 1 (2, 0) (2, 0) :=
  .stationary rfl

end
end OfflineTests
