module

import ILeanSafeAutonomyCBF.Feasibility.HighOrderControl
import all Tests.Counterexamples.HighOrderPlant
import all Tests.Counterexamples.HighOrderCandidate
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Theorems 4.4–4.5 on the order-two system of counterexample 65

Test the repaired conditions and distinguish three different selections
of a controller: a joint equilibrium, the fixed extremizing corner, and
an admissible selector of the feasibility row alone.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open HighOrderPlant HighOrderCandidate

namespace HighOrderControlTests

noncomputable section

theorem highCorner : S.IsFeasibilityCorner (S.autonomousPsi b α 1) X (-1) := by
  rw [first]
  exact corner

theorem level : S.highFeasibilityBarrier b α 1 (-1) = B := by
  rw [highFeasibilityBarrier, first]
  exact barrier

theorem smooth : ContDiff ℝ 1 (S.highFeasibilityBarrier b α 1 (-1)) := by
  rw [level]
  exact barrier_certificate.smooth

theorem sign (s : ℝ) (hs : s < 0) : αf s ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos zero_le_two hs.le

theorem exact_residual (z : State) (u : ℝ) :
    φ z = S.highFeasibilityResidual b α 1 (-1) αf z u := by
  rw [highFeasibilityResidual, first]
  exact residual z u

/-- The printed expression (4.22) recovers the same level at u = −1. -/
example (z : State) : B z = S.autonomousValue b α 2 z (-1) := by
  rw [← level]
  apply highFeasibilityBarrier_eq_autonomousValue _ _ ((chain 0).lieG_last z)
  · exact fun j hj x ↦ degree.smooth j hj x (mem_univ _)
  · intro i j hij
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    exact differentiable_fst.const_mul (1 / 6 : ℝ)

theorem from_independence :
    S.HasRelativeDegreeOn (S.highFeasibilityBarrier b α 1 (-1)) X 1 := by
  refine highBarrier_degree_one_of_independent (αf := αf) (chain 0) univ_nonempty
    (fun _ _ ↦ smooth.differentiable_one _) ?_
  intro z _ u v
  rw [← exact_residual, ← exact_residual]

/-- The remaining term d is constant, so it cannot cancel the nonzero
leading row in the high-barrier derivative. -/
theorem from_linear :
    S.HasRelativeDegreeOn (S.highFeasibilityBarrier b α 1 (-1)) X 1 := by
  have hd : (fun z ↦ S.lieF (S.autonomousPsi b α 1) z +
      S.lieG (S.autonomousPsi b α 1) z (-1)) = fun _ ↦ (1 : ℝ) := by
    funext z
    rw [first, input]
    simp [lieF, S, fderiv_snd]
  have he := highBarrier_degree_one_iff_linear (lo := (-1 : ℝ)) (X := X) (chain 0)
    univ_nonempty (k := 1) (fun s ↦ (one_mul s).symm)
    (by rw [first]; exact fun _ _ ↦ differentiableAt_snd)
    (by rw [hd]; exact fun _ _ ↦ differentiableAt_const _)
  apply he.mpr
  intro z _
  rw [hd, one_smul]
  have hz : S.lieG (fun _ ↦ (1 : ℝ)) z = 0 := by ext; simp [lieG]
  rw [hz, zero_add]
  exact degree.leading z (mem_univ _)

theorem candidate :
    S.CandidateConditions (S.autonomousPsi b α 1) (α 1) (-1) αf X φ 1 :=
  highCandidate_of_parallel (chain 0) (fun z _ ↦ exact_residual z) (degree_shift 2)
    (fun z _ ↦ (alignment z).1) one_pos (fun z _ ↦ (alignment z).2) zero

theorem initialB : 0 ≤ S.highFeasibilityBarrier b α 1 (-1) initial := by
  rw [level, start.2.2.1]
  exact zero_le_two

theorem initialφ : 0 ≤ φ initial := by rw [start.2.2.2.1]; norm_num

theorem initialInput :
    (S.hocbfInputs (b ∘ Prod.snd) α 2 (0, initial)).Nonempty :=
  (highCorner.high_iff (mem_univ _) 0).mpr initialB

example (t : ℝ) :
    ∃ u ∈ S.hocbfInputs (b ∘ Prod.snd) α 2 (t, initial) ∩ S.safeInputs φ id initial,
      u ∈ S.safeInputs B αf initial := by
  rw [← level]
  exact candidate.high_common_input highCorner (mem_univ _) initialB initialφ gain t

variable {T : ℝ}

theorem rest : IsSolutionOn (S.closedLoop fun _ ↦ 0) (fun _ ↦ initial) (Icc 0 T) :=
  IsSolutionOn.mono (T := Ici 0) equilibrium.1 Icc_subset_Ici_self

theorem along_rest :
    ∀ t ∈ Icc 0 T, (S.hocbfInputs (b ∘ Prod.snd) α 2 (t, initial)).Nonempty := by
  apply hocbfInputs_nonempty_on_of_highBarrier highCorner rest
    (fun _ _ ↦ mem_univ _) initialInput smooth sign
  rw [level]
  exact fun t ht ↦ (equilibrium.2 t ht.1).2.2.1.2

example : ∀ _ ∈ Icc 0 T, 0 ≤ S.highFeasibilityBarrier b α 1 (-1) initial :=
  highBarrier_on_of_residual highCorner rest (fun _ _ ↦ mem_univ _) initialInput smooth sign
    (fun t ht ↦ (equilibrium.2 t ht.1).2.1)
    (fun _ _ ↦ by rw [← exact_residual]; exact initialφ)

example : ∀ _ ∈ Icc 0 T, 0 ≤ φ initial ∧ 0 ≤ S.highFeasibilityBarrier b α 1 (-1) initial :=
  candidate.high_preserve highCorner rest (fun _ _ ↦ mem_univ _) initialInput initialφ
    smooth candidate_certificate.smooth sign (fun _ h ↦ h.le) (fun t ht ↦
      ⟨(equilibrium.2 t ht.1).2.1, (equilibrium.2 t ht.1).2.2.2⟩)

theorem gain_sign (i : ℕ) (hi : i < 2) (s : ℝ) (hs : s < 0) : α i s ≤ 0 := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℝ) ≤ 1 / 6) hs.le
  · exact hs.le

theorem safe_rest :
    ∀ t ∈ Icc 0 T, initial ∈ S.hocbfRegion (b ∘ Prod.snd) α 2 t ∧ 0 ≤ b initial :=
  (chain 0).region_and_output_on rest start.2.1 gain_sign
    (fun t ht ↦ (equilibrium.2 t ht.1).2.1)

/-- From the same initial state (6,1), the controller u = −1 increases y. -/
def extreme (t : ℝ) : State := (6 * t - 30 + 36 * r t, 1 + t)

theorem extreme_start : extreme 0 = initial := by norm_num [extreme, initial, r]

theorem extreme_solution : IsSolutionOn (S.closedLoop fun _ ↦ -1) extreme (Icc 0 T) := by
  intro t _
  have hr : HasDerivAt r (r t * (-1 / 6)) t :=
    ((hasDerivAt_id' t).neg.div_const 6).exp
  have hx := (((hasDerivAt_id' t).const_mul 6).sub_const 30).add (hr.const_mul 36)
  rw [dynamics]
  convert! (hx.prodMk ((hasDerivAt_id' t).const_add 1)).hasDerivWithinAt using 1
  ext <;> dsimp [extreme] <;> ring

theorem extreme_rows :
    ∀ t ∈ Icc 0 T, 0 ≤ φ (extreme t) ∧
      (-1 : ℝ) ∈ S.hocbfInputs (b ∘ Prod.snd) α 2 (t, extreme t) ∩
        S.safeInputs φ id (extreme t) ∧
      (-1 : ℝ) ∈ S.safeInputs B αf (extreme t) := by
  rw [← level]
  apply candidate.high_corner_solution highCorner extreme_solution (fun _ _ ↦ mem_univ _)
    _ _ (fun _ _ ↦ smooth.differentiable_one _) sign gain
  · rw [extreme_start]
    exact initialB
  · rw [extreme_start]
    exact initialφ

theorem extreme_safe :
    ∀ t ∈ Icc 0 T, extreme t ∈ S.hocbfRegion (b ∘ Prod.snd) α 2 t ∧ 0 ≤ b (extreme t) :=
  (chain 0).region_and_output_on extreme_solution (by rw [extreme_start]; exact start.2.1)
    gain_sign (fun t ht ↦ (extreme_rows t ht).2.1.1)

/-! ## Theorem 4.4: existence of a common input versus actual execution

Start at (0,0) on the same plant and enforce only the auxiliary row.
The clipped feedback is legal and enforces that row on the whole set B ≥ 0.
The constant input −1 is available for both rows there, but the selected
controller violates the original HOCBF inequality along its entire orbit.
-/

def auxiliary (p : ℝ × State) := max 0 (min (p.2.2 + 1) 1)

theorem auxiliary_regular : LocallyLipschitz auxiliary := by
  have hp := (LipschitzWith.prod_snd (α := ℝ) (β := ℝ)).comp
    (LipschitzWith.prod_snd (α := ℝ) (β := State))
  exact (((hp.add (LipschitzWith.const 1)).min_const 1).const_max 0).locallyLipschitz

theorem auxiliary_selects (t : ℝ) (z : State) (hz : 0 ≤ B z) :
    auxiliary (t, z) ∈ S.safeInputs B αf z ∧
    (-1 : ℝ) ∈ S.hocbfInputs (b ∘ Prod.snd) α 2 (t, z) ∩ S.safeInputs B αf z := by
  change 0 ≤ z.2 + 1 at hz
  have hl : 0 ≤ auxiliary (t, z) := le_max_left _ _
  have hr : auxiliary (t, z) ≤ z.2 + 1 := max_le hz (min_le_left _ _)
  refine ⟨⟨⟨neg_one_lt_zero.le.trans hl, max_le zero_le_one (min_le_right _ _)⟩, ?_⟩,
    ⟨corner.1, ?_⟩, corner.1, ?_⟩
  · rw [feasibility_row]
    linarith
  · rw [value, sub_neg_eq_add]
    exact hz
  · rw [feasibility_row]
    linarith

def orbit (t : ℝ) : State :=
  (-6 - (6 / 5) * Real.exp (-t) + (36 / 5) * r t, Real.exp (-t) - 1)

theorem actual {t : ℝ} (ht : 0 ≤ t) : auxiliary (t, orbit t) = Real.exp (-t) := by
  change max 0 (min (Real.exp (-t) - 1 + 1) 1) = _
  rw [sub_add_cancel, min_eq_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)),
    max_eq_right (Real.exp_pos _).le]

theorem orbit_solution : IsSolution (S.closedLoop auxiliary) orbit := by
  intro t ht
  have hr : HasDerivAt r (r t * (-1 / 6)) t :=
    ((hasDerivAt_id' t).neg.div_const 6).exp
  have hd := (hasDerivAt_id' t).neg.exp
  have hx := ((hd.const_mul (6 / 5)).const_sub (-6)).add (hr.const_mul (36 / 5))
  rw [dynamics, actual ht]
  convert! (hx.prodMk (hd.sub_const 1)).hasDerivWithinAt using 1
  ext <;> dsimp [orbit] <;> ring

theorem auxiliary_only :
    orbit 0 = (0, 0) ∧ orbit 0 ∈ S.hocbfRegion (b ∘ Prod.snd) α 2 0 ∧
    LocallyLipschitz auxiliary ∧ IsSolution (S.closedLoop auxiliary) orbit ∧
    (∀ t ≥ 0, 0 < B (orbit t) ∧
      auxiliary (t, orbit t) ∈ S.safeInputs B αf (orbit t) ∧
      (-1 : ℝ) ∈ S.hocbfInputs (b ∘ Prod.snd) α 2 (t, orbit t) ∩
        S.safeInputs B αf (orbit t) ∧
      S.hocbfValue (b ∘ Prod.snd) α 2 (t, orbit t) (auxiliary (t, orbit t)) = -1) ∧
    b (orbit τ) < 0 := by
  have ho : orbit 0 = (0, 0) := by norm_num [orbit, r]
  refine ⟨ho, by rw [ho, region]; exact ⟨le_rfl, le_rfl⟩, auxiliary_regular,
    orbit_solution, ?_, ?_⟩
  · intro t ht
    have hp : 0 < B (orbit t) := by simpa [B, orbit] using Real.exp_pos (-t)
    obtain ⟨hs, hj⟩ := auxiliary_selects t (orbit t) hp.le
    refine ⟨hp, hs, hj, ?_⟩
    rw [value, actual ht]
    change Real.exp (-t) - 1 - Real.exp (-t) = -1
    ring
  · change -6 - (6 / 5) * Real.exp (-τ) + (36 / 5) * r τ < 0
    rw [decay]
    linarith [Real.exp_pos (-τ)]

end

end HighOrderControlTests
