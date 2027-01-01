module

import ILeanSafeAutonomyCBF.Recovery.Authority
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Counterexample 180. Relative degree two without positive acceleration

For x' = v, v' = -1 + u and u in [0,1], the leading input coefficient is one.
The largest admissible input just cancels gravity. From (-1,0) no admissible
execution reaches the safe set x ≥ 0.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.Recovery

namespace Counterexamples.RecoveryAuthority

noncomputable section

def plant (cap : ℝ) : ControlAffineSystem (ℝ × ℝ) ℝ where
  f z := (z.2, -1)
  g _ := ContinuousLinearMap.inr ℝ ℝ ℝ
  inputs := Icc 0 cap
  closed_inputs := isClosed_Icc
  drift_lip := (LipschitzWith.prod_snd.prodMk (LipschitzWith.const _)).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

theorem position (cap : ℝ) : (plant cap).lieF Prod.fst = Prod.snd := by
  funext z
  rw [lieF, fderiv_fst]
  rfl

theorem velocity (cap : ℝ) (z : ℝ × ℝ) :
    (plant cap).lieG Prod.snd z = ContinuousLinearMap.id ℝ ℝ := by
  rw [lieG, fderiv_snd]
  rfl

theorem degree (cap : ℝ) : (plant cap).HasRelativeDegreeOn Prod.fst univ 2 := by
  refine ⟨univ_nonempty, by decide, ?_, ?_, ?_⟩
  · intro i hi z _
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact differentiableAt_fst
    · change DifferentiableAt ℝ ((plant cap).lieF Prod.fst) z
      rw [position]
      exact differentiableAt_snd
  · intro i hi z _
    obtain rfl : i = 0 := by omega
    rw [iteratedLieF_zero, lieG, fderiv_fst]
    rfl
  · intro z _
    change (plant cap).lieG ((plant cap).lieF Prod.fst) z ≠ 0
    rw [position, velocity]
    intro he
    exact one_ne_zero (DFunLike.congr_fun he 1)

theorem slack (cap W u : ℝ) (z : ℝ × ℝ) :
    (topRow (plant cap) Prod.fst 2 z W).slack u = -1 + u - W := by
  have hf : (plant cap).lieF Prod.snd z = -1 := by
    rw [lieF, fderiv_snd]
    rfl
  have he : (plant cap).iteratedLieF Prod.fst (2 - 1) = Prod.snd := position cap
  simp only [AffineConstraint.slack, topRow, he, hf, fderiv_snd, ContinuousLinearMap.norm_snd,
    velocity, neg_apply, ContinuousLinearMap.id_apply, one_mul]
  linarith

theorem acceleration (cap u : ℝ) (z w : ℝ × ℝ) :
    actual (plant cap) ((plant cap).iteratedLieF Prod.fst (2 - 1)) z u w =
      -1 + u + w.2 := by
  have he : (plant cap).iteratedLieF Prod.fst (2 - 1) = Prod.snd := position cap
  rw [he, actual, nominal_eq, velocity, lieF, fderiv_snd]
  rfl

def rest (_ : ℝ) : ℝ × ℝ := (-1, 0)

def hold (_ : ℝ × (ℝ × ℝ)) : ℝ := 1

theorem stationary : IsSolution ((plant 1).closedLoop hold) rest := by
  intro t _
  simpa [plant, closedLoop, hold, rest, Prod.mk_zero_zero] using!
    (hasDerivAt_const t ((-1, 0) : ℝ × ℝ)).hasDerivWithinAt (s := Ici 0)

theorem fallback (t : ℝ) :
    positiveDegree 2 (executedJet (plant 1) Prod.fst 2 rest hold 0) t = 2 ∧
    executedJet (plant 1) Prod.fst 2 rest hold 0 2 t = 0 := by
  constructor
  · apply positiveDegree_eq_top_iff.mpr
    intro i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · norm_num [executedJet, rest]
    · have he : (plant 1).iteratedLieF Prod.fst 1 = Prod.snd := position 1
      norm_num [executedJet, he, rest]
  · rw [executedJet, ite_eq_left rfl, acceleration]
    norm_num [hold]

theorem no_positive (z : ℝ × ℝ) (u : ℝ) (hu : u ∈ (plant 1).inputs) :
    actual (plant 1) ((plant 1).iteratedLieF Prod.fst (2 - 1)) z u 0 ≤ 0 := by
  rw [acceleration]
  have h : u ≤ 1 := hu.2
  change -1 + u + 0 ≤ 0
  linarith

theorem no_recovery {d : ℝ} {k : ℝ × (ℝ × ℝ) → ℝ} {p : ℝ → ℝ × ℝ}
    (hx : IsSolutionOn ((plant 1).closedLoop k) p (Icc 0 d)) (h₀ : p 0 = (-1, 0))
    (hu : ∀ t ∈ Icc 0 d, k (t, p t) ∈ (plant 1).inputs) :
    ∀ t ∈ Icc 0 d, (p t).2 ≤ 0 ∧ (p t).1 ≤ -1 := by
  have hv (t : ℝ) (ht : t ∈ Icc 0 d) :
      HasDerivWithinAt (Prod.snd ∘ p) (-1 + k (t, p t)) (Icc 0 d) t := by
    have hs := (degree 1).hasDerivWithinAt_leading hx ht (mem_univ _)
    change HasDerivWithinAt ((plant 1).lieF Prod.fst ∘ p)
      ((plant 1).lieF ((plant 1).lieF Prod.fst) (p t) +
        (plant 1).lieG ((plant 1).lieF Prod.fst) (p t) (k (t, p t))) _ _ at hs
    rw [position, velocity, lieF, fderiv_snd] at hs
    exact hs
  have hv' : AntitoneOn (Prod.snd ∘ p) (Icc 0 d) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t ↦ -1 + k (t, p t))
      (convex_Icc 0 d) (fun t ht ↦ (hv t ht).continuousWithinAt)
      (fun t ht ↦ (hv t (interior_subset ht)).mono interior_subset) ?_
    intro t ht
    have h : k (t, p t) ≤ 1 := (hu t (interior_subset ht)).2
    linarith
  have hn (t : ℝ) (ht : t ∈ Icc 0 d) : (p t).2 ≤ 0 := by
    simpa [h₀] using hv' (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  have hp (t : ℝ) (ht : t ∈ Icc 0 d) :
      HasDerivWithinAt (Prod.fst ∘ p) (p t).2 (Icc 0 d) t := by
    have hs := (degree 1).hasDerivWithinAt_lower hx ht (mem_univ _) (i := 0) (by decide)
    rw [iteratedLieF_succ, iteratedLieF_zero, position] at hs
    exact hs
  have hp' : AntitoneOn (Prod.fst ∘ p) (Icc 0 d) := by
    exact antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t ↦ (p t).2)
      (convex_Icc 0 d) (fun t ht ↦ (hp t ht).continuousWithinAt)
      (fun t ht ↦ (hp t (interior_subset ht)).mono interior_subset)
      (fun t ht ↦ hn t (interior_subset ht))
  intro t ht
  refine ⟨hn t ht, ?_⟩
  simpa [h₀] using hp' (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1

/-- A globally executed witness and a universal impossibility on every finite horizon. -/
theorem counterexample180 :
    (plant 1).HasRelativeDegreeOn Prod.fst univ 2 ∧
    IsSolution ((plant 1).closedLoop hold) rest ∧
    rest 0 = (-1, 0) ∧ (∀ t, hold (t, rest t) ∈ (plant 1).inputs) ∧
    (∀ t, positiveDegree 2 (executedJet (plant 1) Prod.fst 2 rest hold 0) t = 2 ∧
      executedJet (plant 1) Prod.fst 2 rest hold 0 2 t = 0) ∧
    (∀ z, ∀ u ∈ (plant 1).inputs,
      actual (plant 1) ((plant 1).iteratedLieF Prod.fst (2 - 1)) z u 0 ≤ 0) ∧
    ∀ (d : ℝ) (k : ℝ × (ℝ × ℝ) → ℝ) (p : ℝ → ℝ × ℝ),
      IsSolutionOn ((plant 1).closedLoop k) p (Icc 0 d) → p 0 = (-1, 0) →
      (∀ t ∈ Icc 0 d, k (t, p t) ∈ (plant 1).inputs) →
      ∀ t ∈ Icc 0 d, (p t).2 ≤ 0 ∧ (p t).1 ≤ -1 :=
  ⟨degree 1, stationary, rfl, fun _ ↦ ⟨zero_le_one, le_rfl⟩, fallback, no_positive,
    fun _ _ _ ↦ no_recovery⟩

end

end Counterexamples.RecoveryAuthority
