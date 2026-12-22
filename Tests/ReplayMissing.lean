module

import Examples.EscapeChain
import ILeanSafeAutonomyCBF.Dynamics.ClosedLoop
import ILeanSafeAutonomyCBF.Learning.FeedbackReplay
import all Tests.Counterexamples.HOCBFEscape
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A missing replay need not witness a failed QP

Use the closed loop of counterexample 49 as the drift. Its hidden coordinate
escapes at π/2, exactly the first tick after the start. Every point admits
a minimizer with the only available input, but a second call is impossible.
The second example has global solutions but fails to attain its minimum.
-/

open Set Real SafeAutonomyCBF SafeAutonomyCBF.Learning Examples.EscapeChain

namespace ReplayMissing

noncomputable section

def O : Online Unit X ℝ Empty where
  S := {
    f := fun z ↦ S.closedLoop k (0, z)
    g := fun _ ↦ 0
    inputs := {0}
    closed_inputs := isClosed_singleton
    drift_lip := by
      obtain ⟨_, hk⟩ := HOCBFEscape.feedback_lipschitz
      exact (locallyLipschitz_closedLoop S.drift_lip S.gain_lip hk.locallyLipschitz).comp
        (LipschitzWith.prodMk_left (0 : ℝ)).locallyLipschitz
    gain_lip := (LipschitzWith.const _).locallyLipschitz }
  τ := SampledData.Schedule.periodic 0 (π / 2) pi_div_two_pos
  steps := 2
  initial := z₀
  b := Empty.elim
  Family := Empty
  kind := id
  order := Empty.elim
  scale := fun _ ↦ Empty.elim
  exponent := fun _ ↦ Empty.elim
  V := fun _ ↦ 0
  rate := 1
  C := fun r ↦ r ^ 2
  weight := 1
  weight_nonneg := zero_le_one

theorem optimum (y : ℝ × X) : (O.problem () y).HasOptimum :=
  (Online.hasOptimum_iff (O := O) isCompact_singleton (continuous_id.pow 2)).mpr
    ⟨0, rfl, fun j ↦ j.elim⟩

theorem first : O.feedbackLabel () 1 none z₀ 1 1 := by
  obtain ⟨z, hz⟩ := optimum (O.τ.tick 0, z₀)
  exact Online.feedbackLabel_one_iff.mpr ⟨rfl, .inl ⟨rfl, z, hz.1⟩⟩

theorem missing {n : ℕ} (hn : 1 < n) (ℓ : ℤ) (q : ℕ) :
    ¬ O.feedbackLabel () n none z₀ ℓ q := by
  rintro ⟨i, _, rfl, r, hs, _, hd, h⟩
  have hi : 0 < i := by
    rcases h with ⟨_, hq, _⟩ | ⟨_, hf⟩
    · omega
    · obtain ⟨z, hz⟩ := optimum (O.τ.tick i, r.x (O.τ.tick i))
      exact (hf ⟨z, hz.1⟩).elim
  have eq : O.S.closedLoop (fun _ ↦ (r.z 0).1) = S.closedLoop k := by
    funext p
    change S.closedLoop k (0, p.2) + (0 : X) = _
    rw [add_zero]
    rfl
  have h0 : O.τ.tick 0 = 0 := by simp [O, SampledData.Schedule.periodic]
  have h1 : O.τ.tick 1 = π / 2 := by simp [O, SampledData.Schedule.periodic]
  have hseg := hd 0 hi
  rw [eq, h0, h1] at hseg
  rw [h0] at hs
  exact HOCBFEscape.no_at_escape ⟨r.x, hseg, hs⟩

example (ℓ : ℤ) : ¬ ∃ r, O.QPLabel () 2 z₀ r ℓ := by
  rw [← Online.feedbackLabel_none_iff]
  exact fun ⟨q, h⟩ ↦ missing (by decide) ℓ q h

end
end ReplayMissing

namespace ReplayUnattained

noncomputable section

/-- The effort jumps at maximum input. This uses the general online objective. -/
def effort (d : ℝ) : ℝ := d + if d < 1 then 0 else 1

theorem increasing : StrictMono effort := by
  intro a b hab
  unfold effort
  split_ifs <;> linarith

def O : Online Unit ℝ ℝ Unit where
  S := {
    f := fun _ ↦ 0
    g := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    inputs := Icc 0 1
    closed_inputs := isClosed_Icc
    drift_lip := (LipschitzWith.const _).locallyLipschitz
    gain_lip := (LipschitzWith.const _).locallyLipschitz }
  τ := SampledData.Schedule.periodic 0 1 zero_lt_one
  steps := 2
  initial := 0
  b := fun _ ↦ Prod.snd
  Family := Unit
  kind := id
  order := fun _ ↦ 1
  scale := fun _ _ _ ↦ 1
  exponent := fun _ _ _ ↦ 1
  V := fun x ↦ (x - 1) ^ 2
  rate := 3
  C := effort
  weight := 1
  weight_nonneg := zero_le_one

/-- Constant inputs admit global solutions from every initial state and time. -/
theorem holds (u x a : ℝ) :
    ∃ r, r a = x ∧ IsSolutionOn (O.S.closedLoop fun _ ↦ u) r univ := by
  refine ⟨fun t ↦ x + (t - a) * u, by simp, fun t _ ↦ ?_⟩
  change HasDerivWithinAt _ (0 + u) _ _
  simpa only [zero_add, one_mul] using
    ((((hasDerivAt_id' t).sub_const a).mul_const u).const_add x).hasDerivWithinAt (s := univ)

private theorem constraints (t u δ : ℝ) :
    (O.problem () (t, 0)).Feasible (u, δ) ↔ u ∈ Icc (0 : ℝ) 1 ∧ 3 - 2 * u ≤ δ := by
  have row (j : Unit) : O.value () j (t, 0) u = u := by
    change fderiv ℝ Prod.snd (t, (0 : ℝ)) (1, 0) + powerGain 1 1 0 +
      fderiv ℝ (fun z : ℝ ↦ z) 0 u = _
    rw [hasFDerivAt_snd.fderiv, fderiv_fun_id]
    simp [powerGain]
  have soft : O.S.clfValue O.V O.rate 0 u = 3 - 2 * u := by
    have hV : HasDerivAt (fun x : ℝ ↦ (x - 1) ^ 2) (-2) 0 := by
      simpa using! ((hasDerivAt_id' (0 : ℝ)).sub_const 1).pow 2
    change fderiv ℝ (fun x : ℝ ↦ (x - 1) ^ 2) 0 0 +
      fderiv ℝ (fun x : ℝ ↦ (x - 1) ^ 2) 0 u + 3 * (0 - 1) ^ 2 = _
    rw [hV.hasFDerivAt.fderiv]
    simp
    ring
  rw [Online.feasible_iff, soft]
  exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, fun j ↦ (row j).symm ▸ h.1.1, h.2⟩⟩

theorem feasible (t : ℝ) : (O.problem () (t, 0)).IsFeasible :=
  ⟨(0, 3), (constraints _ _ _).mpr (by norm_num)⟩

theorem first : O.feedbackLabel () 1 none 0 1 1 :=
  Online.feedbackLabel_one_iff.mpr ⟨rfl, .inl ⟨rfl, feasible _⟩⟩

theorem unattained (t : ℝ) : ¬ (O.problem () (t, 0)).HasOptimum := by
  rintro ⟨⟨u, δ⟩, hf, ho⟩
  obtain ⟨⟨hu, hu'⟩, hδ⟩ := (constraints _ _ _).mp hf
  have bound := pow_le_pow_left₀ (by linarith) hδ 2
  have cmp (v : ℝ) (hv : v ∈ Ico (0 : ℝ) 1) :
      effort u + δ ^ 2 ≤ v + (3 - 2 * v) ^ 2 := by
    have h := ho (v, 3 - 2 * v) ((constraints _ _ _).mpr ⟨⟨hv.1, hv.2.le⟩, le_rfl⟩)
    change effort ‖u‖ + 1 * δ ^ 2 ≤ effort ‖v‖ + 1 * (3 - 2 * v) ^ 2 at h
    rwa [Real.norm_of_nonneg hu, Real.norm_of_nonneg hv.1, one_mul, one_mul,
      show effort v = v by simp [effort, hv.2]] at h
  rcases hu'.eq_or_lt with rfl | hlt
  · have h := cmp (7 / 8) (by norm_num)
    norm_num [effort] at h
    linarith
  · have h := cmp ((1 + u) / 2) ⟨by linarith, by linarith⟩
    rw [show effort u = u by simp [effort, hlt]] at h
    nlinarith [sq_nonneg (1 - u)]

theorem discontinuous : ¬ Continuous effort := by
  intro hc
  exact unattained 0 ((Online.hasOptimum_iff (O := O) isCompact_Icc hc).mpr
    (Online.isFeasible_iff.mp (feasible 0)))

theorem missing {n : ℕ} (hn : 1 < n) (ℓ : ℤ) (q : ℕ) :
    ¬ O.feedbackLabel () n none 0 ℓ q := by
  rintro ⟨i, _, rfl, r, hs, ho, _, h⟩
  by_cases hi : i = 0
  · subst i
    rcases h with ⟨_, hq, _⟩ | ⟨_, hf⟩
    · omega
    · rw [hs] at hf
      exact hf (feasible _)
  · have hopt := ho 0 (Nat.pos_of_ne_zero hi)
    rw [hs] at hopt
    exact unattained _ ⟨_, hopt⟩

end
end ReplayUnattained
