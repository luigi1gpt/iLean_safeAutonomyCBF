module

import ILeanSafeAutonomyCBF
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Checking two barrier inequalities only on the intersection can miss an exit -/

open SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem Set

namespace IntersectionCounterexample

noncomputable section

abbrev P := ℝ × ℝ

def plane : ControlAffineSystem P P where
  f := fun _ ↦ 0
  g := fun _ ↦ ContinuousLinearMap.id ℝ P
  inputs := univ
  closed_inputs := isClosed_univ
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def b₁ (p : P) := p.2
def b₂ (p : P) := -p.2 - p.1 * p.1
def k : ℝ × P → P := fun _ ↦ (1, 0)
def C := safeSet b₁ ∩ safeSet b₂

theorem d1 (p u : P) : plane.lieG b₁ p u = u.2 := by
  have h := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  change (fderiv ℝ (@Prod.snd ℝ ℝ) p) u = u.2
  rw [h.fderiv]
  rfl

theorem d2 (p u : P) : plane.lieG b₂ p u = -u.2 - (p.1 * u.1 + p.1 * u.1) := by
  have h := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have d := (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).fun_neg.fun_sub (h.fun_mul h)
  change (fderiv ℝ (fun i : P ↦ -i.2 - i.1 * i.1) p) u = _
  rw [d.fderiv]
  simp

theorem planeCBF (b : P → ℝ) (hb : ContDiff ℝ 1 b)
    (hreg : ∀ p, plane.lieG b p (0, 1) ≠ 0) : plane.IsCBFWith b id := by
  refine ⟨hb, Or.inr ⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩,
    strictMono_id.strictMonoOn _, rfl⟩, ?_, ?_⟩
  · intro p hp
    refine le_iSup_of_le (⟨0, mem_univ _⟩ : plane.inputs) (EReal.coe_nonneg.mpr ?_)
    simpa [cbfValue, lieF, plane] using (show 0 ≤ b p from hp)
  · intro p _ h
    exact hreg p (by rw [h]; rfl)

theorem intersection_singleton : C = {0} := by
  ext p
  constructor
  · intro hp
    have h₁ : 0 ≤ p.2 := hp.1
    have h₂ : 0 ≤ -p.2 - p.1 * p.1 := hp.2
    have hx : p.1 = 0 := by nlinarith
    have hy : p.2 = 0 := by nlinarith
    exact mem_singleton_iff.mpr (Prod.ext hx hy)
  · intro hp
    rw [mem_singleton_iff.mp hp]
    simp [C, safeSet, b₁, b₂]

/-- Both barriers are regular. At the sole common point both inequalities hold
with equality, but the constant velocity (1, 0) leaves the intersection. -/
theorem multi_counterexample :
    plane.IsCBFWith b₁ id ∧ plane.IsCBFWith b₂ id ∧ LocallyLipschitz k ∧
    (∀ t ≥ 0, ∀ p ∈ C, k (t, p) ∈ plane.safeInputs b₁ id p ∩ plane.safeInputs b₂ id p) ∧
    ¬ IsForwardInvariant (plane.closedLoop k) C := by
  refine ⟨planeCBF _ contDiff_snd (by intro p; simp [d1]),
    planeCBF _ (contDiff_snd.neg.sub (contDiff_fst.mul contDiff_fst)) (by intro p; simp [d2]),
    (LipschitzWith.const _).locallyLipschitz, ?_, ?_⟩
  · intro t _ p hp
    rw [intersection_singleton, mem_singleton_iff] at hp
    subst p
    have hr (b : P → ℝ) : plane.lieF b 0 = 0 := by simp [lieF, plane]
    refine ⟨⟨mem_univ _, ?_⟩, ⟨mem_univ _, ?_⟩⟩
    · simp [cbfValue, hr, d1, k, b₁]
    · simp [cbfValue, hr, d2, k, b₂]
  · intro h
    let x : ℝ → P := fun t ↦ t • ((1, 0) : P)
    have hx : IsSolution (plane.closedLoop k) x := by
      intro t _
      simpa [x, closedLoop, k, plane] using
        ((hasDerivAt_id' t).smul_const ((1, 0) : P)).hasDerivWithinAt (s := Ici 0)
    have h0 : x 0 ∈ C := by simp [x, C, safeSet, b₁, b₂]
    have hbad := (h x hx h0 1 zero_le_one).2
    norm_num [x, safeSet, b₂] at hbad

end

end IntersectionCounterexample
