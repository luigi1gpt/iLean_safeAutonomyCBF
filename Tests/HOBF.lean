module

import ILeanSafeAutonomyCBF.HOCBF.HOBF
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two time-varying examples for Definition 3.2

For the common output b = x - t and identity gains, the first field gives a
moving half-line. The second gives a moving strip with an active upper face.
-/

open Set SafeAutonomyCBF

namespace HOBFTests

noncomputable section

def b (p : ℝ × ℝ) : ℝ := p.2 - p.1

def gain (_ : ℕ) : ℝ → ℝ := id

theorem db (p : ℝ × ℝ) :
    HasFDerivAt b (ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
  hasFDerivAt_snd.sub hasFDerivAt_fst

theorem first (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    hobfPsi F b gain 1 p = F p - 1 + b p := by
  change totalDerivative F b p + b p = _
  rw [totalDerivative, (db p).fderiv]
  rfl

theorem mem_two {F : ℝ × ℝ → ℝ} {t z : ℝ} :
    z ∈ hobfIntersection F b gain 2 t ↔ 0 ≤ z - t ∧ 0 ≤ hobfPsi F b gain 1 (t, z) := by
  constructor
  · intro h
    exact ⟨h 0 (by decide), h 1 (by decide)⟩
  · intro h i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact h.1
    · exact h.2

private theorem certificate {F : ℝ × ℝ → ℝ} {a : ℝ}
    (hreg : Differentiable ℝ (hobfPsi F b gain 1))
    (htop : ∀ t ≥ a, ∀ z ∈ hobfIntersection F b gain 2 t, 0 ≤ hobfPsi F b gain 2 (t, z)) :
    IsHOBFWith F b gain 2 a := by
  refine ⟨by decide, fun _ _ _ ↦ ?_, fun _ _ ↦ Or.inr ?_, ?_, htop⟩
  · exact (contDiff_snd.sub contDiff_fst).contDiffAt
  · exact ⟨⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩, strictMono_id.strictMonoOn _, rfl⟩,
      differentiable_id.differentiableOn⟩
  · intro i hi t _ z
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact (db _).differentiableAt
    · exact hreg _

namespace HalfLine

def field (p : ℝ × ℝ) := 1 - b p

theorem psi_one : hobfPsi field b gain 1 = 0 := by
  funext p
  rw [first, field, Pi.zero_apply]
  ring

theorem psi_two (p : ℝ × ℝ) : hobfPsi field b gain 2 p = 0 := by
  rw [hobfPsi_succ, psi_one]
  simp [totalDerivative, gain]

theorem region (t : ℝ) : hobfIntersection field b gain 2 t = Ici t := by
  ext z
  rw [mem_two, psi_one]
  simp [sub_nonneg]

theorem hobf (a : ℝ) : IsHOBFWith field b gain 2 a := by
  apply certificate
  · rw [psi_one]
    exact differentiable_const _
  · intro t _ z _
    exact (psi_two (t, z)).ge

/-- The same output also satisfies the order-one definition. Its single
constraint uses b, even though the top expression ψ₁ vanishes identically. -/
theorem order_one (a : ℝ) : IsHOBF field b 1 a ∧
    (∀ t, hobfIntersection field b gain 1 t = Ici t) := by
  have h := hobf a
  refine ⟨⟨gain, zero_lt_one, fun _ _ _ ↦ ?_, fun i hi ↦ h.gain i (by omega),
    fun i hi ↦ h.regular i (by omega), ?_⟩, ?_⟩
  · exact (contDiff_snd.sub contDiff_fst).contDiffAt
  · intro t _ z _
    simp [psi_one]
  · intro t
    ext z
    constructor
    · exact fun hz ↦ sub_nonneg.mp (hobf_nonneg_of_mem zero_lt_one hz)
    · intro hz i hi
      obtain rfl : i = 0 := by omega
      exact sub_nonneg.mpr hz

/-- The active last level has zero derivative everywhere, including at the
initial boundary. The strict sufficient condition cannot be necessary. -/
theorem active_zero (t : ℝ) :
    t ∈ hobfIntersection field b gain 2 t ∧
      hobfPsi field b gain 1 (t, t) = 0 ∧ hobfPsi field b gain 2 (t, t) = 0 := by
  simp [region, psi_one, psi_two]

theorem boundary_solution (a : ℝ) : IsSolutionFrom field id a := by
  intro t _
  simpa [field, b] using hasDerivWithinAt_id t (Ici a)

theorem invariant (a : ℝ) : IsTimeVaryingInvariantFrom field (fun t ↦ Ici t) a := by
  rw [← funext region]
  exact (hobf a).forwardInvariant_of_along (fun _ _ _ hr ↦ hr.le)
    (fun _ _ _ _ _ ↦ (psi_two _).ge)

/-- At a zero-derivative contact ψ₁ persists for any positive duration. -/
example (a : ℝ) : IsTimeVaryingInvariantFrom field (hobfIntersection field b gain 2) a := by
  apply ((hobf a).forwardInvariant_iff_tangency (fun _ _ _ hr ↦ hr.le)).mpr
  intro x _ _ t _ _ _ _
  obtain ⟨u, hu⟩ := exists_gt t
  exact ⟨u, hu, fun s _ ↦ by simp [psi_one]⟩

end HalfLine

namespace Strip

def field (p : ℝ × ℝ) := 2 - 2 * b p

theorem psi_one : hobfPsi field b gain 1 = fun p ↦ 1 - b p := by
  funext p
  rw [first, field]
  ring

theorem psi_two (p : ℝ × ℝ) : hobfPsi field b gain 2 p = b p := by
  change totalDerivative field (hobfPsi field b gain 1) p + hobfPsi field b gain 1 p = _
  rw [psi_one, totalDerivative, ((db p).const_sub 1).fderiv]
  change -(field p - 1) + (1 - b p) = b p
  rw [field]
  ring

theorem region (t : ℝ) : hobfIntersection field b gain 2 t = Icc t (t + 1) := by
  ext z
  rw [mem_two, psi_one, mem_Icc]
  change 0 ≤ z - t ∧ 0 ≤ 1 - (z - t) ↔ _
  exact and_congr sub_nonneg ⟨by intro h; linarith, by intro h; linarith⟩

theorem hobf (a : ℝ) : IsHOBFWith field b gain 2 a := by
  apply certificate
  · rw [psi_one]
    exact fun p ↦ (db p).differentiableAt.const_sub 1
  · intro t _ z hz
    rw [psi_two]
    exact hobf_nonneg_of_mem (by decide : 0 < 2) hz

/-- Strictness is checked at the upper face only. At the lower face ψ₂ = 0. -/
theorem active_faces (t : ℝ) :
    t + 1 ∈ hobfIntersection field b gain 2 t ∧ hobfPsi field b gain 1 (t, t + 1) = 0 ∧
      hobfPsi field b gain 2 (t, t + 1) = 1 ∧ hobfPsi field b gain 2 (t, t) = 0 := by
  simp [region, psi_one, psi_two, b]

theorem invariant (a : ℝ) : IsTimeVaryingInvariantFrom field (fun t ↦ Icc t (t + 1)) a := by
  rw [← funext region]
  apply (hobf a).forwardInvariant_of_strict (fun _ _ _ hr ↦ hr.le)
  intro t _ z _ hz
  change hobfPsi field b gain 1 (t, z) = 0 at hz
  rw [psi_one] at hz
  rw [psi_two, ← sub_eq_zero.mp hz]
  exact zero_lt_one

/-- The center of the moving strip is a global solution. -/
theorem center_solution (a : ℝ) : IsSolutionFrom field (fun t ↦ t + 1 / 2) a ∧
    a + 1 / 2 ∈ hobfIntersection field b gain 2 a := by
  constructor
  · intro t _
    have he : field (t, t + 1 / 2) = 1 := by
      rw [field, b]
      ring
    rw [he]
    exact ((hasDerivAt_id' t).add_const (1 / 2)).hasDerivWithinAt
  · rw [region, mem_Icc]
    constructor <;> linarith

/-- The condition on ψ₂ fails outside the strip, despite its invariance. -/
example (t : ℝ) : hobfPsi field b gain 2 (t, t - 1) < 0 := by
  rw [psi_two]
  simp [b]

end Strip

end

end HOBFTests
