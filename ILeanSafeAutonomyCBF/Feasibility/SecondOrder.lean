module

public import ILeanSafeAutonomyCBF.Feasibility.Zero
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# A quantitative repair for relative degree two

For identity gains scaled by k and l, the correction is
(k + l) ψ₁ − k² b. On the *weighted* region its negative part is
bounded by k² b. This estimate needs no bound on the velocity.
-/

public section

open Set

namespace SafeAutonomyCBF.ControlAffineSystem

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  {S : ControlAffineSystem E U} {c : E → ℝ} {X : Set E} {p : ℕ → ℝ} {x : E}

/-- Only the first weight changes the order-two initial region. -/
theorem mem_linear_penalty_region_iff {t : ℝ} :
    x ∈ S.hocbfRegion (c ∘ Prod.snd) (penaltyGain p (fun _ ↦ id)) 2 t ↔
      0 ≤ c x ∧ 0 ≤ S.lieF c x + p 0 * c x := by
  rw [mem_hocbfRegion_iff]
  simp only [hocbfPsi_autonomous, Function.comp_apply]
  constructor
  · exact fun h ↦ ⟨h 0 (by decide), h 1 (by decide)⟩
  · intro h i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact h.1
    · exact h.2

/-- The recursive and printed rows coincide. At ψ₁ = 0 the second
weight has no effect and the entire loss is exactly (p 0)² c x. -/
theorem linear_penalty_values (hd : S.HasRelativeDegreeOn c X 2) (hx : x ∈ X)
    (p : ℕ → ℝ) (t : ℝ) (u : U) :
    let α := penaltyGain p (fun _ ↦ id)
    let v := S.iteratedLieF c 2 x + S.lieG (S.lieF c) x u +
      (p 0 + p 1) * (S.lieF c x + p 0 * c x) - p 0 ^ 2 * c x
    S.hocbfValue (c ∘ Prod.snd) α 2 (t, x) u = v ∧ S.autonomousValue c α 2 x u = v := by
  have hc : DifferentiableAt ℝ c x := hd.smooth 0 (by decide) x hx
  have hf : DifferentiableAt ℝ (S.lieF c) x := hd.smooth 1 (by decide) x hx
  have hg : fderiv ℝ c x (S.g x u) = 0 :=
    DFunLike.congr_fun (hd.lower 0 (by decide) x hx) u
  have hmul := hc.hasFDerivAt.const_mul (p 0)
  have hsum := hf.hasFDerivAt.add hmul
  dsimp only
  rw [hocbfValue, hocbfPsi_autonomous, hocbfPsi_autonomous, autonomousValue,
    show (2 : ℕ) - 1 = 1 by decide, Finset.sum_range_one]
  change S.lieF (fun y ↦ S.lieF c y + p 0 * c y) x +
      p 1 * (S.lieF c x + p 0 * c x) +
      S.lieG (fun y ↦ S.lieF c y + p 0 * c y) x u = _ ∧
    S.iteratedLieF c 2 x + S.lieG (S.lieF c) x u +
      S.lieF (fun y ↦ p 0 * c y) x + p 1 * (S.lieF c x + p 0 * c x) = _
  simp only [iteratedLieF_succ, iteratedLieF_zero, lieF, lieG, ContinuousLinearMap.comp_apply]
  erw [hsum.fderiv, hmul.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, hg]
  constructor <;> ring

/-- A sufficient bound for a whole state domain, allowing boundary
membership. The unweighted row has a pointwise witness of margin δ.
Any nonnegative weights with (p 0)² B ≤ δ work, even for noncompact X. -/
theorem compatible_linear_penalty_of_margin (hd : S.HasRelativeDegreeOn c X 2)
    {B δ : ℝ} (hb : ∀ x ∈ X, c x ≤ B)
    (hs : ∀ x ∈ X, ∃ u ∈ S.inputs, δ ≤ S.iteratedLieF c 2 x + S.lieG (S.lieF c) x u)
    (hp : 0 ≤ p 0) (hq : 0 ≤ p 1) (hδ : p 0 ^ 2 * B ≤ δ) :
    S.PenaltyCompatibleOn c (fun _ ↦ id) 2 X p := by
  intro x hx t hmem
  obtain ⟨u, hu, hm⟩ := hs x hx
  have h₁ := (mem_linear_penalty_region_iff.mp hmem).2
  obtain ⟨hrec, hbook⟩ := linear_penalty_values hd hx p t u
  refine ⟨u, ⟨hu, ?_⟩, ?_⟩
  all_goals
    first | rw [hrec] | rw [hbook]
    exact sub_nonneg.mpr (((mul_le_mul_of_nonneg_left (hb x hx) (sq_nonneg _)).trans
      (hδ.trans hm)).trans (le_add_of_nonneg_right (mul_nonneg (add_nonneg hp hq) h₁)))

end SafeAutonomyCBF.ControlAffineSystem
