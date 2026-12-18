module

public import Examples.ACCSampled
import ILeanSafeAutonomyCBF.Dynamics.GlobalExistence
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # A full sampling interval from a force and a positive lower speed bound

Clip the speed argument of the vector field to a compact interval. The
clipped field is globally Lipschitz. The speed comparison shows that the
solution never uses the modification during the prescribed hold.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open Examples.ACC (rel)

namespace Examples.ACCResistance.Model

@[expose] public noncomputable section

variable (A : Model) {x : ℝ × ℝ} {u d Δ : ℝ}

theorem hold_exists (hΔ : 0 < Δ) (hd : |A.acceleration x.1 u| < d)
    (hlo : 0 < x.1 - d * Δ) :
    ∃ y, y 0 = x ∧ IsSolutionOn (A.system.closedLoop fun _ ↦ u) y (Icc 0 Δ) ∧
      ∀ t ∈ Icc 0 Δ, 0 < (y t).1 := by
  let l := x.1 - d * Δ
  let h := x.1 + d * Δ
  have hl : l ≤ h := sub_le_self _ (mul_nonneg ((abs_nonneg _).trans hd.le) hΔ.le) |>.trans
    (le_add_of_nonneg_right (mul_nonneg ((abs_nonneg _).trans hd.le) hΔ.le))
  let g (v : ℝ) := A.system.f (v, 0) + A.system.g (v, 0) u
  have hg : ContDiff ℝ 1 g := by
    unfold g system
    dsimp only
    unfold movingResistance rel
    simp only [div_eq_mul_inv]
    fun_prop
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc (a := l) (b := h)) hg.locallyLipschitz.locallyLipschitzOn
  let F (z : ℝ × ℝ × ℝ) := g (projIcc l h hl z.2.1)
  have hc : IsForwardCompleteFrom F 0 :=
    isForwardCompleteFrom_of_lipschitz
      (fun _ _ ↦ hK.to_restrict.comp ((LipschitzWith.projIcc hl).comp LipschitzWith.prod_fst))
      (fun z ↦ continuousOn_const (c := F (0, z)))
  obtain ⟨y, hy, he⟩ := hc x
  have hy' : IsSolutionOn F y (Icc 0 Δ) := IsSolutionOn.mono (T := Ici 0) hy Icc_subset_Ici_self
  have hag (s : ℝ) (z : ℝ × ℝ) (hz : z.1 ∈ Icc l h) :
      F (s, z) = A.system.closedLoop (fun _ ↦ u) (s, z) := by
    change g (projIcc l h hl z.1) = _
    rw [projIcc_of_mem hl hz]
    rfl
  have hb : ∀ t ∈ Icc 0 Δ, (y t).1 ∈ Icc l h := by
    have h₁ := A.speed_bounds_of_agree (u := u) (d := d) hy'
      (by rw [he, sub_zero]; exact hag) (by rwa [he]) (by rwa [he, sub_zero])
    rw [he, sub_zero] at h₁
    exact h₁
  refine ⟨y, he, ?_, fun t ht ↦ hlo.trans_le (hb t ht).1⟩
  intro t ht
  rw [← hag t _ (hb t ht)]
  exact hy' t ht

variable (p q vd ε w : ℝ) (hw : 0 ≤ w) {sel : ℝ × ℝ → ℝ → Prop}

/-- The algebraic reserve makes every selected input executable. -/
theorem step_of_check (hΔ : 0 < Δ) (hsel : sel x u) (hc : A.HoldCheck p q x u d Δ) :
    ∃ z, A.holdStep sel Δ x z := by
  obtain ⟨y, hy, hs, hv⟩ := A.hold_exists hΔ hc.rate hc.moving
  exact ⟨y Δ, hΔ, u, hc.legal, hsel, y, hy, rfl, hs, hv⟩

/-- Only a force selection and algebraic tests at the current state
are needed. No existence of any solution or successor is assumed. -/
theorem recursive_of_selection (hp : 0 < p) (hq : 0 < q) (hΔ : 0 < Δ)
    {X : Set (ℝ × ℝ)} (hX : X ⊆ A.sampleDomain p)
    (hs : ∀ x ∈ X, (A.program p q vd ε w hw x).IsFeasible →
      0 ≤ A.candidate p q x → (∃ u, sel x u) ∧
      ∀ u, sel x u → ∃ c, A.HoldCheck p q x u c Δ) :
    IsFeasibilityConstraintOn X (fun x ↦ (A.program p q vd ε w hw x).IsFeasible)
      (A.holdStep sel Δ) (A.candidate p q) := by
  refine A.recursive_of_check p q vd ε w hw hp hq hX ?_ ?_
  · intro z hz hf hφ
    obtain ⟨⟨v, hv⟩, hcheck⟩ := hs z hz hf hφ
    obtain ⟨c, hc⟩ := hcheck v hv
    exact A.step_of_check p q hΔ hv hc
  · intro z hz hf hφ v _ hv
    exact (hs z hz hf hφ).2 v hv

end
end Examples.ACCResistance.Model
