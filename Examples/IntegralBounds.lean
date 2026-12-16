module

public import Examples.SingleIntegrator
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith

/-! # Equations (3.17) and (3.18) for a single integrator

For z' = ν both signed margins have order one. Unit gains turn the
two HOCBF rows into a translated interval for the auxiliary decision.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

namespace Examples.IntegralBounds

@[expose] public noncomputable section

abbrev integrator := SingleIntegrator.integrator

def bounds (l h : ℝ) : AuxiliaryBounds ℝ Unit where
  coord _ := id
  lo _ := l
  hi _ := h
  order _ := 1
  gain _ _ _ := id

theorem box (l h : ℝ) : (bounds l h).box = Icc l h := by
  ext z
  simp [AuxiliaryBounds.box, bounds]

theorem bounds_sign (l h : ℝ) : (bounds l h).SignCondition :=
  fun _ _ _ _ _ hr ↦ hr.le

private theorem smooth_margin (l h : ℝ) (j : Unit) (s : Bool) :
    ContDiff ℝ 1 ((bounds l h).margin j s) := by
  cases s
  · exact contDiff_snd.sub contDiff_const
  · exact contDiff_const.sub contDiff_snd

private theorem row (l h t z v : ℝ) (j : Unit) (s : Bool) :
    integrator.timeLieG ((bounds l h).margin j s) (t, z) v = if s then -v else v := by
  change fderiv ℝ (fun x ↦ (bounds l h).margin j s (t, x)) z v = _
  cases s
  · change fderiv ℝ (fun x ↦ x - l) z v = v
    erw [((hasFDerivAt_id (𝕜 := ℝ) z).sub_const l).fderiv]
    rfl
  · change fderiv ℝ (fun x ↦ h - x) z v = -v
    erw [((hasFDerivAt_id (𝕜 := ℝ) z).const_sub h).fderiv]
    rfl

theorem bounds_chain (l h a : ℝ) : (bounds l h).HasChains integrator a := by
  intro j s
  have hc := smooth_margin l h j s
  have hd := hc.differentiable one_ne_zero
  refine ⟨⟨⟨(a, 0), le_rfl, mem_univ _⟩, Nat.one_pos, ?_, ?_, ?_⟩,
    fun _ _ _ ↦ hc.contDiffAt, ?_, ?_, ?_, fun _ _ _ ↦ rfl⟩
  · intro i hi p _
    change i < 1 at hi
    obtain rfl : i = 0 := by omega
    exact hd p
  · intro i hi
    change i + 1 < 1 at hi
    omega
  · rintro ⟨t, z⟩ _ he
    have hn := DFunLike.congr_fun he 1
    change integrator.timeLieG ((bounds l h).margin j s) (t, z) 1 = 0 at hn
    rw [row] at hn
    cases s <;> simp at hn
  · exact fun _ _ ↦ Or.inr ⟨SingleIntegrator.id_classKOn _, differentiable_id.differentiableOn⟩
  · intro i hi t _ z
    change i < 1 at hi
    obtain rfl : i = 0 := by omega
    exact hd _
  · intro i hi
    change i + 1 < 1 at hi
    omega

private theorem value (l h t z v : ℝ) (j : Unit) (s : Bool) :
    integrator.hocbfValue ((bounds l h).margin j s) (fun _ ↦ id) 1 (t, z) v =
      if s then h - z - v else z - l + v := by
  rw [hocbfValue, hocbfPsi_succ, hocbfPsi_zero, row]
  have hd := hasFDerivAt_snd (𝕜 := ℝ) (p := (t, z))
  cases s
  · unfold totalDerivative
    change fderiv ℝ (fun p : ℝ × ℝ ↦ p.2 - l) (t,z) (1, (0 : ℝ)) + (z-l) + v = z-l+v
    rw [(hd.sub_const l).fderiv]
    simp
  · unfold totalDerivative
    change fderiv ℝ (fun p : ℝ × ℝ ↦ h - p.2) (t,z) (1, (0 : ℝ)) + (h-z) + -v = h-z-v
    rw [(hd.const_sub h).fderiv]
    simp [sub_eq_add_neg]

theorem inputs (l h t z : ℝ) :
    (bounds l h).inputs integrator (t, z) = Icc (l-z) (h-z) := by
  ext v
  change (_ ∧ ∀ j s, 0 ≤ integrator.hocbfValue ((bounds l h).margin j s)
    (fun _ ↦ id) 1 (t, z) v) ↔ l-z ≤ v ∧ v ≤ h-z
  simp only [value]
  constructor
  · rintro ⟨_, hv⟩
    have hlo : 0 ≤ z - l + v := hv () false
    exact ⟨by linarith, sub_nonneg.mp (hv () true)⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨mem_univ _, ?_⟩
    intro _ s
    cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> linarith

end
end Examples.IntegralBounds
