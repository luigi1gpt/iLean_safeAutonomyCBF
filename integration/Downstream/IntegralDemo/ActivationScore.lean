module

import ILeanSafeAutonomyCBF.Learning.ScoreDerivative
import all IntegralDemo.ParameterSearch
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.NormNum

/-! # A grid contact, a surrogate slope and a successful trial without a score

Both one-step experiments use the downstream integrator and zero input.
The boundary experiment has a fixed first index. Starting at one instead
keeps the residual strictly positive even at the final observation.
-/

open Filter Set SafeAutonomyCBF SafeAutonomyCBF.Learning
open IntegralDemo.ParameterSearch

namespace IntegralDemo.ActivationScore

noncomputable section

theorem fixed (p : ℝ) : A.RealizesNear (fun _ ↦ 0) p := by
  refine Offline.realizesNear_grid (A := A) (p := p) O.τ.strict Nat.zero_lt_one
    (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun q ↦ row q _) ?_ ?_
  · intro i hi
    omega
  · intro i hi
    omega

/-- Any local realization of this measured score has zero derivative. -/
theorem flat {D : ℝ → ℝ} {p : ℝ} (h : A.RealizesNear D p) :
    DifferentiableAt ℝ D p ∧ deriv D p = 0 := by
  have hd := (h.differentiableAt_iff (fixed p)).mpr (differentiableAt_const 0)
  have he : deriv D p = deriv (fun _ : ℝ ↦ (0 : ℝ)) p :=
    congrArg (fun f : ℝ →L[ℝ] ℝ ↦ f 1) (h.fderiv_eq (fixed p))
  exact ⟨hd, he.trans (hasDerivAt_const p (0 : ℝ)).deriv⟩

/-- With a constant accepting classifier every direction in the search
box minimizes the true linearized cost, for every local realization. -/
theorem exact_lp {D : ℝ → ℝ} {p v : ℝ} (h : A.RealizesNear D p) (hv : v ∈ Icc (-1 : ℝ) 1) :
    IsExactGuidedMin (fun _ ↦ 0) D id (Icc (-1) 1) p v := by
  rw [h.exactGuided_iff (fixed p)]
  refine ⟨differentiableAt_const _, ⟨hv, differentiableAt_const _, ?_⟩, ?_⟩
  · simp
  · exact isMinOn_iff.mpr fun _ _ ↦ by simp

/-- The surrogate agrees at one point and strictly improves at another
verified gain. The measured scores coincide and their slope is zero. -/
theorem proxy :
    A.Verified (1, 0) ∧ A.Verified (1 / 2, 0) ∧
    (1 : ℝ) - 1 = 0 ∧ (1 / 2 : ℝ) - 1 < 0 ∧
    deriv (fun q : ℝ ↦ q - 1) 1 = 1 ∧ ¬ A.RealizesNear (fun q ↦ q - 1) 1 := by
  have h := ((hasDerivAt_id' (1 : ℝ)).sub_const 1).deriv
  exact ⟨verified zero_lt_one, verified (by norm_num), sub_self _, by norm_num, h,
    fun he ↦ one_ne_zero (h.symm.trans (flat he).2)⟩

def inside : Online ℝ ℝ ℝ Unit := { O with initial := 1 }

def rest (_ : ℝ) : Trial ℝ ℝ := ⟨fun _ ↦ 1, fun _ ↦ (0, 0)⟩

def experiment (mode : Bool) := inside.offline () rest (fun _ ↦ 1) {1} mode

private theorem positive_row (p t : ℝ) : inside.value p () (t, 1) 0 = p := by
  change totalDerivative plant.timeDrift Prod.snd (t, 1) + powerGain p 1 1 +
    plant.timeLieG Prod.snd (t, 1) 0 = p
  rw [totalDerivative, fderiv_snd, map_zero, powerGain_of_nonneg zero_le_one, Real.rpow_one]
  change (0 : ℝ) + p * 1 + 0 = p
  simp

private theorem interior_solves {p : ℝ} (hp : 0 < p) : inside.Solves p (rest p) where
  screened := by
    intro j
    refine ⟨Nat.zero_lt_one, ?_⟩
    intro i hi
    change i < 1 at hi
    obtain rfl : i = 0 := by omega
    exact (zero_le_one : (0 : ℝ) ≤ 1)
  start := rfl
  optimal n _ := by
    refine ⟨Online.feasible_iff.mpr ⟨⟨le_rfl, zero_le_one⟩,
      fun _ ↦ hp.le.trans_eq (positive_row p (inside.τ.tick n)).symm, ?_⟩, ?_⟩
    · simp [rest, inside, O, ControlAffineSystem.clfValue, ControlAffineSystem.lieF,
        ControlAffineSystem.lieG]
    · intro z _
      change ‖(0 : ℝ)‖ ^ 2 + 1 * 0 ^ 2 ≤ ‖z.1‖ ^ 2 + 1 * z.2 ^ 2
      simpa using add_nonneg (sq_nonneg ‖z.1‖) (sq_nonneg z.2)
  ode _ _ := fun t _ ↦ by
    change HasDerivWithinAt (fun _ ↦ (1 : ℝ)) (0 + 0) _ t
    rw [zero_add]
    exact (hasDerivAt_const t _).hasDerivWithinAt

/-- Both observation modes fail to produce any score despite successful execution. -/
theorem no_contact (mode : Bool) {p : ℝ} (hp : 0 < p) :
    p ∈ (experiment mode).domain ∧ (experiment mode).success p ∧
    (∀ d, ¬ ((experiment mode).observe p).Score d) ∧
    ∀ D, ¬ (experiment mode).RealizesNear D p := by
  have hs := interior_solves hp
  have hn : ∀ d, ¬ ((experiment mode).observe p).Score d := by
    apply Observation.no_score
    intro t _
    have hr : ((experiment mode).observe p).residual t = p := by
      cases mode
      · exact positive_row p t
      · change inside.value p () (t, 1) (if t = inside.τ.tick 1 then 0 else 0) = p
        rw [ite_self]
        exact positive_row p t
    exact hr.trans_ne hp.ne'
  exact ⟨⟨fun _ _ _ ↦ ⟨hp, le_rfl⟩, hs.screened⟩, ⟨rfl, hs, rfl⟩, hn,
    Offline.not_realizesNear (not_exists.mpr hn)⟩

end
end IntegralDemo.ActivationScore
