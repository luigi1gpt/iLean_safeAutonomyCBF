module

import all Tests.RACBFSelection
import ILeanSafeAutonomyCBF.Synthesis.RelaxationGeometry
import Mathlib.Tactic.NormNum

/-! # Scope of the zero-state and dimension observations on pp. 89–90

The zero path is a diagnostic of (6.25) and (6.27) alone. It is not a
strictly positive start. The original and transformed commands can differ.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.RACBF SafeAutonomyCBF.ControlAffineSystem
open Tests.RACBFSelection (A data chain_one)

namespace Tests.RACBFScope

noncomputable section

/-- An affine, already input-output linearizable example r' = 1 + ν. -/
def shifted : ControlAffineSystem ℝ ℝ where
  f _ := 1
  g := A.g
  inputs := univ
  closed_inputs := isClosed_univ
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := A.gain_lip

theorem row (t r ν : ℝ) :
    shifted.hocbfValue (id ∘ Prod.snd) (data 1).β 1 (t, r) ν = 1 + ν + r := by
  rw [hocbfValue_one_eq_bookValue _ _ (differentiableAt_id.comp _ differentiableAt_snd),
    bookValue_one_autonomous]
  simp [data, cbfValue, lieF, lieG, shifted, A, Examples.SingleIntegrator.integrator, fderiv_id]

theorem certified : shifted.IsHOCBFWith (id ∘ Prod.snd) (data 1).β 1 0 := by
  have hd : shifted.HasRelativeDegreeOn id univ 1 := hasRelativeDegreeOn_one_iff.mpr
    ⟨univ_nonempty, fun _ _ ↦ differentiableAt_id, fun x _ h ↦ by
      have he : shifted.lieG id x 1 = 0 := DFunLike.congr_fun h 1
      simp [shifted, A, Examples.SingleIntegrator.integrator, lieG, fderiv_id] at he⟩
  apply isHOCBFWith_of_inputs (chain_one hd contDiff_id (fun _ ↦
    ⟨classKOn_linearGain zero_lt_one _, differentiable_id.const_mul 1⟩))
  intro t _ r _
  refine ⟨-1-r, mem_univ _, ?_⟩
  erw [row]
  linarith

theorem zero_path_nonzero_command :
    IsSolution (shifted.closedLoop (fun _ ↦ -1)) (fun _ ↦ 0) ∧
    (∀ t, (-1 : ℝ) ∈ auxInputs shifted (data 1) t 0) ∧ (-1 : ℝ) ≠ 0 := by
  refine ⟨?_, fun t ↦ ⟨mem_univ _, ?_⟩, by norm_num⟩
  · intro t _
    change HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) (1 + -1) (Ici 0) t
    rw [add_neg_cancel]
    exact (hasDerivAt_const t _).hasDerivWithinAt
  · change 0 ≤ shifted.hocbfValue (id ∘ Prod.snd) (data 1).β 1 (t, 0) (-1)
    rw [row]
    norm_num

/-- At a stationary origin with zero drift and injective actuation there
is no command bias. The stationary equation comes from the actual ODE. -/
theorem zero_command {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {P : ControlAffineSystem Z ℝ} {ν : ℝ} (hf : P.f 0 = 0)
    (hg : Function.Injective (P.g 0)) (hs : P.f 0 + P.g 0 ν = 0) : ν = 0 := by
  rw [hf, zero_add] at hs
  exact hg (hs.trans (map_zero _).symm)

example (q m : ℕ) : q + 2 < q + 2 * m - 1 ↔ 2 ≤ m := by omega

example : Module.finrank ℝ ((ℝ × ℝ) × ℝ) = 3 := by
  rw [decision_finrank, Module.finrank_self]

end

end Tests.RACBFScope
