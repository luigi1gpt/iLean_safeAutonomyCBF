module

import all Tests.RACBFSelection
import ILeanSafeAutonomyCBF.Adaptive.RelaxationNoise
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Remark 6.6: sharp reserve for an actual disturbed closed loop

Here x' = u + w, r' = ν. Both gains are the identity, the physical
constraint is x ≥ 0, and the auxiliary barrier is r − ra. From x = r = ra,
the feedback saturates both nominal rows. A constant worst disturbance
proves necessity for this controller over all horizons.
-/

open Set Filter Topology SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open SafeAutonomyCBF.RACBF Tests.RACBFSelection
open Examples.SingleIntegrator (integrator)

namespace Tests.RACBFNoise

noncomputable section

abbrev D := data 1

def feedback (ra : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  (ra - p.2.1, ra - p.2.2)

def budget (ra : ℝ) (i : ℕ) := if i = 0 then ra else 0

theorem shifted_degree (ra : ℝ) :
    A.HasRelativeDegreeOn (fun r ↦ r - ra) univ 1 := by
  refine hasRelativeDegreeOn_one_iff.mpr ⟨univ_nonempty, fun _ _ ↦
    differentiableAt_id.sub_const ra, ?_⟩
  intro z _ he
  have h : A.lieG (fun r ↦ r - ra) z 1 = 0 := DFunLike.congr_fun he 1
  erw [lieG, ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const ra).fderiv] at h
  exact one_ne_zero h

theorem shifted_row (ra t z ν : ℝ) :
    A.hocbfValue (D.reserve ra) D.β D.m (t, z) ν = ν + (z - ra) := by
  let c : ℝ → ℝ := fun r ↦ r - ra
  have dc : DifferentiableAt ℝ (c ∘ Prod.snd) (t, z) :=
    differentiableAt_snd.sub_const ra
  change A.hocbfValue (c ∘ Prod.snd) D.β 1 (t, z) ν = _
  rw [hocbfValue_one_eq_bookValue _ _ dc, bookValue_one_autonomous, cbfValue, lieF, lieG]
  have hd : HasFDerivAt c (ContinuousLinearMap.id ℝ ℝ) z :=
    (hasFDerivAt_id (𝕜 := ℝ) z).sub_const ra
  rw [hd.fderiv]
  change (0 : ℝ) + ν + 1 * (z - ra) = _
  ring

theorem shifted_certificate (ra : ℝ) :
    A.IsHOCBFWith (D.reserve ra) D.β D.m 0 := by
  apply isHOCBFWith_of_inputs
  · change A.HasHOCBFChain ((fun r ↦ r - ra) ∘ Prod.snd) D.β 1 0
    exact chain_one (shifted_degree ra) (contDiff_id.sub contDiff_const)
      (fun _ ↦ ⟨classKOn_linearGain zero_lt_one _, differentiable_id.const_mul 1⟩)
  · intro t _ z _
    refine ⟨ra - z, mem_univ _, ?_⟩
    rw [shifted_row]
    linarith

theorem tight (ra t : ℝ) (y : ℝ × ℝ) :
    value A A D t y (feedback ra (t, y)) = 0 ∧
    A.hocbfValue (D.reserve ra) D.β D.m (t, y.2) (feedback ra (t, y)).2 = 0 := by
  unfold feedback D
  rw [row, Examples.SingleIntegrator.value, shifted_row]
  constructor <;> ring

theorem sensitivity (p : ℝ × ℝ × ℝ) : ‖plantSensitivity A A D 0 p‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  have hf := (hasFDerivAt_fst (𝕜 := ℝ) (p := p.2)).comp p
    (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  have hs := (hasFDerivAt_snd (𝕜 := ℝ) (p := p.2)).comp p
    (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  have h : plantSensitivity A A D 0 p x = x := by
    change fderiv ℝ (fun z : ℝ × ℝ × ℝ ↦ z.2.1 - z.2.2) p (0, x, 0) = x
    erw [(hf.sub hs).fderiv]
    exact sub_zero x
  rw [h, one_mul]

def Robust (ra ρ : ℝ) : Prop :=
  ∀ (T : ℝ) (w : ℝ → ℝ) (y : ℝ → ℝ × ℝ),
    (∀ t ∈ Icc 0 T, |w t| ≤ ρ) → y 0 = (ra, ra) →
    IsSolutionOn (disturbed A A (feedback ra) w) y (Icc 0 T) →
    ∀ t ∈ Icc 0 T, 0 ≤ (y t).1

theorem protected_path {ra ρ : ℝ} (hra : 0 < ra) (hp : ρ ≤ ra) : Robust ra ρ := by
  intro T w y hw hy hx
  have hr := reserve_on (shifted_certificate ra).chain (fun _ _ _ h ↦ by
    change (1 : ℝ) * _ ≤ 0
    simpa using h.le) hx
  have hr₀ : (y 0).2 ∈ A.hocbfRegion (D.reserve ra) D.β D.m 0 := by
    rw [hy]
    intro i hi
    change i < 1 at hi
    obtain rfl : i = 0 := by omega
    exact sub_nonneg.mpr le_rfl
  have haux := hr hr₀ (fun t _ ↦ ⟨mem_univ _, (tight ra t (y t)).2.ge⟩)
  refine physical_of_reserve (D := D) (B := budget ra) (ρ := fun _ ↦ ρ)
    (main_chain A 1) hx ?_ ?_ ?_ ?_ (fun t _ ↦ (tight ra t (y t)).1.ge) haux le_rfl
  · rw [hy]
    intro i hi
    change i < 1 at hi
    obtain rfl : i = 0 := by omega
    exact sub_nonneg.mpr le_rfl
  · intro i hi
    change i < 1 at hi
    obtain rfl : i = 0 := by omega
    exact hra.le
  · apply covers_linear (c := fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
      (fun _ _ s ↦ (one_mul s).symm) rfl
    intro i hi
    change i < 1 at hi
    obtain rfl : i = 0 := by omega
    simpa [budget] using hp
  · intro i hi t ht
    change i < 1 at hi
    obtain rfl : i = 0 := by omega
    have he := rateError_bound (sensitivity (t, y t))
      (show ‖w t‖ ≤ ρ by rw [Real.norm_eq_abs]; exact hw t ht)
    rw [one_mul] at he
    exact (abs_le.mp he).1

def path (ra ρ t : ℝ) : ℝ × ℝ := (ra - ρ + ρ * Real.exp (-t), ra)

theorem start (ra ρ : ℝ) : path ra ρ 0 = (ra, ra) := by simp [path]

theorem solution (ra ρ T : ℝ) :
    IsSolutionOn (disturbed A A (feedback ra) (fun _ ↦ -ρ)) (path ra ρ) (Icc 0 T) := by
  intro t _
  have hd := (((hasDerivAt_id' t).neg.exp.const_mul ρ).const_add (ra - ρ))
  have h := (hd.hasDerivWithinAt (s := Icc 0 T)).prodMk
    ((hasDerivAt_const t ra).hasDerivWithinAt (s := Icc 0 T))
  have hv : disturbed A A (feedback ra) (fun _ ↦ -ρ) (t, path ra ρ t) =
      (ρ * (Real.exp (-t) * -1), 0) := by
    simp [disturbed, closedLoop, joint, augment, A, integrator, path, feedback]
    ring
  rw [hv]
  exact h

theorem threshold {ra ρ : ℝ} (hra : 0 < ra) (hρ : 0 ≤ ρ) : Robust ra ρ ↔ ρ ≤ ra := by
  refine ⟨fun h ↦ ?_, protected_path hra⟩
  have hn (t : ℝ) (ht : 0 ≤ t) : 0 ≤ (path ra ρ t).1 :=
    h t _ _ (fun _ _ ↦ by simp [abs_of_nonneg hρ]) (start ra ρ)
      (solution ra ρ t) t (right_mem_Icc.mpr ht)
  have ht : Tendsto (fun t ↦ (path ra ρ t).1) atTop (𝓝 (ra - ρ)) := by
    simpa only [path, mul_zero, add_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul ρ).const_add (ra - ρ)
  exact sub_nonneg.mp (ge_of_tendsto ht ((eventually_ge_atTop 0).mono hn))

theorem critical :
    Robust 1 1 ∧ ∀ t, (path 1 1 t).1 = Real.exp (-t) ∧ 0 < (path 1 1 t).1 := by
  refine ⟨(threshold zero_lt_one zero_le_one).mpr le_rfl, fun t ↦ ?_⟩
  simp [path, Real.exp_pos]

theorem overflow :
    IsSolutionOn (disturbed A A (feedback 1) (fun _ ↦ -2)) (path 1 2) (Icc 0 1) ∧
    path 1 2 0 = (1, 1) ∧ (∀ t, (path 1 2 t).2 = 1 ∧
      value A A D t (path 1 2 t) (feedback 1 (t, path 1 2 t)) = 0 ∧
      A.hocbfValue (D.reserve 1) D.β D.m (t, 1) 0 = 0) ∧ (path 1 2 1).1 < 0 := by
  refine ⟨solution _ _ _, start _ _, fun t ↦ ⟨rfl, (tight _ _ _).1, ?_⟩, ?_⟩
  · rw [shifted_row]
    norm_num
  · have h : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have hh : 2 * Real.exp (-1) < 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
      exact h
    change (1 : ℝ) - 2 + 2 * Real.exp (-1) < 0
    linarith

end

end Tests.RACBFNoise
