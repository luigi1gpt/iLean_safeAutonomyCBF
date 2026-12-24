module

import ILeanSafeAutonomyCBF
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! # Definition 6.1 and Theorem 6.1 through the public entry point

At relative degree one the list of auxiliary states and inputs is empty.
We check every terminal weight in the definition, then run the physical
integrator with zero terminal weight and constant input one.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.PACBF

namespace IntegralDemo.ParameterAdaptive

noncomputable section

abbrev Z := Fin 0 → ℝ

def S : ControlAffineSystem ℝ ℝ where
  f _ := 0
  g _ := ContinuousLinearMap.id ℝ ℝ
  inputs := Icc 0 1
  closed_inputs := isClosed_Icc
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def A : ControlAffineSystem Z Z where
  f _ := 0
  g _ := 0
  inputs := univ
  closed_inputs := isClosed_univ
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def D : Data ℝ Z := ⟨1, id, fun _ _ ↦ 0, fun _ ↦ id, fun _ _ ↦ id⟩

def k (_ : ℝ × (ℝ × Z)) : ℝ × Z := (1, 0)

theorem row (y : ℝ × Z) (r : ℝ) (w : ℝ × Z) :
    value S A D y r w = w.1 + r * y.1 := by
  change (joint S A).lieF Prod.fst y + (joint S A).lieG Prod.fst y w + r * y.1 = _
  rw [lieF, lieG, (hasFDerivAt_fst (𝕜 := ℝ) (p := y)).fderiv]
  change 0 + 0 + w.1 + r * y.1 = _
  simp

theorem admissible (t : ℝ) (y : ℝ × Z) : k (t, y) ∈ decisions S A D t y.2 := by
  refine ⟨⟨zero_le_one, le_rfl⟩, mem_univ _, ?_⟩
  intro j hj
  change j + 1 < 1 at hj
  omega

/-- The same action witnesses the supremum for all r ≥ 0 on the region. -/
theorem certificate : IsPACBFWith S A D (value S A D) 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply hasRelativeDegreeOn_one_iff.mpr
    refine ⟨univ_nonempty, fun _ _ ↦ differentiableAt_id, ?_⟩
    intro z _ he
    have h : S.lieG id z 1 = 0 := DFunLike.congr_fun he 1
    simp [lieG, S, fderiv_id] at h
  · intro j hj
    change j + 1 < 1 at hj
    omega
  · exact fun _ _ ↦ ⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩, strictMono_id.strictMonoOn _, rfl⟩
  · intro j hj
    change j + 1 < 1 at hj
    omega
  · intro t _ y hy r hr
    refine le_iSup_of_le (⟨_, admissible t y⟩ : decisions S A D t y.2) (EReal.coe_nonneg.mpr ?_)
    change 0 ≤ value S A D y r (k (t, y))
    rw [row]
    exact add_nonneg zero_le_one (mul_nonneg hr (hy 0 Nat.one_pos))

example : IsPACBF S A id (fun _ _ ↦ 0) 1 0 :=
  ⟨D.α, D.β, certificate⟩

theorem regular : Regular S A D := by
  constructor
  · intro j hj
    change j < 1 at hj
    obtain rfl : j = 0 := by omega
    exact differentiable_fst
  · intro j hj
    change j + 1 < 1 at hj
    omega

theorem signs : Signs D :=
  ⟨fun _ _ _ hx ↦ hx.le, fun _ _ _ _ _ hx ↦ hx.le⟩

theorem executes (t : ℝ) (y : ℝ × Z) :
    k (t, y) ∈ PACBF.inputs S A D (value S A D) t y 0 := by
  refine ⟨admissible t y, ?_⟩
  rw [row, zero_mul, add_zero]
  exact zero_le_one

def path (t : ℝ) : ℝ × Z := (t + 1, 0)

theorem solution : IsSolution ((joint S A).closedLoop k) path := by
  intro t _
  have h := ((hasDerivAt_id' t).add_const 1).prodMk (hasDerivAt_const t (0 : Z))
  change HasDerivWithinAt path (0 + 0 + 1, (0 : Z) + 0) (Ici 0) t
  rw [zero_add, zero_add, zero_add]
  exact h.hasDerivWithinAt

theorem initial : path 0 ∈ safe S A D 0 := by
  constructor
  · intro j hj
    change j < 1 at hj
    obtain rfl : j = 0 := by omega
    change (0 : ℝ) ≤ 0 + 1
    simp
  · intro j hj
    change j + 1 < 1 at hj
    omega

/-- Invoke Theorem 6.1 on the entire ray for every safe-start solution. -/
theorem invariant :
    IsTimeVaryingInvariantFrom ((joint S A).closedLoop k) (safe S A D) 0 :=
  certificate.forwardInvariant (r := fun _ ↦ 0) regular signs (fun _ _ ↦ le_rfl)
    (fun y _ _ t _ ↦ executes t (y t))

/-- A concrete solution witnesses the ray result at initial position one. -/
example : ∃ y, IsSolution ((joint S A).closedLoop k) y ∧ (y 0).1 = 1 ∧
    ∀ t ≥ 0, 0 ≤ (y t).1 := by
  refine ⟨path, solution, zero_add _, fun t ht ↦ ?_⟩
  exact (invariant path solution initial t ht).1 0 Nat.one_pos

/-- The finite-interval API accepts solutions restricted to the interval. -/
theorem interval (T : ℝ) : ∀ t ∈ Icc (0 : ℝ) T, path t ∈ safe S A D t :=
  certificate.mem_on (k := k) (r := fun _ ↦ 0) regular signs
    (IsSolutionOn.mono (T := Ici 0) solution Icc_subset_Ici_self) initial
    (fun _ _ ↦ le_rfl) (fun t _ ↦ executes t (path t))

end

end IntegralDemo.ParameterAdaptive
