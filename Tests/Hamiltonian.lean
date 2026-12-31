module

import ILeanSafeAutonomyCBF.OptimalControl.HamiltonianRows
import ILeanSafeAutonomyCBF.OptimalControl.QuadraticTrip
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Degeneracy of an active control bound (§8.2.1)

The unit trip saturates the upper bound throughout. Its normal upper multiplier
is forced to be β − 1, which vanishes for β = 1 despite global optimality.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.FreeOCP SafeAutonomyCBF.QuadraticTrip

namespace HamiltonianTests

noncomputable section

def D := P (fun _ ↦ 0) (fun _ ↦ le_rfl) 1

def B := ContinuousLinearMap.id ℝ ℝ

theorem model_linear : D.LinearModel 0 B := ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

theorem valid : D.Valid (trip 1) :=
  valid_trip _ continuous_const one_pos (by norm_num)

theorem dynamics (t : ℝ) (ht : t ∈ Icc 0 1) :
    HasDerivWithinAt (trip 1).x (0 + B ((trip 1).u t)) (Icc 0 1) t :=
  (model_linear.solution_iff _).mp valid.1.solution t ht

theorem optimum {β : ℝ} (hb : 1 ≤ β) : D.IsOptimal β (trip 1) := by
  refine ⟨valid, fun p hp ↦ ?_⟩
  have hpos : 0 < p.T := hp.1.time
  have hT : 1 ≤ p.T := by
    simpa using (div_le_iff₀ hpos).mp (mean_le_cap hp.1)
  unfold D
  rw [cost_trip _ continuous_const _ _ one_pos]
  refine le_trans ?_ (value_le hp continuous_const β)
  norm_num [value]
  have hbt : 1 ≤ β * p.T := one_le_mul_of_one_le_of_one_le hb hT
  apply (mul_le_mul_iff_left₀ hpos).mp
  rw [add_mul, add_mul, inv_mul_cancel₀ hpos.ne']
  nlinarith only [mul_nonneg (sub_nonneg.mpr hT) (sub_nonneg.mpr hbt)]

/-- The other four families of multipliers are zero. -/
def weights (β : ℝ) : Multipliers Unit Unit Unit :=
  ⟨fun _ ↦ β - 1, 0, 0, 0, 0⟩

theorem path {β : ℝ} (hb : 1 ≤ β) {t : ℝ} (ht : t ∈ Icc 0 1) :
    D.Complementary t 1 (weights β) := by
  constructor <;> intro i <;>
    norm_num [D, P, InputBox.scalar, weights, SlackPair] <;> linarith [ht.1, ht.2]

theorem active (t : ℝ) : D.box.coord () ((trip 1).u t) = D.box.upper () := by
  norm_num [D, P, InputBox.scalar, trip]

theorem control_partial (t x : ℝ) :
    HasFDerivAt (fun u ↦ D.C x u t) (price 2) 1 := by
  have hd := ((hasDerivAt_id' (1 : ℝ)).pow 2).add_const (0 : ℝ)
  have he : ContinuousLinearMap.toSpanSingleton ℝ (2 : ℝ) = price 2 := by
    apply ContinuousLinearMap.ext
    intro z
    simp [price, mul_comm]
  simpa [D, P, he] using hd.hasFDerivAt

/-- Use the actual derivative of (8.10), rather than just its value at u = 1. -/
theorem forced {β : ℝ} {v : ℝ →L[ℝ] ℝ} {μ : Multipliers Unit Unit Unit}
    (hc : D.Complementary 1 1 μ)
    (he : D.augmented 0 B β 1 1 1 v μ = 0)
    (hu : HasFDerivAt (fun u ↦ D.augmented 0 B β 1 1 u v μ) (0 : ℝ →L[ℝ] ℝ) 1) :
    μ.upperU () = β - 1 := by
  have hl := (hc.lowerU ()).zero_of_strict (by norm_num [D, P, InputBox.scalar])
  rw [hc.value] at he
  norm_num [hamiltonian, D, P, B] at he
  have hd := augmented_input 0 B β 1 v (control_partial 1 1) μ
  have h := DFunLike.congr_fun (hd.unique hu) 1
  norm_num [D, P, InputBox.scalar, price, B, hl] at h
  linarith

theorem terminal (β : ℝ) :
    D.augmented 0 B β 1 1 1 (price (-(1 + β))) (weights β) = 0 := by
  simp [D, P, hamiltonian, InputBox.scalar, B, augmented, weights, price]

theorem stationary (β t : ℝ) :
    HasFDerivAt (fun u ↦ D.augmented 0 B β t t u (price (-(1 + β))) (weights β))
      (0 : ℝ →L[ℝ] ℝ) 1 := by
  have hd := augmented_input 0 B β t (price (-(1 + β))) (control_partial t t) (weights β)
  convert hd using 1
  apply ContinuousLinearMap.ext
  intro z
  simp [D, P, InputBox.scalar, B, price, weights]
  ring

theorem adjoint (β t : ℝ) :
    HasFDerivAt (fun x ↦ D.augmented 0 B β t x 1 (price (-(1 + β))) (weights β))
      (0 : ℝ →L[ℝ] ℝ) t ∧
    HasDerivWithinAt (fun _ ↦ price (-(1 + β))) 0 (Icc (0 : ℝ) 1) t := by
  have hx : HasFDerivAt (fun x ↦ D.C x 1 t) (0 : ℝ →L[ℝ] ℝ) t :=
    hasFDerivAt_const (𝕜 := ℝ) (D.C t 1 t) t
  refine ⟨?_, (hasDerivAt_const t _).hasDerivWithinAt⟩
  simpa [weights] using augmented_state 0 B β t (price (-(1 + β))) hx (weights β)

/-- All the displayed equalities hold for a single choice of dual data
on the saturated arc, with the fixed target multiplier equal to v. -/
theorem certificate {β : ℝ} (hb : 1 ≤ β) :
    let v := price (-(1 + β))
    D.augmented 0 B β 1 1 1 v (weights β) = 0 ∧
    ∀ t ∈ Icc (0 : ℝ) 1,
      D.Complementary t 1 (weights β) ∧
      HasFDerivAt (fun u ↦ D.augmented 0 B β t t u v (weights β)) (0 : ℝ →L[ℝ] ℝ) 1 ∧
      HasFDerivAt (fun x ↦ D.augmented 0 B β t x 1 v (weights β)) (0 : ℝ →L[ℝ] ℝ) t ∧
      HasDerivWithinAt (fun _ ↦ v) 0 (Icc (0 : ℝ) 1) t :=
  ⟨terminal β, fun t ht ↦ ⟨path hb ht, stationary β t, adjoint β t⟩⟩

/-- At β = 1 the active row is forced to carry zero at the terminal time.
The supplied dual data satisfy stationarity and the adjoint equation on the whole arc. -/
theorem degenerate :
    D.IsOptimal 1 (trip 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, D.box.coord () ((trip 1).u t) = D.box.upper () ∧
      D.Complementary t 1 (weights 1)) ∧
    (weights 1).upperU () = 0 ∧
    ∀ (v : ℝ →L[ℝ] ℝ) (μ : Multipliers Unit Unit Unit), D.Complementary 1 1 μ →
      D.augmented 0 B 1 1 1 1 v μ = 0 →
      HasFDerivAt (fun u ↦ D.augmented 0 B 1 1 1 u v μ) (0 : ℝ →L[ℝ] ℝ) 1 →
      μ.upperU () = 0 :=
  ⟨optimum le_rfl, fun t ht ↦ ⟨active t, path le_rfl ht⟩, sub_self _,
    fun _ _ hc he hu ↦ (forced hc he hu).trans (sub_self _)⟩

/-- At β = 2, the same active point has a positive multiplier. Values agree
but the reduced Hamiltonian is not stationary at u = 1. -/
theorem positive :
    D.IsOptimal 2 (trip 1) ∧ (weights 2).upperU () = 1 ∧
    ¬ HasFDerivAt (fun u ↦ D.hamiltonian 0 B 2 1 1 u (price (-3))) (0 : ℝ →L[ℝ] ℝ) 1 := by
  have hm := forced (path (by norm_num : (1 : ℝ) ≤ 2) (right_mem_Icc.mpr zero_le_one))
    (terminal 2) (stationary 2 1)
  refine ⟨optimum (by norm_num), hm.trans (by norm_num), fun he ↦ ?_⟩
  have hd := hamiltonian_input 0 B 2 (price (-3)) (control_partial 1 1)
  have h := DFunLike.congr_fun (hd.unique he) 1
  norm_num [B, price] at h

/-- Check the reduced equations separately. Stationarity also happens to
hold for this active solution at β = 1. -/
theorem reduced :
    D.Extremal 0 B 1 (trip 1) (fun _ ↦ price (-2)) (price (-2)) := by
  apply integrator_extremal
  · exact fun t _ ↦ hasDerivAt_const _ _
  · intro t _
    simpa [D, P, trip] using ((hasDerivAt_id' (1 : ℝ)).pow 2).add_const (0 : ℝ)
  · norm_num [D, P, trip]

theorem expanded (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    price 2 + (price (-2)).comp B = 0 := by
  have hx (s : ℝ) (_ : s ∈ Icc D.t₀ (trip 1).T) :
      HasFDerivAt (fun x ↦ D.C x ((trip 1).u s) s) (0 : ℝ →L[ℝ] ℝ) ((trip 1).x s) :=
    hasFDerivAt_const _ _
  have hu (s : ℝ) (_ : s ∈ Icc D.t₀ (trip 1).T) :
      HasFDerivAt (fun u ↦ D.C ((trip 1).x s) u s) (price 2) ((trip 1).u s) := by
    simpa [trip] using control_partial s ((trip 1).x s)
  have he := (extremal_iff (cx := fun _ ↦ 0) (cu := fun _ ↦ price 2) hx hu).mp reduced
  exact he.2.1 t ht

theorem adjoint_partial (t : ℝ) :
    HasFDerivAt (fun x ↦ D.hamiltonian 0 B 1 t x 1 (price (-2))) (0 : ℝ →L[ℝ] ℝ) t := by
  have hx : HasFDerivAt (fun x ↦ D.C x 1 t) (0 : ℝ →L[ℝ] ℝ) t :=
    hasFDerivAt_const _ _
  simpa using hamiltonian_state 0 B 1 (price (-2)) hx

/-- In the interior, every complementary choice gives the same function,
including at trial points outside the box. -/
theorem strictly_inside (μ : Multipliers Unit Unit Unit) (hc : D.Complementary 0 0 μ)
    (x u : ℝ) :
    μ = Multipliers.zero ∧
    D.augmented 0 B 2 0 x u (price 1) μ = D.hamiltonian 0 B 2 0 x u (price 1) := by
  have hi : D.Inactive 0 0 := by norm_num [Inactive, D, P, InputBox.scalar]
  exact ⟨hc.zero_of_inactive hi, hc.reduction 0 B 2 0 (price 1) hi x u⟩

theorem interior_example (x u : ℝ) :
    D.augmented 0 B 2 0 x u (price 1) Multipliers.zero =
      D.hamiltonian 0 B 2 0 x u (price 1) := by
  apply (strictly_inside _ _ x u).2
  rw [zero_complementary_iff]
  norm_num [D, P, model]

end

end HamiltonianTests
