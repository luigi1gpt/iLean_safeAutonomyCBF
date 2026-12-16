module

import Examples.UnicycleLiftedDegree
import Examples.UnicycleSafety
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.NormNum

/-! # Counterexample 41. The sign of the unicycle constraint changes

The point lies strictly inside the three lower-level constraints. The
printed formula accepts the input, while the derivative recursion rejects it.
This is a pointwise counterexample to the expansion, not a trajectory exit.
-/

open Examples.Unicycle SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

namespace UnicycleCounterexample

noncomputable section

def z : State := (3, 4, 1, 0, 0)
def y : Aug := (z, -2)

theorem radius_five : radius z = 5 := by
  norm_num [radius, X, Y, z, Real.sqrt_eq_iff_eq_sq]

theorem noncentral : radius z ≠ 0 := by
  rw [radius_five]
  norm_num

theorem initial (t : ℝ) :
    (augmented 1).hocbfPsi (lifted 3) unitGains 0 (t, y) = 2 ∧
    (augmented 1).hocbfPsi (lifted 3) unitGains 1 (t, y) = 2.6 ∧
    (augmented 1).hocbfPsi (lifted 3) unitGains 2 (t, y) = 2.128 := by
  unfold y
  rw [first 1 3 noncentral, second_level 1 3 noncentral]
  simp only [hocbfPsi_zero, lifted, second, driftTwo, driftN, H, K, rate, margin,
    N, radius_five]
  norm_num [z, X, Y, V, angle, yaw, P, Q]

theorem printed_value : printed 1 3 z (0, -2) 0 = 881 / 3125 := by
  simp only [printed, driftThree, driftH, driftK, driftTwo, driftN, H, K, rate, margin,
    N, radius_five]
  norm_num [z, X, Y, V, angle, yaw, P, Q]

theorem missing : omitted 1 z (-2) = -64 / 125 := by
  simp only [omitted, driftN, H, N, K, radius_five]
  norm_num [z, X, Y, V, angle, yaw, P, Q]

theorem recursive_value (t : ℝ) :
    (augmented 1).hocbfValue (lifted 3) unitGains 3 (t, y) (0, 0) = -719 / 3125 := by
  rw [y, full_value 1 3 noncentral, printed_value, missing]
  norm_num

/-- Both control channels are active. A fixed force of −2 and the candidate
decision (u₁, ν) = (0, 0) give a false positive in the printed formula. -/
theorem false_positive (t : ℝ) :
    N z ≠ 0 ∧ V z * K z ≠ 0 ∧
    (∀ i < 3, 0 < (augmented 1).hocbfPsi (lifted 3) unitGains i (t, y)) ∧
    0 < printed 1 3 z (0, -2) 0 ∧
    (augmented 1).hocbfValue (lifted 3) unitGains 3 (t, y) (0, 0) < 0 ∧
    ((0, 0) : Input) ∉ (augmented 1).hocbfInputs (lifted 3) unitGains 3 (t, y) := by
  have hv := recursive_value t
  have hi := initial t
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [N, radius_five]
    norm_num [z, X, Y, angle, P]
  · rw [K, radius_five]
    norm_num [z, X, Y, V, angle, Q]
  · intro i hi'
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · rw [hi.1]; norm_num
    · rw [hi.2.1]; norm_num
    · rw [hi.2.2]; norm_num
  · rw [printed_value]; norm_num
  · rw [hv]; norm_num
  · intro h
    have hne := h.2
    rw [hv] at hne
    norm_num at hne

theorem channels :
    (sys 1).HasRelativeDegreeSetOn (margin 3) {z} directions orders ∧
      (sys 1).HasRelativeDegreeOn (margin 3) {z} 2 := by
  have hf := false_positive 0
  have hc := (degree_pair_iff 1 3 zero_lt_one (Set.singleton_nonempty z)
    (by simpa using noncentral)).mpr ⟨by simpa using hf.2.1, by simpa using hf.1⟩
  exact ⟨hc, overall_degree 1 3 hc⟩

/-- An exact integral curve through the test point, with constant force.
Only a neighbourhood of t = 0 is needed for the differential comparison. -/
def path (s : ℝ) : State := (3 + s - s * s, 4, 1 - (s + s), 0, 0)

def control (_ : ℝ × State) : Input := (0, -2)

theorem solution : IsSolutionOn ((sys 1).closedLoop control) path Set.univ := by
  intro t _
  have hd := hasDerivAt_id' t
  have h0 := hasDerivAt_const t (0 : ℝ)
  have h4 := hasDerivAt_const t (4 : ℝ)
  have h := ((hd.const_add 3).sub (hd.mul hd)).prodMk
    (h4.prodMk (((hd.add hd).const_sub 1).prodMk (h0.prodMk h0)))
  rw [closedLoop, dynamics]
  simpa [flow, V, yaw, angle, path, control, one_add_one_eq_two] using!
    h.hasDerivWithinAt (s := Set.univ)

/-- The three successive derivatives of the clearance have the expected
exact values on the original (unaugmented) trajectory. -/
theorem derivatives_at_zero :
    HasDerivWithinAt (fun s ↦ margin 3 (path s)) (3 / 5) Set.univ 0 ∧
    HasDerivWithinAt (fun s ↦ rate (path s)) (-134 / 125) Set.univ 0 ∧
    HasDerivWithinAt (fun s ↦ accel 1 (path s, -2)) (-2544 / 3125) Set.univ 0 := by
  have hz : path 0 = z := by norm_num [path, z]
  have hn : radius (path 0) ≠ 0 := by rw [hz]; exact noncentral
  have h₁ := deriv_margin 3 solution (Set.mem_univ 0) hn
  have h₂ := deriv_rate solution (Set.mem_univ 0) hn
  have h₃ := deriv_accel 3 solution (Set.mem_univ 0) hn
    (hasDerivAt_const (0 : ℝ) (-2 : ℝ)).hasDerivWithinAt
  rw [hz] at h₁ h₂ h₃
  have hval : rate z = 3 / 5 ∧ accel 1 (z, -2) = -134 / 125 ∧ margin 3 z = 2 := by
    simp only [rate, accel, driftTwo, driftN, H, K, margin, N, radius_five]
    norm_num [P, Q, z, angle, yaw, X, Y, V]
  simp only [control, printed_value, missing, hval.1, hval.2.1, hval.2.2] at h₁ h₂ h₃
  refine ⟨h₁, h₂, ?_⟩
  norm_num at h₃ ⊢
  exact h₃

theorem lifted_channels :
    (augmented 1).HasRelativeDegreeSetOn (liftedMargin 3) {y} directions (fun _ ↦ 3) := by
  rw [lifted_pair_iff 1 3 zero_lt_one (Set.singleton_nonempty y)
    (by simpa [y] using noncentral), Set.image_singleton]
  exact channels.1

/-- For *any* force interval containing −2, ν = 0 satisfies the auxiliary
bounds. The corrected test rejects (0,0) but accepts (1,0). -/
theorem decisions (l h t : ℝ) (hf : (-2 : ℝ) ∈ Set.Icc l h) :
    (0, 0) ∈ (extension 1 l h).domain (t, y) ∧
    (0, 0) ∉ (extension 1 l h).inputs (margin 3) unitGains 3 (t, y) ∧
    (1, 0) ∈ (extension 1 l h).inputs (margin 3) unitGains 3 (t, y) := by
  have hv : (0 : ℝ) ∈ Set.Icc (l - -2) (h - -2) :=
    ⟨sub_nonpos.mpr hf.1, sub_nonneg.mpr hf.2⟩
  unfold y
  rw [joint_input_iff 1 l h 3 t noncentral, joint_input_iff 1 l h 3 t noncentral,
    printed_value, missing]
  refine ⟨⟨Set.mem_univ _, ?_⟩, ?_, hv, ?_⟩
  · change (0 : ℝ) ∈ (Examples.IntegralBounds.bounds l h).inputs
      Examples.IntegralBounds.integrator (t, -2)
    rw [Examples.IntegralBounds.inputs]
    exact hv
  · norm_num
  · simp only [printed, driftThree, driftH, driftK, driftTwo, driftN, H, K, rate, margin,
      N, radius_five]
    norm_num [z, X, Y, V, angle, yaw, P, Q]

/-- The exact curve is a test of a pointwise inequality only. Its y-coordinate
stays at 4, so in fact its clearance from the radius-3 obstacle never drops
below 1. No sign restriction on speed is imposed by the model (3.11). -/
theorem path_clearance (s : ℝ) : 1 ≤ margin 3 (path s) := by
  rw [margin, le_sub_iff_add_le, radius]
  apply Real.le_sqrt_of_sq_le
  have h : Y (path s) = 4 := rfl
  rw [h, show (1 + 3 : ℝ) ^ 2 = 4 * 4 by norm_num]
  exact le_add_of_nonneg_left (mul_self_nonneg _)

end
end UnicycleCounterexample
