module

public import Examples.RobotDisks
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Section 5.2.6. Distance derivatives for both disks

The inputs, in order, are angular velocity and longitudinal acceleration.
The unit gains extend to the identity across zero. We can therefore evaluate
the recursive row on a safety circle as well as in its exterior.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.Learning
open Examples.Unicycle (Along)
open scoped Topology

namespace Examples.RobotDisks

@[expose] public noncomputable section

variable {j : Bool} {z : State}

private theorem pullback {u : Input} {f : Unicycle.State → ℝ} {d : ℝ}
    (h : Along f (geo j (u 0) z) (Unicycle.flow (geo j (u 0) z) (u 1) 0) d) :
    Along (fun y ↦ f (geo j (u 0) y)) z (flow z u) d := by
  have h₁ := hasFDerivAt_fst (𝕜 := ℝ) (p := z)
  have h₂ := hasFDerivAt_snd (𝕜 := ℝ) (p := z)
  have hg := (h₁.sub_const (center j).1).prodMk ((h₂.fst.sub_const (center j).2).prodMk
    (h₂.snd.snd.prodMk (h₂.snd.fst.prodMk (hasFDerivAt_const (u 0) z))))
  have hc := h.diff.hasFDerivAt.comp z hg
  refine ⟨hc.differentiableAt, ?_⟩
  erw [hc.fderiv]
  exact h.eq

private theorem b_along (hr : Unicycle.radius (geo j 0 z) ≠ 0) (u : Input) :
    Along (b j) z (flow z u) (z.2.2.2 * Unicycle.N (geo j 0 z)) :=
  pullback (u := u) (j := j) (z := z)
    (Unicycle.margin_along 7 (z := geo j (u 0) z) hr (u 1) 0)

private theorem rate_along (hr : Unicycle.radius (geo j 0 z) ≠ 0) (u : Input) :
    Along (fun y : State ↦ y.2.2.2 * Unicycle.N (geo j 0 y)) z (flow z u)
      (z.2.2.2 ^ 2 * Unicycle.H (geo j 0 z) +
        z.2.2.2 * Unicycle.K (geo j 0 z) * u 0 + Unicycle.N (geo j 0 z) * u 1) := by
  have h := pullback (u := u) (j := j) (z := z)
    (Unicycle.rate_along (z := geo j (u 0) z) hr (u 1) 0)
  apply h.changeRate
  change z.2.2.2 * (z.2.2.2 * Unicycle.H (geo j 0 z) + u 0 * Unicycle.K (geo j 0 z)) +
    u 1 * Unicycle.N (geo j 0 z) = _
  ring

private theorem unit_gain (j : Bool) (i : ℕ) (s : ℝ) : O.gain () j i s = s := by
  change powerGain 1 1 s = s
  simp [powerGain]

theorem first_level (hr : Unicycle.radius (geo j 0 z) ≠ 0) (t : ℝ) :
    S.hocbfPsi (O.b j) (O.gain () j) 1 (t, z) =
      z.2.2.2 * Unicycle.N (geo j 0 z) + b j z := by
  change totalDerivative S.timeDrift (O.b j) (t, z) + O.gain () j 0 (b j z) = _
  rw [unit_gain]
  exact congrArg (· + b j z) ((b_along hr 0).snd t (1 : ℝ)).eq

private theorem radius_cont (j : Bool) : Continuous (fun y ↦ Unicycle.radius (geo j 0 y)) :=
  Unicycle.radius_continuous.comp (by unfold geo; fun_prop)

private theorem first_along (hr : Unicycle.radius (geo j 0 z) ≠ 0) (t : ℝ) (u : Input) :
    Along (S.hocbfPsi (O.b j) (O.gain () j) 1) (t, z) (1, flow z u)
      (z.2.2.2 ^ 2 * Unicycle.H (geo j 0 z) +
        z.2.2.2 * Unicycle.K (geo j 0 z) * u 0 + Unicycle.N (geo j 0 z) * u 1 +
        z.2.2.2 * Unicycle.N (geo j 0 z)) := by
  have h := ((rate_along hr u).add (b_along hr u)).snd t (1 : ℝ)
  have he : S.hocbfPsi (O.b j) (O.gain () j) 1 =ᶠ[𝓝 (t, z)]
      fun p ↦ p.2.2.2.2 * Unicycle.N (geo j 0 p.2) + b j p.2 :=
    (((radius_cont j).comp continuous_snd).continuousAt (x := (t, z)) |>.eventually_ne hr).mono
      fun _ hne ↦ first_level hne _
  refine ⟨he.differentiableAt_iff.mpr h.diff, ?_⟩
  rw [he.fderiv_eq, h.eq]

/-- The full residual for either obstacle, including both input columns. -/
theorem full_row (hr : Unicycle.radius (geo j 0 z) ≠ 0) (t : ℝ) (u : Input) :
    O.value () j (t, z) u =
      z.2.2.2 ^ 2 * Unicycle.H (geo j 0 z) +
      z.2.2.2 * Unicycle.K (geo j 0 z) * u 0 + Unicycle.N (geo j 0 z) * u 1 +
      2 * (z.2.2.2 * Unicycle.N (geo j 0 z)) + b j z := by
  have h := first_along hr t u
  have he := totalDerivative_closedLoop (S := S) (fun _ ↦ u) h.diff
  rw [totalDerivative, closedLoop, dynamics] at he
  let ψ := S.hocbfPsi (O.b j) (O.gain () j) 1
  change totalDerivative S.timeDrift ψ (t, z) + O.gain () j 1 (ψ (t, z)) +
    S.timeLieG ψ (t, z) u = _
  rw [add_right_comm, ← he, h.eq, unit_gain]
  unfold ψ
  rw [first_level hr]
  ring

/-! ### Both disks on the approach line -/

theorem axis_geometry (x v : ℝ) (hx : x ≤ 15) :
    Unicycle.radius (geo false 0 (axis x v)) = 22 - x ∧
    Unicycle.N (geo false 0 (axis x v)) = -1 ∧
    Unicycle.K (geo false 0 (axis x v)) = 0 ∧ b false (axis x v) = 15 - x := by
  have hr : Unicycle.radius (geo false 0 (axis x v)) = 22 - x := by
    simp [geo, axis, center, Unicycle.radius, Unicycle.X, Unicycle.Y,
      ← sq, Real.sqrt_sq_eq_abs, abs_of_nonpos (by linarith : x - 22 ≤ 0)]
  refine ⟨hr, ?_, ?_, ?_⟩
  · rw [Unicycle.N, hr, div_eq_iff (by linarith : 22 - x ≠ 0)]
    simp [geo, axis, center, Unicycle.P, Unicycle.X, Unicycle.Y, Unicycle.angle]
  · simp [Unicycle.K, geo, axis, center, Unicycle.Q, Unicycle.X, Unicycle.Y, Unicycle.angle]
  · rw [b, Unicycle.margin, hr]
    ring

theorem axis_row (x v t : ℝ) (hx : x ≤ 15) (u : Input) :
    O.value () false (t, axis x v) u = 15 - x - 2 * v - u 1 := by
  obtain ⟨hr, hn, hk, hb⟩ := axis_geometry x v hx
  rw [full_row (by linarith : Unicycle.radius (geo false 0 (axis x v)) ≠ 0),
    Unicycle.H, hn, hk, hb]
  simp [axis]
  ring

private theorem far_geometry (x v : ℝ) (hx : x ≤ 15) :
    16 ≤ Unicycle.radius (geo true 0 (axis x v)) ∧
    Unicycle.N (geo true 0 (axis x v)) ∈ Icc (-1) 0 ∧ 9 ≤ b true (axis x v) := by
  have hr : 31 - x ≤ Unicycle.radius (geo true 0 (axis x v)) := by
    apply Real.le_sqrt_of_sq_le
    norm_num [geo, axis, center, Unicycle.X, Unicycle.Y]
    linarith
  have hp : 0 < Unicycle.radius (geo true 0 (axis x v)) := by linarith
  have he : Unicycle.P (geo true 0 (axis x v)) = x - 31 := by
    simp [geo, axis, center, Unicycle.P, Unicycle.X, Unicycle.Y, Unicycle.angle]
  refine ⟨by linarith, ?_, ?_⟩
  · rw [Unicycle.N, he, mem_Icc, le_div_iff₀ hp, div_le_iff₀ hp]
    constructor <;> linarith
  · rw [b, Unicycle.margin]
    linarith

theorem far_row (x v t a : ℝ) (hx : x ≤ 15) (hv : v ∈ Icc 0 2) (ha : a ∈ Icc (-0.5) 0) :
    0 ≤ O.value () true (t, axis x v) !₂[0, a] := by
  obtain ⟨hr, hn, hb⟩ := far_geometry x v hx
  have hp : 0 < Unicycle.radius (geo true 0 (axis x v)) := by linarith
  have hh : 0 ≤ Unicycle.H (geo true 0 (axis x v)) := by
    apply div_nonneg _ hp.le
    nlinarith [hn.1, hn.2]
  have hrate := mul_le_mul_of_nonneg_left hn.1 hv.1
  rw [full_row hp.ne']
  change 0 ≤ v ^ 2 * Unicycle.H (geo true 0 (axis x v)) +
    v * Unicycle.K (geo true 0 (axis x v)) * 0 + Unicycle.N (geo true 0 (axis x v)) * a +
    2 * (v * Unicycle.N (geo true 0 (axis x v))) + b true (axis x v)
  rw [mul_zero]
  linarith [hv.2, mul_nonneg (sq_nonneg v) hh, mul_nonneg_of_nonpos_of_nonpos hn.2 ha.2]

theorem axis_levels (x v t : ℝ) (hx : x ≤ 15) (hv : v ∈ Icc 0 2) (hl : v ≤ 15 - x)
    (j : Bool) : axis x v ∈ S.hocbfRegion (O.b j) (O.gain () j) 2 t := by
  have h : Unicycle.radius (geo j 0 (axis x v)) ≠ 0 ∧ 0 ≤ b j (axis x v) ∧
      0 ≤ v * Unicycle.N (geo j 0 (axis x v)) + b j (axis x v) := by
    cases j
    · obtain ⟨hr, hn, _, hb⟩ := axis_geometry x v hx
      rw [hn, hb, hr]
      refine ⟨by linarith, by linarith, by linarith⟩
    · obtain ⟨hr, hn, hb⟩ := far_geometry x v hx
      exact ⟨by linarith, by linarith, by linarith [mul_le_mul_of_nonneg_left hn.1 hv.1, hv.2]⟩
  apply mem_hocbfRegion_iff.mpr
  intro i hi
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact h.2.1
  · rw [first_level h.1]
    exact h.2.2

/-! ### Where the second input row degenerates -/

private theorem row_sub (c : State → ℝ) (z : State) (u : Input) :
    S.lieG c z u = fderiv ℝ c z (flow z u) - fderiv ℝ c z (flow z 0) := by
  rw [← dynamics, map_add]
  exact (add_sub_cancel_left _ _).symm

private theorem near_rate (hr : Unicycle.radius (geo j 0 z) ≠ 0) :
    S.iteratedLieF (b j) 1 =ᶠ[𝓝 z] fun y ↦ y.2.2.2 * Unicycle.N (geo j 0 y) :=
  ((radius_cont j).continuousAt.eventually_ne hr).mono fun _ h ↦ (b_along h 0).eq

theorem row_one (hr : Unicycle.radius (geo j 0 z) ≠ 0) : S.lieG (b j) z = 0 := by
  ext u
  rw [row_sub, (b_along hr u).eq, (b_along hr 0).eq, sub_self]
  rfl

/-- The input coefficient of the first drift derivative, before adding any gain. -/
theorem row_two (hr : Unicycle.radius (geo j 0 z) ≠ 0) (u : Input) :
    S.lieG (S.iteratedLieF (b j) 1) z u =
      z.2.2.2 * Unicycle.K (geo j 0 z) * u 0 + Unicycle.N (geo j 0 z) * u 1 := by
  rw [row_sub, (near_rate hr).fderiv_eq, (rate_along hr u).eq, (rate_along hr 0).eq]
  simp
  ring

private theorem projections {y : Unicycle.State} (hr : Unicycle.radius y ≠ 0) :
    Unicycle.N y ^ 2 + Unicycle.K y ^ 2 = 1 := by
  have hr₂ : Unicycle.radius y ^ 2 =
      Unicycle.X y * Unicycle.X y + Unicycle.Y y * Unicycle.Y y :=
    Real.sq_sqrt (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
  unfold Unicycle.N Unicycle.K
  rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero 2 hr), one_mul, hr₂]
  unfold Unicycle.P Unicycle.Q
  linear_combination (Unicycle.X y ^ 2 + Unicycle.Y y ^ 2) *
    Real.sin_sq_add_cos_sq (Unicycle.angle y)

theorem row_two_zero_iff (hr : Unicycle.radius (geo j 0 z) ≠ 0) :
    S.lieG (S.iteratedLieF (b j) 1) z = 0 ↔
      z.2.2.2 = 0 ∧ Unicycle.N (geo j 0 z) = 0 := by
  constructor
  · intro h
    have hn : Unicycle.N (geo j 0 z) = 0 := by
      have he := DFunLike.congr_fun h !₂[0, 1]
      rw [row_two hr] at he
      simpa using he
    have hk : Unicycle.K (geo j 0 z) ≠ 0 := by
      intro hk
      have hp := projections hr
      norm_num [hn, hk] at hp
    have he := DFunLike.congr_fun h !₂[1, 0]
    rw [row_two hr] at he
    exact ⟨(mul_eq_zero.mp (by simpa using he : z.2.2.2 * Unicycle.K (geo j 0 z) = 0)).resolve_right
      hk, hn⟩
  · rintro ⟨hv, hn⟩
    ext u
    simp [row_two hr, hv, hn]

/-- On a nonempty region off the centre, degree two is equivalent to
excluding stationary states with tangential heading. -/
theorem degree_two_iff {D : Set State} (hne : D.Nonempty)
    (hr : ∀ y ∈ D, Unicycle.radius (geo j 0 y) ≠ 0) :
    S.HasRelativeDegreeOn (b j) D 2 ↔
      ∀ y ∈ D, y.2.2.2 ≠ 0 ∨ Unicycle.N (geo j 0 y) ≠ 0 := by
  constructor
  · intro h y hy
    exact not_and_or.mp (mt (row_two_zero_iff (hr y hy)).mpr (h.leading y hy))
  · intro h
    refine ⟨hne, by decide, ?_, ?_, ?_⟩
    · intro i hi y hy
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact (b_along (hr y hy) 0).diff
      · exact (rate_along (hr y hy) 0).diff.congr_of_eventuallyEq (near_rate (hr y hy))
    · intro i hi y hy
      obtain rfl : i = 0 := by omega
      exact row_one (hr y hy)
    · intro y hy
      exact mt (row_two_zero_iff (hr y hy)).mp (not_and_or.mpr (h y hy))

def tangent (j : Bool) : State := ((center j).1, (center j).2 + 7, 0, 0)

/-- Each disk admits a stationary tangent state on its safety circle
that also respects the other disk and the speed constraints. -/
theorem tangent_degeneracy (j : Bool) (t : ℝ) :
    Safe (tangent j) ∧ b j (tangent j) = 0 ∧
    S.lieG (S.iteratedLieF (b j) 1) (tangent j) = 0 ∧
    ∀ u, O.value () j (t, tangent j) u = 0 := by
  have hr : Unicycle.radius (geo j 0 (tangent j)) = 7 := by
    norm_num [Unicycle.radius, Unicycle.X, Unicycle.Y, geo, tangent, Real.sqrt_eq_iff_eq_sq]
  have hn : Unicycle.N (geo j 0 (tangent j)) = 0 := by
    simp [Unicycle.N, Unicycle.P, Unicycle.X, Unicycle.Y, Unicycle.angle, geo, tangent]
  have hp : Unicycle.radius (geo j 0 (tangent j)) ≠ 0 := by linarith
  have hb : b j (tangent j) = 0 := by rw [b, Unicycle.margin, hr, sub_self]
  refine ⟨⟨?_, by norm_num [tangent]⟩, hb, (row_two_zero_iff hp).mpr ⟨rfl, hn⟩, ?_⟩
  · intro k
    rw [b, Unicycle.margin, sub_nonneg]
    apply Real.le_sqrt_of_sq_le
    cases j <;> cases k <;> norm_num [Unicycle.X, Unicycle.Y, geo, tangent, center]
  · intro u
    rw [full_row hp, hn, hb]
    simp [tangent]

theorem not_degree_two_on_safe (j : Bool) : ¬ S.HasRelativeDegreeOn (b j) {z | Safe z} 2 := by
  intro h
  obtain ⟨hs, _, hz, _⟩ := tangent_degeneracy j 0
  exact h.leading _ hs hz

end
end Examples.RobotDisks
