module

public import Examples.RobotDiskGeometry
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A piecewise solution from the boundary rest state to the destination

The robot turns in place and follows the three sides of a rectangle via
(15, 40) and (45, 40). Each straight stretch includes acceleration, coasting
and braking. The duration is independent of the six-second training horizon.
-/

open Set SafeAutonomyCBF
open scoped Real

namespace Examples.RobotDisks

@[expose] public noncomputable section

/-- A finite concatenation of physical motions with piecewise constant input.
At every junction the entire state agrees. Derivatives there are one-sided
on the two closed time intervals, so the two inputs may differ. -/
inductive Route : ℝ → State → State → Prop
  | leg {T z w} (u : Input) (x : ℝ → State) (positive : 0 < T)
      (input : u ∈ S.inputs) (start : x 0 = z) (finish : x T = w)
      (motion : IsSolutionOn (S.closedLoop fun _ ↦ u) x (Icc 0 T))
      (safe : ∀ t ∈ Icc 0 T, Safe (x t)) : Route T z w
  | append {T R z y w} (first : Route T z y) (next : Route R y w) : Route (T + R) z w

private def along (x y θ d v : ℝ) : State :=
  (x + d * Real.cos θ, y + d * Real.sin θ, θ, v)

private theorem drive {x y θ : ℝ}
    (hs : ∀ d v, v ∈ Icc (0 : ℝ) 2 → Safe (along x y θ d v))
    (T d v a : ℝ) (hT : 0 < T) (ha : a ∈ Icc (-0.5 : ℝ) 0.5)
    (hv : ∀ t ∈ Icc 0 T, v + a * t ∈ Icc (0 : ℝ) 2) :
    Route T (along x y θ d v) (along x y θ (d + v * T + a * T ^ 2 / 2) (v + a * T)) := by
  let p := fun t : ℝ ↦ d + v * t + a * t ^ 2 / 2
  let s := fun t : ℝ ↦ v + a * t
  refine .leg (WithLp.toLp 2 ![0, a]) (fun t ↦ along x y θ (p t) (s t))
    hT ((inputs _).mpr ⟨?_, ha⟩) (by simp [p, s]) rfl ?_ (fun t ht ↦ hs _ _ (hv t ht))
  · change (-0.2 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0.2
    norm_num
  intro t _
  rw [ControlAffineSystem.closedLoop, dynamics]
  change HasDerivWithinAt _ (s t * Real.cos θ, s t * Real.sin θ, 0, a) _ _
  have h := hasDerivAt_id' t
  have hp : HasDerivAt p (s t) t := by
    convert! ((h.const_mul v).const_add d).add (((h.fun_pow 2).const_mul a).div_const 2) using 1
    norm_num [s]
    ring
  have hs' : HasDerivAt s a t := by
    simpa only [mul_one] using (h.const_mul a).const_add v
  exact (((hp.mul_const (Real.cos θ)).const_add x).prodMk
    (((hp.mul_const (Real.sin θ)).const_add y).prodMk
      ((hasDerivAt_const t θ).prodMk hs'))).hasDerivWithinAt

/-- Four seconds each to accelerate to speed two and brake back to rest,
with an intervening coast of length c seconds. -/
private theorem stretch {x y θ : ℝ}
    (hs : ∀ d v, v ∈ Icc (0 : ℝ) 2 → Safe (along x y θ d v))
    (c : ℝ) (hc : 0 < c) :
    Route (4 + c + 4) (x, y, θ, 0) (along x y θ (8 + 2 * c) 0) := by
  have h₁ := drive hs 4 0 0 0.5 (by norm_num) (by norm_num)
    (fun t ht ↦ by constructor <;> linarith [ht.1, ht.2])
  have h₂ := drive hs c 4 2 0 hc (by norm_num) (fun _ _ ↦ by norm_num)
  have h₃ := drive hs 4 (4 + 2 * c) 2 (-0.5) (by norm_num) (by norm_num)
    (fun t ht ↦ by constructor <;> linarith [ht.1, ht.2])
  rw [show 4 + 2 * c + 2 * 4 + -0.5 * 4 ^ 2 / 2 = 8 + 2 * c by ring] at h₃
  norm_num at h₁ h₂ h₃
  simpa [along] using (h₁.append h₂).append h₃

private theorem turn {x y θ θ' : ℝ} (hs : ∀ α, Safe (x, y, α, 0))
    (ω : ℝ) (hω : ω ∈ Icc (-0.2 : ℝ) 0.2) (hend : θ + ω * (5 * π / 2) = θ') :
    Route (5 * π / 2) (x, y, θ, 0) (x, y, θ', 0) := by
  refine .leg (WithLp.toLp 2 ![ω, 0]) (fun t ↦ (x, y, θ + ω * t, 0))
    (by linarith [Real.pi_pos]) ((inputs _).mpr ⟨hω, ?_⟩) (by simp) (by rw [hend]) ?_
    (fun _ _ ↦ hs _)
  · change (-0.5 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0.5
    norm_num
  intro t _
  rw [ControlAffineSystem.closedLoop, dynamics]
  change HasDerivWithinAt _ ((0 : ℝ) * _, (0 : ℝ) * _, ω, 0) _ _
  rw [zero_mul, zero_mul]
  have hθ : HasDerivAt (fun r ↦ θ + ω * r) ω t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul ω).const_add θ
  exact ((hasDerivAt_const t x).prodMk ((hasDerivAt_const t y).prodMk
    (hθ.prodMk (hasDerivAt_const t (0 : ℝ))))).hasDerivWithinAt

private theorem side {x y θ v : ℝ} (h : x = 15 ∨ y = 40 ∨ x = 45)
    (hv : v ∈ Icc (0 : ℝ) 2) : Safe (x, y, θ, v) := by
  refine ⟨fun j ↦ (margin_nonneg j _).mpr ?_, hv⟩
  rcases h with rfl | rfl | rfl
  · cases j <;> norm_num [distSq, center] <;> nlinarith [sq_nonneg (y - 28), sq_nonneg (y - 19)]
  · cases j <;> norm_num [distSq, center] <;> nlinarith [sq_nonneg (x - 22), sq_nonneg (x - 31)]
  · cases j <;> norm_num [distSq, center] <;> nlinarith [sq_nonneg (y - 28), sq_nonneg (y - 19)]

private theorem north : Route 10 (15, 28, π / 2, 0) (15, 40, π / 2, 0) := by
  have h := stretch (x := 15) (y := 28) (θ := π / 2)
    (fun _ _ hv ↦ side (Or.inl (by simp)) hv) 2 (by norm_num)
  norm_num [along] at h
  exact h

private theorem east : Route 19 (15, 40, 0, 0) (45, 40, 0, 0) := by
  have h := stretch (x := 15) (y := 40) (θ := 0)
    (fun _ _ hv ↦ side (Or.inr (Or.inl (by simp))) hv) 11 (by norm_num)
  norm_num [along] at h
  exact h

private theorem south : Route 10 (45, 40, -(π / 2), 0) (45, 28, -(π / 2), 0) := by
  have h := stretch (x := 45) (y := 40) (θ := -(π / 2))
    (fun _ _ hv ↦ side (Or.inr (Or.inr (by simp))) hv) 2 (by norm_num)
  norm_num [along] at h
  exact h

/-- The boundary rest state admits a physical detour to the goal, ending at rest.
The three turns take 15π/2 seconds in total and the drives take 39 seconds. -/
theorem detour : Route (39 + 15 * π / 2) (axis 15 0) (45, 28, -(π / 2), 0) := by
  have a : Route (5 * π / 2) (15, 28, 0, 0) (15, 28, π / 2, 0) :=
    turn (fun _ ↦ side (Or.inl rfl) (by norm_num)) 0.2 (by norm_num) (by ring)
  have b : Route (5 * π / 2) (15, 40, π / 2, 0) (15, 40, 0, 0) :=
    turn (fun _ ↦ side (Or.inl rfl) (by norm_num)) (-0.2) (by norm_num) (by ring)
  have c : Route (5 * π / 2) (45, 40, 0, 0) (45, 40, -(π / 2), 0) :=
    turn (fun _ ↦ side (Or.inr (Or.inr rfl)) (by norm_num)) (-0.2) (by norm_num) (by ring)
  rw [show 39 + 15 * π / 2 = 5 * π / 2 + 10 + 5 * π / 2 + 19 + 5 * π / 2 + 10 by ring]
  exact ((((a.append north).append b).append east).append c).append south

end
end Examples.RobotDisks
