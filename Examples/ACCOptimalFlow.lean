module

public import Examples.ACCTable
public import Examples.ACCHoldBounds
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Acceleration under a constant force for the vehicle in Table 4.1

The initial speed envelope keeps the physical drag law on its moving branch.
On this branch the acceleration solves a scalar linear decay equation with
a time-varying coefficient. The bounds below apply to the entire closed hold.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

namespace Examples.ACCResistance.Optimal

@[expose] public noncomputable section

variable {x : ℝ → ℝ × ℝ} {a b u : ℝ}

theorem speed_deriv (hy : IsSolutionOn (table.system.closedLoop fun _ ↦ u) x (Icc a b))
    (hv : ∀ s ∈ Icc a b, 0 < (x s).1) (t : ℝ) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun s ↦ (x s).1) (table.acceleration (x t).1 u) (Icc a b) t := by
  have h := hy t ht
  rw [closedLoop, table.dynamics (x := x t) (hv t ht)] at h
  exact (hasFDerivAt_fst (𝕜 := ℝ) (p := x t)).comp_hasDerivWithinAt t h

theorem gap_deriv (hy : IsSolutionOn (table.system.closedLoop fun _ ↦ u) x (Icc a b))
    (hv : ∀ s ∈ Icc a b, 0 < (x s).1) (t : ℝ) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun s ↦ (x s).2 - table.l₀) (table.vp - (x t).1) (Icc a b) t := by
  have h := hy t ht
  rw [closedLoop, table.dynamics (x := x t) (hv t ht)] at h
  exact ((hasFDerivAt_snd (𝕜 := ℝ) (p := x t)).comp_hasDerivWithinAt t h).sub_const _

/-- The derivative uses the actual changing speed within a constant-force segment. -/
theorem accel_deriv (hy : IsSolutionOn (table.system.closedLoop fun _ ↦ u) x (Icc a b))
    (hv : ∀ s ∈ Icc a b, 0 < (x s).1) (t : ℝ) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun s ↦ table.acceleration (x s).1 u)
      (-((5 + (x t).1 / 2) / 1650) * table.acceleration (x t).1 u) (Icc a b) t := by
  have h := speed_deriv hy hv t ht
  have hd := ((((h.const_mul 5).const_add (1 / 10)).add
    ((h.pow 2).const_mul (1 / 4))).const_sub u).div_const 1650
  have he : -((5 + (x t).1 / 2) / 1650) * table.acceleration (x t).1 u =
      -(5 * table.acceleration (x t).1 u +
        1 / 4 * (↑(2 : ℕ) * (x t).1 ^ (2 - 1) * table.acceleration (x t).1 u)) / 1650 := by
    norm_num
    ring
  rw [he]
  refine hd.congr_of_mem ?_ ht
  intro s hs
  rw [Model.acceleration, ← table.moving_eq (hv s hs)]
  rfl

/-- The envelope allows speeds up to 24.5 before the optimality bound is used. -/
theorem slope_bounds (hy : IsSolutionOn (table.system.closedLoop fun _ ↦ u) x (Icc a b))
    (hΔ : b - a = step) (hv : 6 ≤ (x a).1) (h24 : (x a).1 < 24)
    (hd : |table.acceleration (x a).1 u| < 5) (t : ℝ) (ht : t ∈ Icc a b) :
    0 ≤ (5 + (x t).1 / 2) / 1650 ∧ (5 + (x t).1 / 2) / 1650 ≤ 11 / 1000 := by
  have htime : b - a = 1 / 10 := hΔ
  have hm : 0 < (x a).1 - 5 * (b - a) := by linarith
  obtain ⟨hl, hu, _⟩ := table.hold_bounds hy hd hm t ht
  constructor <;> linarith

/-- Positive initial data for g' = -r g stay between two affine envelopes. -/
private theorem decay {g r : ℝ → ℝ}
    (hΔ : b - a = step) (hi : 0 ≤ g a)
    (hd : ∀ s ∈ Icc a b, HasDerivWithinAt g (-r s * g s) (Icc a b) s)
    (hr : ∀ s ∈ Icc a b, 0 ≤ r s ∧ r s ≤ 11 / 1000) (t : ℝ) (ht : t ∈ Icc a b) :
    0 ≤ g t ∧ g t ≤ g a ∧ (1 - 1 / 10 * (11 / 1000)) * g a ≤ g t := by
  have hn := nonneg_of_deriv_nonneg_of_neg_on hi hd
    (fun s hs h ↦ mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hr s hs).1) h.le)
  have hu (s : ℝ) (hs : s ∈ Icc a b) : g s ≤ g a := by
    apply sub_nonneg.mp
    exact nonneg_of_deriv_nonneg_of_neg_on (y := fun w ↦ g a - g w)
      (dy := fun w ↦ -(-r w * g w)) (sub_nonneg.mpr le_rfl)
      (fun w hw ↦ (hd w hw).const_sub _)
      (fun w hw _ ↦ neg_nonneg.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hr w hw).1) (hn w hw))) s hs
  refine ⟨hn t ht, hu t ht, ?_⟩
  have hl := nonneg_of_deriv_nonneg_of_neg_on
    (y := fun s ↦ g s - g a + (11 / 1000 * g a) * (s - a))
    (dy := fun s ↦ -r s * g s + 11 / 1000 * g a * 1) (a := a) (b := b)
    (by simp)
    (fun s hs ↦ ((hd s hs).sub_const _).add
      (((hasDerivWithinAt_id s _).sub_const a).const_mul _))
    (fun s hs _ ↦ by
      have hL : (0 : ℝ) ≤ 11 / 1000 := by norm_num
      linarith only [mul_le_mul (hr s hs).2 (hu s hs) (hn s hs) hL])
  have htime : t - a ≤ 1 / 10 :=
    by linarith only [ht.2, show b - a = 1 / 10 from hΔ]
  linarith only [hl t ht, mul_le_mul_of_nonneg_left htime hi]

/-- Acceleration keeps its sign. Braking retains at least 99.89% of the initial
magnitude over a hold of length 0.1 seconds. -/
theorem accel_bounds (hy : IsSolutionOn (table.system.closedLoop fun _ ↦ u) x (Icc a b))
    (hΔ : b - a = step) (hv : 6 ≤ (x a).1) (h24 : (x a).1 < 24)
    (hd : |table.acceleration (x a).1 u| < 5) (t : ℝ) (ht : t ∈ Icc a b) :
    let a₀ := table.acceleration (x a).1 u
    let acc := table.acceleration (x t).1 u
    (0 ≤ a₀ → 0 ≤ acc ∧ acc ≤ a₀) ∧
    (a₀ ≤ 0 → a₀ ≤ acc ∧ acc ≤ (1 - (1 / 10) * (11 / 1000)) * a₀) := by
  have hm : 0 < (x a).1 - 5 * (b - a) := by linarith only [hv, show b - a = 1 / 10 from hΔ]
  have hpos (s : ℝ) (hs : s ∈ Icc a b) := hm.trans_le (table.hold_bounds hy hd hm s hs).1
  let g := fun s ↦ table.acceleration (x s).1 u
  let r := fun s ↦ (5 + (x s).1 / 2) / 1650
  have hg : ∀ s ∈ Icc a b, HasDerivWithinAt g (-r s * g s) (Icc a b) s :=
    accel_deriv hy hpos
  have hr : ∀ s ∈ Icc a b, 0 ≤ r s ∧ r s ≤ 11 / 1000 := slope_bounds hy hΔ hv h24 hd
  constructor
  · intro h
    obtain ⟨hl, hu, _⟩ := decay hΔ h hg hr t ht
    exact ⟨hl, hu⟩
  intro h
  have hn (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivWithinAt (fun w ↦ -g w) (-r s * -g s) (Icc a b) s := by
    rw [mul_neg]
    exact (hg s hs).neg
  obtain ⟨_, hu, hl⟩ := decay (g := fun w ↦ -g w) hΔ (neg_nonneg.mpr h) hn hr t ht
  rw [mul_neg] at hl
  exact ⟨neg_le_neg_iff.mp hu, neg_le_neg_iff.mp hl⟩

end
end Examples.ACCResistance.Optimal
