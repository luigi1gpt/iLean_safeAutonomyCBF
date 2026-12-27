module

public import ILeanSafeAutonomyCBF.EventDriven.GapRow
public import ILeanSafeAutonomyCBF.Optimization.RelaxedInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-! # An exact robust force limit on the independent box in §7.3

The minimum of drag/mass minus twice speed need not occur at a speed
endpoint. The box here does not discard unsafe points or correlate errors.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.EventDriven.Gap

structure Box where
  v : ℝ
  z : ℝ
  sv : ℝ
  sz : ℝ
  w : ℝ
  ν : ℝ
  μ : ℝ
  radii : 0 ≤ sv ∧ 0 ≤ sz ∧ 0 ≤ w ∧ 0 ≤ ν ∧ 0 ≤ μ

def Box.Contains (B : Box) (p : Reading) : Prop :=
  |p.v - B.v| ≤ B.sv ∧ |p.z - B.z| ≤ B.sz ∧ |p.e| ≤ B.w ∧ |p.r| ≤ B.ν ∧ |p.d| ≤ B.μ

def Box.speeds (B : Box) := Icc (B.v - B.sv) (B.v + B.sv)

def Box.corner (B : Box) (v : ℝ) : Reading :=
  ⟨v, B.z - B.sz, -B.w, -B.ν, -B.μ⟩

def Minimum (A : Model) (B : Box) (v : ℝ) : Prop :=
  v ∈ B.speeds ∧ ∀ y ∈ B.speeds, A.drag v / A.mass - 2 * v ≤ A.drag y / A.mass - 2 * y

variable {A : Model} {B : Box} {v u : ℝ}

/-- Clip the unconstrained vertex to the speed interval. The identity
for drag is only needed on this interval, e.g. at strictly positive speed. -/
theorem quadratic_minimum {c₀ c₁ c₂ : ℝ} (hc : 0 < c₂)
    (hf : ∀ y ∈ B.speeds, A.drag y = c₀ + c₁ * y + c₂ * y ^ 2) :
    Minimum A B (min (B.v + B.sv) (max (B.v - B.sv) ((2 * A.mass - c₁) / (2 * c₂)))) := by
  let l := B.v - B.sv
  let h := B.v + B.sv
  let x := (2 * A.mass - c₁) / (2 * c₂)
  let z := min h (max l x)
  have hl : l ≤ h := by unfold l h; linarith [B.radii.1]
  have hz : z ∈ B.speeds := ⟨le_min hl (le_max_left _ _), min_le_left _ _⟩
  refine ⟨hz, fun y hy ↦ ?_⟩
  have hy' : l ≤ y ∧ y ≤ h := hy
  have hs : 0 ≤ (z - x) * (y - z) := by
    by_cases hxl : x ≤ l
    · rw [show z = l from by unfold z; rw [max_eq_left hxl, min_eq_right hl]]
      exact mul_nonneg (sub_nonneg.mpr hxl) (sub_nonneg.mpr hy'.1)
    rw [show z = min h x from by unfold z; rw [max_eq_right (le_of_not_ge hxl)]]
    rcases le_total h x with hh | hh
    · rw [min_eq_left hh]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hh) (sub_nonpos.mpr hy'.2)
    simp [min_eq_right hh]
  have hx : x * (2 * c₂) = 2 * A.mass - c₁ :=
    div_mul_cancel₀ _ (mul_pos (by norm_num) hc).ne'
  have hr : 0 ≤ c₂ * ((y - z) ^ 2 + 2 * ((z - x) * (y - z))) :=
    mul_nonneg hc.le (add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) hs))
  change A.drag z / A.mass - 2 * z ≤ A.drag y / A.mass - 2 * y
  rw [hf z hz, hf y hy, div_sub' A.positive.ne', div_sub' A.positive.ne']
  apply (div_le_div_iff_of_pos_right A.positive).mpr
  have hx' := congrArg (fun a ↦ a * (y - z)) hx
  linarith only [hr, hx']

theorem Minimum.robust_iff (hm : Minimum A B v) :
    (∀ p, B.Contains p → 0 ≤ A.row p u) ↔ 0 ≤ A.row (B.corner v) u := by
  obtain ⟨hv, hz, hw, hr, hd⟩ := B.radii
  constructor
  · intro h
    apply h
    have hv' : B.v - B.sv ≤ v ∧ v ≤ B.v + B.sv := hm.1
    simp only [Box.Contains, Box.corner, abs_neg, abs_of_nonneg hw,
      abs_of_nonneg hr, abs_of_nonneg hd, le_refl, and_true]
    exact ⟨abs_le.mpr (by constructor <;> linarith), abs_le.mpr (by constructor <;> linarith)⟩
  rintro h p ⟨h₁, h₂, h₃, h₄, h₅⟩
  have hy := hm.2 p.v (by
    obtain ⟨ha, hb⟩ := abs_le.mp h₁
    exact ⟨by linarith, by linarith⟩)
  simp only [Model.row, Model.second, Model.rate, Reading.gap, Box.corner] at h ⊢
  linarith only [h, hy, (abs_le.mp h₂).1, (abs_le.mp h₃).1,
    (abs_le.mp h₄).1, (abs_le.mp h₅).1]

/-- The offset is explicit. Using the nominal resistance in the cost
is an implementable alternative to knowing the real resistance. -/
structure Decision where
  A : Model
  B : Box
  vertex : ℝ
  minimum : Minimum A B vertex
  lo : ℝ
  hi : ℝ
  ordered : lo ≤ hi
  reference : ℝ
  target : ℝ
  ε : ℝ
  ε_pos : 0 < ε
  penalty : ℝ
  positive : 0 < penalty

namespace Decision

variable (Q : Decision)

def cap := Q.A.row (Q.B.corner Q.vertex) 0 * Q.A.mass

def qp : PointProblem ℝ where
  hard := Icc Q.lo (min Q.hi Q.cap)
  residual u := 2 * (Q.B.v - Q.target) * (Q.A.speedDrift Q.B.v + u / Q.A.mass) +
    Q.ε * (Q.B.v - Q.target) ^ 2
  effort u := ((u - Q.reference) / Q.A.mass) ^ 2
  weight := Q.penalty
  weight_nonneg := Q.positive.le

theorem cap_iff : u ≤ Q.cap ↔ 0 ≤ Q.A.row (Q.B.corner Q.vertex) u := by
  rw [cap, ← div_le_iff₀ Q.A.positive]
  simp only [Model.row, Model.second, zero_div]
  constructor <;> intro h <;> linarith

theorem hard_iff :
    u ∈ Q.qp.hard ↔ u ∈ Icc Q.lo Q.hi ∧ ∀ p, Q.B.Contains p → 0 ≤ Q.A.row p u := by
  change u ∈ Icc Q.lo (min Q.hi Q.cap) ↔ _
  rw [mem_Icc, le_min_iff, ← and_assoc, Q.cap_iff, Q.minimum.robust_iff, mem_Icc]

theorem feasible_iff : Q.qp.IsFeasible ↔ 0 ≤ Q.A.row (Q.B.corner Q.vertex) Q.lo := by
  rw [Q.qp.isFeasible_iff, ← Q.cap_iff]
  change (Icc Q.lo (min Q.hi Q.cap)).Nonempty ↔ _
  rw [nonempty_Icc, le_min_iff, and_iff_right Q.ordered]

private theorem affine (u : ℝ) : Q.qp.residual u =
    (2 * (Q.B.v - Q.target) / Q.A.mass) * u + Q.qp.residual 0 := by
  simp only [qp, div_eq_mul_inv]
  ring

theorem quadratic : Q.qp.IsQuadraticProgram (Option Bool) :=
  PointProblem.isQuadraticProgram_relaxed_Icc (Q := Q.qp)
    (lo := Q.lo) (hi := min Q.hi Q.cap) rfl
    (r := Q.reference) (m := Q.A.mass) (fun _ ↦ rfl) Q.affine

/-- The optimum is unique in both the force and the relaxed CLF slack. -/
theorem unique_iff : Q.qp.HasUniqueOptimum ↔ Q.qp.IsFeasible := by
  rw [PointProblem.hasUniqueOptimum_iff_relaxed_Icc (Q := Q.qp)
    (lo := Q.lo) (hi := min Q.hi Q.cap) rfl
    (r := Q.reference) (m := Q.A.mass) (fun _ ↦ rfl) Q.affine Q.A.positive Q.positive,
    Q.qp.isFeasible_iff]
  exact nonempty_Icc.symm

end Decision
end SafeAutonomyCBF.EventDriven.Gap
