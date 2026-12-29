module

public import ILeanSafeAutonomyCBF.EventDriven.GapFloor
public import ILeanSafeAutonomyCBF.EventDriven.GapHold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-! # A force QP without an attaining speed (`7.3)

The number L is a parameter. Safety requires a certified lower bound,
and equivalence with the full robust constraint uses a greatest lower
bound. A solution of the signed dynamics is a separate hypothesis.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.EventDriven.Gap

structure FloorDecision where
  A : Model
  B : Box
  lo : ℝ
  hi : ℝ
  ordered : lo ≤ hi
  reference : ℝ
  target : ℝ
  ε : ℝ
  ε_pos : 0 < ε
  penalty : ℝ
  positive : 0 < penalty

namespace FloorDecision

variable (Q : FloorDecision) {u L K : ℝ}

def cap (L : ℝ) := (L + Q.A.boxOffset Q.B) * Q.A.mass

def qp (L : ℝ) : PointProblem ℝ where
  hard := Icc Q.lo (min Q.hi (Q.cap L))
  residual u := 2 * (Q.B.v - Q.target) * (Q.A.speedDrift Q.B.v + u / Q.A.mass) +
    Q.ε * (Q.B.v - Q.target) ^ 2
  effort u := ((u - Q.reference) / Q.A.mass) ^ 2
  weight := Q.penalty
  weight_nonneg := Q.positive.le

theorem cap_sub (K L : ℝ) : Q.cap K - Q.cap L = (K - L) * Q.A.mass := by
  unfold cap
  ring

theorem hard_mono (h : L ≤ K) : (Q.qp L).hard ⊆ (Q.qp K).hard := by
  have hc : Q.cap L ≤ Q.cap K :=
    mul_le_mul_of_nonneg_right (add_le_add_left h _) Q.A.positive.le
  exact Icc_subset_Icc le_rfl (min_le_min le_rfl hc)

theorem robust (hL : L ∈ lowerBounds (Q.A.speedTerms Q.B)) (hu : u ∈ (Q.qp L).hard) :
    ∀ p, Q.B.Contains p → 0 ≤ Q.A.row p u := by
  have hc : u ≤ Q.cap L := (le_min_iff.mp hu.2).2
  have hd := (div_le_iff₀ Q.A.positive).mpr hc
  exact fun p hp ↦ (sub_nonneg.mpr hd).trans (row_of_lower hL u p hp)

theorem hard_iff (hL : IsGLB (Q.A.speedTerms Q.B) L) :
    u ∈ (Q.qp L).hard ↔ u ∈ Icc Q.lo Q.hi ∧ ∀ p, Q.B.Contains p → 0 ≤ Q.A.row p u := by
  change u ∈ Icc Q.lo (min Q.hi (Q.cap L)) ↔ _
  rw [mem_Icc, le_min_iff, ← and_assoc, robust_iff_glb hL, mem_Icc]
  rfl

variable (L : ℝ)

theorem feasible_iff : (Q.qp L).IsFeasible ↔ Q.lo ≤ Q.cap L := by
  rw [(Q.qp L).isFeasible_iff]
  change (Icc Q.lo (min Q.hi (Q.cap L))).Nonempty ↔ _
  rw [nonempty_Icc, le_min_iff, and_iff_right Q.ordered]

private theorem affine (u : ℝ) : (Q.qp L).residual u =
    (2 * (Q.B.v - Q.target) / Q.A.mass) * u + (Q.qp L).residual 0 := by
  simp only [qp, div_eq_mul_inv]
  ring

theorem quadratic : (Q.qp L).IsQuadraticProgram (Option Bool) :=
  PointProblem.isQuadraticProgram_relaxed_Icc (Q := (Q.qp L))
    (lo := Q.lo) (hi := min Q.hi (Q.cap L)) rfl
    (r := Q.reference) (m := Q.A.mass) (fun _ ↦ rfl) (Q.affine L)

/-- The optimum is unique in both the force and the relaxed CLF slack. -/
theorem unique_iff : (Q.qp L).HasUniqueOptimum ↔ (Q.qp L).IsFeasible := by
  rw [PointProblem.hasUniqueOptimum_iff_relaxed_Icc (Q := (Q.qp L))
    (lo := Q.lo) (hi := min Q.hi (Q.cap L)) rfl
    (r := Q.reference) (m := Q.A.mass) (fun _ ↦ rfl) (Q.affine L) Q.A.positive Q.positive,
    (Q.qp L).isFeasible_iff]
  exact nonempty_Icc.symm

variable {Q L} {x : ℝ → Reading} {a b : ℝ}

theorem safe_hold (hL : L ∈ lowerBounds (Q.A.speedTerms Q.B))
    (g : Guard Q.B x (Icc a b)) (run : Follows Q.A u x (Icc a b))
    (hu : u ∈ (Q.qp L).hard) (hg : 0 ≤ (x a).gap)
    (hp : 0 ≤ Q.A.rate (x a) + (x a).gap) :
    ∀ t ∈ Icc a b, 0 ≤ (x t).gap ∧ 0 ≤ Q.A.rate (x t) + (x t).gap :=
  run.safe hg hp (fun _ ht ↦ Q.robust hL hu _ (g.contains ht))

end FloorDecision

def Decision.asFloor (Q : Decision) : FloorDecision :=
  ⟨Q.A, Q.B, Q.lo, Q.hi, Q.ordered, Q.reference, Q.target, Q.ε, Q.ε_pos, Q.penalty, Q.positive⟩

/-- Exact compatibility, including the CLF residual and both cost terms. -/
theorem Decision.asFloor_qp (Q : Decision) :
    Q.asFloor.qp (Q.A.drag Q.vertex / Q.A.mass - 2 * Q.vertex) = Q.qp := by
  have h : Q.asFloor.cap (Q.A.drag Q.vertex / Q.A.mass - 2 * Q.vertex) = Q.cap := by
    simp only [FloorDecision.cap, asFloor, cap, Model.boxOffset, Model.row,
      Model.second, Model.rate, Reading.gap, Box.corner]
    ring
  unfold FloorDecision.qp
  rw [h]
  rfl

end SafeAutonomyCBF.EventDriven.Gap
