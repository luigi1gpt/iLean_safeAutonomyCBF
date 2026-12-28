module

public import ILeanSafeAutonomyCBF.EventDriven.GapHold
public import ILeanSafeAutonomyCBF.EventDriven.GapReset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Closed force margins for the ACC restart in §7.3

The closed window limits the jump relative to the previously applied force.
All original cost and slack data are retained. The lower end of the
intersection replaces the original braking force in the reserve test.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.EventDriven

namespace Gap.Decision

variable (Q : Decision)

/-- Intersect the physical interval with the closed window before
applying the robust cap. Inconsistent bounds give the empty set. -/
def limited (old radius : ℝ) : PointProblem ℝ :=
  { Q.qp with hard := Icc (max Q.lo (old - radius)) (min (min Q.hi (old + radius)) Q.cap) }

theorem limited_hard_iff (old radius w : ℝ) :
    w ∈ (Q.limited old radius).hard ↔ w ∈ Q.qp.hard ∧ |w - old| ≤ radius := by
  simp only [limited, qp, mem_Icc, max_le_iff, le_min_iff, abs_le]
  constructor
  · rintro ⟨⟨lo, l⟩, ⟨hi, h⟩, cap⟩
    exact ⟨⟨lo, hi, cap⟩, by linarith, by linarith⟩
  · rintro ⟨⟨lo, hi, cap⟩, l, h⟩
    exact ⟨⟨lo, by linarith⟩, ⟨hi, by linarith⟩, cap⟩

theorem limited_feasible_iff (old radius : ℝ) (z : ℝ × ℝ) :
    (Q.limited old radius).Feasible z ↔ Q.qp.Feasible z ∧ |z.1 - old| ≤ radius := by
  rw [PointProblem.Feasible, Q.limited_hard_iff]
  exact ⟨fun ⟨⟨h, j⟩, hr⟩ ↦ ⟨⟨h, hr⟩, j⟩, fun ⟨⟨h, hr⟩, j⟩ ↦ ⟨⟨h, j⟩, hr⟩⟩

/-- The exact intersection test includes the possibility of an empty
physical window even when the original problem admits an optimizer. -/
theorem limited_iff (old radius : ℝ) :
    (Q.limited old radius).IsFeasible ↔
      max Q.lo (old - radius) ≤ min Q.hi (old + radius) ∧
      0 ≤ Q.A.row (Q.B.corner Q.vertex) (max Q.lo (old - radius)) := by
  rw [PointProblem.isFeasible_iff, ← Q.cap_iff, ← le_min_iff]
  exact nonempty_Icc

theorem limited_of_previous {old radius : ℝ} (h : old ∈ Q.qp.hard) (hr : 0 ≤ radius) :
    (Q.limited old radius).IsFeasible :=
  (PointProblem.isFeasible_iff _).mpr
    ⟨old, (Q.limited_hard_iff _ _ _).mpr ⟨h, by simpa using hr⟩⟩

theorem limited_optimal {z : ℝ × ℝ} {old radius : ℝ} (hz : Q.qp.IsOptimal z)
    (hj : |z.1 - old| ≤ radius) : (Q.limited old radius).IsOptimal z :=
  ⟨(Q.limited_feasible_iff _ _ _).mpr ⟨hz.1, hj⟩,
    fun y hy ↦ hz.2 y ((Q.limited_feasible_iff _ _ _).mp hy).1⟩

private theorem residual_affine (u : ℝ) : Q.qp.residual u =
    (2 * (Q.B.v - Q.target) / Q.A.mass) * u + Q.qp.residual 0 := by
  simp only [qp, div_eq_mul_inv]
  ring

theorem limited_quadratic (old radius : ℝ) :
    (Q.limited old radius).IsQuadraticProgram (Option Bool) :=
  PointProblem.isQuadraticProgram_relaxed_Icc (Q := Q.limited old radius)
    (lo := max Q.lo (old - radius)) (hi := min (min Q.hi (old + radius)) Q.cap) rfl
    (r := Q.reference) (m := Q.A.mass) (fun _ ↦ rfl) Q.residual_affine

theorem limited_unique_iff (old radius : ℝ) :
    (Q.limited old radius).HasUniqueOptimum ↔ (Q.limited old radius).IsFeasible := by
  rw [PointProblem.hasUniqueOptimum_iff_relaxed_Icc (Q := Q.limited old radius)
    (lo := max Q.lo (old - radius)) (hi := min (min Q.hi (old + radius)) Q.cap) rfl
    (r := Q.reference) (m := Q.A.mass) (fun _ ↦ rfl) Q.residual_affine
    Q.A.positive Q.positive, PointProblem.isFeasible_iff]
  exact nonempty_Icc.symm

/-- Sufficient braking budget using only braking that is still available
under the force jump limit. -/
structure WindowReserve (old radius gap q C : ℝ) : Prop where
  fits : max Q.lo (old - radius) ≤ min Q.hi (old + radius)
  centered : Q.B.z = gap
  approach : -C ≤ q
  mismatch : q - Q.B.ν ≤ Q.A.h₂ + Q.A.lead - Q.B.v
  brake : C + Q.B.sz + Q.B.w + 2 * Q.B.sv + 4 * Q.B.ν + Q.B.μ ≤
    -Q.A.h₁ + Q.A.drag Q.vertex / Q.A.mass - max Q.lo (old - radius) / Q.A.mass

variable {Q} {old radius gap q C : ℝ}

theorem WindowReserve.feasible (h : Q.WindowReserve old radius gap q C)
    (hψ : 0 ≤ q + gap) : (Q.limited old radius).IsFeasible := by
  refine (Q.limited_iff old radius).mpr ⟨h.fits, ?_⟩
  simp only [Model.row, Model.second, Model.rate, Reading.gap, Box.corner]
  linarith only [h.centered, h.approach, h.mismatch, h.brake, Q.minimum.1.2, hψ]

end Gap.Decision

namespace GapReset.Data

variable (D : Data) {old y radius K base : ℝ} {h δ : ℝ × ℝ}

/-- Exact margin test on the entire closed force window. When the gain
is matched the radius drops out without division by zero. -/
theorem synced_margin_iff (h : ℝ × ℝ) (old μ η : ℝ) (hr : 0 ≤ radius) :
    (∀ w, |w - old| ≤ radius →
      |(D.sample D.v (update h (D.sample D.v h old)) w).2| + η ≤ μ) ↔
      |1 - D.σ₃| * radius ≤ D.mass * (μ - η) := by
  have eq (w : ℝ) :
      |(D.sample D.v (update h (D.sample D.v h old)) w).2| + η ≤ μ ↔
        |1 - D.σ₃| * |w - old| ≤ D.mass * (μ - η) := by
    rw [D.increment]
    simp only [mismatch, sub_self, zero_div, zero_add, abs_div, abs_mul,
      abs_of_pos D.mass_pos, ← le_sub_iff_add_le, div_le_iff₀ D.mass_pos, mul_comm D.mass]
  simp only [eq]
  constructor
  · intro hf
    simpa [abs_of_nonneg hr] using hf (radius + old) (by simp [abs_of_nonneg hr])
  · exact fun hc _ hj ↦ (mul_le_mul_of_nonneg_left hj (abs_nonneg _)).trans hc

/-- Evaluate the baseline with the new offsets and synchronized model
but the old input. This includes all offsets and any past innovations. -/
theorem jump_bound (hbase : |(D.sample D.v (update h δ) old).2| ≤ base)
    (hgain : |1 - D.σ₃| / D.mass ≤ K) (w : ℝ) :
    |(D.sample D.v (update h δ) w).2| ≤ base + K * |w - old| := by
  have eq : (D.sample D.v (update h δ) w).2 =
      (D.sample D.v (update h δ) old).2 + (1 - D.σ₃) * (w - old) / D.mass := by
    simp only [sample, div_eq_mul_inv]
    ring
  rw [eq]
  refine (abs_add_le _ _).trans (add_le_add hbase ?_)
  rw [abs_div, abs_mul, abs_of_pos D.mass_pos, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right hgain (abs_nonneg _)

/-- The cumulative version does not silently drop the older readings. -/
theorem cumulative_bound {d : ℕ → ℝ × ℝ} {k : ℕ} (hd : d k = D.sample y h old)
    (hb : |(D.nominalForce y - D.nominalForce D.v) / D.mass -
      (∑ i ∈ Finset.range k, d i).2| ≤ base)
    (hk : |1 - D.σ₃| / D.mass ≤ K) (w : ℝ) :
    |(D.sample D.v (update h (driftSum d k)) w).2| ≤ base + K * |w - old| := by
  refine D.jump_bound (old := old) ?_ hk w
  rw [D.cumulative hd]
  simpa only [Prod.snd_sub, mismatch, sub_self, mul_zero, zero_div, add_zero] using hb

/-- A feasible limited decision restarts both derivative monitors under
a positive acceleration margin. No ratio by the gain error is needed. -/
theorem limited_restart {Q : Gap.Decision} {z : ℝ × ℝ}
    (hf : (Q.limited old radius).Feasible z)
    (hr : |(D.sample D.v (update h δ) old).1| < Q.B.ν)
    (hb : |(D.sample D.v (update h δ) old).2| ≤ base)
    (hk : |1 - D.σ₃| / D.mass ≤ K) (hs : base + K * radius < Q.B.μ) :
    Inside (D.sample D.v (update h δ) z.1) Q.B.ν Q.B.μ := by
  have hj := ((Q.limited_feasible_iff old radius _).mp hf).2
  have hK := (div_nonneg (abs_nonneg _) D.mass_pos.le).trans hk
  exact ⟨hr, (D.jump_bound hb hk z.1).trans_lt
    ((add_le_add_right (mul_le_mul_of_nonneg_left hj hK) base).trans_lt hs)⟩

end GapReset.Data

end SafeAutonomyCBF.EventDriven
