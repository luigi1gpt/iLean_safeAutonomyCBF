module

public import ILeanSafeAutonomyCBF.EventDriven.GapMargin
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# One-sided ACC readings at a disturbance jump (§7.3)

The physical velocity, lead velocity, mass and resistance laws are shared.
The additive disturbances, input gain and one-sided derivative of the
range disturbance may change. Updating the model at the right limit uses
the preceding force. The new force is selected only after this update.
-/

@[expose] public noncomputable section

namespace SafeAutonomyCBF.EventDriven.GapReset

/-- Values on the incoming hold. The derivative is taken on that hold. -/
structure Noise where
  σ₁ : ℝ
  σ₂ : ℝ
  σ₃ : ℝ
  dσ₂ : ℝ

namespace Data

variable (D : Data) (n : Noise)

/-- Replace only the disturbance data at the event. -/
def withNoise : Data :=
  { D with σ₁ := n.σ₁, σ₂ := n.σ₂, σ₃ := n.σ₃, dσ₂ := n.dσ₂ }

/-- Change of the error derivatives evaluated under the same old force. -/
def noiseJump (old : ℝ) : ℝ × ℝ :=
  (n.σ₂ - D.σ₂, (n.dσ₂ - D.dσ₂) - (n.σ₁ - D.σ₁) - (n.σ₃ - D.σ₃) * old / D.mass)

/-- Decompose the post-switch reading into the old residual, the jump at
the old force, and the synchronization and force mismatch at the new gain. -/
theorem jump_residual (h δ : ℝ × ℝ) (y old w : ℝ) :
    (D.withNoise n).sample D.v (update h δ) w =
      D.sample y h old - δ + D.noiseJump n old + (D.withNoise n).mismatch y old w := by
  refine ((D.withNoise n).residual h δ y old w).trans ?_
  apply Prod.ext <;> simp [sample, withNoise, noiseJump, div_eq_mul_inv] <;> ring

/-- An old-side innovation leaves the jump uncompensated even after
synchronizing the velocity. -/
theorem stale_inside_iff (h : ℝ × ℝ) (y old w ν μ : ℝ) :
    Inside ((D.withNoise n).sample D.v (update h (D.sample y h old)) w) ν μ ↔
      |n.σ₂ - D.σ₂ + (D.v - y)| < ν ∧
      |(D.noiseJump n old).2 + ((D.withNoise n).mismatch y old w).2| < μ := by
  rw [D.jump_residual n h _ y old w, sub_self, zero_add]
  rfl

/-- Correct the synchronized reading with the observed disturbance jump.
Its realization requires right-side information before the force choice. -/
def resample (h : ℝ × ℝ) (old : ℝ) : ℝ × ℝ :=
  update h (D.sample D.v h old + D.noiseJump n old)

/-- Equivalently, sample the right-hand data directly with the old force. -/
theorem resample_eq (h : ℝ × ℝ) (old : ℝ) :
    D.resample n h old = update h ((D.withNoise n).sample D.v h old) := by
  unfold resample
  congr 1
  apply Prod.ext <;> simp [sample, withNoise, noiseJump, div_eq_mul_inv]
  ring

/-- Right-side model whose offsets are fixed before optimization. -/
def resampledModel (h : ℝ × ℝ) (old : ℝ) : Gap.Model :=
  ⟨D.mass, D.mass_pos, D.nominalForce, D.vp,
    (D.resample n h old).1, (D.resample n h old).2⟩

/-- The synchronized gap is the physical clearance. Only the derivative
readings need to be recomputed when testing a particular new force. -/
def resampledReading (h : ℝ × ℝ) (old w b : ℝ) : Gap.Reading :=
  let s := (D.withNoise n).sample D.v (D.resample n h old) w
  ⟨D.v, b, 0, s.1, s.2⟩

/-- Reconstruct the right-hand physical rate and acceleration of (7.33)
from the recomputed model and error readings. No derivative across the
jump is used. -/
theorem resampled_physics (h : ℝ × ℝ) (old w b : ℝ) :
    let A := D.resampledModel n h old
    let p := D.resampledReading n h old w b
    p.gap = b ∧ A.rate p = n.σ₂ + D.vp - D.v ∧
      A.second p w =
        n.dσ₂ - (n.σ₁ + n.σ₃ / D.mass * w - D.realForce D.v / D.mass) := by
  simp only [resampledModel, resampledReading, Gap.Reading.gap, Gap.Model.rate,
    Gap.Model.second, sample, withNoise, add_zero, true_and, div_eq_mul_inv]
  constructor <;> ring

variable {radius : ℝ}

/-- Exact acceleration reserve on the entire force window after resampling.
The incoming gain determines the permitted change of force. -/
theorem resampled_margin_iff (h : ℝ × ℝ) (old μ η : ℝ) (hr : 0 ≤ radius) :
    (∀ w, |w - old| ≤ radius →
      |((D.withNoise n).sample D.v (D.resample n h old) w).2| + η ≤ μ) ↔
      |1 - n.σ₃| * radius ≤ D.mass * (μ - η) := by
  rw [D.resample_eq]
  exact (D.withNoise n).synced_margin_iff h old μ η hr

/-- Every feasible choice in a budgeted window starts strictly inside
both derivative monitors. Feasibility and the segment's growth estimates
are separate checks. -/
theorem resampled_restart (h : ℝ × ℝ) {Q : Gap.Decision} {old η : ℝ} {z : ℝ × ℝ}
    (hf : (Q.limited old radius).Feasible z) (hr : 0 ≤ radius)
    (hν : 0 < Q.B.ν) (hη : 0 < η)
    (hbudget : |1 - n.σ₃| * radius ≤ D.mass * (Q.B.μ - η)) :
    Inside ((D.withNoise n).sample D.v (D.resample n h old) z.1) Q.B.ν Q.B.μ ∧
      |((D.withNoise n).sample D.v (D.resample n h old) z.1).2| + η ≤ Q.B.μ := by
  have hw := ((Q.limited_feasible_iff old radius z).mp hf).2
  have hb := (D.resampled_margin_iff n h old Q.B.μ η hr).mpr hbudget z.1 hw
  refine ⟨⟨?_, (lt_add_of_pos_right _ hη).trans_le hb⟩, hb⟩
  change |((D.withNoise n).sample (D.withNoise n).v _ _).1| < _
  rw [D.resample_eq, (D.withNoise n).increment]
  simpa only [mismatch, withNoise, sub_self, abs_zero] using hν

end Data

end SafeAutonomyCBF.EventDriven.GapReset
