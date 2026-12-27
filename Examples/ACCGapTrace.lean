module

public import Examples.UnknownACC
public import ILeanSafeAutonomyCBF.EventDriven.GapHold
public import ILeanSafeAutonomyCBF.EventDriven.GapReset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Ring

/-! # From the two ACC equations to a monitored hold in §7.3

Readings use the actual trajectory pair at one held force. The nominal
speed and distance are independent of the physical trajectory. Only the
physical safety distance is used in both clearance coordinates.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.EventDriven
open Examples.ACCResistance
open Examples.ACC (gap)

namespace Examples.UnknownACC

@[expose] public noncomputable section

/-- Two vehicles in the sense of (7.33) and (7.34), one real and one
modeled. Sharing the mass and lead speed does not equate the two drags. -/
structure Hold where
  A : Model
  B : Model
  mass : B.mass = A.mass
  lead : B.vp = A.vp
  h₁ : ℝ
  h₂ : ℝ
  u : ℝ
  s₁ : ℝ → ℝ
  s₂ : ℝ → ℝ
  s₃ : ℝ → ℝ
  ds₂ : ℝ → ℝ
  x : ℝ → ℝ × ℝ
  y : ℝ → ℝ × ℝ

namespace Hold

variable (H : Hold)

/-- Dynamics of the held model in the scalar distance test. -/
def gapModel : Gap.Model :=
  ⟨H.B.mass, H.B.mass_pos, H.B.resistance, H.B.vp, H.h₁, H.h₂⟩

/-- The real gap rate is independent of the force only at fixed state. -/
def q (t : ℝ) := H.s₂ t + H.A.vp - (H.x t).1

/-- The last component is the physical gap acceleration minus its
counterpart from the held nominal model. -/
def reading (t : ℝ) : Gap.Reading where
  v := (H.y t).1
  z := gap H.A.l₀ (H.y t)
  e := (H.x t).2 - (H.y t).2
  r := H.q t - (H.h₂ + H.B.vp - (H.y t).1)
  d := (H.ds₂ t - (plant H.A (H.s₁ t) (H.s₂ t) (H.s₃ t) (H.x t) H.u).1) -
    (0 - (adaptive H.B H.h₁ H.h₂ (H.y t) H.u).1)

/-- Data for one side of an update. Equality of the physical data across
the two sides is a separate requirement of the reset formulas. -/
def resetData (t : ℝ) : GapReset.Data :=
  ⟨H.A.mass, H.A.mass_pos, H.A.vp, (H.x t).1, H.s₁ t, H.s₂ t, H.s₃ t, H.ds₂ t,
    H.A.resistance, H.B.resistance⟩

theorem sample (t : ℝ) :
    (H.resetData t).sample (H.y t).1 (H.h₁, H.h₂) H.u =
      ((H.reading t).r, (H.reading t).d) := by
  simp [resetData, GapReset.Data.sample, reading, q, plant, adaptive, H.mass, H.lead]
  ring

theorem clearance (t : ℝ) :
    (H.reading t).gap = gap H.A.l₀ (H.x t) := by
  simp only [Gap.Reading.gap, reading, gap]
  ring

theorem rate (t : ℝ) : H.gapModel.rate (H.reading t) = H.q t := by
  simp [gapModel, Gap.Model.rate, reading]

/-- Identity of the complete frozen row with the physical expression,
including the derivative of the additive distance-rate disturbance. -/
theorem physical_row (t : ℝ) :
    H.gapModel.row (H.reading t) H.u =
      H.ds₂ t - (plant H.A (H.s₁ t) (H.s₂ t) (H.s₃ t) (H.x t) H.u).1 +
        2 * H.q t + gap H.A.l₀ (H.x t) := by
  rw [Gap.Model.row, H.rate, H.clearance]
  simp only [Gap.Model.second, gapModel, reading, adaptive]
  ring

/-- Actual joint execution and the derivative of σ₂ on a single piece. -/
structure Solves (T : Set ℝ) : Prop where
  physical : IsSolutionOn (fun p ↦ plant H.A (H.s₁ p.1) (H.s₂ p.1) (H.s₃ p.1) p.2 H.u) H.x T
  nominal : IsSolutionOn (fun p ↦ adaptive H.B H.h₁ H.h₂ p.2 H.u) H.y T
  disturbance : ∀ t ∈ T, HasDerivWithinAt H.s₂ (H.ds₂ t) T t

variable {H : Hold} {T : Set ℝ} {a b : ℝ}

/-- Exact readings from the vehicle ODEs satisfy all four derivative
obligations of the scalar safety result, including at closed endpoints. -/
theorem Solves.follows (run : H.Solves T) :
    Gap.Follows H.gapModel H.u H.reading T := by
  have h₁ (t : ℝ) (ht : t ∈ T) :=
    physical_jet H.A (u := fun _ ↦ H.u) run.physical ht (run.disturbance t ht)
  have h₂ (t : ℝ) (ht : t ∈ T) :=
    adaptive_jet H.B (a₁ := fun _ ↦ H.h₁) (a₂ := fun _ ↦ H.h₂) (u := fun _ ↦ H.u)
      run.nominal ht (hasDerivWithinAt_const t T H.h₂)
  constructor
  · intro t ht
    exact hasFDerivAt_fst.comp_hasDerivWithinAt t (run.nominal t ht)
  · intro t ht
    exact (hasFDerivAt_snd.comp_hasDerivWithinAt t (run.nominal t ht)).sub_const H.A.l₀
  · intro t ht
    have h := ((h₁ t ht).1.add_const H.A.l₀).sub ((h₂ t ht).1.add_const H.B.l₀)
    simpa only [gap, Function.comp_def, sub_add_cancel] using! h
  · intro t ht
    exact (h₁ t ht).2.sub (h₂ t ht).2

/-- From an admissible robust force and the sampled margin on its actual
execution, infer (7.35) and the physical first HOCBF level on the hold. -/
theorem Solves.safe_hold {Q : Gap.Decision} (run : H.Solves (Icc a b))
    (hm : Q.A = H.gapModel) (hl : Q.lo = H.A.lower) (hu : Q.hi = H.A.upper)
    (g : Gap.Guard Q.B H.reading (Icc a b)) (hf : H.u ∈ Q.qp.hard)
    (hg : H.A.l₀ ≤ (H.x a).2) (hp : 0 ≤ H.q a + gap H.A.l₀ (H.x a)) :
    H.u ∈ Icc H.A.lower H.A.upper ∧
      ∀ t ∈ Icc a b, H.A.l₀ ≤ (H.x t).2 ∧ 0 ≤ H.q t + gap H.A.l₀ (H.x t) := by
  refine ⟨by rw [← hl, ← hu]; exact (Q.hard_iff.mp hf).1, ?_⟩
  have h := Gap.Decision.safe_hold g (by rw [hm]; exact run.follows) hf
    (by rw [H.clearance]; exact sub_nonneg.mpr hg)
    (by rw [hm, H.rate, H.clearance]; exact hp)
  simpa only [hm, H.clearance, H.rate, safe] using h

/-- The measured layers are the physical clearance and its derivative.
The second derivative is represented on the same one-sided hold. -/
theorem Solves.layers (run : H.Solves T) {t : ℝ} (ht : t ∈ T) :
    HasDerivWithinAt (gap H.A.l₀ ∘ H.x) (H.q t) T t ∧
    HasDerivWithinAt H.q (H.gapModel.second (H.reading t) H.u) T t := by
  constructor
  · simpa only [H.rate, H.clearance, Function.comp_def] using run.follows.gap_deriv ht
  · simpa only [H.rate] using run.follows.rate_deriv ht

/-- A positive speed box permits the clipped quadratic minimum for the
signed nominal resistance. This does not require global smoothness at rest. -/
theorem minimum (H : Hold) (B : Gap.Box) (h : 0 < B.v - B.sv) :
    Gap.Minimum H.gapModel B
      (min (B.v + B.sv) (max (B.v - B.sv) ((2 * H.B.mass - H.B.f₁) / (2 * H.B.f₂)))) := by
  apply Gap.quadratic_minimum (c₀ := H.B.f₀) H.B.drag_pos
  intro v hv
  exact (H.B.moving_eq (h.trans_le hv.1)).symm

end Hold

end

end Examples.UnknownACC
