module

public import ILeanSafeAutonomyCBF.Foundations.Comparison
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-! # A scalar distance channel on one closed hold (§7.3)

The model gap is measured relative to the safety distance. Only the error
in this channel needs two derivatives. The physical speed may have a
time-dependent disturbance. Derivative witnesses belong to one piece.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.EventDriven.Gap

/-- Frozen model (7.34). The drag law may differ from the plant law. -/
structure Model where
  mass : ℝ
  positive : 0 < mass
  drag : ℝ → ℝ
  lead : ℝ
  h₁ : ℝ
  h₂ : ℝ

/-- Nominal speed, nominal clearance, and the distance error jet. -/
structure Reading where
  v : ℝ
  z : ℝ
  e : ℝ
  r : ℝ
  d : ℝ

def Reading.gap (p : Reading) := p.z + p.e

def Model.rate (A : Model) (p : Reading) := A.h₂ + A.lead - p.v + p.r

def Model.speedDrift (A : Model) (v : ℝ) := A.h₁ - A.drag v / A.mass

def Model.second (A : Model) (p : Reading) (u : ℝ) :=
  -A.h₁ + A.drag p.v / A.mass - u / A.mass + p.d

/-- The entire left side of (7.36), with the actual clearance. -/
def Model.row (A : Model) (p : Reading) (u : ℝ) :=
  A.second p u + 2 * A.rate p + p.gap

/-- In the real model (7.33) a derivative of the range disturbance
is required. No derivative of the other two disturbances occurs. -/
theorem real_accel {T : Set ℝ} {t : ℝ} {v σ₂ : ℝ → ℝ}
    {σ₁ σ₃ lead u mass drag dσ : ℝ}
    (hv : HasDerivWithinAt v (σ₁ + σ₃ / mass * u - drag / mass) T t)
    (hs : HasDerivWithinAt σ₂ dσ T t) :
    HasDerivWithinAt (fun s ↦ σ₂ s + lead - v s)
      (dσ - σ₁ - σ₃ / mass * u + drag / mass) T t := by
  convert (hs.add_const lead).sub hv using 1
  ring

variable {A : Model} {p : Reading} {T : Set ℝ} {a b t u : ℝ}

/-- At a point where h₂ has derivative k, the physical HOCBF residual
contains k. No jump is differentiated across adjacent holds. -/
theorem corrected_row {h v r : ℝ → ℝ} {k : ℝ}
    (hh : HasDerivWithinAt h k T t) (hh₂ : h t = A.h₂)
    (hv : HasDerivWithinAt v (A.speedDrift p.v + u / A.mass) T t)
    (hr : HasDerivWithinAt r p.d T t) (hv₀ : v t = p.v) (hr₀ : r t = p.r)
    (ht : UniqueDiffWithinAt ℝ T t) :
    let q := fun s ↦ h s + A.lead - v s + r s
    derivWithin q T t + 2 * q t + p.gap = A.row p u + k := by
  dsimp only
  have he : HasDerivWithinAt (fun s ↦ h s + A.lead - v s + r s)
      (k - (A.speedDrift p.v + u / A.mass) + p.d) T t :=
    ((hh.add_const A.lead).sub hv).add hr
  rw [he.derivWithin ht, hh₂, hv₀, hr₀]
  unfold Model.row Model.rate Model.second Model.speedDrift
  ring

/-- At fixed mass the error acceleration depends on the applied force
when the physical and nominal gains differ. -/
theorem error_accel_iff {dσ σ₁ σ₃ drag : ℝ} :
    A.second p u = dσ - σ₁ - σ₃ / A.mass * u + drag / A.mass ↔
    p.d = dσ - σ₁ + A.h₁ + (drag - A.drag p.v) / A.mass +
      (1 - σ₃) * u / A.mass := by
  unfold Model.second
  simp only [div_eq_mul_inv]
  constructor <;> intro h <;> linarith only [h]

/-- A held model and error trace. Its output is the reconstructed
physical clearance, with derivative equal to the physical range rate. -/
structure Follows (A : Model) (u : ℝ) (x : ℝ → Reading) (T : Set ℝ) : Prop where
  speed : ∀ t ∈ T, HasDerivWithinAt (fun s ↦ (x s).v)
    (A.speedDrift (x t).v + u / A.mass) T t
  distance : ∀ t ∈ T, HasDerivWithinAt (fun s ↦ (x s).z) (A.h₂ + A.lead - (x t).v) T t
  error : ∀ t ∈ T, HasDerivWithinAt (fun s ↦ (x s).e) (x t).r T t
  rate : ∀ t ∈ T, HasDerivWithinAt (fun s ↦ (x s).r) (x t).d T t

variable {x : ℝ → Reading}

theorem Follows.gap_deriv (run : Follows A u x T) (ht : t ∈ T) :
    HasDerivWithinAt (fun s ↦ (x s).gap) (A.rate (x t)) T t :=
  (run.distance t ht).add (run.error t ht)

theorem Follows.rate_deriv (run : Follows A u x T) (ht : t ∈ T) :
    HasDerivWithinAt (fun s ↦ A.rate (x s)) (A.second (x t) u) T t := by
  convert ((run.speed t ht).const_sub (A.h₂ + A.lead)).add (run.rate t ht) using 1
  · rfl
  unfold Model.second Model.speedDrift
  ring

/-- Safety uses two initial levels. The terminal residual is certified
on the full hold, so a weak inequality suffices, even on its zero set. -/
theorem Follows.safe (run : Follows A u x (Icc a b))
    (hg : 0 ≤ (x a).gap) (hp : 0 ≤ A.rate (x a) + (x a).gap)
    (hr : ∀ t ∈ Icc a b, 0 ≤ A.row (x t) u) :
    ∀ t ∈ Icc a b, 0 ≤ (x t).gap ∧ 0 ≤ A.rate (x t) + (x t).gap := by
  have hψ := nonneg_of_forcing_nonneg_on_neg (a := a) (b := b) (α := id)
    (y := fun t ↦ A.rate (x t) + (x t).gap) (u := fun t ↦ A.row (x t) u)
    (fun t ht ↦ by
      convert (run.rate_deriv ht).add (run.gap_deriv ht) using 1
      simp only [id, Model.row]
      ring)
    hp (fun _ _ h ↦ h.le) (fun t ht _ ↦ hr t ht)
  have h := nonneg_of_forcing_nonneg_on_neg (a := a) (b := b) (α := id)
    (y := fun t ↦ (x t).gap) (u := fun t ↦ A.rate (x t) + (x t).gap)
    (fun t ht ↦ by simpa using run.gap_deriv ht) hg
    (fun _ _ h ↦ h.le) (fun t ht _ ↦ hψ t ht)
  exact fun t ht ↦ ⟨h t ht, hψ t ht⟩

end SafeAutonomyCBF.EventDriven.Gap
