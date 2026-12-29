module

public import ILeanSafeAutonomyCBF.EventDriven.Dwell
public import ILeanSafeAutonomyCBF.EventDriven.Hold
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-!
# Dwell for the velocity error in Event 2

On one hold the true and model velocities can move in opposite directions.
Use variation along each path, or compose spatial bounds with speed bounds.
The initial reading is taken after the reset and command selection.
A bound for one coordinate only constrains contacts of that coordinate.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF

namespace EventDriven

variable {a b r η K δ : ℝ} {f : ℝ → ℝ}

/-- Two bounds relative to the start of the hold suffice. The whole
initial mismatch must be subtracted from the radius. -/
theorem FaceDwell.of_sub_growth {p q : ℝ → ℝ} {P Q : ℝ} (r : ℝ)
    (hp : ∀ t ∈ Icc a b, |p t - p a| ≤ P * (t - a))
    (hq : ∀ t ∈ Icc a b, |q t - q a| ≤ Q * (t - a)) :
    FaceDwell (fun t ↦ p t - q t) r a b (r - |p a - q a|) (P + Q) := by
  refine ⟨by simp, fun t ht ↦ ?_⟩
  rw [sub_sub_sub_comm, add_mul]
  exact (abs_sub _ _).trans (add_le_add (hp t ht) (hq t ht))

/-- Starting with positive slack, a coordinate that reaches the boundary
must have a strictly positive growth bound. -/
theorem FaceDwell.pos_of_hit (h : FaceDwell f r a b η K) (hη : 0 < η)
    (hab : a ≤ b) (hit : |f b| = r) : 0 < K := by
  by_contra! hn
  have hle := (h.growth b ⟨hab, le_rfl⟩).trans
    (mul_nonpos_of_nonpos_of_nonneg hn (sub_nonneg.mpr hab))
  linarith only [h.margin, hit, hη, hle, abs_sub_abs_le_abs_sub (f b) (f a)]

/-- A constant face with a positive margin cannot trigger, even at an
intermediate time. No division by zero is needed. -/
theorem FaceDwell.no_hit_of_nonpos (h : FaceDwell f r a b η K) (hη : 0 < η)
    (hK : K ≤ 0) {t : ℝ} (ht : t ∈ Icc a b) : |f t| < r := by
  have hle := (h.growth t ht).trans
    (mul_nonpos_of_nonpos_of_nonneg hK (sub_nonneg.mpr ht.1))
  linarith only [h.margin, hη, hle, abs_sub_abs_le_abs_sub (f t) (f a)]

/-- A budget of time times growth is meaningful even if some coordinates
are constant. Only the contacting coordinate needs a positive denominator. -/
theorem FaceDwell.dwell_of_budget (h : FaceDwell f r a b η K) (hη : 0 < η)
    (budget : δ * K ≤ η) (hab : a ≤ b) (hit : |f b| = r) : δ ≤ b - a := by
  have hk := h.pos_of_hit hη hab hit
  exact ((le_div_iff₀ hk).mpr budget).trans (h.dwell_le hk hab hit)

/-- A common time budget for three families of faces. Each coordinate
uses its own margin and growth bound, possibly zero for a constant signal. -/
theorem Monitor.dwell_le_of_faces {ι : Type*} {M : Monitor ι}
    (hi : M.Inside a) (first : FirstAfter M.Hit a b)
    (he : ∀ i, ∃ K, FaceDwell (fun t ↦ M.e t i) (M.w i) a b
      (M.w i - |M.e a i|) K ∧ δ * K ≤ M.w i - |M.e a i|)
    (hv : ∀ i, ∃ K, FaceDwell (fun t ↦ M.de t i) (M.v i) a b
      (M.v i - |M.de a i|) K ∧ δ * K ≤ M.v i - |M.de a i|)
    (hs : ∀ i, ∃ K, FaceDwell (fun t ↦ M.shift t i) (M.s i) a b
      (M.s i - |M.shift a i|) K ∧ δ * K ≤ M.s i - |M.shift a i|) :
    δ ≤ b - a := by
  rcases first.2.1 with ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩
  · obtain ⟨_, face, budget⟩ := he i
    exact face.dwell_of_budget (sub_pos.mpr (hi.1 i)) budget first.1.le h
  · obtain ⟨_, face, budget⟩ := hv i
    exact face.dwell_of_budget (sub_pos.mpr (hi.2.1 i)) budget first.1.le h
  · obtain ⟨_, face, budget⟩ := hs i
    exact face.dwell_of_budget (sub_pos.mpr (hi.2.2 i)) budget first.1.le h

/-- Spatial constants for the two observed velocity components can be
restricted to different domains. Each multiplies its own path constant. -/
theorem sub_lipschitz_of_paths {E : Type*} [PseudoMetricSpace E]
    {x y : ℝ → E} {X Y : Set E} {T : Set ℝ} {p q : E → ℝ} {LF LA VF VA : NNReal}
    (hx : MapsTo x T X) (hy : MapsTo y T Y)
    (hf : LipschitzOnWith LF p X) (hg : LipschitzOnWith LA q Y)
    (vx : LipschitzOnWith VF x T) (vy : LipschitzOnWith VA y T) :
    LipschitzOnWith (LF * VF + LA * VA) (fun t ↦ p (x t) - q (y t)) T :=
  (hf.comp vx hx).sub (hg.comp vy hy)

end EventDriven

open EventDriven ModelMatching

namespace ModelMatching.IsJointRunOn

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  {F : E → U → E} {A : ControlAffineSystem E U} {u : U} {x y : ℝ → E}
  {a b : ℝ} {X Y : Set E} {LF LA VF VA : NNReal}

/-- On a constant-command joint run, speed bounds give time Lipschitz
bounds by the mean value theorem. Spatial bounds concern the observed
component, so any coordinate operator norm is already accounted for. -/
theorem rate_lipschitzOnWith (run : IsJointRunOn F A (fun _ ↦ u) x y (Icc a b))
    (c : E →L[ℝ] ℝ) (hx : MapsTo x (Icc a b) X) (hy : MapsTo y (Icc a b) Y)
    (hf : LipschitzOnWith LF (fun z ↦ c (F z u)) X)
    (hg : LipschitzOnWith LA (fun z ↦ c (field A z u)) Y)
    (vx : ∀ t ∈ Icc a b, ‖F (x t) u‖ ≤ (VF : ℝ))
    (vy : ∀ t ∈ Icc a b, ‖field A (y t) u‖ ≤ (VA : ℝ)) :
    LipschitzOnWith (LF * VF + LA * VA)
      (fun t ↦ c (errorRate F A (x t) (y t) u)) (Icc a b) := by
  have px : LipschitzOnWith VF x (Icc a b) :=
    (convex_Icc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun t ↦ F (x t) u) (fun t ht ↦ run.plant t ht) vx
  have py : LipschitzOnWith VA y (Icc a b) :=
    (convex_Icc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun t ↦ field A (y t) u) (fun t ht ↦ run.model t ht) vy
  simp only [errorRate, map_sub]
  have h := sub_lipschitz_of_paths hx hy hf hg px py
  exact h

/-- The spatial route to a face certificate at its full available margin. -/
theorem rate_face (run : IsJointRunOn F A (fun _ ↦ u) x y (Icc a b))
    (c : E →L[ℝ] ℝ) (r : ℝ) (hx : MapsTo x (Icc a b) X) (hy : MapsTo y (Icc a b) Y)
    (hf : LipschitzOnWith LF (fun z ↦ c (F z u)) X)
    (hg : LipschitzOnWith LA (fun z ↦ c (field A z u)) Y)
    (vx : ∀ t ∈ Icc a b, ‖F (x t) u‖ ≤ (VF : ℝ))
    (vy : ∀ t ∈ Icc a b, ‖field A (y t) u‖ ≤ (VA : ℝ)) :
    FaceDwell (fun t ↦ c (errorRate F A (x t) (y t) u)) r a b
      (r - |c (errorRate F A (x a) (y a) u)|) (LF * (VF : ℝ) + LA * (VA : ℝ)) :=
  FaceDwell.of_lipschitzOnWith (by simp) (run.rate_lipschitzOnWith c hx hy hf hg vx vy)

/-- An actual Event 2 contact from a strict start forces positive growth
and a positive dwell bound, even without a separate positivity assumption. -/
theorem rate_dwell_le (run : IsJointRunOn F A (fun _ ↦ u) x y (Icc a b))
    (c : E →L[ℝ] ℝ) {r : ℝ} (hx : MapsTo x (Icc a b) X) (hy : MapsTo y (Icc a b) Y)
    (hf : LipschitzOnWith LF (fun z ↦ c (F z u)) X)
    (hg : LipschitzOnWith LA (fun z ↦ c (field A z u)) Y)
    (vx : ∀ t ∈ Icc a b, ‖F (x t) u‖ ≤ (VF : ℝ))
    (vy : ∀ t ∈ Icc a b, ‖field A (y t) u‖ ≤ (VA : ℝ))
    (hi : |c (errorRate F A (x a) (y a) u)| < r) (hab : a ≤ b)
    (hit : |c (errorRate F A (x b) (y b) u)| = r) :
    0 < LF * (VF : ℝ) + LA * (VA : ℝ) ∧
      0 < (r - |c (errorRate F A (x a) (y a) u)|) / (LF * (VF : ℝ) + LA * (VA : ℝ)) ∧
      (r - |c (errorRate F A (x a) (y a) u)|) / (LF * (VF : ℝ) + LA * (VA : ℝ)) ≤ b - a := by
  have h := run.rate_face c r hx hy hf hg vx vy
  have hk := h.pos_of_hit (sub_pos.mpr hi) hab hit
  exact ⟨hk, div_pos (sub_pos.mpr hi) hk, h.dwell_le hk hab hit⟩

end ModelMatching.IsJointRunOn

end SafeAutonomyCBF
