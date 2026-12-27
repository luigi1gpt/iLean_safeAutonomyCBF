module

public import ILeanSafeAutonomyCBF.EventDriven.Envelope
public import ILeanSafeAutonomyCBF.EventDriven.StrictBoundary
import Mathlib.Tactic.Linarith

set_option linter.style.header false

@[expose] public noncomputable section

open Set SafeAutonomyCBF.ModelMatching

namespace SafeAutonomyCBF.EventDriven

variable {E U ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- A certified lower bound works even if the search algorithm does not
attain an extremum. A sampled minimum alone does not give this certificate. -/
structure Bound (C : Cell E ι) (A : ControlAffineSystem E U) (α : ℝ → ℝ)
    (dir : κ → U) (R : Envelope κ) (j : ℝ) : Prop where
  base : ∀ p ∈ C.points, j ≤ C.base A α p
  lo : ∀ p ∈ C.points, ∀ i, R.lo i ≤ C.col A (dir i) p
  hi : ∀ p ∈ C.points, ∀ i, C.col A (dir i) p ≤ R.hi i

variable {C : Cell E ι} {A : ControlAffineSystem E U} {α : ℝ → ℝ}
  {dir : κ → U} {R : Envelope κ} {j : ℝ} {p : E × E × E}

/-- Exact extrema give ordered endpoints, including for zero commands. -/
theorem Exact.ordered (h : Exact C A α dir R) (i : κ) : R.lo i ≤ R.hi i :=
  (h.lo i).2 (h.hi i).1

/-- The separate minima of (7.12)–(7.14) can safely be added. -/
theorem Exact.separate (h : Exact C A α dir R) :
    Bound C A α dir R (R.f + R.k + R.d) where
  base p hp := add_le_add (add_le_add (h.drift.2 ⟨p, hp, rfl⟩)
    (h.comparison.2 ⟨p, hp, rfl⟩)) (h.noise.2 ⟨p, hp, rfl⟩)
  lo p hp i := (h.lo i).2 ⟨p, hp, rfl⟩
  hi p hp i := (h.hi i).2 ⟨p, hp, rfl⟩

/-- Remark 7.1 uses the same input columns and a single common search point. -/
theorem Exact.joint (h : Exact C A α dir R) (hj : IsLeast (C.base A α '' C.points) j) :
    Bound C A α dir R j :=
  ⟨fun p hp ↦ hj.2 ⟨p, hp, rfl⟩, h.separate.lo, h.separate.hi⟩

/-- The combined bound can only increase. -/
theorem Exact.sum_le_joint (h : Exact C A α dir R)
    (hj : IsLeast (C.base A α '' C.points) j) : R.f + R.k + R.d ≤ j := by
  obtain ⟨q, hq, rfl⟩ := hj.1
  exact h.separate.base q hq

/-- Equality holds exactly when all three minima have a common witness. -/
theorem Exact.sum_eq_joint_iff (h : Exact C A α dir R)
    (hj : IsLeast (C.base A α '' C.points) j) :
    R.f + R.k + R.d = j ↔ ∃ q ∈ C.points,
      C.drift A q = R.f ∧ C.comparison α q = R.k ∧ C.noise q = R.d := by
  constructor
  · intro he
    obtain ⟨q, hq, rfl⟩ := hj.1
    have hf := h.drift.2 ⟨q, hq, rfl⟩
    have hk := h.comparison.2 ⟨q, hq, rfl⟩
    have hd := h.noise.2 ⟨q, hq, rfl⟩
    unfold Cell.base at he
    exact ⟨q, hq, by linarith, by linarith, by linarith⟩
  · rintro ⟨q, hq, hf, hk, hd⟩
    apply le_antisymm (h.sum_le_joint hj)
    rw [← hf, ← hk, ← hd]
    exact hj.2 ⟨q, hq, rfl⟩

variable [Fintype κ]

/-- Every input passing (7.16) passes the test in Remark 7.1. -/
theorem Exact.row_le_joint (h : Exact C A α dir R)
    (hj : IsLeast (C.base A α '' C.points) j) (u : κ → ℝ) :
    R.row u ≤ Robust.robustRow j R.lo R.hi u :=
  add_le_add (h.sum_le_joint hj) le_rfl

/-- Formula (7.6) in the coordinates used for (7.15). -/
theorem Cell.expand (C : Cell E ι) (A : ControlAffineSystem E U) (α : ℝ → ℝ)
    (dir : κ → U) (u : κ → ℝ) (p : E × E × E) :
    modelCBFValue A C.b α p.1 p.2.1 p.2.2 (command dir u) =
      C.base A α p + ∑ i, C.col A (dir i) p * u i := by
  unfold command modelCBFValue Cell.base Cell.col Cell.drift Cell.comparison Cell.noise
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  ac_rfl

/-- The comparison with (7.6) is conditional on membership in the search
domain. In particular, this statement alone gives no forward invariance. -/
theorem Bound.row_le (h : Bound C A α dir R j) (hp : p ∈ C.points) (u : κ → ℝ) :
    Robust.robustRow j R.lo R.hi u ≤ modelCBFValue A C.b α p.1 p.2.1 p.2.2 (command dir u) := by
  rw [C.expand]
  exact Robust.robustRow_le (h.base p hp) (h.lo p hp) (h.hi p hp)

/-- Holding the model state and state error fixed, every closed-box error
velocity is still a legal search point. The actual interior rate therefore
strictly improves the bound whenever the output differential is nonzero. -/
theorem Bound.row_lt [Finite ι] (h : Bound C A α dir R j) (hp : p ∈ C.points)
    (hd : ∀ i, |C.c i p.2.2| < C.v i) (hL : fderiv ℝ C.b (p.1 + p.2.1) ≠ 0)
    (u : κ → ℝ) :
    Robust.robustRow j R.lo R.hi u < modelCBFValue A C.b α p.1 p.2.1 p.2.2 (command dir u) := by
  have hmin (z : E) (hz : ∀ i, |C.c i z| ≤ C.v i) :
      j - (C.drift A p + C.comparison α p) ≤ fderiv ℝ C.b (p.1 + p.2.1) z := by
    rw [sub_le_iff_le_add']
    exact h.base (p.1, p.2.1, z) ⟨hp.1, hp.2.1, hp.2.2.1, hz⟩
  have hstrict : j < C.base A α p :=
    sub_lt_iff_lt_add'.mp (strict_of_box_lower_bound hL hd hmin)
  rw [C.expand]
  exact lt_of_lt_of_le (add_lt_add_left hstrict _)
    (Robust.robustRow_le le_rfl (h.lo p hp) (h.hi p hp))

end SafeAutonomyCBF.EventDriven
