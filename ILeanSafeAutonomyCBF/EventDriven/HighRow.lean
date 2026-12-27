module

public import ILeanSafeAutonomyCBF.EventDriven.HighJet
public import ILeanSafeAutonomyCBF.EventDriven.StrictBoundary
import Mathlib.Tactic.Linarith

set_option linter.style.header false

@[expose] public noncomputable section

open Set SafeAutonomyCBF.ModelMatching

namespace SafeAutonomyCBF.EventDriven

variable {E U ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]


variable {m : ℕ} {P : HighData E U ι κ m} {R : Envelope κ} {r j : ℝ}
  {p : Jet E m × E}

namespace HighData

variable (P)

def base (p : Jet E m × E) : ℝ := P.drift p + P.remainder p + P.comparison p + P.noise p

/-- The column one would obtain by freezing e before taking the Lie derivatives. -/
def frozenCol (i : κ) (p : Jet E m × E) : ℝ :=
  P.A.lieG (P.A.iteratedLieF (fun y ↦ P.b (y + errorZero p.1)) (m - 1))
    p.1.1 (P.dir i)

variable [Fintype κ]

/-- The verified affine expansion uses the full derivative of the last level. -/
theorem expand (p : Jet E m × E) (u : κ → ℝ) :
    P.terminal p.1 (command P.dir u) p.2 = P.base p + ∑ i, P.col i p * u i := by
  have hc : P.inputVec p.1 (command P.dir u) = ∑ i, u i • P.inputVec p.1 (P.dir i) := by
    apply Prod.ext <;> simp [inputVec, command, Prod.fst_sum, Prod.snd_sum]
  simp only [terminal, velocity, hc, base, remainder, comparison, noise, highest, col,
    ContinuousLinearMap.comp_apply, map_add, map_sum, map_smul, smul_eq_mul, mul_comm,
    add_sub_cancel]
  abel

/-- A corrected frozen form of (7.21). Both coefficient identifications
are explicit checks, independent of the lower-level recursion. -/
theorem frozen_expansion (p : Jet E m × E) (u : κ → ℝ)
    (hd : P.highest p.1 = fderiv ℝ P.b (p.1.1 + errorZero p.1))
    (hc : ∀ i, P.col i p = P.frozenCol i p) :
    P.terminal p.1 (command P.dir u) p.2 =
      P.drift p + P.remainder p + P.comparison p +
        fderiv ℝ P.b (p.1.1 + errorZero p.1) p.2 + ∑ i, P.frozenCol i p * u i := by
  simp only [P.expand, base, noise, hd, hc]

end HighData

/-- Certified lower and column bounds suffice, without an attainment requirement. -/
structure HighBound (P : HighData E U ι κ m) (R : Envelope κ) : Prop where
  base : ∀ p ∈ P.points, R.f + R.k + R.d ≤ P.base p
  lo : ∀ p ∈ P.points, ∀ i, R.lo i ≤ P.col i p
  hi : ∀ p ∈ P.points, ∀ i, P.col i p ≤ R.hi i

theorem HighExact.bound (h : HighExact P R r) : HighBound P (R.withRemainder r) where
  base p hp := add_le_add (add_le_add (add_le_add (h.drift.2 ⟨p, hp, rfl⟩)
    (h.remainder.2 ⟨p, hp, rfl⟩)) (h.comparison.2 ⟨p, hp, rfl⟩)) (h.noise.2 ⟨p, hp, rfl⟩)
  lo p hp i := (h.lo i).2 ⟨p, hp, rfl⟩
  hi p hp i := (h.hi i).2 ⟨p, hp, rfl⟩

theorem HighExact.joint (h : HighExact P R r) (hj : IsLeast (P.base '' P.points) j) :
    HighBound P ⟨j, 0, 0, R.lo, R.hi⟩ where
  base p hp := by simpa using hj.2 ⟨p, hp, rfl⟩
  lo := h.bound.lo
  hi := h.bound.hi

theorem HighExact.sum_le_joint (h : HighExact P R r) (hj : IsLeast (P.base '' P.points) j) :
    R.f + r + R.k + R.d ≤ j := by
  obtain ⟨q, hq, rfl⟩ := hj.1
  exact h.bound.base q hq

/-- Equality requires a single witness for all four scalar minima. -/
theorem HighExact.sum_eq_joint_iff (h : HighExact P R r) (hj : IsLeast (P.base '' P.points) j) :
    R.f + r + R.k + R.d = j ↔ ∃ q ∈ P.points,
      P.drift q = R.f ∧ P.remainder q = r ∧ P.comparison q = R.k ∧ P.noise q = R.d := by
  constructor
  · intro he
    obtain ⟨q, hq, rfl⟩ := hj.1
    have hf := h.drift.2 ⟨q, hq, rfl⟩
    have hk := h.comparison.2 ⟨q, hq, rfl⟩
    have hd := h.noise.2 ⟨q, hq, rfl⟩
    have hr := h.remainder.2 ⟨q, hq, rfl⟩
    unfold HighData.base at he
    exact ⟨q, hq, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨q, hq, hf, hr, hk, hd⟩
    apply le_antisymm (h.sum_le_joint hj)
    rw [← hf, ← hr, ← hk, ← hd]
    exact hj.2 ⟨q, hq, rfl⟩

variable [Fintype κ]

theorem HighExact.row_le_joint (h : HighExact P R r) (hj : IsLeast (P.base '' P.points) j)
    (u : κ → ℝ) : (R.withRemainder r).row u ≤ Robust.robustRow j R.lo R.hi u :=
  add_le_add (h.sum_le_joint hj) le_rfl

theorem HighBound.row_le (h : HighBound P R) (hp : p ∈ P.points) (u : κ → ℝ) :
    R.row u ≤ P.terminal p.1 (command P.dir u) p.2 := by
  rw [P.expand]
  exact Robust.robustRow_le (h.base p hp) (h.lo p hp) (h.hi p hp)

/-- At an interior highest derivative with nonzero coefficient, even a
tight robust row gives a strict improvement on the actual trajectory. -/
theorem HighBound.row_lt [Finite ι] (h : HighBound P R) (hp : p ∈ P.points)
    (hd : ∀ i, |P.c i p.2| < P.v m i) (hL : P.highest p.1 ≠ 0) (u : κ → ℝ) :
    R.row u < P.terminal p.1 (command P.dir u) p.2 := by
  have hmin (z : E) (hz : ∀ i, |P.c i z| ≤ P.v m i) :
      R.f + R.k + R.d - (P.drift p + P.remainder p + P.comparison p) ≤ P.highest p.1 z := by
    rw [sub_le_iff_le_add']
    exact h.base (p.1, z) ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hz⟩
  have hstrict : R.f + R.k + R.d < P.base p :=
    sub_lt_iff_lt_add'.mp (strict_of_box_lower_bound hL hd hmin)
  rw [P.expand]
  exact lt_of_lt_of_le (add_lt_add_left hstrict _)
    (Robust.robustRow_le le_rfl (h.lo p hp) (h.hi p hp))

end SafeAutonomyCBF.EventDriven
