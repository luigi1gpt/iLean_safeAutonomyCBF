module

public import Examples.ACCCandidate
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Section 4.3: minimum braking distance, equation (4.38)

Keep the square also for an opening gap, exactly as printed. The best
admissible force for this row changes endpoint at equal speed. A separate
criterion checks compatibility with the original high-order safety row.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open Examples.ACC (gap rel output)

namespace Examples.ACCResistance.Model

@[expose] public noncomputable section

variable (A : Model) {x : ℝ × ℝ}

/-- The distance margin in (4.38), with no positive-part truncation. -/
def stopping (x : ℝ × ℝ) :=
  gap A.l₀ x - (2 * (A.cd * A.gravity))⁻¹ * rel A.vp x ^ 2

theorem stopping_iff (x : ℝ × ℝ) :
    0 ≤ A.stopping x ↔ (A.vp - x.1) ^ 2 / (2 * (A.cd * A.gravity)) + A.l₀ ≤ x.2 := by
  rw [stopping, sub_nonneg, gap, le_sub_iff_add_le, mul_comm, ← div_eq_mul_inv]
  rfl

theorem gap_of_stopping (hb : 0 ≤ A.stopping x) : 0 ≤ gap A.l₀ x := by
  exact (mul_nonneg (inv_nonneg.mpr (mul_pos two_pos (mul_pos A.cd_pos A.gravity_pos)).le)
    (sq_nonneg _)).trans (sub_nonneg.mp hb)

private theorem stopping_deriv (x : ℝ × ℝ) :
    HasFDerivAt A.stopping (ContinuousLinearMap.snd ℝ ℝ ℝ -
      (2 * (A.cd * A.gravity))⁻¹ •
        ((2 • (A.vp - x.1) ^ (2 - 1 : ℕ)) • (-ContinuousLinearMap.fst ℝ ℝ ℝ))) x := by
  have hw := (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).const_sub A.vp
  exact (hasFDerivAt_snd.sub_const A.l₀).sub ((hw.pow 2).const_mul _)

theorem stopping_input (x : ℝ × ℝ) (u : ℝ) :
    A.system.lieG A.stopping x u = rel A.vp x / (A.cd * A.gravity) * (u / A.mass) := by
  simp [lieG, (A.stopping_deriv x).fderiv, system, rel, two_smul]
  ring

theorem stopping_drift (hv : 0 < x.1) :
    A.system.lieF A.stopping x =
      rel A.vp x - rel A.vp x / (A.cd * A.gravity) * (A.resistance x.1 / A.mass) := by
  simp [lieF, (A.stopping_deriv x).fderiv, system, rel, A.moving_eq hv, two_smul]
  ring

theorem stopping_degenerate (x : ℝ × ℝ) :
    A.system.lieG A.stopping x = 0 ↔ x.1 = A.vp := by
  have hd := (mul_pos A.cd_pos A.gravity_pos).ne'
  constructor
  · intro he
    have h := DFunLike.congr_fun he 1
    simpa [A.stopping_input, rel, A.mass_pos.ne', hd, sub_eq_zero, eq_comm] using h
  · intro he
    apply ContinuousLinearMap.ext
    intro u
    simp [A.stopping_input, rel, he]

/-- First relative degree holds exactly on nonempty sets avoiding equal speed. -/
theorem stopping_degree_iff {X : Set (ℝ × ℝ)} :
    A.system.HasRelativeDegreeOn A.stopping X 1 ↔
      X.Nonempty ∧ ∀ y ∈ X, y.1 ≠ A.vp := by
  rw [hasRelativeDegreeOn_one_iff,
    and_iff_right (show ∀ y ∈ X, DifferentiableAt ℝ A.stopping y from
      fun y _ ↦ (A.stopping_deriv y).differentiableAt)]
  simp only [ne_eq, A.stopping_degenerate]

/-- The boundary point (vp,l₀) fails the regularity clause of Definition 2.3. -/
theorem stopping_not_regular : ¬ A.system.IsCBF A.stopping := by
  rintro ⟨_, h⟩
  exact h.regular (A.vp, A.l₀) (by simp [stopping, gap, rel])
    ((A.stopping_degenerate _).mpr rfl)

/-- The row used for Fig. 4.8 has k = 2. -/
theorem stopping_value (hv : 0 < x.1) (k u : ℝ) :
    A.system.cbfValue A.stopping (fun s ↦ k * s) x u =
      rel A.vp x / (A.cd * A.gravity) *
        (A.cd * A.gravity + u / A.mass - A.resistance x.1 / A.mass) + k * A.stopping x := by
  rw [cbfValue, A.stopping_drift hv, A.stopping_input]
  have hc := div_mul_cancel₀ (rel A.vp x) (mul_pos A.cd_pos A.gravity_pos).ne'
  linarith only [hc]

/-- Endpoint maximizing the braking-distance row in a scalar force interval. -/
def stoppingBest (x : ℝ × ℝ) (hi : ℝ) := if x.1 ≤ A.vp then hi else A.lower

private theorem stoppingBest_iff (k hi : ℝ) :
    (∃ u ∈ Icc A.lower hi, 0 ≤ A.system.cbfValue A.stopping (fun s ↦ k * s) x u) ↔
      A.lower ≤ hi ∧
        0 ≤ A.system.cbfValue A.stopping (fun s ↦ k * s) x (A.stoppingBest x hi) := by
  constructor
  · rintro ⟨u, hu, h⟩
    refine ⟨hu.1.trans hu.2, h.trans ?_⟩
    rw [cbfValue, cbfValue, A.stopping_input, A.stopping_input, stoppingBest]
    apply add_le_add_left
    apply add_le_add_right
    split
    · next he =>
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hu.2 A.mass_pos.le)
        (div_nonneg (sub_nonneg.mpr he) (mul_pos A.cd_pos A.gravity_pos).le)
    · next he =>
      exact mul_le_mul_of_nonpos_left (div_le_div_of_nonneg_right hu.1 A.mass_pos.le)
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge he))
          (mul_pos A.cd_pos A.gravity_pos).le)
  · rintro ⟨h, he⟩
    refine ⟨_, ?_, he⟩
    unfold stoppingBest
    split <;> simp [h]

/-- Exact test in the physical box, valid even at a violated distance margin. -/
theorem stopping_feasible_iff (k : ℝ) :
    (A.system.safeInputs A.stopping (fun s ↦ k * s) x).Nonempty ↔
      0 ≤ A.system.cbfValue A.stopping (fun s ↦ k * s) x (A.stoppingBest x A.upper) := by
  exact (A.stoppingBest_iff k A.upper).trans (and_iff_right A.ordered)

/-- With the high-order row enforced as well, clip the upper endpoint first. -/
theorem stopping_joint_iff (hv : 0 < x.1) (p q k t : ℝ) :
    (A.system.hocbfInputs (output A.l₀) (gains p q) 2 (t, x) ∩
      A.system.safeInputs A.stopping (fun s ↦ k * s) x).Nonempty ↔
      0 ≤ A.margin p q x ∧ 0 ≤ A.system.cbfValue A.stopping (fun s ↦ k * s) x
        (A.stoppingBest x (min A.upper (A.mass * A.cap p q x))) := by
  rw [A.margin_iff p q t hv, A.inputs p q t hv, nonempty_Icc, ← A.stoppingBest_iff]
  exact ⟨fun ⟨u, hu, hs⟩ ↦ ⟨u, hu, hs.2⟩, fun ⟨u, hu, he⟩ ↦
    ⟨u, hu, ⟨hu.1, hu.2.trans (min_le_left _ _)⟩, he⟩⟩

private theorem stopping_lower (hv : 0 < x.1) (hb : 0 ≤ A.stopping x) (hw : A.vp ≤ x.1)
    {k : ℝ} (hk : 0 ≤ k) :
    A.lower ∈ A.system.safeInputs A.stopping (fun s ↦ k * s) x := by
  have h : A.lower / A.mass = -(A.cd * A.gravity) := by
    rw [div_eq_iff A.mass_pos.ne', lower]
    ring
  refine ⟨⟨le_rfl, A.ordered⟩, ?_⟩
  rw [A.stopping_value hv, h, add_neg_cancel, zero_sub]
  exact add_nonneg (mul_nonneg_of_nonpos_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hw) (mul_pos A.cd_pos A.gravity_pos).le)
    (neg_nonpos.mpr (div_pos (A.resistance_pos hv) A.mass_pos).le)) (mul_nonneg hk hb)

private theorem stopping_opening (hv : 0 < x.1) (hb : 0 ≤ A.stopping x) (hw : x.1 ≤ A.vp)
    (hr : A.resistance x.1 / A.mass ≤ A.cd * A.gravity + A.upper / A.mass)
    {k : ℝ} (hk : 0 ≤ k) :
    min A.upper (A.resistance x.1) ∈ A.system.safeInputs A.stopping (fun s ↦ k * s) x := by
  have h₀ : A.lower ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr A.cd_pos.le) A.mass_pos.le) A.gravity_pos.le
  have hd := (mul_pos A.cd_pos A.gravity_pos).le
  refine ⟨⟨le_min A.ordered (h₀.trans (A.resistance_pos hv).le), min_le_left _ _⟩, ?_⟩
  rw [A.stopping_value hv]
  refine add_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr hw) hd) ?_) (mul_nonneg hk hb)
  rcases le_total A.upper (A.resistance x.1) with h | h
  · rw [min_eq_left h]
    exact sub_nonneg.mpr hr
  · rw [min_eq_right h, add_sub_cancel_right]
    exact hd

/-- In the safe region a closing car can brake. For an opening gap it suffices
that drag not exceed propulsion plus braking capacity. At equal speeds both
Lie derivatives vanish and the only remaining term is k times the margin. -/
theorem stopping_feasible (hv : 0 < x.1) (hb : 0 ≤ A.stopping x)
    (hr : x.1 < A.vp → A.resistance x.1 / A.mass ≤ A.cd * A.gravity + A.upper / A.mass)
    {k : ℝ} (hk : 0 ≤ k) :
    (A.system.safeInputs A.stopping (fun s ↦ k * s) x).Nonempty := by
  rcases lt_or_ge x.1 A.vp with h | h
  · exact ⟨_, A.stopping_opening hv hb h.le (hr h) hk⟩
  · exact ⟨_, A.stopping_lower hv hb h hk⟩

/-- In the same region the braking-distance row does not destroy
pointwise feasibility of the original high-order row. This says nothing
about an intersample excursion outside that region. -/
theorem stopping_joint_of_safe (hv : 0 < x.1) (hb : 0 ≤ A.stopping x)
    (hr : x.1 < A.vp → A.resistance x.1 / A.mass ≤ A.cd * A.gravity + A.upper / A.mass)
    {p q k : ℝ} (hp : 0 < p) (hq : 0 < q) (hk : 0 ≤ k) (t : ℝ) :
    (A.system.hocbfInputs (output A.l₀) (gains p q) 2 (t, x) ∩
      A.system.safeInputs A.stopping (fun s ↦ k * s) x).Nonempty ↔ 0 ≤ A.margin p q x := by
  rw [A.margin_iff p q t hv, A.inputs p q t hv, nonempty_Icc]
  constructor
  · exact fun ⟨_, hu, _⟩ ↦ hu.1.trans hu.2
  intro h
  rcases lt_or_ge x.1 A.vp with hw | hw
  · have hs := A.stopping_opening hv hb hw.le (hr hw) hk
    refine ⟨_, ⟨hs.1.1, le_min hs.1.2 ?_⟩, hs⟩
    rw [← div_le_iff₀' A.mass_pos]
    exact (div_le_div_of_nonneg_right (min_le_right _ _) A.mass_pos.le).trans
      (((le_add_of_nonneg_right (mul_nonneg (add_pos hp hq).le
        (show 0 ≤ rel A.vp x from sub_nonneg.mpr hw.le)))).trans
        (le_add_of_nonneg_right (mul_nonneg (mul_pos hp hq).le (A.gap_of_stopping hb))))
  · exact ⟨A.lower, ⟨le_rfl, h⟩, A.stopping_lower hv hb hw hk⟩

end

end Examples.ACCResistance.Model
