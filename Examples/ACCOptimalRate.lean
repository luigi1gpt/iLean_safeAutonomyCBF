module

public import Examples.ACCOptimalExecution
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Speed error for an optimal sampled force in (4.36)

Use the minimum-norm point of the soft half-plane as a comparison pair.
If the chosen acceleration exceeds that of the comparison pair, lowering
the force keeps the hard rows feasible and strictly decreases the cost.
Only the decision at the start of the interval must be optimal.
-/

open Set SafeAutonomyCBF

namespace Examples.ACCResistance.Optimal

@[expose] public noncomputable section

/-- The cost difference is the squared distance plus a nonnegative inner
product with the normal to the soft half-plane. -/
private theorem cheaper {e a δ A D : ℝ} (hD : 0 ≤ D) (hn : A = 2 * e * D)
    (hb : 2 * e * A + D = 10 * e ^ 2) (hδ : 10 * e ^ 2 ≤ 2 * e * a + δ) (h : A < a) :
    A ^ 2 + D ^ 2 < a ^ 2 + δ ^ 2 := by
  have hm := mul_le_mul_of_nonneg_left (hb.trans_le hδ) hD
  subst A
  linarith only [hm, sq_nonneg (δ - D), sq_pos_of_ne_zero (sub_ne_zero.mpr h.ne')]

/-- The cubic bound holds for every positive speed below the target and
every positive pair of barrier gains. No lower speed threshold is needed. -/
theorem accel_le_cubic {p q : ℝ} {x d : ℝ × ℝ} (hp : 0 < p) (hq : 0 < q)
    (hv : 0 < x.1) (h24 : x.1 < 24) (hd : (qp p q x).IsOptimal d) :
    table.acceleration x.1 d.1 ≤ 20 * (24 - x.1) ^ 3 / (1 + 4 * (24 - x.1) ^ 2) := by
  by_contra! h
  let e := 24 - x.1
  let A := 20 * e ^ 3 / (1 + 4 * e ^ 2)
  let D := 10 * e ^ 2 / (1 + 4 * e ^ 2)
  have he : 0 < e := sub_pos.mpr h24
  have hA : 0 < A := by unfold A; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hn : A = 2 * e * D := by unfold A D; ring
  have hb : 2 * e * A + D = 10 * e ^ 2 := by
    unfold A D
    field_simp
    ring
  let u := table.resistance x.1 + A * table.mass
  have hu : 0 < u := add_pos (table.resistance_pos hv) (mul_pos hA table.mass_pos)
  have ha : table.acceleration x.1 u = A := by
    rw [Model.acceleration, show u - table.resistance x.1 = A * table.mass from
      add_sub_cancel_left _ _, mul_div_cancel_right₀ _ table.mass_pos.ne']
  have hu' : u < d.1 := lt_sub_iff_add_lt'.mp ((lt_div_iff₀ table.mass_pos).mp h)
  have hf : (qp p q x).Feasible (u, D) := by
    refine ⟨?_, ?_⟩
    · have hh := hd.1.1
      rw [qp, table.hard_interval p q _ _ _ _ _ hp hq] at hh ⊢
      exact ⟨(show table.lower ≤ 0 by rw [limits.1]; norm_num).trans hu.le,
        hu'.le.trans hh.2⟩
    change 2 * (x.1 - 24) * table.acceleration x.1 u + 10 * (x.1 - 24) ^ 2 ≤ D
    rw [ha, show x.1 - 24 = -e by unfold e; ring]
    linarith only [hb]
  have hδ : 10 * e ^ 2 ≤ 2 * e * table.acceleration x.1 d.1 + d.2 := by
    have hs := hd.1.2
    change 2 * (x.1 - 24) * table.acceleration x.1 d.1 + 10 * (x.1 - 24) ^ 2 ≤ d.2 at hs
    rw [show x.1 - 24 = -e by unfold e; ring] at hs
    linarith only [hs]
  have hc := hd.2 (u, D) hf
  change table.acceleration x.1 d.1 ^ 2 + 1 * d.2 ^ 2 ≤
    table.acceleration x.1 u ^ 2 + 1 * D ^ 2 at hc
  rw [ha, one_mul, one_mul] at hc
  exact (cheaper hD hn hb hδ h).not_ge hc

/-- If the speed crosses above the affine envelope, then it exceeds the
starting speed. The resulting increase in resistance prevents such a crossing. -/
theorem hold_error {p q a b : ℝ} {x : ℝ → ℝ × ℝ} {d : ℝ × ℝ}
    (hp : 0 < p) (hq : 0 < q)
    (hy : IsSolutionOn (table.system.closedLoop fun _ ↦ d.1) x (Icc a b))
    (hv : ∀ s ∈ Icc a b, 0 < (x s).1) (h24 : (x a).1 < 24)
    (hd : (qp p q (x a)).IsOptimal d) (t : ℝ) (ht : t ∈ Icc a b) :
    (24 - (x a).1) - 20 * (24 - (x a).1) ^ 3 / (1 + 4 * (24 - (x a).1) ^ 2) * (t - a) ≤
      24 - (x t).1 := by
  have hva := hv a (left_mem_Icc.mpr (ht.1.trans ht.2))
  let A := 20 * (24 - (x a).1) ^ 3 / (1 + 4 * (24 - (x a).1) ^ 2)
  have hA : 0 ≤ A := by
    have he := sub_pos.mpr h24
    unfold A
    positivity
  have hline := nonneg_of_deriv_nonneg_of_neg_on
    (y := fun s ↦ (x a).1 + A * (s - a) - (x s).1)
    (dy := fun s ↦ A * 1 - table.acceleration (x s).1 d.1) (a := a) (b := b) (by simp)
    (fun s hs ↦ ((((hasDerivWithinAt_id s _).sub_const a).const_mul A).const_add _).sub
      (speed_deriv hy hv s hs))
    (fun s hs h ↦ by
      have hvs : (x a).1 ≤ (x s).1 :=
        (le_add_of_nonneg_right (mul_nonneg hA (sub_nonneg.mpr hs.1))).trans (sub_neg.mp h).le
      rw [mul_one]
      exact sub_nonneg.mpr (le_trans
        (div_le_div_of_nonneg_right (sub_le_sub_left (table.resistance_mono hva hvs) d.1)
          table.mass_pos.le) (accel_le_cubic hp hq hva h24 hd)))
  change 24 - (x a).1 - A * (t - a) ≤ 24 - (x t).1
  linarith only [hline t ht]

end
end Examples.ACCResistance.Optimal
