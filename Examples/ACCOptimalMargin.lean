module

public import Examples.ACCTable
public import Examples.ACCQP
import Examples.ACCOptimalFlow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Exact maximum-braking margin over a physical hold

On the moving branch the slope of normalized drag lies in [0, 0.011].
The estimate uses both the force lower bound and the drag at the start
of a braking segment. It does not enforce the sampled hard rows again
at intermediate times.
-/

open Set SafeAutonomyCBF
open Examples.ACC (rel gap)

namespace Examples.ACCResistance.Optimal

@[expose] public noncomputable section

variable {p q a b u : ℝ} {x : ℝ → ℝ × ℝ}

/-- The candidate controls the contribution from the derivative of the gap. -/
private theorem distance_rate {z : ℝ × ℝ} (hp : 0 < p) (hq : 0 < q)
    (hc : 0 ≤ table.candidate p q z) :
    -(p + q) * (table.cd * table.gravity) ≤ p * q * rel table.vp z := by
  have h := mul_nonneg (add_pos hp hq).le hc
  unfold Model.candidate ratio at h
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ (add_pos hp hq).ne'] at h
  linarith only [h]

/-- A common comparison coefficient for either sign of initial acceleration. -/
private def coeff (s a₀ : ℝ) : ℝ :=
  if 0 ≤ a₀ then s else (s - 11 / 1000) * (1 - (1 / 10) * (11 / 1000))

private theorem coeff_le (s a₀ : ℝ) (hs : 3 / 2 ≤ s) : coeff s a₀ ≤ s := by
  unfold coeff
  split
  · exact le_rfl
  linarith

private theorem coeff_drag {v a₀ s : ℝ} (hs : 3 / 2 ≤ s) (hv : 6 ≤ v)
    (hneg : a₀ < 0 → table.vp < v) :
    s * (table.cd * table.gravity) ≤
      coeff s a₀ * (table.cd * table.gravity + table.resistance v / table.mass) := by
  unfold coeff
  split
  · have hr := div_pos (table.resistance_pos (by linarith : 0 < v)) table.mass_pos
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hr.le) (by linarith)
  next h =>
    have hr : (71 / 1000 : ℝ) ≤ table.resistance v / table.mass := by
      have hm := table.resistance_mono (by norm_num [table] : 0 < table.vp)
        (hneg (lt_of_not_ge h)).le
      refine le_trans ?_ (div_le_div_of_nonneg_right hm table.mass_pos.le)
      norm_num [table, Model.resistance, Real.sign_of_pos]
    have hk : 0 ≤ (s - 11 / 1000) * (1 - (1 / 10) * (11 / 1000)) := by linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl hr) hk)
    norm_num [table]
    linarith

private theorem coeff_rate {s a₀ a₁ v : ℝ} (hs : 3 / 2 ≤ s) (hv : 6 ≤ v ∧ v < 24)
    (ha : (0 ≤ a₀ → 0 ≤ a₁ ∧ a₁ ≤ a₀) ∧
      (a₀ ≤ 0 → a₀ ≤ a₁ ∧ a₁ ≤ (1 - (1 / 10) * (11 / 1000)) * a₀)) :
    (s - (5 + v / 2) / 1650) * a₁ ≤ coeff s a₀ * a₀ := by
  have hd : 0 ≤ (5 + v / 2) / 1650 := by linarith only [hv.1]
  have hd' : (5 + v / 2) / 1650 ≤ 11 / 1000 := by linarith only [hv.2]
  unfold coeff
  split
  next h =>
    obtain ⟨hl, hu⟩ := ha.1 h
    exact (mul_le_mul_of_nonneg_right (sub_le_self _ hd) hl).trans
      (mul_le_mul_of_nonneg_left hu (by linarith))
  next h =>
    have hu := (ha.2 (lt_of_not_ge h).le).2
    have hl : a₁ ≤ 0 := by linarith only [hu, h]
    rw [mul_assoc]
    exact (mul_le_mul_of_nonpos_right (sub_le_sub_left hd' s) hl).trans
      (mul_le_mul_of_nonneg_left hu (by linarith))

private theorem margin_deriv (p q : ℝ)
    (hy : IsSolutionOn (table.system.closedLoop fun _ ↦ u) x (Icc a b))
    (hv : ∀ t ∈ Icc a b, 0 < (x t).1) (t : ℝ) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun s ↦ table.margin p q (x s))
      (-((p + q) - (5 + (x t).1 / 2) / 1650) * table.acceleration (x t).1 u +
        p * q * rel table.vp (x t)) (Icc a b) t := by
  have hd := ((((accel_deriv hy hv t ht).const_sub (u / table.mass)).add
    (((speed_deriv hy hv t ht).const_sub table.vp).const_mul (p + q))).add
    ((gap_deriv hy hv t ht).const_mul (p * q))).add_const (table.cd * table.gravity)
  have he : -((p + q) - (5 + (x t).1 / 2) / 1650) * table.acceleration (x t).1 u +
        p * q * rel table.vp (x t) =
      -(-((5 + (x t).1 / 2) / 1650) * table.acceleration (x t).1 u) +
        (p + q) * -table.acceleration (x t).1 u + p * q * (table.vp - (x t).1) := by
    unfold rel
    ring
  rw [he]
  refine hd.congr_of_mem ?_ ht
  intro s _
  simp only [Model.margin, Model.cap, Model.acceleration, rel, gap, sub_div, sub_sub_cancel,
    Pi.add_apply]

/-- The linear lower envelope is nonnegative up to the next sample.
The first factor uses the force box, the second uses the drag reserve. -/
private theorem envelope {s r a₀ d τ c : ℝ} (hτ : τ ∈ Icc (0 : ℝ) (1 / 10))
    (hs : s ≤ 8) (hc : c ≤ s) (hbox : 0 ≤ d + r + a₀) (hdrag : s * d ≤ c * (d + r)) :
    0 ≤ d + r + a₀ - (c * a₀ + s * d) * τ := by
  have h₁ : 0 ≤ 1 - c * τ := by
    linarith only [mul_le_mul_of_nonneg_right (hc.trans hs) hτ.1, hτ.2]
  have h₂ := mul_nonneg (sub_nonneg.mpr hdrag) hτ.1
  linarith only [mul_nonneg h₁ hbox, h₂]

/-- The exact margin for selecting a new force stays nonnegative even
when the previously chosen force no longer satisfies the original row. -/
theorem margin_on (hp : 0 < p) (hq : 0 < q) (hs : 3 / 2 ≤ p + q) (hs' : p + q ≤ 8)
    (hy : IsSolutionOn (table.system.closedLoop fun _ ↦ u) x (Icc a b))
    (hΔ : b - a = step) (hv : ∀ t ∈ Icc a b, 6 ≤ (x t).1 ∧ (x t).1 < 24)
    (hc : ∀ t ∈ Icc a b, 0 ≤ table.candidate p q (x t)) (hh : table.Hard p q (x a) u)
    (hneg : table.acceleration (x a).1 u < 0 → table.vp < (x a).1)
    (ha : ∀ t ∈ Icc a b,
      let a₀ := table.acceleration (x a).1 u
      let acc := table.acceleration (x t).1 u
      (0 ≤ a₀ → 0 ≤ acc ∧ acc ≤ a₀) ∧
      (a₀ ≤ 0 → a₀ ≤ acc ∧ acc ≤ (1 - (1 / 10) * (11 / 1000)) * a₀)) :
    ∀ t ∈ Icc a b, 0 ≤ table.margin p q (x t) := by
  let a₀ := table.acceleration (x a).1 u
  let d := table.cd * table.gravity
  let r := table.resistance (x a).1 / table.mass
  let c := coeff (p + q) a₀
  let m := c * a₀ + (p + q) * d
  have hv' (t) (ht : t ∈ Icc a b) : 0 < (x t).1 := by linarith only [(hv t ht).1]
  have hid : r + a₀ = u / table.mass := by
    unfold r a₀ Model.acceleration
    rw [sub_div, add_sub_cancel]
  have hbox : 0 ≤ d + r + a₀ := by
    have hu := ((table.force_iff u).mp hh.1).1
    unfold d
    linarith only [hid, hu]
  have hi : d + r + a₀ ≤ table.margin p q (x a) := by
    unfold Model.margin d
    linarith only [hid, hh.2.1]
  have h := nonneg_of_deriv_nonneg_of_neg_on (a := a) (b := b)
    (y := fun t ↦ table.margin p q (x t) - (d + r + a₀ - m * (t - a)))
    (dy := fun t ↦ -((p + q) - (5 + (x t).1 / 2) / 1650) * table.acceleration (x t).1 u +
      p * q * rel table.vp (x t) - -(m * 1))
    (by simpa using sub_nonneg.mpr hi)
    (fun t ht ↦ (margin_deriv p q hy hv' t ht).sub
      ((((hasDerivWithinAt_id t _).sub_const a).const_mul m).const_sub _))
    (fun t ht _ ↦ by
      have hr := coeff_rate hs (hv t ht) (ha t ht)
      have hz := distance_rate hp hq (hc t ht)
      unfold m c a₀ d
      linarith only [hr, hz])
  intro t ht
  have hτ : t - a ∈ Icc (0 : ℝ) (1 / 10) :=
    ⟨sub_nonneg.mpr ht.1, (sub_le_sub ht.2 (le_refl a)).trans_eq hΔ⟩
  have hv₀ := (hv a (left_mem_Icc.mpr (ht.1.trans ht.2))).1
  exact (envelope hτ hs' (coeff_le _ _ hs) hbox (coeff_drag hs hv₀ hneg)).trans
    (sub_nonneg.mp (h t ht))

end
end Examples.ACCResistance.Optimal
