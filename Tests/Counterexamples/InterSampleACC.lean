module

import Examples.ACCTable
import Examples.UnknownACC
import ILeanSafeAutonomyCBF.EventDriven.GapProgram
import ILeanSafeAutonomyCBF.EventDriven.HighTrigger
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexample 151. Two endpoint checks at 20 Hz do not certify the hold

The physical parameters are those of Table 4.1. The initial state is chosen
near the safety boundary. The disturbance is a deterministic path satisfying
the support bounds in §7.3. We distinguish continuous monitoring and
endpoint monitoring. This is not a reconstruction of Figure 7.2.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.EventDriven
open Examples.ACC (gap)
open Examples.ACCResistance
open Examples.UnknownACC (plant adaptive)

namespace Counterexamples.InterSampleACC

noncomputable section

def J := Icc (0 : ℝ) (1 / 20)
def s (t : ℝ) := 20 * t
def w (t : ℝ) := s t * (1 - s t)
def b (t : ℝ) := 1 / 400 - 8 / 25 * w t ^ 3
def db (t : ℝ) := -(96 / 5) * w t ^ 2 * (1 - 2 * s t)
def ddb (t : ℝ) := 768 * (w t ^ 2 - w t * (1 - 2 * s t) ^ 2)

theorem ds (t : ℝ) : HasDerivAt s 20 t := by
  simpa only [s, mul_one] using! (hasDerivAt_id' t).const_mul (20 : ℝ)

theorem dw (t : ℝ) : HasDerivAt w (20 * (1 - 2 * s t)) t := by
  convert! (ds t).mul ((ds t).const_sub 1) using 1
  ring

theorem first (t : ℝ) : HasDerivAt b (db t) t := by
  convert! (((dw t).fun_pow 3).const_mul (8 / 25)).const_sub (1 / 400) using 1
  unfold db
  norm_num
  ring

theorem second (t : ℝ) : HasDerivAt db (ddb t) t := by
  convert! (((dw t).fun_pow 2).const_mul (-(96 / 5))).mul
    (((ds t).const_mul 2).const_sub 1) using 1
  unfold ddb
  norm_num
  ring

theorem rate_bound {t : ℝ} (ht : t ∈ J) : |db t| ≤ 6 / 5 := by
  obtain ⟨ht₀, ht₁⟩ := ht
  have h₀ : 0 ≤ s t := by unfold s; linarith
  have h₁ : s t ≤ 1 := by unfold s; linarith
  have h₂ : 0 ≤ w t := mul_nonneg h₀ (sub_nonneg.mpr h₁)
  have h₃ : w t ≤ 1 / 4 := by unfold w; nlinarith [sq_nonneg (s t - 1 / 2)]
  have h₄ : |1 - 2 * s t| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  rw [db, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (w t))]
  calc
    _ ≤ |-(96 / 5 : ℝ)| * (1 / 4) ^ 2 * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₂ h₃ 2)
        (abs_nonneg _)) h₄ (abs_nonneg _) (by positivity)
    _ = _ := by norm_num

/-- Two different resistance laws agree at the equilibrium speed. -/
def nominal : Model := Examples.UnknownACC.nominal table (1399 / 100) 4 (1 / 4)
  (by norm_num) (by norm_num) (by norm_num)

def force : ℝ := table.resistance table.vp
def x (t : ℝ) : ℝ × ℝ := (table.vp, table.l₀ + b t)
def y (_ : ℝ) : ℝ × ℝ := (table.vp, table.l₀ + 1 / 400)

theorem trim :
    nominal.f₀ ≠ table.f₀ ∧ nominal.resistance table.vp = force ∧
    0 < table.vp ∧ force = 4711321 / 40000 ∧ force ∈ table.system.inputs := by
  change _ ∧ _ ∧ _ ∧ _ ∧ table.lower ≤ force ∧ force ≤ table.upper
  rw [limits.1, limits.2]
  norm_num [nominal, Examples.UnknownACC.nominal, force, Model.resistance, table,
    Real.sign_of_pos (by norm_num : (0 : ℝ) < 1389 / 100)]

theorem physical (t : ℝ) : HasDerivAt x (plant table 0 (db t) 1 (x t) force) t := by
  have he : plant table 0 (db t) 1 (x t) force = (0, db t) := by
    unfold plant force x
    apply Prod.ext <;> dsimp <;> ring
  rw [he]
  exact (hasDerivAt_const t table.vp).prodMk ((first t).const_add table.l₀)

theorem model (t : ℝ) : HasDerivAt y (adaptive nominal 0 0 (y t) force) t := by
  have he : adaptive nominal 0 0 (y t) force = 0 := by
    simp only [adaptive, y, trim.2.1]
    change ((0 : ℝ) - force / nominal.mass + force / nominal.mass,
      0 + table.vp - table.vp) = ((0 : ℝ), (0 : ℝ))
    simp
  rw [he]
  exact hasDerivAt_const t (y t)

theorem gap_eq (t : ℝ) : gap table.l₀ (x t) = b t := by simp [gap, x]

def error (t : ℝ) := (x t).2 - (y t).2

theorem error_rate (t : ℝ) : HasDerivAt error (db t) t := by
  exact ((first t).const_add table.l₀).sub_const (table.l₀ + 1 / 400)

def A : Gap.Model := ⟨table.mass, table.mass_pos, nominal.resistance, table.vp, 0, 0⟩

def read (t : ℝ) : Gap.Reading := ⟨table.vp, 1 / 400, error t, db t, ddb t⟩

theorem follows : Gap.Follows A force read J := by
  refine ⟨fun t _ ↦ ?_, fun t _ ↦ ?_, fun t _ ↦ (error_rate t).hasDerivWithinAt,
    fun t _ ↦ (second t).hasDerivWithinAt⟩
  · simp only [Gap.Model.speedDrift, A, read, trim.2.1, sub_add_cancel]
    exact (hasDerivAt_const t table.vp).hasDerivWithinAt
  · simp only [A, read, zero_add, sub_self]
    exact (hasDerivAt_const t (1 / 400 : ℝ)).hasDerivWithinAt

theorem row (t : ℝ) :
    A.row (read t) force = ddb t + 2 * db t + b t := by
  simp only [Gap.Model.row, Gap.Model.second, Gap.Model.rate, Gap.Reading.gap,
    A, read, trim.2.1, error, x, y]
  ring

theorem row_violation :
    (1 / 80 : ℝ) ∈ J ∧ 0 < b (1 / 80) ∧ A.row (read (1 / 80)) force = -(24767 / 2560) := by
  norm_num [J, row, ddb, db, b, w, s]

def Sample (t : ℝ) : Prop :=
  x t = y t ∧ error t = 0 ∧ db t = 0 ∧ ddb t = 0 ∧
  0 < b t ∧ 0 < db t + b t ∧ 0 < ddb t + 2 * db t + b t

theorem endpoints : Sample 0 ∧ Sample (1 / 20) := by
  norm_num [Sample, error, x, y, b, db, ddb, w, s]

theorem midpoint :
    (1 / 40 : ℝ) ∈ J ∧ b (1 / 40) = -(1 / 400) ∧ db (1 / 40) = 0 ∧
    ddb (1 / 40) = 48 ∧ (x (1 / 40)).2 < table.l₀ := by
  norm_num [J, x, b, db, ddb, w, s]

/-- For this run the adaptive state never moves and its speed error is
identically zero. The only nonconstant channels in §7.3 are the distance
error and its first two derivatives, evaluated before any reset. -/
def monitor : HighMonitor Unit 2 where
  e t _ := error t
  de k t _ := if k = 1 then db t else ddb t
  shift _ _ := 0
  w _ := 1 / 10000
  v _ _ := 1 / 10000
  s _ := 1 / 10000

theorem inside {t : ℝ} (h : Sample t) : monitor.Inside t := by
  refine ⟨fun _ ↦ ?_, fun k _ _ _ ↦ ?_, fun _ ↦ ?_⟩ <;>
    norm_num [monitor, h.2.1, h.2.2.1, h.2.2.2.1]

theorem regular (T : Set ℝ) : monitor.Regular T := by
  refine ⟨fun _ ↦ ?_, fun k _ _ _ ↦ ?_, fun _ ↦ continuousOn_const⟩
  · exact (show Continuous error from continuous_iff_continuousAt.mpr
      (fun t ↦ (error_rate t).continuousAt)).continuousOn
  · by_cases hk : k = 1
    · simp only [monitor, hk, ite_true]
      exact (show Continuous db from continuous_iff_continuousAt.mpr
        (fun t ↦ (second t).continuousAt)).continuousOn
    · simp only [monitor, hk, ite_false, ddb, w, s]
      fun_prop

theorem within_safe {t : ℝ} (ht : monitor.Within t) :
    0 < b t ∧ 0 < db t + b t ∧ 0 < ddb t + 2 * db t + b t := by
  have he : error t = b t - 1 / 400 := by simp only [error, x, y]; ring
  have hb := (abs_le.mp (ht.1 ())).1
  have hv := (abs_le.mp (ht.2.1 1 (by decide) (by decide) ())).1
  have ha := (abs_le.mp (ht.2.1 2 (by decide) (by decide) ())).1
  norm_num [monitor, he] at hb hv ha
  exact ⟨by linarith, by linarith, by linarith⟩

/-- With the same candidate hold, continuous observation finds a first
contact while the true gap and both higher levels are still positive. -/
theorem early_contact :
    ∃ τ ∈ Ioo (0 : ℝ) (1 / 80), FirstAfter monitor.Hit 0 τ ∧
      ∀ t ∈ Icc 0 τ, 0 < b t ∧ 0 < db t + b t ∧ 0 < ddb t + 2 * db t + b t := by
  have h₀ := inside endpoints.1
  have outside : ¬ monitor.Within (1 / 80) := by
    intro h
    have hp := (within_safe h).2.2
    rw [← row, row_violation.2.2] at hp
    norm_num at hp
  rcases HighMonitor.first_or_forever (regular _) h₀ with ⟨τ, hτ, _⟩ | hall
  · have h := (HighMonitor.bounds_until_first (regular _) h₀ hτ).2
    have hlt : τ < 1 / 80 := by
      by_contra! hn
      exact outside (h _ ⟨by norm_num, hn⟩)
    exact ⟨τ, ⟨hτ.1, hlt⟩, hτ, fun t ht ↦ within_safe (h t ht)⟩
  · exact (outside (hall _ (by norm_num)).within).elim

/-- All five radii are positive. Only the nominal distance radius varies. -/
def box (r : ℝ) (hr : 0 ≤ r) : Gap.Box :=
  ⟨table.vp, 1 / 400, 1 / 10000, r, 1 / 10000, 1 / 10000, 1 / 10000,
    ⟨by norm_num, hr, by norm_num, by norm_num, by norm_num⟩⟩

def vertex := table.vp + 1 / 10000
def excess := (nominal.resistance vertex - force) / table.mass

/-- Select a positive nominal distance radius making the robust row
tight at the trim force. This radius is a witness parameter. -/
def radius := 19 / 10000 + excess

theorem excess_eq : excess = 437801 / 660000000000 := by
  rw [excess, trim.2.2.2.1, Model.resistance, Real.sign_of_pos]
  · norm_num [vertex, nominal, Examples.UnknownACC.nominal, table]
  · norm_num [vertex, table]

theorem radius_pos : 0 < radius := by norm_num [radius, excess_eq]

theorem corner (r : ℝ) (hr : 0 ≤ r) :
    A.row ((box r hr).corner vertex) force = radius - r := by
  simp only [Gap.Model.row, Gap.Model.second, Gap.Model.rate, Gap.Reading.gap,
    Gap.Box.corner, A, box, radius, excess, vertex, div_eq_mul_inv]
  ring

theorem small_box :
    0 < A.row ((box (1 / 10000) (by norm_num)).corner vertex) force := by
  norm_num [corner, radius, excess_eq]

theorem minimum (r : ℝ) (hr : 0 ≤ r) : Gap.Minimum A (box r hr) vertex := by
  have hf : ∀ v ∈ (box r hr).speeds, A.drag v =
      nominal.f₀ + nominal.f₁ * v + nominal.f₂ * v ^ 2 := by
    intro v hv
    have hv₀ : 0 < v := lt_of_lt_of_le (by norm_num [box, table]) hv.1
    exact (nominal.moving_eq hv₀).symm
  have hm := Gap.quadratic_minimum nominal.drag_pos hf
  have he : min (table.vp + 1 / 10000)
      (max (table.vp - 1 / 10000) ((2 * A.mass - nominal.f₁) / (2 * nominal.f₂))) =
      vertex := by
    apply min_eq_left
    apply le_trans _ (le_max_right _ _)
    norm_num [A, table, nominal, Examples.UnknownACC.nominal]
  rw [← he]
  exact hm

/-- Use the nominal drag as reference. At the chosen speed this is
also the actual drag. The target remains the Table 4.1 value of 24. -/
def Q : Gap.Decision where
  A := A
  B := box radius radius_pos.le
  vertex := vertex
  minimum := minimum _ _
  lo := table.lower
  hi := table.upper
  ordered := table.ordered
  reference := nominal.resistance table.vp
  target := desired
  ε := rate
  ε_pos := positive.2.1
  penalty := penalty
  positive := positive.2.2.1

theorem cap : Q.cap = force := by
  have hc : Q.A.row (Q.B.corner Q.vertex) force = 0 :=
    (corner _ radius_pos.le).trans (sub_self _)
  have he : Q.A.row (Q.B.corner Q.vertex) 0 = force / Q.A.mass := by
    simp only [Gap.Model.row, Gap.Model.second, zero_div] at hc ⊢
    linarith only [hc]
  rw [Gap.Decision.cap, he, div_mul_cancel₀ _ Q.A.positive.ne']

theorem robust : force ∈ Q.qp.hard ∧ ∀ p, Q.B.Contains p → 0 ≤ A.row p force := by
  have hf := trim.2.2.2.2
  have h : force ∈ Q.qp.hard := by
    change force ∈ Icc table.lower (min table.upper Q.cap)
    exact ⟨hf.1, le_min hf.2 cap.ge⟩
  exact ⟨h, (Q.hard_iff.mp h).2⟩

theorem observed (t : ℝ) : Q.B.Contains (read t) ↔ monitor.Within t := by
  simp only [Q, box, Gap.Box.Contains, read, sub_self, abs_zero,
    and_iff_right radius_pos.le, and_iff_right (by norm_num : (0 : ℝ) ≤ 1 / 10000)]
  constructor
  · rintro ⟨he, hv, ha⟩
    refine ⟨fun _ ↦ he, fun k _ _ _ ↦ ?_, fun _ ↦ by norm_num [monitor]⟩
    by_cases hk : k = 1
    · simpa only [monitor, hk, ite_true] using hv
    · simpa only [monitor, hk, ite_false] using ha
  · exact fun h ↦ ⟨h.1 (), h.2.1 1 le_rfl (by decide) (), h.2.1 2 (by decide) le_rfl ()⟩

def slack := rate * (table.vp - desired) ^ 2

theorem soft (u : ℝ) : Q.qp.residual u =
    2 * (table.vp - desired) * ((u - force) / table.mass) + slack := by
  simp only [Q, Gap.Decision.qp, box, Gap.Model.speedDrift, A,
    trim.2.1, slack, div_eq_mul_inv]
  ring

theorem optimal : Q.qp.IsOptimal (force, slack) := by
  refine ⟨⟨robust.1, ?_⟩, ?_⟩
  · change Q.qp.residual force ≤ slack
    simp [soft]
  rintro ⟨u, δ⟩ ⟨hu, hδ⟩
  have hu' : u ≤ force := (le_min_iff.mp hu.2).2.trans_eq cap
  have hs : slack ≤ δ := by
    refine le_trans ?_ (show Q.qp.residual u ≤ δ from hδ)
    rw [soft]
    exact le_add_of_nonneg_left (mul_nonneg_of_nonpos_of_nonpos
      (by norm_num [table, desired]) (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr hu') table.mass_pos.le))
  have hcost : Q.qp.effort force = 0 := by simp [Q, Gap.Decision.qp, trim.2.1]
  have hzero : 0 ≤ slack := mul_nonneg positive.2.1.le (sq_nonneg _)
  exact add_le_add (hcost.trans_le (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hzero hs 2) Q.positive.le)

theorem unique (z : ℝ × ℝ) : Q.qp.IsOptimal z ↔ z = (force, slack) := by
  constructor
  · exact fun hz ↦ (Q.unique_iff.mpr ⟨_, optimal.1⟩).unique hz optimal
  · rintro rfl
    exact optimal

theorem missed :
    Q.B.Contains (read 0) ∧ Q.B.Contains (read (1 / 20)) ∧
    ¬ Q.B.Contains (read (1 / 80)) := by
  refine ⟨(observed _).mpr (inside endpoints.1).within,
    (observed _).mpr (inside endpoints.2).within, fun h ↦ ?_⟩
  have hp := robust.2 _ h
  rw [row_violation.2.2] at hp
  norm_num at hp

/-- The same admissible constant force drives both equations. Checking
even all three HOCBF levels and all monitor channels at both sampling
times does not imply (7.35) in between. -/
theorem counterexample151 :
    force ∈ table.system.inputs ∧ nominal.f₀ ≠ table.f₀ ∧
    (∀ t ∈ J, (0 : ℝ) ∈ Icc (-(1 / 5)) (1 / 5) ∧ |db t| ≤ 6 / 5 ∧
      db t ∈ Icc (-2) 2 ∧ (1 : ℝ) ∈ Icc (9 / 10) 1) ∧
    IsSolutionOn (fun p ↦ plant table 0 (db p.1) 1 p.2 force) x J ∧
    IsSolutionOn (fun p ↦ adaptive nominal 0 0 p.2 force) y J ∧
    (∀ t ∈ J, gap table.l₀ (x t) = b t ∧ HasDerivAt b (db t) t ∧
      HasDerivAt error (db t) t ∧ HasDerivAt db (ddb t) t) ∧
    Gap.Follows A force read J ∧ (∀ z, Q.qp.IsOptimal z ↔ z = (force, slack)) ∧
    (∀ p, Q.B.Contains p → 0 ≤ A.row p force) ∧
    (Q.B.Contains (read 0) ∧ Q.B.Contains (read (1 / 20)) ∧ ¬ Q.B.Contains (read (1 / 80))) ∧
    Sample 0 ∧ Sample (1 / 20) ∧ monitor.Inside 0 ∧ monitor.Inside (1 / 20) ∧
    A.row (read (1 / 80)) force = -(24767 / 2560) ∧
    (1 / 40 : ℝ) ∈ J ∧ b (1 / 40) = -(1 / 400) ∧
    ¬ (∀ t ∈ J, table.l₀ ≤ (x t).2) := by
  refine ⟨trim.2.2.2.2, trim.1, ?_, fun t _ ↦ (physical t).hasDerivWithinAt,
    fun t _ ↦ (model t).hasDerivWithinAt,
    fun t _ ↦ ⟨gap_eq t, first t, error_rate t, second t⟩, follows, unique, robust.2, missed,
    endpoints.1, endpoints.2, inside endpoints.1, inside endpoints.2, row_violation.2.2,
    midpoint.1, midpoint.2.1,
    fun h ↦ (midpoint.2.2.2.2).not_ge (h _ midpoint.1)⟩
  intro t ht
  refine ⟨by norm_num, rate_bound ht, ?_, by norm_num⟩
  exact abs_le.mp ((rate_bound ht).trans (by norm_num))

end
end Counterexamples.InterSampleACC
