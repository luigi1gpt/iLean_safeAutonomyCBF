module

public import Examples.PACBFCruise
import ILeanSafeAutonomyCBF.Adaptive.WeightSelection
import ILeanSafeAutonomyCBF.Foundations.Nonnegative
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Example 6.2 and the exact control authority in (6.15)

The first weight evolves by p' = ν, the terminal weight is one and the
auxiliary gain is the identity. We also study a specified disturbance
model for the relative speed, vᵣ' = -u + e with |e| ≤ ρ. Each pair (u, ν)
is selected before e is known. Setting ρ = 0 recovers the book model.
-/

open Set SafeAutonomyCBF

namespace Examples.ACC.PACBF

@[expose] public noncomputable section

variable (vp lo hi δ : ℝ) (x : ℝ × ℝ) (p ν u ρ : ℝ)

/-- Equation (6.15) as a specialization of the actual second-order row. -/
theorem equation_6_15 :
    row vp δ x p ν 1 u =
      -u + gap δ x * ν + p * rel vp x + rel vp x + p * gap δ x := by
  unfold row level
  ring

/-- The same auxiliary input satisfies the auxiliary row and the main
row for every disturbance. The bound ρ is assumed nonnegative below. -/
def robust : Prop :=
  u ∈ Icc lo hi ∧ 0 ≤ ν + p ∧
    ∀ e ∈ Icc (-ρ) ρ, 0 ≤ row vp δ x p ν 1 u + e

theorem robust_zero :
    robust vp lo hi δ x p ν u 0 ↔ accepts vp lo hi δ x p ν 1 u := by
  simp [robust, accepts]

/-- Exact lower bound on the auxiliary input in the strict interior. -/
def threshold : ℝ :=
  max (-p) ((u + ρ - (p + 1) * rel vp x) / gap δ x - p)

variable {vp lo hi δ x p ν u ρ}

/-- The worst additive disturbance is -ρ. Grouping the coefficient of
the gap as ν + p makes its connection to the auxiliary constraint explicit. -/
theorem robust_iff (hρ : 0 ≤ ρ) :
    robust vp lo hi δ x p ν u ρ ↔
      u ∈ Icc lo hi ∧ -p ≤ ν ∧ u + ρ ≤ (p + 1) * rel vp x + (ν + p) * gap δ x := by
  constructor
  · rintro ⟨hu, hν, he⟩
    have h := he (-ρ) ⟨le_rfl, neg_le_self hρ⟩
    rw [equation_6_15] at h
    exact ⟨hu, by linarith, by linarith⟩
  · rintro ⟨hu, hν, h⟩
    refine ⟨hu, by linarith, ?_⟩
    intro e he
    rw [equation_6_15]
    linarith [he.1]

/-- One choice must satisfy both rows, including when p = 0. -/
theorem threshold_iff (hρ : 0 ≤ ρ) (hb : 0 < gap δ x) :
    robust vp lo hi δ x p ν u ρ ↔
      u ∈ Icc lo hi ∧ threshold vp δ x p u ρ ≤ ν := by
  rw [robust_iff hρ, threshold, max_le_iff, sub_le_iff_le_add,
    div_le_iff₀ hb, sub_le_iff_le_add']

theorem interior_iff (hρ : 0 ≤ ρ) (hb : 0 < gap δ x) :
    (∃ v, robust vp lo hi δ x p v u ρ) ↔ u ∈ Icc lo hi := by
  refine ⟨fun ⟨_, h⟩ ↦ h.1, fun hu ↦ ⟨threshold vp δ x p u ρ, ?_⟩⟩
  exact (threshold_iff hρ hb).2 ⟨hu, le_rfl⟩

/-- The threshold at the upper endpoint also works for all smaller
allowed accelerations, even when the box is supplied afresh at each time. -/
theorem common_input (hρ : 0 ≤ ρ) (hb : 0 < gap δ x) (hu : u ∈ Icc lo hi) :
    robust vp lo hi δ x p (threshold vp δ x p hi ρ) u ρ := by
  have hv : robust vp lo hi δ x p (threshold vp δ x p hi ρ) hi ρ :=
    (threshold_iff hρ hb).2 ⟨⟨hu.1.trans hu.2, le_rfl⟩, le_rfl⟩
  rw [robust_iff hρ] at hv ⊢
  exact ⟨hu, hv.2.1, (add_le_add_left hu.2 ρ).trans hv.2.2⟩

/-- At zero gap, changing ν cannot increase the maximum acceleration. -/
theorem boundary_iff (hρ : 0 ≤ ρ) (hb : gap δ x = 0) :
    (∃ v, robust vp lo hi δ x p v u ρ) ↔
      u ∈ Icc lo hi ∧ u + ρ ≤ (p + 1) * rel vp x := by
  simp only [robust_iff hρ, hb, mul_zero, add_zero]
  exact ⟨fun ⟨_, hu, _, h⟩ ↦ ⟨hu, h⟩, fun ⟨hu, h⟩ ↦ ⟨-p, hu, le_rfl, h⟩⟩

/-- With ν ≤ N and nonnegative gap, (lo, N) is an exact test for joint
feasibility. This includes reversed intervals and zero gap. -/
theorem capped_iff (N : ℝ) (hρ : 0 ≤ ρ) (hb : 0 ≤ gap δ x) :
    (∃ a v, v ≤ N ∧ robust vp lo hi δ x p v a ρ) ↔
      lo ≤ hi ∧ -p ≤ N ∧ lo + ρ ≤ (p + 1) * rel vp x + (N + p) * gap δ x := by
  simp only [robust_iff hρ]
  constructor
  · rintro ⟨a, v, hv, ha, hν, h⟩
    refine ⟨ha.1.trans ha.2, hν.trans hv, ?_⟩
    linarith [ha.1, mul_le_mul_of_nonneg_right hv hb]
  · rintro ⟨hlo, hν, h⟩
    exact ⟨lo, N, le_rfl, ⟨le_rfl, hlo⟩, hν, h⟩

/-- A strictly failing boundary inequality rules out any uniform finite
cap on ν, even over arbitrarily small *positive* gaps with all speeds
fixed. The uncapped row still admits the lower endpoint of the box. -/
theorem no_uniform_cap {v ε : ℝ} (δ N : ℝ) (hbox : lo ≤ hi) (hρ : 0 ≤ ρ)
    (hfail : (p + 1) * (vp - v) < lo + ρ) (hε : 0 < ε) :
    ∃ z ∈ Ioo δ (δ + ε), (∃ w, robust vp lo hi δ (v, z) p w lo ρ) ∧
      ¬∃ a w, w ≤ N ∧ robust vp lo hi δ (v, z) p w a ρ := by
  let D := lo + ρ - (p + 1) * (vp - v)
  let g := min (ε / 2) (D / (|N + p| + 1))
  have hd : 0 < |N + p| + 1 := by linarith [abs_nonneg (N + p)]
  have hg : 0 < g := lt_min (half_pos hε) (div_pos (sub_pos.mpr hfail) hd)
  have hg' : g < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hgap : gap δ (v, δ + g) = g := add_sub_cancel_left _ _
  have hb : 0 < gap δ (v, δ + g) := hgap.symm ▸ hg
  refine ⟨δ + g, ⟨by linarith, by linarith⟩,
    (interior_iff hρ hb).2 ⟨le_rfl, hbox⟩, ?_⟩
  intro h
  have ha := ((capped_iff N hρ hb.le).1 h).2.2
  rw [hgap, rel] at ha
  have hle : g * (|N + p| + 1) ≤ D := (le_div_iff₀ hd).mp (min_le_right _ _)
  unfold D at hle
  linarith [mul_le_mul_of_nonneg_right (le_abs_self (N + p)) hg.le]

/-- Time-varying boxes and additive relative acceleration error on an
actual trajectory. The whole interval must satisfy the robust rows.
Continuity of the dynamic weight supplies a ceiling on each closed
segment. The first high-order level may start at zero. -/
theorem strict_gap_on {a d : ℝ} {x : ℝ → ℝ × ℝ}
    {vp lo hi p ν u ρ e : ℝ → ℝ}
    (hg : ∀ t ∈ Icc a d, HasDerivWithinAt (fun s ↦ gap δ (x s))
      (rel (vp t) (x t)) (Icc a d) t)
    (hr : ∀ t ∈ Icc a d, HasDerivWithinAt (fun s ↦ rel (vp s) (x s))
      (-u t + e t) (Icc a d) t)
    (hp : ∀ t ∈ Icc a d, HasDerivWithinAt p (ν t) (Icc a d) t)
    (he : ∀ t ∈ Icc a d, e t ∈ Icc (-ρ t) (ρ t))
    (ha : 0 ≤ p a) (hb : δ < (x a).2) (hc : 0 ≤ level (vp a) δ (x a) (p a))
    (hu : ∀ t ∈ Icc a d,
      robust (vp t) (lo t) (hi t) δ (x t) (p t) (ν t) (u t) (ρ t)) :
    ∀ t ∈ Icc a d, 0 ≤ p t ∧ 0 ≤ level (vp t) δ (x t) (p t) ∧ δ < (x t).2 := by
  have h₀ := nonneg_of_deriv_nonneg_of_neg_on ha hp (by
    intro t ht hn
    linarith [(hu t ht).2.1])
  have h₁ := nonneg_of_deriv_nonneg_of_neg_on
    (y := fun s ↦ level (vp s) δ (x s) (p s))
    (dy := fun s ↦ -u s + e s + (ν s * gap δ (x s) + p s * rel (vp s) (x s))) hc
    (fun t ht ↦ (hr t ht).add ((hp t ht).mul (hg t ht))) (by
      intro t ht hn
      have h := (hu t ht).2.2 (e t) (he t ht)
      unfold row at h
      linarith)
  have hcont : ContinuousOn p (Icc a d) := fun t ht ↦ (hp t ht).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hcont
  have hid : ClassKOn id (Ici (0 : ℝ)) :=
    ⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩, strictMono_id.strictMonoOn _, rfl⟩
  have h₂ := SafeAutonomyCBF.PACBF.positive_on (y := fun s ↦ gap δ (x s))
    (sub_pos.mpr hb) hg hid h₀ ⟨M, fun t ht ↦ hM (mem_image_of_mem p ht)⟩ h₁
  exact fun t ht ↦ ⟨h₀ t ht, h₁ t ht, sub_pos.mp (h₂ t ht)⟩

/-- Specialization to the original SACC dynamics and actual row (6.15). -/
theorem strict_nominal_on {a d : ℝ} {x : ℝ → ℝ × ℝ}
    {k : ℝ × ℝ × ℝ → ℝ} {p ν : ℝ → ℝ}
    (hx : IsSolutionOn ((sys vp lo hi).closedLoop k) x (Icc a d))
    (hp : ∀ t ∈ Icc a d, HasDerivWithinAt p (ν t) (Icc a d) t)
    (ha : 0 ≤ p a) (hb : δ < (x a).2) (hc : 0 ≤ level vp δ (x a) (p a))
    (hu : ∀ t ∈ Icc a d, accepts vp lo hi δ (x t) (p t) (ν t) 1 (k (t, x t))) :
    ∀ t ∈ Icc a d, 0 ≤ p t ∧ 0 ≤ level vp δ (x t) (p t) ∧ δ < (x t).2 := by
  refine strict_gap_on (vp := fun _ ↦ vp) (lo := fun _ ↦ lo) (hi := fun _ ↦ hi)
    (u := fun s ↦ k (s, x s)) (ρ := fun _ ↦ 0) (e := fun _ ↦ 0)
    (fun _ ht ↦ gap_deriv hx ht) ?_ hp (by simp) ha hb hc ?_
  · intro t ht
    simpa only [add_zero] using rel_deriv hx ht
  · intro t ht
    exact (robust_zero ..).2 (hu t ht)

end

end Examples.ACC.PACBF
