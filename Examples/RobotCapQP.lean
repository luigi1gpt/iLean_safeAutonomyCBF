module

public import Examples.RobotDiskLearning
public import Examples.RobotDiskPolicy
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Section 5.2.6. Optimal braking under a learned speed cap

On the approach line, the score imposes the acceleration bound a ≤ -B.
Below reference speed, extra braking cannot lower the required CLF slack.
The gap estimate compares every feasible command with the one on the cap.
-/

open Set SafeAutonomyCBF.Learning

namespace Examples.RobotDisks.CapRun

@[expose] public noncomputable section

def decision (v B : ℝ) : Input × ℝ := stepDecision v (-B)

theorem near_margin (x v B t : ℝ) (hx : x ≤ 10) (hv : v ≤ 1.5) (hb : 0 ≤ B) :
    2 ≤ O.value () false (t, axis x v) (decision v B).1 := by
  rw [axis_row _ _ _ (by linarith)]
  change 2 ≤ 15 - x - 2 * v - -B
  linarith

theorem learned_iff (k x v B : ℝ) (he : B = k * v - score k (axis x v)) (u : Input) :
    u ∈ (cap k).jointInputs S (axis x v) ↔ u ∈ S.inputs ∧ u 1 ≤ -B := by
  rw [cap_inputs, he]
  simp only [axis, Real.cos_zero, mul_one]
  exact and_congr_right fun _ ↦ by constructor <;> intro h <;> linarith

theorem feasible (k x v B t : ℝ) (hx : x ≤ 10) (hv : v ∈ Icc (0 : ℝ) 1.5)
    (hb : B ∈ Icc (0 : ℝ) 0.5) (he : B = k * v - score k (axis x v)) :
    (O.augmented () (cap k) (t, axis x v)).Feasible (decision v B) := by
  have ha : -B ∈ Icc (-0.5 : ℝ) 0 := ⟨neg_le_neg hb.2, neg_nonpos.mpr hb.1⟩
  have hu : (decision v B).1 ∈ S.inputs := (inputs _).mpr
    ⟨by norm_num [decision, stepDecision], ha.1, ha.2.trans (by norm_num : (0 : ℝ) ≤ 0.5)⟩
  refine Online.augmented_feasible_iff.mpr ⟨Online.feasible_iff.mpr ⟨hu, ?_, ?_⟩,
    (learned_iff _ _ _ _ he _).mpr ⟨hu, le_rfl⟩⟩
  · rintro (_ | _)
    · exact le_trans (by norm_num) (near_margin x v B t hx hv.2 hb.1)
    · exact far_row x v t (-B) (by linarith) ⟨hv.1, hv.2.trans (by norm_num)⟩ ha
  · change S.clfValue O.V O.rate (axis x v) (decision v B).1 ≤ _
    rw [clf_axis]
    exact le_rfl

/-- Every feasible alternative costs at least its squared decision distance extra. -/
theorem cost_gap (k x v B t : ℝ) (hv : v ≤ 1.5) (hb : 0 ≤ B)
    (he : B = k * v - score k (axis x v)) (z : Input × ℝ)
    (hz : (O.augmented () (cap k) (t, axis x v)).Feasible z) :
    (O.augmented () (cap k) (t, axis x v)).cost (decision v B) +
      z.1 0 ^ 2 + (z.1 1 - -B) ^ 2 + (z.2 - (decision v B).2) ^ 2 ≤
      (O.augmented () (cap k) (t, axis x v)).cost z := by
  obtain ⟨hf, hc⟩ := Online.augmented_feasible_iff.mp hz
  have ha := ((learned_iff _ _ _ _ he _).mp hc).2
  have hs := (Online.feasible_iff.mp hf).2.2
  change S.clfValue O.V O.rate (axis x v) z.1 ≤ z.2 at hs
  rw [clf_axis] at hs
  have hk : 2 * (v - 1.5) ≤ 0 := by linarith
  have hd : 0 ≤ (decision v B).2 := add_nonneg
    (mul_nonneg_of_nonpos_of_nonpos hk (neg_nonpos.mpr hb))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) (sq_nonneg _))
  have hδ : (decision v B).2 ≤ z.2 :=
    le_trans (add_le_add_left (mul_le_mul_of_nonpos_left ha hk) _) hs
  change ‖(decision v B).1‖ ^ 2 + 1 * (decision v B).2 ^ 2 +
    z.1 0 ^ 2 + (z.1 1 - -B) ^ 2 + (z.2 - (decision v B).2) ^ 2 ≤
    ‖z.1‖ ^ 2 + 1 * z.2 ^ 2
  rw [norm_sq, norm_sq]
  change 0 ^ 2 + (-B) ^ 2 + 1 * (decision v B).2 ^ 2 +
    z.1 0 ^ 2 + (z.1 1 - -B) ^ 2 + (z.2 - (decision v B).2) ^ 2 ≤ _
  linarith only [mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hb) (sub_nonpos.mpr ha),
    mul_nonneg hd (sub_nonneg.mpr hδ)]

theorem optimal (k x v B t : ℝ) (hx : x ≤ 10) (hv : v ∈ Icc (0 : ℝ) 1.5)
    (hb : B ∈ Icc (0 : ℝ) 0.5) (he : B = k * v - score k (axis x v)) :
    (O.augmented () (cap k) (t, axis x v)).IsOptimal (decision v B) := by
  refine ⟨feasible k x v B t hx hv hb he, fun z hz ↦ ?_⟩
  refine le_trans ?_ (cost_gap k x v B t hv.2 hb.1 he z hz)
  linarith only [sq_nonneg (z.1 0), sq_nonneg (z.1 1 - -B), sq_nonneg (z.2 - (decision v B).2)]

theorem optimal_iff (k x v B t : ℝ) (hx : x ≤ 10) (hv : v ∈ Icc (0 : ℝ) 1.5)
    (hb : B ∈ Icc (0 : ℝ) 0.5) (he : B = k * v - score k (axis x v)) (z : Input × ℝ) :
    (O.augmented () (cap k) (t, axis x v)).IsOptimal z ↔ z = decision v B := by
  have ho := optimal k x v B t hx hv hb he
  constructor
  · intro h
    have hg := (cost_gap k x v B t hv.2 hb.1 he z h.1).trans (h.2 _ ho.1)
    have hω := sq_nonneg (z.1 0)
    have ha := sq_nonneg (z.1 1 - -B)
    have hδ := sq_nonneg (z.2 - (decision v B).2)
    have h₀ : z.1 0 = 0 := sq_eq_zero_iff.mp (by linarith only [hg, hω, ha, hδ])
    have h₁ : z.1 1 = -B :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [hg, hω, ha, hδ]))
    refine Prod.ext ?_ (sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [hg, hω, ha, hδ])))
    ext i
    fin_cases i
    · exact h₀
    · exact h₁
  · rintro rfl
    exact ho

end
end Examples.RobotDisks.CapRun
