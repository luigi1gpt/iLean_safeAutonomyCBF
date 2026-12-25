module

import all Tests.RACBFSelection
import ILeanSafeAutonomyCBF.Synthesis.RelaxationGeometry
import ILeanSafeAutonomyCBF.Adaptive.Tracking
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Remark 6.5: reference selection and continuation after one optimal hold

The time interval, plant, gains, cost weights and initial state are shared.
Only the CLF reference changes. Each optimizer at time zero is held for one
second. Continuation permits new decisions, even continuously replanned ones.
No worst-case feasibility certificate for the larger reference is assumed.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.RACBF
open Tests.RACBFSelection (A data scalar_certificate aux_row row)

namespace Tests.RACBFTarget

noncomputable section

abbrev State := ℝ × ℝ
abbrev Cmd := (ℝ × ℝ) × ℝ

def bounds : PACBF.TimedBox ℝ Unit where
  coord _ := ContinuousLinearMap.id ℝ ℝ
  lower _ _ := -2
  upper t _ := min 0 (140 * (1 - t))
  lower_lip _ := ⟨_, LipschitzWith.const _⟩
  upper_lip _ := by
    have h : LipschitzWith 140 (fun t : ℝ ↦ 140 * (1 - t)) := by
      apply lipschitzWith_iff_dist_le_mul.mpr
      intro s t
      rw [Real.dist_eq, Real.dist_eq,
        show 140 * (1 - s) - 140 * (1 - t) = -140 * (s - t) by ring, abs_mul]
      norm_num
    exact ⟨_, h.const_min 0⟩

def design (target : ℝ) : Design ℝ ℝ ℝ Unit (data (1 / 2)) where
  plant := A
  aux := A
  bounds := bounds
  error r := r - target
  rate := 1
  rate_pos := zero_lt_one
  C s := s ^ 2
  weight := 1
  weight_pos := zero_lt_one

theorem cost (a t : ℝ) (y : State) (z : Cmd) :
    ((design a).point t y).cost z = z.1.1 ^ 2 + z.1.2 ^ 2 + z.2 ^ 2 := by
  change ‖z.1.1‖ ^ 2 + 1 * z.1.2 ^ 2 + 1 * z.2 ^ 2 = _
  rw [Real.norm_eq_abs, sq_abs, one_mul, one_mul]

theorem feasible (a t : ℝ) (y : State) (z : Cmd) :
    ((design a).point t y).Feasible z ↔
      z.1.1 ∈ Icc (-2) (min 0 (140 * (1 - t))) ∧ 0 ≤ z.1.2 + (1 / 2) * y.2 ∧
      z.1.2 + y.2 ≤ z.1.1 + y.1 ∧ 2 * (y.2 - a) * z.1.2 + (y.2 - a) ^ 2 ≤ z.2 := by
  have haux := aux_row (1 / 2) t y.2 z.1.2
  have hmain : value A A (data (1 / 2)) t y z.1 = z.1.1 + y.1 - (z.1.2 + y.2) := by
    rw [row, Examples.SingleIntegrator.value]
  have hres : ((design a).point t y).residual z.1 =
      2 * (y.2 - a) * z.1.2 + (y.2 - a) ^ 2 := by
    change A.clfValue (PACBF.trackingCLF (fun r : ℝ ↦ r - a)) 1 y.2 z.1.2 = _
    have he : DifferentiableAt ℝ (fun r : ℝ ↦ r - a) y.2 := differentiableAt_id.sub_const _
    rw [PACBF.trackingCLF_value A he]
    simp [lieF, lieG, A, Examples.SingleIntegrator.integrator, fderiv_sub_const]
  rw [PointProblem.Feasible, hres]
  constructor
  · rintro ⟨⟨⟨⟨_, _, ha⟩, hp⟩, hb⟩, hs⟩
    exact ⟨hb (), haux ▸ ha, sub_nonneg.mp (hmain ▸ hp), hs⟩
  · rintro ⟨hb, ha, hp, hs⟩
    exact ⟨⟨⟨⟨mem_univ _, mem_univ _, haux.symm ▸ ha⟩, hmain.symm ▸ sub_nonneg.mpr hp⟩,
      fun _ ↦ hb⟩, hs⟩

theorem dynamics (t : ℝ) (y : State) (w : ℝ → Cmd) :
    (joint A A).closedLoop (fun p ↦ (w p.1).1) (t, y) = (w t).1 := by
  ext <;> simp [joint, A, Examples.SingleIntegrator.integrator, closedLoop, augment]

def large : Cmd := ((0, 2 / 5), 1 / 5)

/-- At reference one, zero is the only possible zero-cost choice. -/
theorem low_optimal (z : Cmd) : ((design 1).point 0 (2, 1)).IsOptimal z ↔ z = 0 := by
  have hf : ((design 1).point 0 (2, 1)).Feasible 0 := by norm_num [feasible]
  constructor
  · intro h
    have he := h.2 0 hf
    simp only [cost, Prod.fst_zero, Prod.snd_zero] at he
    have h₁ := sq_nonneg z.1.1
    have h₂ := sq_nonneg z.1.2
    have h₃ := sq_nonneg z.2
    exact Prod.ext (Prod.ext (sq_eq_zero_iff.mp (by linarith)) (sq_eq_zero_iff.mp
      (by linarith))) (sq_eq_zero_iff.mp (by linarith))
  · rintro rfl
    refine ⟨hf, fun w _ ↦ ?_⟩
    simp only [cost, Prod.fst_zero, Prod.snd_zero]
    nlinarith [sq_nonneg w.1.1, sq_nonneg w.1.2, sq_nonneg w.2]

/-- The cost gap splits into a squared distance and a nonnegative multiple
of the difference between the slack and the CLF residual. -/
theorem high_optimal (z : Cmd) : ((design 2).point 0 (2, 1)).IsOptimal z ↔ z = large := by
  have hf : ((design 2).point 0 (2, 1)).Feasible large := by norm_num [feasible, large]
  have gap (w : Cmd) (hw : ((design 2).point 0 (2, 1)).Feasible w) :
      ((design 2).point 0 (2, 1)).cost large + w.1.1 ^ 2 +
        (w.1.2 - 2 / 5) ^ 2 + (w.2 - 1 / 5) ^ 2 ≤ ((design 2).point 0 (2, 1)).cost w := by
    have hs := ((feasible _ _ _ _).mp hw).2.2.2
    norm_num [cost, large] at hs ⊢
    linarith
  constructor
  · intro h
    have he := h.2 large hf
    have hl := gap z h.1
    have h₁ := sq_nonneg z.1.1
    have h₂ := sq_nonneg (z.1.2 - 2 / 5)
    have h₃ := sq_nonneg (z.2 - 1 / 5)
    change z = ((0, 2 / 5), 1 / 5)
    exact Prod.ext (Prod.ext (sq_eq_zero_iff.mp (by linarith)) (sub_eq_zero.mp
      (sq_eq_zero_iff.mp (by linarith)))) (sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))
  · rintro rfl
    refine ⟨hf, fun w hw ↦ ?_⟩
    linarith [gap w hw, sq_nonneg w.1.1, sq_nonneg (w.1.2 - 2 / 5), sq_nonneg (w.2 - 1 / 5)]

def highState (t : ℝ) : State := (2, 1 + 2 / 5 * t)

/-- The entire optimal decision, including its original slack, works on [0,1]. -/
theorem low_prefix : (design 1).FeasibleOn (2, 1) 1 (fun _ ↦ (2, 1)) (fun _ ↦ 0) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro t _
    erw [dynamics t _ (fun _ ↦ 0)]
    exact hasDerivWithinAt_const _ _ _
  · intro t ht
    norm_num [feasible, le_min_iff]
    linarith [ht.2]

theorem high_prefix : (design 2).FeasibleOn (2, 1) 1 highState (fun _ ↦ large) := by
  refine ⟨by norm_num [highState], ?_, ?_⟩
  · intro t _
    erw [dynamics t _ (fun _ ↦ large)]
    unfold highState
    simpa [large] using ((hasDerivAt_const t (2 : ℝ)).prodMk
      (((hasDerivAt_id' t).const_mul (2 / 5)).const_add 1)).hasDerivWithinAt (s := Icc 0 1)
  · intro t ht
    rw [feasible]
    norm_num [large, highState, le_min_iff]
    constructor <;> try constructor <;> try constructor
    all_goals nlinarith [ht.1, ht.2, mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]

abbrev T : ℝ := 101 / 100

/-- Continuation is a new arc. Only the state is shared at the switch. -/
def Continuation (a : ℝ) (start : State) (y : ℝ → State) (w : ℝ → Cmd) : Prop :=
  y 1 = start ∧ IsSolutionOn ((joint A A).closedLoop (fun p ↦ (w p.1).1)) y (Icc 1 T) ∧
    ∀ t ∈ Icc 1 T, ((design a).point t (y t)).Feasible (w t)

def lowState (t : ℝ) : State := (2 - 7 / 5 * (t - 1), 1 - 9 / 20 * (t - 1))

def brake : Cmd := ((-7 / 5, -9 / 20), 1)

/-- A fresh feasible decision after the first sample. -/
theorem low_next : Continuation 1 (2, 1) lowState (fun _ ↦ brake) := by
  refine ⟨by norm_num [lowState], ?_, ?_⟩
  · intro t _
    erw [dynamics t _ (fun _ ↦ brake)]
    have d := (hasDerivAt_id' t).sub_const 1
    unfold lowState
    simpa [brake, neg_div] using ((((d.const_mul (7 / 5)).const_sub 2).prodMk
      ((d.const_mul (9 / 20)).const_sub 1))).hasDerivWithinAt (s := Icc 1 T)
  · intro t ht
    rw [feasible]
    norm_num [brake, lowState, le_min_iff]
    have hl := ht.1
    have hu := ht.2
    unfold T at hu
    constructor <;> try constructor <;> try constructor
    all_goals nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

theorem slack_needed : ¬ ((design 1).point T (lowState T)).Feasible (brake.1, 0) := by
  norm_num [feasible, T, lowState, brake]

private theorem anti {f g : ℝ → ℝ}
    (hd : ∀ t ∈ Icc 1 T, HasDerivWithinAt f (g t) (Icc 1 T) t)
    (hn : ∀ t ∈ Icc 1 T, g t ≤ 0) : AntitoneOn f (Icc 1 T) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    (fun t ht ↦ (hd t ht).continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).mono interior_subset)
    (fun t ht ↦ hn t (interior_subset ht))

/-- No choice of controls or slack can repair the larger-reference prefix.
In fact the terminal physical box and two hard barriers alone conflict. -/
theorem high_no_next (y : ℝ → State) (w : ℝ → Cmd) :
    ¬ Continuation 2 (2, 7 / 5) y w := by
  rintro ⟨h₀, hy, hf⟩
  have hrow (t : ℝ) (ht : t ∈ Icc 1 T) := (feasible _ _ _ _).mp (hf t ht)
  have hdx (t : ℝ) (ht : t ∈ Icc 1 T) :
      HasDerivWithinAt (fun s ↦ (y s).1) (w t).1.1 (Icc 1 T) t := by
    have hs := hy t ht
    rw [dynamics] at hs
    exact (hasFDerivAt_fst (𝕜 := ℝ) (p := y t)).comp_hasDerivWithinAt t hs
  have hdr (t : ℝ) (ht : t ∈ Icc 1 T) :
      HasDerivWithinAt (fun s ↦ (y s).2) (w t).1.2 (Icc 1 T) t := by
    have hs := hy t ht
    rw [dynamics] at hs
    exact (hasFDerivAt_snd (𝕜 := ℝ) (p := y t)).comp_hasDerivWithinAt t hs
  have hinit : y 1 ∈ region A A (data (1 / 2)) 1 := by
    rw [h₀]
    intro i hi
    change i < 1 at hi
    obtain rfl : i = 0 := by omega
    change (0 : ℝ) ≤ 2 - 7 / 5
    norm_num
  have hmain := (scalar_certificate (by norm_num : (0 : ℝ) < 1 / 2)).main.mem_on
    zero_le_one hy hinit (fun _ _ _ _ h ↦ h.le) (fun t ht _ ↦ (hf t ht).1.1.2)
  have hupper : AntitoneOn (fun t ↦ (y t).1) (Icc 1 T) :=
    anti hdx (fun t ht ↦ (hrow t ht).1.2.trans (min_le_left _ _))
  have hlo : 1 ≤ T := by norm_num [T]
  have hx (t : ℝ) (ht : t ∈ Icc 1 T) : (y t).1 ≤ 2 := by
    simpa only [h₀] using hupper (left_mem_Icc.mpr hlo) ht ht.1
  have hν (t : ℝ) (ht : t ∈ Icc 1 T) : -1 ≤ (w t).1.2 := by
    have hb : 0 ≤ (y t).1 - (y t).2 := hmain t ht 0 (by decide)
    linarith [(hrow t ht).2.1, hx t ht]
  have hanti : AntitoneOn (fun t ↦ -t - (y t).2) (Icc 1 T) := by
    refine anti (g := fun t ↦ -1 - (w t).1.2) ?_ (fun t ht ↦ sub_nonpos.mpr (hν t ht))
    intro t ht
    exact (hasDerivAt_id' t).neg.hasDerivWithinAt.sub (hdr t ht)
  have ht := right_mem_Icc.mpr hlo
  have hterm : 139 / 100 ≤ (y T).2 := by
    have ha := hanti (left_mem_Icc.mpr hlo) ht hlo
    simp only [h₀] at ha
    unfold T at ha ⊢
    linarith
  have hmax : (w T).1.1 ≤ -7 / 5 := by
    have hb := (hrow T ht).1.2.trans (min_le_right _ _)
    norm_num [T] at hb ⊢
    exact hb
  obtain ⟨_, ha, hp, _⟩ := hrow T ht
  linarith [hx T ht]

/-- Both initial QPs have unique optima. A held optimizer has a feasible
continuation for target 1 only, even though target 2 is larger. -/
theorem target_comparison :
    IsRACBFWith A A (data (1 / 2)) 0 ∧
    (∀ z, ((design 1).point 0 (2, 1)).IsOptimal z ↔ z = 0) ∧
    (∀ z, ((design 2).point 0 (2, 1)).IsOptimal z ↔ z = large) ∧
    (design 1).FeasibleOn (2, 1) 1 (fun _ ↦ (2, 1)) (fun _ ↦ 0) ∧
    (design 2).FeasibleOn (2, 1) 1 highState (fun _ ↦ large) ∧
    Continuation 1 (2, 1) lowState (fun _ ↦ brake) ∧
    (¬ ∃ y w, Continuation 2 (highState 1) y w) ∧
    ((2, 1) : State) ∈ safe A A (data (1 / 2)) 0 ∧
    (∀ t ∈ Icc 0 T, bounds.lower t () < bounds.upper t ()) ∧
    ∀ a t y, ((design a).point t y).IsQuadraticProgram
      (Option (Option (Option (Unit × Bool)))) := by
  refine ⟨scalar_certificate (by norm_num), low_optimal, high_optimal, low_prefix, high_prefix,
    low_next, ?_, ?_, ?_, ?_⟩
  · have he : highState 1 = (2, 7 / 5) := by norm_num [highState]
    rw [he]
    exact fun ⟨y, w, h⟩ ↦ high_no_next y w h
  · constructor <;> intro i hi <;> change i < 1 at hi <;> obtain rfl : i = 0 := by omega
    · change (0 : ℝ) ≤ 2 - 1
      norm_num
    · exact zero_le_one
  · intro t ht
    change (-2 : ℝ) < min 0 (140 * (1 - t))
    have hu := ht.2
    unfold T at hu
    exact lt_min (by norm_num) (by linarith)
  · intro a t y
    exact ((design a).isQP_iff t y rfl rfl).mpr isQuadraticObjective_norm_sq

end
end Tests.RACBFTarget
