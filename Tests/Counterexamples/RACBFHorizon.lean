module

import all Tests.RACBFSelection
import ILeanSafeAutonomyCBF.Synthesis.RelaxationGeometry
import ILeanSafeAutonomyCBF.Adaptive.Tracking
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 126: optimizing each current decision can destroy feasibility

The moving box is Lipschitz, with positive width. A feasible competitor solves
both integrator dynamics with a continuous input and an integrable cost. A
prefix of pointwise optima, in contrast, cannot be continued even by arbitrary
feasible decisions. This concerns the frozen controllers for (6.33).
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.RACBF
open Tests.RACBFSelection (A data scalar_certificate aux_row row)

namespace Counterexamples.RACBFHorizon

noncomputable section

abbrev State := ℝ × ℝ
abbrev Cmd := (ℝ × ℝ) × ℝ

/-- A single Lipschitz box, with strictly positive width throughout [0,1]. -/
def bounds : PACBF.TimedBox ℝ Unit where
  coord _ := ContinuousLinearMap.id ℝ ℝ
  lower _ _ := -3
  upper t _ := 6 - 8 * t
  lower_lip _ := ⟨_, LipschitzWith.const _⟩
  upper_lip _ := by
    refine ⟨8, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro s t
    rw [Real.dist_eq, Real.dist_eq, show 6 - 8 * s - (6 - 8 * t) = -8 * (s - t) by ring,
      abs_mul]
    norm_num

def B : Design ℝ ℝ ℝ Unit (data 1) where
  plant := A
  aux := A
  bounds := bounds
  error r := r - 1
  rate := 1
  rate_pos := zero_lt_one
  C s := s ^ 2
  weight := 1
  weight_pos := zero_lt_one

theorem residual (t : ℝ) (y : State) (w : ℝ × ℝ) :
    (B.point t y).residual w = 2 * (y.2 - 1) * w.2 + (y.2 - 1) ^ 2 := by
  have h : DifferentiableAt ℝ (fun r : ℝ ↦ r - 1) y.2 := differentiableAt_id.sub_const _
  change A.clfValue (PACBF.trackingCLF (fun r : ℝ ↦ r - 1)) 1 y.2 w.2 = _
  rw [PACBF.trackingCLF_value A h]
  simp [lieF, lieG, A, Examples.SingleIntegrator.integrator, fderiv_sub_const]

theorem cost (t : ℝ) (y : State) (z : Cmd) :
    (B.point t y).cost z = z.1.1 ^ 2 + z.1.2 ^ 2 + z.2 ^ 2 := by
  change ‖z.1.1‖ ^ 2 + 1 * z.1.2 ^ 2 + 1 * z.2 ^ 2 = _
  rw [Real.norm_eq_abs, sq_abs, one_mul, one_mul]

theorem feasible (t : ℝ) (y : State) (z : Cmd) :
    (B.point t y).Feasible z ↔
      z.1.1 ∈ Icc (-3) (6 - 8 * t) ∧ 0 ≤ z.1.2 + y.2 ∧ z.1.2 + y.2 ≤ z.1.1 + y.1 ∧
        2 * (y.2 - 1) * z.1.2 + (y.2 - 1) ^ 2 ≤ z.2 := by
  have haux : A.hocbfValue ((data 1).r ∘ Prod.snd) (data 1).β 1 (t, y.2) z.1.2 =
      z.1.2 + y.2 := by rw [aux_row, one_mul]
  have hmain : value A A (data 1) t y z.1 = z.1.1 + y.1 - (z.1.2 + y.2) := by
    rw [row, Examples.SingleIntegrator.value]
  rw [PointProblem.Feasible, residual]
  constructor
  · rintro ⟨⟨⟨⟨_, _, ha⟩, hp⟩, hb⟩, hs⟩
    exact ⟨hb (), haux ▸ ha, sub_nonneg.mp (hmain ▸ hp), hs⟩
  · rintro ⟨hb, ha, hp, hs⟩
    exact ⟨⟨⟨⟨mem_univ _, mem_univ _, haux.symm ▸ ha⟩, hmain.symm ▸ sub_nonneg.mpr hp⟩,
      fun _ ↦ hb⟩, hs⟩

theorem dynamics (t : ℝ) (y : State) (w : ℝ → Cmd) :
    (joint B.plant B.aux).closedLoop (fun p ↦ (w p.1).1) (t, y) = (w t).1 := by
  ext <;> simp [joint, B, A, Examples.SingleIntegrator.integrator, closedLoop, augment]

/-- Zero is the unique optimizer throughout the stationary prefix. -/
theorem idle_optimal (t : ℝ) (ht : t ≤ 3 / 4) (z : Cmd) :
    (B.point t (1, 1)).IsOptimal z ↔ z = 0 := by
  have hf : (B.point t (1, 1)).Feasible 0 := by
    rw [feasible]
    norm_num
    linarith
  have hz : (B.point t (1, 1)).cost 0 = 0 := by simp [cost]
  constructor
  · intro h
    have he := h.2 0 hf
    rw [hz, cost] at he
    have h₁ := sq_nonneg z.1.1
    have h₂ := sq_nonneg z.1.2
    have h₃ := sq_nonneg z.2
    exact Prod.ext (Prod.ext (sq_eq_zero_iff.mp (by linarith)) (sq_eq_zero_iff.mp
      (by linarith))) (sq_eq_zero_iff.mp (by linarith))
  · rintro rfl
    refine ⟨hf, fun w _ ↦ ?_⟩
    rw [hz, cost]
    exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

theorem idle_prefix : B.FeasibleOn (1, 1) (3 / 4) (fun _ ↦ (1, 1)) (fun _ ↦ 0) := by
  refine ⟨rfl, ?_, fun t ht ↦ ((idle_optimal t ht.2 0).mpr rfl).1⟩
  intro t _
  rw [dynamics t _ (fun _ ↦ 0)]
  exact hasDerivWithinAt_const _ _ _

/-- A continuous alternative anticipates the shrinking upper bound. -/
def path (t : ℝ) := 1 + 6 * t - 4 * t ^ 2
def state (t : ℝ) : State := (path t, path t)
def control (t : ℝ) : Cmd := ((6 - 8 * t, 6 - 8 * t), 40)

theorem derivative (t : ℝ) : HasDerivAt path (6 - 8 * t) t := by
  have h := hasDerivAt_id' t
  convert ((h.const_mul 6).const_add 1).sub ((h.fun_pow 2).const_mul 4) using 1
  · rfl
  · norm_num
    ring

theorem tracking_bound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ path t - 1 ∧ path t - 1 ≤ 9 / 4 := by
  unfold path
  constructor
  · nlinarith [ht.1, ht.2]
  · nlinarith [sq_nonneg (4 * t - 3)]

theorem alternative_rows (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    (B.point t (state t)).Feasible (control t) := by
  rw [feasible]
  change (6 - 8 * t) ∈ Icc (-3 : ℝ) (6 - 8 * t) ∧ 0 ≤ 6 - 8 * t + path t ∧
    6 - 8 * t + path t ≤ 6 - 8 * t + path t ∧
      2 * (path t - 1) * (6 - 8 * t) + (path t - 1) ^ 2 ≤ 40
  refine ⟨⟨by linarith [ht.2], le_rfl⟩, ?_, le_rfl, ?_⟩
  · unfold path
    nlinarith [ht.1, ht.2]
  · obtain ⟨hl, hu⟩ := tracking_bound t ht
    nlinarith [mul_nonneg ht.1 hl, (sq_le_sq₀ hl (by norm_num : (0 : ℝ) ≤ 9 / 4)).mpr hu]

theorem alternative : B.Admissible (1, 1) 1 state control := by
  refine ⟨⟨by norm_num [state, path], ?_, alternative_rows⟩, ?_⟩
  · intro t _
    rw [dynamics]
    exact ((derivative t).prodMk (derivative t)).hasDerivWithinAt
  · simp_rw [cost]
    exact (show Continuous (fun t ↦ (control t).1.1 ^ 2 + (control t).1.2 ^ 2 +
      (control t).2 ^ 2) from by unfold control; fun_prop).intervalIntegrable _ _

private theorem antitone {f g : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt f (g t) (Icc a b) t)
    (hn : ∀ t ∈ Icc a b, g t ≤ 0) : AntitoneOn f (Icc a b) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    (fun t ht ↦ (hd t ht).continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).mono interior_subset)
    (fun t ht ↦ hn t (interior_subset ht))

/-- Compare every admissible continuation to the integrated upper envelope. -/
theorem late_bound (x u : ℝ → ℝ) (hs : x (3 / 4) = 1)
    (hd : ∀ t ∈ Icc (3 / 4 : ℝ) 1, HasDerivWithinAt x (u t) (Icc (3 / 4) 1) t)
    (hb : ∀ t ∈ Icc (3 / 4 : ℝ) 1, u t ≤ 6 - 8 * t) : x 1 ≤ 3 / 4 := by
  have h : AntitoneOn (x - path) (Icc (3 / 4 : ℝ) 1) :=
    antitone (g := fun t ↦ u t - (6 - 8 * t))
      (fun t ht ↦ (hd t ht).sub (derivative t).hasDerivWithinAt)
      (fun t ht ↦ sub_nonpos.mpr (hb t ht))
  have hl := h (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num))
    (by norm_num)
  simp only [Pi.sub_apply, hs, path] at hl
  linarith

theorem terminal_impossible (y : State) (hx : y.1 ≤ 3 / 4) :
    ¬ (B.point 1 y).IsFeasible := by
  rintro ⟨z, hz⟩
  obtain ⟨⟨_, hb⟩, ha, hp, _⟩ := (feasible _ _ _).mp hz
  linarith

/-- Even replanning the entire remaining interval cannot repair this prefix. -/
theorem no_extension (y : ℝ → State) (w : ℝ → Cmd) (hs : (y (3 / 4)).1 = 1)
    (hy : IsSolutionOn ((joint B.plant B.aux).closedLoop (fun p ↦ (w p.1).1)) y
      (Icc (3 / 4) 1))
    (hu : ∀ t ∈ Icc (3 / 4 : ℝ) 1, (w t).1.1 ≤ 6 - 8 * t) :
    ¬ (B.point 1 (y 1)).IsFeasible := by
  apply terminal_impossible
  apply late_bound (fun t ↦ (y t).1) (fun t ↦ (w t).1.1) hs _ hu
  intro t ht
  have h := hy t ht
  rw [dynamics] at h
  exact (hasFDerivAt_fst (𝕜 := ℝ) (p := y t)).comp_hasDerivWithinAt t h

theorem start_safe : ((1, 1) : State) ∈ safe A A (data 1) 0 := by
  constructor <;> intro i hi <;> change i < 1 at hi <;> obtain rfl : i = 0 := by omega
  · change (0 : ℝ) ≤ 1 - 1
    norm_num
  · exact zero_le_one

theorem signs : Signs (data 1) := by
  refine ⟨fun _ _ _ hs ↦ hs.le, fun _ _ s hs ↦ ?_⟩
  change 1 * s ≤ 0
  simpa only [one_mul] using hs.le

/-- The idle comparison with the least allowed slack bounds both the tracking
error derivative and the whole cost. -/
theorem bound_optimal {t : ℝ} (ht : t ≤ 3 / 4) {y : State}
    (hr : 0 ≤ y.2) (hx : y.2 ≤ y.1) {z : Cmd} (ho : (B.point t y).IsOptimal z) :
    2 * (y.2 - 1) * z.1.2 ≤ 0 ∧ (B.point t y).cost z ≤ ((y.2 - 1) ^ 2) ^ 2 := by
  have hf : (B.point t y).Feasible ((0, 0), (y.2 - 1) ^ 2) := by
    rw [feasible]
    simp only [zero_add, mul_zero, le_refl, and_true, mem_Icc]
    exact ⟨⟨by norm_num, by linarith⟩, hr, hx⟩
  have hc := ho.2 _ hf
  rw [cost _ _ ((0, 0), _)] at hc
  simp only [zero_pow (by decide : 2 ≠ 0), add_zero, zero_add] at hc
  refine ⟨?_, hc⟩
  rw [cost] at hc
  obtain ⟨_, _, _, hδ⟩ := (feasible _ _ _).mp ho.1
  have hd : z.2 ^ 2 ≤ ((y.2 - 1) ^ 2) ^ 2 := by linarith [sq_nonneg z.1.1, sq_nonneg z.1.2]
  have ha := sq_le_sq.mp hd
  rw [abs_of_nonneg (sq_nonneg (y.2 - 1))] at ha
  linarith [le_abs_self z.2]

/-- Every optimal prefix starting at (1,1) must hold the auxiliary
state at the target. Its physical state cannot build any reserve. -/
theorem prefix_bound {y : ℝ → State} {w : ℝ → Cmd}
    (h : B.FeasibleOn (1, 1) (3 / 4) y w)
    (ho : ∀ t ∈ Icc (0 : ℝ) (3 / 4), (B.point t (y t)).IsOptimal (w t)) :
    ∀ t ∈ Icc (0 : ℝ) (3 / 4), y t = (1, 1) ∧ w t = 0 := by
  have hs := h.safe_on (scalar_certificate zero_lt_one) signs start_safe
  have dy (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (3 / 4)) :
      HasDerivWithinAt y (w t).1 (Icc 0 (3 / 4)) t := by
    have ht' := h.trajectory t ht
    rw [dynamics] at ht'
    exact ht'
  have ctrl (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (3 / 4)) :=
    bound_optimal ht.2 (hs t ht).1 (hs t ht).2.1 (ho t ht)
  have herr : AntitoneOn (fun t ↦ ((y t).2 - 1) ^ 2) (Icc (0 : ℝ) (3 / 4)) := by
    apply antitone (g := fun t ↦ 2 * ((y t).2 - 1) * (w t).1.2) _ (fun t ht ↦ (ctrl t ht).1)
    intro t ht
    have hr : HasDerivWithinAt (fun s ↦ (y s).2) (w t).1.2 (Icc 0 (3 / 4)) t :=
      (hasFDerivAt_snd (𝕜 := ℝ) (p := y t)).comp_hasDerivWithinAt t (dy t ht)
    simpa using (hr.sub_const 1).fun_pow 2
  have hr (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (3 / 4)) : (y t).2 = 1 := by
    have he := herr (left_mem_Icc.mpr (by norm_num)) ht ht.1
    simp only [h.initial, sub_self, zero_pow (by decide : 2 ≠ 0)] at he
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _)))
  have hx : AntitoneOn (fun s ↦ (y s).1) (Icc (0 : ℝ) (3 / 4)) := by
    apply antitone (g := fun t ↦ (w t).1.1)
    · intro t ht
      exact (hasFDerivAt_fst (𝕜 := ℝ) (p := y t)).comp_hasDerivWithinAt t (dy t ht)
    · intro t ht
      have hc := (ctrl t ht).2
      rw [cost, hr t ht, sub_self] at hc
      have hu : (w t).1.1 ^ 2 ≤ 0 := by
        linarith [sq_nonneg (w t).1.2, sq_nonneg (w t).2]
      exact (sq_eq_zero_iff.mp (le_antisymm hu (sq_nonneg _))).le
  intro t ht
  have he : y t = (1, 1) := by
    refine Prod.ext (le_antisymm ?_ ((hr t ht).symm.le.trans (hs t ht).2.1)) (hr t ht)
    exact (hx (left_mem_Icc.mpr (by norm_num)) ht ht.1).trans_eq (congrArg Prod.fst h.initial)
  exact ⟨he, (idle_optimal t ht.2 (w t)).mp (he ▸ ho t ht)⟩

/-- No globally feasible process can even be pointwise optimal just on
the initial three quarters of the horizon. -/
theorem no_greedy {y : ℝ → State} {w : ℝ → Cmd}
    (h : B.FeasibleOn (1, 1) 1 y w) :
    ¬ ∀ t ∈ Icc (0 : ℝ) (3 / 4), (B.point t (y t)).IsOptimal (w t) := by
  intro ho
  have sub : Icc (3 / 4 : ℝ) 1 ⊆ Icc 0 1 := Icc_subset_Icc_left (by norm_num)
  have pre : Icc (0 : ℝ) (3 / 4) ⊆ Icc 0 1 := Icc_subset_Icc_right (by norm_num)
  have hi : B.FeasibleOn (1, 1) (3 / 4) y w :=
    ⟨h.initial, h.trajectory.mono pre, fun t ht ↦ h.rows t (pre ht)⟩
  have he := (prefix_bound hi ho _ (right_mem_Icc.mpr (by norm_num))).1
  exact no_extension y w (congrArg Prod.fst he) (h.trajectory.mono sub)
    (fun t ht ↦ ((feasible _ _ _).mp (h.rows t (sub ht))).1.2)
    ⟨w 1, h.rows 1 (right_mem_Icc.mpr zero_le_one)⟩

theorem increasing : StrictMonoOn B.C (Ici 0) :=
  fun _ hx _ _ h ↦ pow_lt_pow_left₀ h hx (by decide : 2 ≠ 0)

theorem width (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    bounds.lower t () < bounds.upper t () := by
  change (-3 : ℝ) < 6 - 8 * t
  linarith [ht.2]

/-- These are genuine finite quadratic programs, also at the terminal state. -/
theorem qp (t : ℝ) (y : State) :
    (B.point t y).IsQuadraticProgram (Option (Option (Option (Unit × Bool)))) :=
  (B.isQP_iff t y rfl rfl).mpr isQuadraticObjective_norm_sq

/-- No ties and no loss of attainment can explain failure of the horizon. -/
theorem unique (t : ℝ) (ht : 0 ≤ t) (y : State) (hf : (B.point t y).IsFeasible) :
    (B.point t y).HasUniqueOptimum := by
  apply B.unique_optimum t y (scalar_certificate zero_lt_one) ht _ _ _ convex_univ hf
  · have hbox : B.plant.inputs ∩ (B.bounds.atTime t).inputs = Icc (-3 : ℝ) (6 - 8 * t) := by
      ext u
      exact ⟨fun h ↦ h.2 (), fun h ↦ ⟨mem_univ _, fun _ ↦ h⟩⟩
    rw [hbox]
    exact isCompact_Icc
  · exact continuous_norm.pow 2
  · change StrictConvexOn ℝ univ (fun u : ℝ ↦ ‖u‖ ^ 2)
    simp only [Real.norm_eq_abs, sq_abs]
    refine ⟨convex_univ, ?_⟩
    intro u _ v _ hne p q hp hq hpq
    simp only [smul_eq_mul]
    have he : p * u ^ 2 + q * v ^ 2 =
        (p * u + q * v) ^ 2 + p * q * (u - v) ^ 2 := by
      rw [eq_sub_of_add_eq hpq]
      ring
    rw [he]
    exact lt_add_of_pos_right _ (mul_pos (mul_pos hp hq) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))

theorem counterexample126 :
    (∀ t y, (B.point t y).IsQuadraticProgram (Option (Option (Option (Unit × Bool))))) ∧
    (∀ t ≥ 0, ∀ y, (B.point t y).IsFeasible → (B.point t y).HasUniqueOptimum) ∧
    StrictMonoOn B.C (Ici 0) ∧ (∀ t ∈ Icc (0 : ℝ) 1, bounds.lower t () < bounds.upper t ()) ∧
    IsRACBFWith A A (data 1) 0 ∧ ((1, 1) : State) ∈ safe A A (data 1) 0 ∧
    B.Admissible (1, 1) 1 state control ∧
    B.FeasibleOn (1, 1) (3 / 4) (fun _ ↦ (1, 1)) (fun _ ↦ 0) ∧
    (∀ t ∈ Icc (0 : ℝ) (3 / 4), ∀ z, (B.point t (1, 1)).IsOptimal z ↔ z = 0) ∧
    ¬ ∃ y w, B.FeasibleOn (1, 1) 1 y w ∧
      ∀ t ∈ Icc (0 : ℝ) (3 / 4), (B.point t (y t)).IsOptimal (w t) :=
  ⟨qp, unique, increasing, width, scalar_certificate zero_lt_one, start_safe, alternative,
    idle_prefix,
    fun t ht ↦ idle_optimal t ht.2, fun ⟨_, _, h, ho⟩ ↦ no_greedy h ho⟩

end

end Counterexamples.RACBFHorizon
