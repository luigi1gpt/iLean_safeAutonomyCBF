module

public import Examples.AdaptiveCruiseControl
public import ILeanSafeAutonomyCBF.CLF.Basic
public import ILeanSafeAutonomyCBF.OptimalControl.Problem
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! # Speed tracking and acceleration cost in the ACC case study

The target is a speed, with no target distance. Section 3.3 gives a
control cost with no terminal penalty. The formulas below do not assume
that an optimal control is attained or that the speed target is reachable.
-/

open Set MeasureTheory SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

namespace Examples.ACC

@[expose] public noncomputable section

/-- Squared speed error in Section 3.3, independent of the distance. -/
def tracking (vd : ℝ) (x : ℝ × ℝ) : ℝ := (x.1 - vd) ^ 2

theorem tracking_zero_iff (vd : ℝ) (x : ℝ × ℝ) :
    tracking vd x = 0 ↔ x.1 = vd := by
  simp [tracking, sub_eq_zero]

theorem tracking_value (vp lo hi vd c : ℝ) (x : ℝ × ℝ) (u : ℝ) :
    (sys vp lo hi).clfValue (tracking vd) c x u =
      2 * (x.1 - vd) * u + c * (x.1 - vd) ^ 2 := by
  unfold clfValue lieF lieG tracking
  rw [fderiv_fun_pow 2 (differentiableAt_fst.sub_const vd), fderiv_sub_const, fderiv_fst]
  simp [sys, two_smul, two_mul]

/-- Along a supplied solution the speed row gives the actual tracking derivative. -/
theorem tracking_deriv {vp lo hi : ℝ} (vd : ℝ) {k : ℝ × ℝ × ℝ → ℝ}
    {x : ℝ → ℝ × ℝ} {T : Set ℝ} {t : ℝ}
    (hx : IsSolutionOn ((sys vp lo hi).closedLoop k) x T) (ht : t ∈ T) :
    HasDerivWithinAt (tracking vd ∘ x) (2 * ((x t).1 - vd) * k (t, x t)) T t := by
  have he := tracking_value vp lo hi vd 0 (x t) (k (t, x t))
  rw [clfValue, zero_mul, add_zero, zero_mul, add_zero] at he
  rw [← he]
  exact hasDerivWithinAt_output hx ht ((differentiableAt_fst.sub_const vd).pow 2)

/-- The required positive quadratic lower bound on the full state fails
at (vd, 1), where the speed error vanishes even though the state is nonzero. -/
theorem not_full_state_clf (vp lo hi vd : ℝ) :
    ¬ (sys vp lo hi).IsCLF (tracking vd) := by
  rintro ⟨c₁, c₂, c₃, h⟩
  have hn : (vd, (1 : ℝ)) ≠ 0 := fun he ↦ one_ne_zero (congrArg Prod.snd he)
  have he := h.lower (vd, 1)
  rw [(tracking_zero_iff vd _).mpr rfl] at he
  exact (mul_pos h.c₁_pos (sq_pos_of_pos (norm_pos_iff.mpr hn))).not_ge he

/-- The finite-horizon objective of Section 3.3. -/
def effort (u : ℝ → ℝ) (a d : ℝ) : ℝ := ∫ t in a..d, u t ^ 2

/-- A measurable control respecting a finite box has integrable squared effort. -/
theorem effort_integrable {u : ℝ → ℝ} {a d lo hi : ℝ} (had : a ≤ d)
    (hu : Measurable u) (hb : ∀ t ∈ Icc a d, u t ∈ Icc lo hi) :
    IntervalIntegrable (fun t ↦ u t ^ 2) volume a d := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le had).mpr
  refine IntegrableOn.of_bound isCompact_Icc.measure_lt_top
    (hu.pow_const 2).aestronglyMeasurable (max (-lo) hi ^ 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hu' := hb t ht
  have ha : |u t| ≤ max (-lo) hi := abs_le.mpr
    ⟨(neg_le.mpr (le_max_left _ _)).trans hu'.1, hu'.2.trans (le_max_right _ _)⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ha 2

theorem effort_nonneg (u : ℝ → ℝ) {a d : ℝ} (had : a ≤ d) : 0 ≤ effort u a d :=
  intervalIntegral.integral_nonneg had fun _ _ ↦ sq_nonneg _

/-- The Section 3.3 objective in the Chapter 2 OCP interface. The target
field is irrelevant because the terminal weight is zero. -/
def effortProblem (vp lo hi δ : ℝ) (x₀ : ℝ × ℝ) (T : ℝ) (hT : 0 < T) :
    OCP (ℝ × ℝ) ℝ Unit where
  sys := sys vp lo hi
  box := InputBox.scalar lo hi
  inputs_eq := Set.ext fun _ ↦ InputBox.mem_scalar.symm
  T := T
  T_pos := hT
  initial := x₀
  target := x₀
  running := fun r ↦ r ^ 2
  increasing := fun _ hx _ hy hxy ↦ (sq_lt_sq₀ hx hy).mpr hxy
  weight := 0
  weight_nonneg := le_rfl
  b := gap δ
  smooth := by
    unfold gap
    exact ContDiff.sub contDiff_snd contDiff_const

variable (vp lo hi δ : ℝ) (x₀ : ℝ × ℝ) (a d : ℝ) (had : a < d)

/-- A translation of the time origin matches the OCP cost domain exactly. -/
theorem effortProblem_integrable_iff (u : ℝ → ℝ) :
    (effortProblem vp lo hi δ x₀ (d - a) (sub_pos.mpr had)).CostIntegrable (fun t ↦ u (a + t)) ↔
      IntervalIntegrable (fun t ↦ u t ^ 2) volume a d := by
  simpa only [OCP.CostIntegrable, effortProblem, Real.norm_eq_abs, sq_abs, sub_self] using
    (IntervalIntegrable.comp_add_left_iff (f := fun t ↦ u t ^ 2) (a := a) (b := d) (c := a))

/-- With the same translation the Chapter 2 objective is J(u) exactly. -/
theorem effortProblem_cost (x : ℝ → ℝ × ℝ) (u : ℝ → ℝ) :
    (effortProblem vp lo hi δ x₀ (d - a) (sub_pos.mpr had)).cost x (fun t ↦ u (a + t)) =
      effort u a d := by
  simp only [OCP.cost, effortProblem, Real.norm_eq_abs, sq_abs, zero_mul, add_zero, effort]
  rw [intervalIntegral.integral_comp_add_left (fun t ↦ u t ^ 2) a, add_zero, add_sub_cancel]

open Filter Topology in
/-- A safe infinite-horizon solution cannot converge to a speed above that
of the lead car. A persistent positive closing speed would exhaust the gap. -/
theorem speed_limit_le_lead {vp lo hi δ a vd : ℝ}
    {k : ℝ × ℝ × ℝ → ℝ} {x : ℝ → ℝ × ℝ}
    (hx : IsSolutionFrom ((sys vp lo hi).closedLoop k) x a)
    (hs : ∀ t ≥ a, δ ≤ (x t).2)
    (hv : Tendsto (fun t ↦ (x t).1) atTop (𝓝 vd)) : vd ≤ vp := by
  by_contra! h
  obtain ⟨m, hpm, hmd⟩ := exists_between h
  obtain ⟨r, hr⟩ := eventually_atTop.mp ((eventually_ge_atTop a).and
    (hv.eventually_const_le hmd))
  let c := m - vp
  have hc : 0 < c := sub_pos.mpr hpm
  let w := fun t ↦ gap δ (x t) + c * t
  let w' := fun t ↦ rel vp (x t) + c
  have hd (t : ℝ) (ht : t ∈ Ici r) : HasDerivWithinAt w (w' t) (Ici r) t := by
    have hg := gap_deriv (δ := δ) (IsSolutionOn.mono (T := Ici a) hx
      (Ici_subset_Ici.mpr (hr r le_rfl).1)) ht
    have he := (hasDerivAt_id' t).const_mul c
    rw [mul_one] at he
    exact hg.add he.hasDerivWithinAt
  have hmono : AntitoneOn w (Ici r) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := w') (convex_Ici r)
      (fun t ht ↦ (hd t ht).continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).mono interior_subset) ?_
    intro t ht
    dsimp only [w', rel, c]
    rw [add_comm, sub_add_sub_cancel, sub_nonpos]
    exact (hr t (interior_subset ht : t ∈ Ici r)).2
  obtain ⟨t, ht, hlt⟩ := ((eventually_ge_atTop r).and (eventually_gt_atTop (w r / c))).exists
  have hg : 0 ≤ gap δ (x t) := sub_nonneg.mpr (hs t (hr t ht).1)
  have hle : c * t ≤ w r :=
    (le_add_of_nonneg_left hg).trans (hmono (self_mem_Ici (a := r)) ht ht)
  exact hle.not_gt ((div_lt_iff₀' hc).mp hlt)

end

end Examples.ACC
