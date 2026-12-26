module

import Examples.PACBFSaturation
import ILeanSafeAutonomyCBF.Foundations.Nonnegative
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 135: resolving the smaller-target QP

A minimizer at each state of a previously held trajectory does not make
that trajectory a solution driven by those new controls. We check the
optimal closed loop separately, including existence on a positive interval.
-/

open Set Filter SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.PACBF
open scoped Topology

namespace PACBFSaturation

noncomputable section

/-- A run executing an actual minimizer at every time on the closed segment. -/
structure Resolves (T : ℝ) (z : ℝ → State) (w : ℝ → Cmd) : Prop where
  initial : z 0 = start
  solution : IsSolutionOn ((joint S A).closedLoop (fun p ↦ (w p.1).1)) z (Icc 0 T)
  optimal : ∀ t ∈ Icc 0 T, (point (1 / 2) t (z t)).IsOptimal (w t)

/-- Moving u to 1/4 and reducing r by the same amount strictly improves
every feasible command with u < 1/4 in this region. -/
theorem quarter_le {s : State} {d : Cmd} {t : ℝ}
    (hx : s.1.1 ≤ 1) (hy : 0 ≤ s.1.2) (hd : (point (1 / 2) t s).IsOptimal d) :
    1 / 4 ≤ d.1.1 := by
  by_contra! hu
  obtain ⟨_, hr, hv⟩ := (feasible _ _ _ _).mp hd.1
  have hl : 1 ≤ d.1.1 + d.2.1 := by
    linarith [mul_le_mul_of_nonneg_left hx hr]
  have hf : (point (1 / 2) t s).Feasible (cmd (1 / 4) (d.2.1 + d.1.1 - 1 / 4)) := by
    rw [feasible]
    simp only [cmd, mem_Icc]
    refine ⟨by norm_num, by linarith, ?_⟩
    linarith [mul_nonneg (sub_nonneg.mpr hu.le) (sub_nonneg.mpr hx)]
  have hcost := hd.2 _ hf
  rw [cost, cost] at hcost
  simp only [cmd] at hcost
  linarith [mul_pos (sub_pos.mpr hu) (show 0 < d.2.1 - 3 / 4 by linarith)]

namespace Resolves

variable {T : ℝ} {z : ℝ → State} {w : ℝ → Cmd} (h : Resolves T z w)
include h

private theorem dx (t : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s ↦ (z s).1.1) (-1 - 2 * (z t).1.2 + (w t).1.1) (Icc 0 T) t := by
  have e := (hasFDerivAt_fst (𝕜 := ℝ) (p := z t)).fst.comp_hasDerivWithinAt t
    (h.solution t ht)
  simpa [closedLoop, joint, augment, S, A] using! e

private theorem dy (t : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s ↦ (z s).1.2) (-1 + 5 * (w t).1.1) (Icc 0 T) t := by
  have e := (hasFDerivAt_fst (𝕜 := ℝ) (p := z t)).snd.comp_hasDerivWithinAt t
    (h.solution t ht)
  simpa [closedLoop, joint, augment, S, A] using! e

private theorem x_bound {t : ℝ} (ht : t ∈ Icc 0 T) (hy : ∀ s ∈ Icc 0 t, 0 ≤ (z s).1.2) :
    (z t).1.1 ≤ 1 := by
  have sub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  apply sub_nonneg.mp
  refine nonneg_of_deriv_nonneg_of_neg_on (y := fun s ↦ 1 - (z s).1.1)
    (dy := fun s ↦ -(-1 - 2 * (z s).1.2 + (w s).1.1))
    (by simp [h.initial, start]) (fun s hs ↦ ((h.dx s (sub hs)).mono sub).const_sub 1)
    (fun s hs _ ↦ ?_) t (right_mem_Icc.mpr ht.1)
  have hu := ((feasible _ _ _ _).mp (h.optimal s (sub hs)).1).1.2
  linarith [hy s hs]

/-- Continuous induction uses the entire prefix of nonnegative y to bound x.
At its right endpoint y' ≥ 1/4, so the prefix can be extended. -/
theorem y_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ (z t).1.2 := by
  let Y := fun s ↦ (z s).1.2
  have hc : ContinuousOn Y (Icc 0 T) := fun t ht ↦ (h.dy t ht).continuousWithinAt
  have hcl : IsClosed ({t | 0 ≤ Y t} ∩ Icc 0 T) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_le continuousOn_const hc
  suffices Icc 0 T ⊆ {t | 0 ≤ Y t} from fun _ ht ↦ this ht
  refine hcl.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset (by simp [Y, h.initial, start]) ?_
  intro t ht hprev
  have ht' := Ico_subset_Icc_self ht
  have hyt : 0 ≤ Y t := hprev (right_mem_Icc.mpr ht.1)
  have hxt := h.x_bound ht' (fun _ hs ↦ hprev hs)
  have hp : 0 < -1 + 5 * (w t).1.1 := by
    linarith [quarter_le hxt hyt (h.optimal t ht')]
  have hd := ((h.dy t ht').mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)).mono
    Ioi_subset_Ici_self
  have hs : Tendsto (slope Y t) (𝓝[>] t) (𝓝 (-1 + 5 * (w t).1.1)) :=
    (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mp hd
  filter_upwards [hs (Ioi_mem_nhds hp), self_mem_nhdsWithin] with s hsl hst
  exact hyt.trans ((slope_pos_iff_of_le (le_of_lt hst)).mp hsl).le

theorem bounds (t : ℝ) (ht : t ∈ Icc 0 T) :
    t / 4 ≤ (z t).1.2 ∧ (z t).1.1 ≤ 1 - t ^ 2 / 4 := by
  have hu (s : ℝ) (hs : s ∈ Icc 0 T) : 1 / 4 ≤ (w s).1.1 :=
    quarter_le (h.x_bound hs (fun r hr ↦ h.y_nonneg r (Icc_subset_Icc le_rfl hs.2 hr)))
      (h.y_nonneg s hs) (h.optimal s hs)
  have hy : ∀ s ∈ Icc 0 T, 0 ≤ (z s).1.2 - (1 / 4) * s := by
    refine nonneg_of_deriv_nonneg_of_neg_on (dy := fun s ↦ -1 + 5 * (w s).1.1 - (1 / 4) * 1)
      (by simp [h.initial, start]) (fun s hs ↦ (h.dy s hs).sub
        ((hasDerivAt_id' s).const_mul (1 / 4)).hasDerivWithinAt) (fun s hs _ ↦ ?_)
    linarith [hu s hs]
  have hx : ∀ s ∈ Icc 0 T, 0 ≤ 1 - (1 / 4) * s ^ 2 - (z s).1.1 := by
    refine nonneg_of_deriv_nonneg_of_neg_on (dy := fun s ↦
      -((1 / 4) * ((2 : ℝ) * s ^ (2 - 1 : ℕ) * 1)) - (-1 - 2 * (z s).1.2 + (w s).1.1))
      (by simp [h.initial, start]) (fun s hs ↦
        ((((hasDerivAt_id' s).pow 2).const_mul (1 / 4)).const_sub 1).hasDerivWithinAt.sub
          (h.dx s hs)) (fun s hs _ ↦ ?_)
    norm_num
    linarith [hy s hs, ((feasible _ _ _ _).mp (h.optimal s hs).1).1.2]
  constructor <;> linarith [hy t ht, hx t ht]

/-- A bound on the length of any continuously reoptimized closed run,
not a claim about its exact maximal lifetime. -/
theorem duration_lt_two : T < 2 := by
  by_contra! hT
  have ht : (2 : ℝ) ∈ Icc 0 T := ⟨by norm_num, hT⟩
  obtain ⟨hy, hx⟩ := h.bounds 2 ht
  obtain ⟨hu, hr, hv⟩ := (feasible _ _ _ _).mp (h.optimal 2 ht).1
  linarith [hu.2, mul_nonpos_of_nonneg_of_nonpos hr (show (z 2).1.1 ≤ 0 by linarith)]

end Resolves

section Frozen

/-- The unconstrained projection multiplier, before the upper bound on u. -/
def raw (s : State) : ℝ := (1 + 2 * s.1.2 - s.1.1 / 2) / (1 + s.1.1 ^ 2)

/-- The first-order inequality is certified both in the interior and at u=1. -/
private theorem projection (s : State) (t u L : ℝ) (hx : 0 ≤ s.1.1) (hL : 0 ≤ L)
    (hu : u ∈ Icc 0 1) (hclip : u = L ∨ u = 1 ∧ 1 ≤ L)
    (he : -1 - 2 * s.1.2 + u + (1 / 2 + L * s.1.1) * s.1.1 = 0) :
    (point (1 / 2) t s).IsOptimal (cmd u (1 / 2 + L * s.1.1)) ∧
      ∀ d : Cmd, (point (1 / 2) t s).IsOptimal d → d = cmd u (1 / 2 + L * s.1.1) := by
  let r := 1 / 2 + L * s.1.1
  have hf : (point (1 / 2) t s).Feasible (cmd u r) :=
    (feasible _ _ _ _).mpr ⟨hu, add_nonneg (by norm_num) (mul_nonneg hL hx), he.ge⟩
  have gap (d : Cmd) (hd : (point (1 / 2) t s).Feasible d) :
      ((d.1.1 - u) ^ 2 + (d.2.1 - r) ^ 2) / 2 ≤
        (point (1 / 2) t s).cost d - (point (1 / 2) t s).cost (cmd u r) := by
    obtain ⟨hbox, _, hv⟩ := (feasible _ _ _ _).mp hd
    have hc : 0 ≤ (u - L) * (d.1.1 - u) := by
      rcases hclip with h | ⟨h, hh⟩
      · simp [h]
      · rw [h]
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hh) (sub_nonpos.mpr hbox.2)
    rw [cost, cost]
    dsimp only [cmd, r]
    linarith [mul_nonneg hL hv, congrArg (fun a ↦ L * a) he]
  refine ⟨⟨hf, fun d hd ↦ sub_nonneg.mp (le_trans (by positivity) (gap d hd))⟩, ?_⟩
  intro d hd
  have h := (gap d hd.1).trans (sub_nonpos.mpr (hd.2 _ hf))
  have ha := sq_nonneg (d.1.1 - u)
  have hb := sq_nonneg (d.2.1 - r)
  refine Prod.ext (Prod.ext ?_ (Subsingleton.elim _ _))
    (Prod.ext ?_ (Subsingleton.elim _ _))
  · change d.1.1 = u
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  · change d.2.1 = r
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))

theorem interior_projection (s : State) (t : ℝ) (hx : 0 ≤ s.1.1) (hr : raw s ∈ Icc 0 1) :
    (point (1 / 2) t s).IsOptimal (cmd (raw s) (1 / 2 + raw s * s.1.1)) ∧
      ∀ d : Cmd, (point (1 / 2) t s).IsOptimal d →
        d = cmd (raw s) (1 / 2 + raw s * s.1.1) := by
  apply projection s t _ _ hx hr.1 hr (.inl rfl)
  have hp : 0 < 1 + s.1.1 ^ 2 := by positivity
  have h : raw s * (1 + s.1.1 ^ 2) = 1 + 2 * s.1.2 - s.1.1 / 2 :=
    div_mul_cancel₀ _ hp.ne'
  linarith

/-- Re-solving at any state reached *by the old hold* before one second
gives a unique optimizer. This is a family of frozen problems only. -/
theorem frozen_unique {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    ∃! d : Cmd, (point (1 / 2) t (path (1 / 4) t)).IsOptimal d := by
  let s := path (1 / 4) t
  have hex : s.1.1 = (1 - t) * (1 + t / 4) := by simp only [s, path]; ring
  have hx : 0 < s.1.1 := by
    rw [hex]
    exact mul_pos (sub_pos.mpr ht.2) (by linarith [ht.1])
  have hr : 0 ≤ raw s := by
    refine div_nonneg ?_ (by positivity)
    simp only [s, path]
    linarith [ht.1, sq_nonneg t]
  by_cases hb : raw s ≤ 1
  · obtain ⟨ho, hu⟩ := interior_projection s t hx.le ⟨hr, hb⟩
    exact ⟨_, ho, hu⟩
  · let L := (2 * s.1.2 - s.1.1 / 2) / s.1.1 ^ 2
    have hp : 0 < s.1.1 ^ 2 := by positivity
    have he : L * s.1.1 ^ 2 = 2 * s.1.2 - s.1.1 / 2 := div_mul_cancel₀ _ hp.ne'
    have hl : 1 ≤ L := by
      apply (le_div_iff₀ hp).mpr
      linarith [(lt_div_iff₀ (show 0 < 1 + s.1.1 ^ 2 by positivity)).mp (lt_of_not_ge hb)]
    obtain ⟨ho, hu⟩ := projection s t 1 L hx.le (zero_le_one.trans hl)
      ⟨zero_le_one, le_rfl⟩ (.inr ⟨rfl, hl⟩) (by linarith)
    exact ⟨_, ho, hu⟩

theorem frozen_different {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ d : Cmd, (point (1 / 2) t (path (1 / 4) t)).IsOptimal d ∧ d ≠ cmd (1 / 4) (3 / 4) := by
  obtain ⟨d, hd, _⟩ := frozen_unique (Ioo_subset_Ico_self ht)
  exact ⟨d, hd, fun he ↦ small_negative ht.1 (he ▸ hd.1)⟩

end Frozen

section Feedback

private def projected (s : State) : Cmd := cmd (raw s) (1 / 2 + raw s * s.1.1)

/-- Use the smooth interior feedback near the common start. No optimality
is assumed before constructing the actual trajectory. -/
theorem local_resolve :
    ∃ T > (0 : ℝ), ∃ z : ℝ → State, ∃ w : ℝ → Cmd, Resolves T z w ∧
      ∀ t ∈ Icc 0 T, 0 < (z t).1.1 ∧ 0 < (w t).1.1 ∧ (w t).1.1 < 1 ∧
        ∀ d : Cmd, (point (1 / 2) t (z t)).IsOptimal d → d = w t := by
  let F := fun s : State ↦ ((-1 - 2 * s.1.2 + raw s, -1 + 5 * raw s), (0 : EmptyBlock))
  have he (s : State) : 1 + s.1.1 ^ 2 ≠ 0 := by positivity
  have hr : ContDiff ℝ 1 raw := by
    unfold raw
    fun_prop (disch := exact he _)
  have hf : ContDiffAt ℝ 1 F start := by
    unfold F
    fun_prop
  obtain ⟨z, hz, ε, hε, hd⟩ :=
    hf.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have h₀ : (0 : ℝ) ∈ Ioo (0 - ε) (0 + ε) := by simp [hε]
  have hc := (hd 0 h₀).continuousAt
  have hp : {t | 0 < (z t).1.1} ∈ 𝓝 0 :=
    hc.fst.fst (Ioi_mem_nhds (show 0 < (z 0).1.1 by simp [hz, start]))
  have hs : raw (z 0) ∈ Ioo 0 1 := by norm_num [raw, hz, start, mem_Ioo]
  have hu : {t | raw (z t) ∈ Ioo 0 1} ∈ 𝓝 0 :=
    (hr.continuous.continuousAt.comp hc) (Ioo_mem_nhds hs.1 hs.2)
  obtain ⟨T, hT, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (mem_nhdsWithin_of_mem_nhds (inter_mem (Ioo_mem_nhds h₀.1 h₀.2) (inter_mem hp hu)))
  have hopt (t : ℝ) (ht : t ∈ Icc 0 T) :=
    interior_projection (z t) t (le_of_lt (hsub ht).2.1) (Ioo_subset_Icc_self (hsub ht).2.2)
  refine ⟨T, hT, z, fun t ↦ projected (z t), ⟨hz, ?_, fun t ht ↦ (hopt t ht).1⟩, ?_⟩
  · intro t ht
    simpa [closedLoop, joint, augment, S, A, projected, cmd, F] using!
      (hd t (hsub ht).1).hasDerivWithinAt (s := Icc 0 T)
  · intro t ht
    obtain ⟨hx, hl, hu'⟩ := (hsub ht).2
    exact ⟨hx, hl, hu', (hopt t ht).2⟩

/-- A competing input u=1 gives strictly positive residual at *both*
initial choices of r, even if only the frozen box is used. -/
theorem not_sup_at_start (q u r : ℝ) (hr : 0 < r)
    {B : Set (ℝ × EmptyBlock)} (hb : (point q 0 start).domain ⊆ B) :
    ¬ (point q 0 start).SupActive B 0 (cmd u r) := by
  intro hs
  have hf : (point q 0 start).Feasible (cmd 1 r) := by
    rw [feasible]
    norm_num [cmd, start, mem_Icc]
    exact hr.le
  have h := (((point q 0 start).supActive_iff hb 0 _).mp hs).2 (cmd 1 r).1 (hb hf.1)
  change (point q 0 start).offset (cmd 1 r).1 + (cmd 1 r).2.1 *
    (point q 0 start).slope ≤ 0 at h
  rw [residual] at h
  norm_num [cmd, start] at h
  exact hr.not_ge h

/-- The smaller target still has an all-time feasible execution if pointwise
optimality is dropped. It has exactly the same hard rows on the larger run. -/
theorem smaller_feasible_forever :
    path 0 0 = start ∧
    IsSolutionFrom ((joint S A).closedLoop (fun _ ↦ (cmd 0 1).1)) (path 0) 0 ∧
    ∀ t ≥ 0, (point (1 / 2) t (path 0 t)).Feasible (cmd 0 1) ∧
      3 / 4 ≤ D.b (path 0 t).1 := by
  refine ⟨path_zero 0, ?_, fun t ht ↦ ⟨?_, large_safe t⟩⟩
  · simpa using solution 0
  · exact (feasible _ _ _ _).mpr ((feasible _ _ _ _).mp (large_optimal t ht).1)

end Feedback

end

end PACBFSaturation
