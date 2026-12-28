module

import all Tests.Counterexamples.ForceJumpPath
import Examples.ACCGapTrace
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Short continuations of the ACC switch in counterexample 156

Freeze the disturbances at their terminal values. The new command drives both
vehicles from the synchronized state. At positive speed the signed drag is
locally polynomial, so there are actual solutions on a nontrivial next hold.
-/

open Set Filter SafeAutonomyCBF SafeAutonomyCBF.EventDriven
open SafeAutonomyCBF.EventDriven.Gap Examples.UnknownACC
open scoped Topology

namespace Counterexamples.ForceJump

noncomputable section

abbrev State := ℝ × ℝ

def realF (w : ℝ) (z : State) := plant car (H.s₁ 2) 0 (H.s₃ 2) z w
def nomF (w : ℝ) (z : State) := adaptive estimate 0 0 z w

def post (w : ℝ) (x y : ℝ → State) : Hold :=
  { H with u := w, x := x, y := y, s₁ := fun _ ↦ H.s₁ 2, s₃ := fun _ ↦ H.s₃ 2 }

theorem physical_smooth (w : ℝ) : ContDiffAt ℝ 1 (realF w) (path 2) := by
  let f : State → State := fun z ↦
    (H.s₁ 2 + H.s₃ 2 / car.mass * w - car.movingResistance z.1 / car.mass,
      0 + car.vp - z.1)
  have h : ContDiff ℝ 1 f := by
    unfold f Examples.ACCResistance.Model.movingResistance
    fun_prop
  refine h.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [continuous_fst.continuousAt.eventually
    (lt_mem_nhds (show 0 < (path 2).1 from zero_lt_one))] with z hz
  unfold f realF plant
  rw [car.moving_eq hz]

theorem nominal_smooth (w : ℝ) : ContDiffAt ℝ 1 (nomF w) (path 2) := by
  let f : State → State := fun z ↦
    (0 - estimate.movingResistance z.1 / estimate.mass + w / estimate.mass,
      0 + estimate.vp - z.1)
  have h : ContDiff ℝ 1 f := by
    unfold f Examples.ACCResistance.Model.movingResistance
    fun_prop
  refine h.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [continuous_fst.continuousAt.eventually
    (lt_mem_nhds (show 0 < (path 2).1 from zero_lt_one))] with z hz
  unfold f nomF adaptive
  rw [estimate.moving_eq hz]

def Running (w : ℝ) (x y : ℝ → State) (t : ℝ) : Prop :=
  HasDerivAt x (realF w (x t)) t ∧ HasDerivAt y (nomF w (y t)) t

theorem local_pair (w : ℝ) :
    ∃ x y, x 2 = path 2 ∧ y 2 = path 2 ∧ ∀ᶠ t in 𝓝 2, Running w x y t := by
  obtain ⟨x, hx, a, ha, h₁⟩ :=
    (physical_smooth w).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 2
  obtain ⟨y, hy, b, hb, h₂⟩ :=
    (nominal_smooth w).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 2
  refine ⟨x, y, hx, hy, ?_⟩
  filter_upwards [Ioo_mem_nhds (show 2 - a < (2 : ℝ) by linarith)
    (show (2 : ℝ) < 2 + a by linarith),
    Ioo_mem_nhds (show 2 - b < (2 : ℝ) by linarith)
    (show (2 : ℝ) < 2 + b by linarith)] with t ht ht'
  exact ⟨h₁ t ht, h₂ t ht'⟩

variable {x y : ℝ → State} {w b : ℝ}

theorem solves (hr : ∀ t ∈ Icc 2 b, Running w x y t) : (post w x y).Solves (Icc 2 b) :=
  ⟨fun t ht ↦ (hr t ht).1.hasDerivWithinAt, fun t ht ↦ (hr t ht).2.hasDerivWithinAt,
    fun t _ ↦ hasDerivWithinAt_const t _ 0⟩

theorem post_start (w : ℝ) (hx : x 2 = path 2) (hy : y 2 = path 2) :
    (post w x y).reading 2 = ⟨1, b₀ + 2, 0, (after w).1, (after w).2⟩ := by
  rw [switched]
  norm_num [Hold.reading, post, Hold.q, H, plant, adaptive, hx, hy, path, car,
    nominal, estimate, Examples.ACC.gap, Examples.ACCResistance.Model.resistance, Real.sign_of_pos]
  constructor <;> ring

def signal (w : ℝ) (x y : ℝ → State) (i : Channel) (t : ℝ) :=
  (B (b₀ + 2)).signal ((post w x y).reading t) i

theorem smooth_signals (hx : x 2 = path 2) (hy : y 2 = path 2) (hr : Running w x y 2)
    (i : Channel) : DifferentiableAt ℝ (signal w x y i) 2 := by
  have dx := hr.1.differentiableAt
  have dy := hr.2.differentiableAt
  have rf : DifferentiableAt ℝ (realF w) (x 2) := by
    rw [hx]
    exact (physical_smooth w).differentiableAt one_ne_zero
  have nf : DifferentiableAt ℝ (nomF w) (y 2) := by
    rw [hy]
    exact (nominal_smooth w).differentiableAt one_ne_zero
  cases i with
  | speed => exact dy.fst.sub_const _
  | distance => exact (dy.snd.sub_const _).sub_const _
  | error => exact dx.snd.sub dy.snd
  | rate => exact (dx.fst.const_sub (0 + car.vp)).sub (dy.fst.const_sub (0 + estimate.vp))
  | accel =>
    exact ((rf.comp 2 dx).fst.const_sub 0).sub ((nf.comp 2 dy).fst.const_sub 0)

theorem right_piece {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝 2, P t) :
    ∃ b > (2 : ℝ), ∀ t ∈ Icc 2 b, P t := by
  obtain ⟨r, hr, hm⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨2 + r / 2, by linarith, fun t ht ↦ hm ?_⟩
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
  linarith [ht.2]

/-- The physical and nominal flows continue. Their observed acceleration
difference stays strictly outside the entire recentered box on a right interval. -/
def BadFlow : Prop :=
  ∃ x y b, 2 < b ∧ x 2 = path 2 ∧ y 2 = path 2 ∧ (post 5 x y).Solves (Icc 2 b) ∧
    (∀ t ∈ Icc 2 b, (B (b₀ + 2)).μ < |((post 5 x y).reading t).d|) ∧
    ¬ Nonempty (Guard (B (b₀ + 2)) (post 5 x y).reading (Icc 2 b))

theorem bad_flow : BadFlow := by
  obtain ⟨x, y, hx, hy, hr⟩ := local_pair 5
  have h₀ : (B (b₀ + 2)).μ < |signal 5 x y .accel 2| := by
    rw [signal, post_start _ hx hy]
    exact failure.2
  have hc := (smooth_signals hx hy hr.self_of_nhds .accel).continuousAt.abs
  obtain ⟨b, hb, h⟩ := right_piece (hr.and (hc.eventually (lt_mem_nhds h₀)))
  refine ⟨x, y, b, hb, hx, hy, solves (fun t ht ↦ (h t ht).1), fun t ht ↦ (h t ht).2, ?_⟩
  rintro ⟨g⟩
  exact h₀.not_ge (g.contains (left_mem_Icc.mpr hb.le)).2.2.2.2

/-- One sample at the actual reset suffices on a short interval. The
age bound and five growth rates may depend on the chosen force. -/
def GoodFlow (w : ℝ) : Prop :=
  ∃ x y b, 2 < b ∧ x 2 = path 2 ∧ y 2 = path 2 ∧ (post w x y).Solves (Icc 2 b) ∧
    (∃ g : Guard (B (b₀ + 2)) (post w x y).reading (Icc 2 b),
      g.samples = {2} ∧ g.δ = b - 2 ∧ ∀ i, g.noise i = 0) ∧
    ∀ t ∈ Icc 2 b, car.l₀ ≤ (x t).2 ∧
      0 ≤ (post w x y).q t + Examples.ACC.gap car.l₀ (x t)

theorem start_signal (hx : x 2 = path 2) (hy : y 2 = path 2)
    (hw : 2 < w ∧ w < 4) (i : Channel) :
    |signal w x y i 2| < (B (b₀ + 2)).radius i := by
  rw [signal, post_start _ hx hy]
  have h := (restart_iff w).mpr hw
  cases i with
  | rate => exact h.1
  | accel => exact h.2
  | _ => norm_num [Box.signal, B, Box.radius]

theorem good_flow (hw : 2 < w ∧ w < 4) : GoodFlow w := by
  obtain ⟨x, y, hx, hy, hr⟩ := local_pair w
  have hc := smooth_signals hx hy hr.self_of_nhds
  choose L hL hvar using fun i ↦ Asymptotics.isBigO_iff'.mp (hc i).isBigO_sub
  have hb (i : Channel) : ∀ᶠ t in 𝓝 (2 : ℝ),
      |signal w x y i t - signal w x y i 2| ≤ L i * |t - 2| ∧
      |signal w x y i 2| + L i * (t - 2) < (B (b₀ + 2)).radius i := by
    have cont : ContinuousAt (fun t : ℝ ↦ |signal w x y i 2| + L i * (t - 2)) 2 := by
      fun_prop
    have hi := cont.eventually (gt_mem_nhds (show
      |signal w x y i 2| + L i * (2 - 2) < (B (b₀ + 2)).radius i by
        simpa using start_signal hx hy hw i))
    simpa only [Real.norm_eq_abs] using (hvar i).and hi
  have hall : ∀ᶠ t in 𝓝 (2 : ℝ), ∀ i, |signal w x y i t - signal w x y i 2| ≤
      L i * |t - 2| ∧ |signal w x y i 2| + L i * (t - 2) < (B (b₀ + 2)).radius i := by
    filter_upwards [hb .speed, hb .distance, hb .error, hb .rate, hb .accel]
      with t h₁ h₂ h₃ h₄ h₅
    exact fun i ↦ by cases i <;> assumption
  obtain ⟨b, hb', h⟩ := right_piece (hr.and hall)
  have run' := solves (w := w) (x := x) (y := y) (b := b) (fun t ht ↦ (h t ht).1)
  let g : Guard (B (b₀ + 2)) (post w x y).reading (Icc 2 b) := {
    samples := {2}
    δ := b - 2
    measured := fun t i ↦ signal w x y i t
    noise := fun _ ↦ 0
    L := L
    growth := fun i ↦ (hL i).le
    cover := fun t ht ↦ ⟨2, rfl, left_mem_Icc.mpr hb'.le, ht.1, sub_le_sub_right ht.2 _⟩
    sensor := fun _ _ _ _ ↦ by simp [signal]
    change := by
      intro s hs _ t ht _ _ i
      obtain rfl : s = 2 := hs
      have e := ((h t ht).2 i).1
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1)] at e
      exact e
    buffer := by
      intro s hs _ i
      obtain rfl : s = 2 := hs
      rw [add_zero]
      exact ((h b (right_mem_Icc.mpr hb'.le)).2 i).2.le
  }
  refine ⟨x, y, b, hb', hx, hy, run', ⟨g, rfl, rfl, fun _ ↦ rfl⟩, ?_⟩
  refine (run'.safe_hold (Q := Q (b₀ + 2)) rfl ?_ ?_ g ?_ ?_ ?_).2
  · norm_num [Q, post, H, car, Examples.ACCResistance.Model.lower]
  · norm_num [Q, post, H, car, Examples.ACCResistance.Model.upper]
  · rw [hard₂]
    change w ∈ Icc (-10 : ℝ) 5
    exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
  · norm_num [post, H, hx, path, b₀, car]
  · norm_num [post, Hold.q, H, hx, path, b₀, car, Examples.ACC.gap]

structure FlowEvidence : Prop where
  outside : BadFlow
  accepted : ∀ w, 2 < w ∧ w < 4 → GoodFlow w
  retained : GoodFlow 3
  limited : GoodFlow (7/2)
  conservative : GoodFlow (13/4)

theorem flowEvidence : FlowEvidence :=
  ⟨bad_flow, fun _ hw ↦ good_flow hw, good_flow (by norm_num), good_flow (by norm_num),
    good_flow (by norm_num)⟩

end

end Counterexamples.ForceJump
