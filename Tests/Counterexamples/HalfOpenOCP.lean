module

import ILeanSafeAutonomyCBF.Feasibility.Forward
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Counterexample 110: a half-open physical feasibility region

For x' = x² + u, every admissible control has u ≥ 0. A positive initial
state z imposes a strict upper bound 1/z on the duration of a closed
solution segment. Zero input realizes every shorter duration.
-/

open Set Filter SafeAutonomyCBF
open scoped Topology

namespace HalfOpenOCP

noncomputable section

def S : ControlAffineSystem ℝ ℝ where
  f z := z ^ 2
  g _ := ContinuousLinearMap.id ℝ ℝ
  inputs := (InputBox.scalar 0 1).inputs
  closed_inputs := (InputBox.scalar 0 1).isClosed_inputs
  drift_lip := by
    have h : ContDiff ℝ 1 (fun z : ℝ ↦ z ^ 2) := contDiff_id.pow 2
    exact h.locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def P : OCP ℝ ℝ Unit where
  sys := S
  box := InputBox.scalar 0 1
  inputs_eq := rfl
  T := 1
  T_pos := zero_lt_one
  initial := 0
  target := 0
  running := id
  increasing := strictMono_id.strictMonoOn _
  weight := 1
  weight_nonneg := zero_le_one
  b := id
  smooth := contDiff_id

def path (z t : ℝ) := z / (1 - z * t)

theorem initial (z : ℝ) : path z 0 = z := by simp [path]

theorem path_inv (z : ℝ) : path z = fun t ↦ z * (1 - z * t)⁻¹ :=
  funext fun _ ↦ div_eq_mul_inv _ _

theorem zero_mem : (0 : ℝ) ∈ S.inputs := InputBox.mem_scalar.mpr ⟨le_rfl, zero_le_one⟩

theorem solution {z : ℝ} {I : Set ℝ} (h : ∀ t ∈ I, z * t < 1) :
    IsSolutionOn (S.closedLoop fun _ ↦ 0) (path z) I := by
  intro t ht
  have hp := sub_pos.mpr (h t ht)
  have hd := ((((hasDerivAt_id' t).const_mul z).const_sub 1).inv hp.ne').const_mul z
  rw [neg_neg, mul_one, div_eq_mul_inv, ← inv_pow] at hd
  change HasDerivWithinAt _ ((path z t) ^ 2 + 0) _ _
  rw [path_inv]
  convert hd.hasDerivWithinAt using 1
  ring

theorem safe {z t : ℝ} (hz : 0 ≤ z) (ht : z * t < 1) : 0 ≤ path z t :=
  div_nonneg hz (sub_pos.mpr ht).le

theorem plan {z : ℝ} (hz : z ∈ Ico (0 : ℝ) 1) :
    ({ P with initial := z } : OCP ℝ ℝ Unit).Feasible (path z) (fun _ ↦ 0) := by
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : z * t < 1 :=
    (mul_le_of_le_one_right hz.1 ht.2).trans_lt hz.2
  exact ⟨⟨initial z, solution hp, fun _ _ ↦ zero_mem⟩, fun t ht ↦ safe hz.1 (hp t ht)⟩

theorem leaves {a t : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioc (0 : ℝ) 1) :
    a < path a t := by
  have hp : 0 < 1 - a * t :=
    sub_pos.mpr ((mul_le_of_le_one_right ha.1.le ht.2).trans_lt ha.2)
  exact (lt_div_iff₀ hp).mpr (mul_lt_of_lt_one_right ha.1 (sub_lt_self _ (mul_pos ha.1 ht.1)))

theorem escape {z : ℝ} (hz : 0 < z) : Tendsto (path z) (𝓝[<] (1 / z)) atTop := by
  have h : Tendsto (fun t ↦ 1 - z * t) (𝓝[<] (1 / z)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hd := ((hasDerivAt_id' (1 / z)).const_mul z).const_sub 1
      have hc := hd.continuousAt.continuousWithinAt (s := Iio (1 / z))
      simpa only [ContinuousWithinAt, mul_div_cancel₀ _ hz.ne', sub_self] using hc
    · exact eventually_mem_nhdsWithin.mono fun t ht ↦
        sub_pos.mpr ((lt_div_iff₀' hz).mp ht)
  rw [path_inv]
  exact h.inv_tendsto_nhdsGT_zero.const_mul_atTop hz

variable {x u : ℝ → ℝ} {d : ℝ}

/-- No safety condition or control differentiability is needed for this bound. -/
theorem deadline (hd : 0 ≤ d) (hz : 0 < x 0)
    (hx : IsSolutionOn (S.closedLoop fun p ↦ u p.1) x (Icc 0 d))
    (hu : ∀ t ∈ Icc 0 d, 0 ≤ u t) :
    d < 1 / x 0 := by
  have dx (t : ℝ) (ht : t ∈ Icc (0 : ℝ) d) :
      HasDerivWithinAt x ((x t) ^ 2 + u t) (Icc 0 d) t := hx t ht
  have mono : MonotoneOn x (Icc 0 d) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t ↦ (x t) ^ 2 + u t) (convex_Icc 0 d)
      (fun t ht ↦ (dx t ht).continuousWithinAt)
      (fun t ht ↦ (dx t (interior_subset ht)).mono interior_subset)
      (fun t ht ↦ add_nonneg (sq_nonneg _) (hu t (interior_subset ht)))
  have pos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) d) : 0 < x t :=
    hz.trans_le (mono (left_mem_Icc.mpr hd) ht ht.1)
  have dy (t : ℝ) (ht : t ∈ Icc (0 : ℝ) d) :
      HasDerivWithinAt (fun s ↦ (x s)⁻¹ + s)
        (-((x t) ^ 2 + u t) / (x t) ^ 2 + 1) (Icc 0 d) t :=
    ((dx t ht).inv (pos t ht).ne').add (hasDerivWithinAt_id t _)
  have anti : AntitoneOn (fun s ↦ (x s)⁻¹ + s) (Icc 0 d) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun t ↦ -((x t) ^ 2 + u t) / (x t) ^ 2 + 1) (convex_Icc 0 d)
      (fun t ht ↦ (dy t ht).continuousWithinAt)
      (fun t ht ↦ (dy t (interior_subset ht)).mono interior_subset) ?_
    intro t ht
    have h := interior_subset ht
    rw [neg_div, neg_add_eq_sub, sub_nonpos]
    exact (le_div_iff₀ (sq_pos_of_pos (pos t h))).mpr (by linarith [hu t h])
  have he := anti (left_mem_Icc.mpr hd) (right_mem_Icc.mpr hd) hd
  rw [one_div]
  simpa only [add_zero] using
    (lt_add_of_pos_left d (inv_pos.mpr (pos d (right_mem_Icc.mpr hd)))).trans_le he

theorem segment_iff (hd : 0 ≤ d) {z : ℝ} (hz : 0 ≤ z) :
    (∃ x u : ℝ → ℝ, IsSolutionOn (S.closedLoop fun p ↦ u p.1) x (Icc 0 d) ∧
      x 0 = z ∧ ∀ t ∈ Icc 0 d, u t ∈ S.inputs ∧ 0 ≤ x t) ↔ z * d < 1 := by
  constructor
  · rintro ⟨x, u, hx, rfl, hp⟩
    rcases hz.eq_or_lt with hz | hz
    · rw [← hz, zero_mul]
      exact zero_lt_one
    · exact (lt_div_iff₀' hz).mp
        (deadline hd hz hx (fun t ht ↦ (InputBox.mem_scalar.mp (hp t ht).1).1))
  · intro h
    have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) d) : z * t < 1 :=
      (mul_le_mul_of_nonneg_left ht.2 hz).trans_lt h
    exact ⟨path z, fun _ ↦ 0, solution hp, initial z,
      fun t ht ↦ ⟨zero_mem, safe hz (hp t ht)⟩⟩

theorem feasible_iff {z : ℝ} : z ∈ P.feasibleStarts ↔ z ∈ Ico (0 : ℝ) 1 := by
  constructor
  · intro h
    have hz : 0 ≤ z := OCP.IsFeasible.initial_safe (P := { P with initial := z }) h
    obtain ⟨x, u, hx⟩ := h
    have hlt := (segment_iff zero_le_one hz).mp ⟨x, u, hx.solution, hx.start,
      fun t ht ↦ ⟨hx.inputs t ht, hx.safe t ht⟩⟩
    exact ⟨hz, by simpa using hlt⟩
  · exact fun hz ↦ ⟨_, _, plan hz⟩

theorem starts : P.feasibleStarts = Ico (0 : ℝ) 1 := Set.ext fun _ ↦ feasible_iff

end
end HalfOpenOCP
