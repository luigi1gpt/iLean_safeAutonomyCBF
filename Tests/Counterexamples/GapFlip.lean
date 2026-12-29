module

import Examples.UnknownACC
import ILeanSafeAutonomyCBF.EventDriven.GapJump
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexample 166: identical uniform marginals with a failed ACC layer transfer

One draw is shared over time. The right-continuous sign flip changes the
gap rate at a fixed switching state. The failure event concerns transfer
of the first layer at that state, with no claim about a collision or
the probability of reaching that state in a closed-loop experiment.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology
open Examples.ACC (gap)
open SafeAutonomyCBF Examples.ACCResistance Examples.UnknownACC SafeAutonomyCBF.ModelMatching
open scoped ENNReal

namespace Counterexamples.GapFlip

noncomputable section

def support : Set ℝ := Icc (-2) 2

/-- One sample u, drawn from normalized Lebesgue measure on [-2,2]. -/
def law : Measure ℝ := cond volume support

theorem uniform_id : pdf.IsUniform id support law :=
  ⟨measurable_id.aemeasurable, Measure.map_id⟩

theorem probability : IsProbabilityMeasure law := by
  apply uniform_id.isProbabilityMeasure <;> norm_num [support, Real.volume_Icc]

theorem uniform_neg : pdf.IsUniform (fun u : ℝ ↦ -u) support law := by
  have h : (fun u : ℝ ↦ -u) ⁻¹' support = support := by
    ext u
    simp only [support, mem_preimage, mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith
  refine ⟨measurable_neg.aemeasurable, ?_⟩
  have hm := Measure.restrict_map (μ := (volume : Measure ℝ)) measurable_neg
    (show MeasurableSet support from measurableSet_Icc)
  rw [h, Measure.map_neg_eq_self (volume : Measure ℝ)] at hm
  unfold law ProbabilityTheory.cond
  rw [Measure.map_smul _ measurable_neg.aemeasurable, ← hm]

def σ₂ (s t u : ℝ) : ℝ := if t < s then u else -u

/-- For every fixed time, including the switch, the distribution is unchanged. -/
theorem uniform_time (s t : ℝ) : pdf.IsUniform (σ₂ s t) support law := by
  by_cases h : t < s
  · rw [show σ₂ s t = id by funext u; simp [σ₂, h]]
    exact uniform_id
  · rw [show σ₂ s t = (fun u ↦ -u) by funext u; simp [σ₂, h]]
    exact uniform_neg

theorem bounded (s : ℝ) : ∀ᵐ u ∂law, ∀ t, |σ₂ s t u| ≤ 2 := by
  refine ae_cond_of_forall_mem (show MeasurableSet support from measurableSet_Icc) ?_
  intro u hu t
  simp only [σ₂, apply_ite abs, abs_neg, ite_self]
  exact abs_le.mpr hu

/-- The left limit uses the old draw. The value at the switch uses its negative. -/
theorem sides (s u : ℝ) :
    Tendsto (fun t ↦ σ₂ s t u) (𝓝[<] s) (𝓝 u) ∧ σ₂ s s u = -u := by
  refine ⟨tendsto_const_nhds.congr' ?_, by simp [σ₂]⟩
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  exact (ite_eq_left (show t < s from ht)).symm

theorem discontinuous (s u : ℝ) (hu : u ≠ 0) :
    ¬ ContinuousAt (fun t ↦ σ₂ s t u) s := by
  intro h
  have he := tendsto_nhds_unique (sides s u).1 (h.continuousWithinAt (s := Iio s))
  change u = σ₂ s s u at he
  rw [(sides s u).2] at he
  exact hu (by linarith)

def failure : Set ℝ := {u | 0 ≤ u + 1 ∧ -u + 1 < 0}

theorem failure_eq : failure = Ioi 1 := by
  ext u
  simp only [failure, mem_ofPred_eq, mem_Ioi]
  constructor
  · intro h
    linarith
  · intro h
    constructor <;> linarith

theorem one_quarter : law failure = 1 / 4 := by
  have inter : support ∩ Ioi 1 = Ioc 1 2 := by
    ext u
    simp only [support, mem_inter_iff, mem_Icc, mem_Ioi, mem_Ioc]
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨by linarith [h.1], h.2⟩, h.1⟩⟩
  rw [failure_eq, show Ioi (1 : ℝ) = id ⁻¹' Ioi 1 from rfl,
    uniform_id.measure_preimage measurableSet_Ioi, inter]
  norm_num [support, Real.volume_Ioc, Real.volume_Icc]

/-- A constant-speed plant. The held force exactly balances the drag at 1. -/
def car : Model where
  mass := 1
  vp := 1
  l₀ := 1
  gravity := 10
  cd := 1
  ca := 1
  f₀ := 1
  f₁ := 1
  f₂ := 1
  mass_pos := by norm_num
  lead_nonneg := by norm_num
  distance_pos := by norm_num
  gravity_pos := by norm_num
  cd_pos := by norm_num
  ca_pos := by norm_num
  coulomb_pos := by norm_num
  viscous_pos := by norm_num
  drag_pos := by norm_num

theorem admissible : (3 : ℝ) ∈ (model car 0 0).inputs := by
  rw [force]
  norm_num [car]

/-- Smooth extension of either one-sided trace to the switching time s.
The old side uses the left limit, not the post-switch value of σ₂. -/
def side (s r t : ℝ) : ℝ × ℝ := (1, 2 + (t - s) * r)

theorem side_run (s r : ℝ) (T : Set ℝ) :
    IsSolutionOn (fun p ↦ plant car 0 r 1 p.2 3) (side s r) T := by
  intro t _
  have h : plant car 0 r 1 (side s r t) 3 = (0, r) := by
    norm_num [plant, side, car, Model.resistance, Real.sign_of_pos]
  change HasDerivWithinAt _ (plant car 0 r 1 (side s r t) 3) _ _
  rw [h]
  have hz := ((((hasDerivAt_id' t).sub_const s).mul_const r).const_add 2)
  rw [one_mul] at hz
  exact ((hasDerivAt_const t (1 : ℝ)).prodMk hz).hasDerivWithinAt

theorem gap_bound {s t r : ℝ} (ht : |t - s| ≤ 1 / 4) (hr : |r| ≤ 2) :
    1 / 2 ≤ gap car.l₀ (side s r t) := by
  have h := mul_le_mul ht hr (abs_nonneg r) (by norm_num)
  rw [← abs_mul] at h
  change 1 / 2 ≤ 2 + (t - s) * r - 1
  linarith [neg_le_abs ((t - s) * r)]

def q (s r t : ℝ) := rate (plant car 0 r 1) (gap car.l₀) (side s r t) 3

theorem q_eq (s r t : ℝ) : q s r t = r := by
  unfold q
  rw [plant_gap]
  exact add_sub_cancel_right r 1

def ψ (s r t : ℝ) := q s r t + gap car.l₀ (side s r t)

theorem layer (s r : ℝ) : ψ s r s = r + 1 := by
  unfold ψ
  rw [q_eq]
  norm_num [gap, side, car]

theorem physical_failure (s : ℝ) :
    {u | 0 ≤ ψ s u s ∧ ψ s (σ₂ s s u) s < 0} = failure := by
  ext u
  simp only [mem_ofPred_eq, failure, layer, (sides s u).2]

theorem threshold (s : ℝ) :
    ψ s 1 s = 2 ∧ ψ s (-1) s = 0 ∧ (1 : ℝ) ∉ failure ∧
    ψ s (3 / 2) s = 5 / 2 ∧ ψ s (-(3 / 2)) s = -(1 / 2) := by
  norm_num [layer, failure_eq]

theorem incompatible {u : ℝ} (hu : u ≠ 0) (s : ℝ) :
    ¬ ∃ v : ℝ → ℝ, EqOn v (q s u) (Icc (s - 1 / 4) s) ∧
      EqOn v (q s (-u)) (Icc s (s + 1 / 4)) := by
  rintro ⟨v, h₁, h₂⟩
  have he := (h₁ (right_mem_Icc.mpr (by linarith))).symm.trans
    (h₂ (left_mem_Icc.mpr (by linarith)))
  rw [q_eq, q_eq] at he
  exact hu (by linarith)

theorem jump (s u : ℝ) : q s (-u) s = q s u s + (-2 * u) := by
  rw [q_eq, q_eq]
  ring

/-- The exact reset condition for this family includes equality at u = 1. -/
theorem restart_iff (s u : ℝ) : 0 ≤ ψ s (-u) s ↔ u ≤ 1 := by
  have h := EventDriven.Gap.layer_jump_iff (b := 1) (jump s u)
  rw [layer, ← q_eq s (-u) s, h, q_eq]
  constructor <;> intro h' <;> linarith

/-- Both sides are genuine local solutions with positive gap. The
pre-switch layer is strictly positive on the entire old segment for
every sample that fails the transfer. -/
theorem local_run (s u : ℝ) (hu : u ∈ support) (hf : u ∈ failure) :
    (3 : ℝ) ∈ (model car 0 0).inputs ∧
    IsSolutionOn (fun p ↦ plant car 0 u 1 p.2 3) (side s u) (Icc (s - 1 / 4) s) ∧
    IsSolutionOn (fun p ↦ plant car 0 (-u) 1 p.2 3) (side s (-u)) (Icc s (s + 1 / 4)) ∧
    side s u s = side s (-u) s ∧
    (∀ t ∈ Icc (s - 1 / 4) s, 1 / 2 ≤ gap car.l₀ (side s u t) ∧ 0 < ψ s u t) ∧
    (∀ t ∈ Icc s (s + 1 / 4), 1 / 2 ≤ gap car.l₀ (side s (-u) t)) ∧
    ψ s (-u) s < 0 := by
  have hb : |u| ≤ 2 := abs_le.mpr hu
  rw [failure_eq, mem_Ioi] at hf
  refine ⟨admissible, side_run s u _, side_run s (-u) _, by simp [side], ?_, ?_, ?_⟩
  · intro t ht
    have h := gap_bound (s := s) (t := t) (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]) hb
    refine ⟨h, ?_⟩
    rw [ψ, q_eq]
    linarith
  · intro t ht
    exact gap_bound (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]) (by rwa [abs_neg])
  · exact lt_of_not_ge (mt (restart_iff s u).mp hf.not_ge)

/-- Unconditional probability of the local transfer failure for a
single shared draw. This is not a conditional probability given that
the incoming layer is safe. -/
theorem counterexample166 (s : ℝ) :
    IsProbabilityMeasure law ∧
    (∀ t, pdf.IsUniform (σ₂ s t) support law) ∧
    (∀ᵐ u ∂law, ∀ t, |σ₂ s t u| ≤ 2) ∧
    (∀ u, Tendsto (fun t ↦ σ₂ s t u) (𝓝[<] s) (𝓝 u) ∧ σ₂ s s u = -u) ∧
    (∀ u, u ≠ 0 → ¬ ContinuousAt (fun t ↦ σ₂ s t u) s) ∧
    (∀ u, q s (-u) s = q s u s + (-2 * u)) ∧
    {u | 0 ≤ ψ s u s ∧ ψ s (σ₂ s s u) s < 0} = Ioi 1 ∧
    law {u | 0 ≤ ψ s u s ∧ ψ s (σ₂ s s u) s < 0} = 1 / 4 :=
  ⟨probability, uniform_time s, bounded s, sides s, discontinuous s, jump s,
    (physical_failure s).trans failure_eq, by rw [physical_failure, one_quarter]⟩

/-- Restricting to samples with a nonnegative incoming layer removes
the bottom quarter of the original support. -/
theorem incoming_eq (s : ℝ) : {u | 0 ≤ ψ s u s} = Ici (-1) := by
  ext u
  simp only [mem_ofPred_eq, layer, mem_Ici]
  constructor <;> intro h <;> linarith

theorem three_quarters (s : ℝ) : law {u | 0 ≤ ψ s u s} = 3 / 4 := by
  have inter : support ∩ Ici (-1) = Icc (-1) 2 := by
    ext u
    simp only [support, mem_inter_iff, mem_Icc, mem_Ici]
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨by linarith [h.1], h.2⟩, h.1⟩⟩
  rw [incoming_eq, show Ici (-1 : ℝ) = id ⁻¹' Ici (-1) from rfl,
    uniform_id.measure_preimage measurableSet_Ici, inter]
  norm_num [support, Real.volume_Icc]

/-- The numerator is the same joint failure event as in counterexample
166, but the probability space is now conditioned on the incoming layer. -/
theorem conditional_failure (s : ℝ) :
    ProbabilityTheory.cond law {u | 0 ≤ ψ s u s} {u | ψ s (σ₂ s s u) s < 0} = 1 / 3 := by
  have hm : MeasurableSet {u | 0 ≤ ψ s u s} := by rw [incoming_eq]; exact measurableSet_Ici
  rw [ProbabilityTheory.cond_apply hm, three_quarters]
  change (3 / 4 : ℝ≥0∞)⁻¹ * law {u | 0 ≤ ψ s u s ∧ ψ s (σ₂ s s u) s < 0} = _
  rw [physical_failure, one_quarter, ← ENNReal.div_eq_inv_mul]
  have h := ENNReal.ofReal_div_of_pos (x := 1 / 4) (y := 3 / 4) (by norm_num)
  rw [show (1 / 4 : ℝ) / (3 / 4) = 1 / 3 by norm_num,
    ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num),
    ENNReal.ofReal_div_of_pos (by norm_num)] at h
  simpa using h.symm

end

end Counterexamples.GapFlip
