module

import all Tests.Counterexamples.OptimalZenoModel
import ILeanSafeAutonomyCBF.EventDriven.Program
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Exact extrema and unique optimality with the actual CLF slack -/

open Set Filter SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven SafeAutonomyCBF.SampledData
open scoped Topology

namespace Counterexamples.OptimalZeno

noncomputable section

theorem exact_bounds (n : ℕ) : Exact (C n) (model n) id dir R := by
  let p : E × E × E := (0, 0, vec 0 (-1))
  obtain ⟨hn, hn'⟩ := tick_bounds n
  have hmem : p ∈ (C n).points := by
    refine ⟨⟨⟨le_rfl, zero_le_one⟩, ?_⟩, ?_, ?_, ?_⟩
    · intro i
      change x (a n) i - 4 ≤ 0 ∧ 0 ≤ x (a n) i + 4
      fin_cases i
      · change 4 * a n - 4 ≤ 0 ∧ 0 ≤ 4 * a n + 4
        constructor <;> linarith
      · change a n - 4 ≤ 0 ∧ 0 ≤ a n + 4
        constructor <;> linarith
    · intro i
      change |(0 : ℝ)| ≤ 4
      norm_num
    · change 0 ≤ (0 : ℝ) + 0
      norm_num
    · intro i
      fin_cases i
      · change |(0 : ℝ)| ≤ 1
        norm_num
      · change |(-1 : ℝ)| ≤ 1
        norm_num
  have hf (q : E × E × E) : (C n).drift (model n) q = 0 := by
    rw [Cell.drift, show (C n).b = coord 1 from rfl, (coord 1).hasFDerivAt.fderiv]
    rfl
  have hd (q : E × E × E) : (C n).noise q = q.2.2 1 := by
    rw [Cell.noise, show (C n).b = coord 1 from rfl, (coord 1).hasFDerivAt.fderiv]
    rfl
  have hg (q : E × E × E) (i : Unit) : (C n).col (model n) (dir i) q = 1 := by
    rw [Cell.col, show (C n).b = coord 1 from rfl, (coord 1).hasFDerivAt.fderiv]
    exact one_mul _
  refine ⟨⟨⟨p, hmem, hf p⟩, ?_⟩, ⟨⟨p, hmem, zero_add _⟩, ?_⟩,
    ⟨⟨p, hmem, hd p⟩, ?_⟩, fun i ↦ ⟨⟨p, hmem, hg p i⟩, ?_⟩,
    fun i ↦ ⟨⟨p, hmem, hg p i⟩, ?_⟩⟩
  · rintro _ ⟨q, _, rfl⟩
    exact (hf q).ge
  · rintro _ ⟨q, hq, rfl⟩
    exact hq.2.2.1
  · rintro _ ⟨q, hq, rfl⟩
    rw [hd]
    exact (abs_le.mp (hq.2.2.2 1)).1
  · rintro _ ⟨q, _, rfl⟩
    exact (hg q i).ge
  · rintro _ ⟨q, _, rfl⟩
    exact (hg q i).le

theorem row (u : Unit → ℝ) : R.row u = u () - 1 := by
  simp [R, Envelope.row, Robust.robustRow, Robust.signedTerm]
  ring

def V (z : E) : ℝ := ‖z - 0‖ ^ 2

theorem grad (z h : E) :
    fderiv ℝ V z h = 2 * (z 0 * h 0 + z 1 * h 1) := by
  unfold V
  simp only [sub_zero, fderiv_norm_sq_apply, two_smul, add_apply,
    innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply]
  ring

theorem drift_nonneg (n : ℕ) : 0 ≤ (model n).lieF V (x (a n)) := by
  rw [lieF, grad]
  change 0 ≤ 2 * (4 * a n * c n + a n * 0)
  have h₁ := (tick_bounds n).1
  have h₂ := (c_bounds n).1
  positivity

theorem input_term (n : ℕ) (u : ℝ) :
    (model n).lieG V (x (a n)) u =
      2 * (4 * a n * gain n (a n) + a n) * u := by
  rw [lieG, ContinuousLinearMap.comp_apply, grad]
  change 2 * (4 * a n * (u * gain n (a n)) + a n * (u * 1)) = _
  ring

theorem gain_nonneg (n : ℕ) : 0 ≤ 2 * (4 * a n * gain n (a n) + a n) := by
  obtain ⟨hl, hr⟩ := tick_bounds n
  have h : 0 ≤ gain n (a n) := zero_le_one.trans (gain_ge n ⟨hl, hr.le⟩)
  positivity

variable {ε p : ℝ}

def Q (n : ℕ) (hε : 0 < ε) (hp : 0 < p) : Program E ℝ Unit where
  model := model n
  y := x (a n)
  target := 0
  ε := ε
  ε_pos := hε
  box := box
  inputs_eq := rfl
  dir := dir
  R := R
  ordered _ := le_rfl
  p := p
  p_pos := hp

def slack (n : ℕ) (ε : ℝ) := (model n).clfValue V ε (x (a n)) 1

theorem slack_nonneg (n : ℕ) (hε : 0 < ε) : 0 ≤ slack n ε := by
  rw [slack, clfValue, input_term, mul_one]
  exact add_nonneg (add_nonneg (drift_nonneg n) (gain_nonneg n))
    (mul_nonneg hε.le (sq_nonneg _))

variable (n : ℕ) (hε : 0 < ε) (hp : 0 < p)

theorem feasible_iff (u : Unit → ℝ) (δ : ℝ) :
    (Q n hε hp).point.Feasible (u, δ) ↔
      (1 ≤ u () ∧ u () ≤ 2) ∧ (model n).clfValue V ε (x (a n)) (u ()) ≤ δ := by
  rw [Program.feasible_iff]
  change command dir u ∈ (InputBox.scalar 1 2).inputs ∧ 0 ≤ R.row u ∧
    (model n).clfValue V ε (x (a n)) (command dir u) ≤ δ ↔ _
  rw [applied, InputBox.mem_scalar, row, sub_nonneg]
  exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, h.1.1, h.2⟩⟩

theorem min_slack {u : Unit → ℝ} {δ : ℝ} (hz : (Q n hε hp).point.Feasible (u, δ)) :
    slack n ε ≤ δ := by
  obtain ⟨hu, h⟩ := (feasible_iff n hε hp u δ).mp hz
  unfold slack clfValue
  rw [input_term]
  rw [clfValue, input_term] at h
  exact le_trans (add_le_add_left (add_le_add_right
    (mul_le_mul_of_nonneg_left hu.1 (gain_nonneg n)) _) _) h

theorem cost (u : Unit → ℝ) (δ : ℝ) :
    (Q n hε hp).point.cost (u, δ) = u () ^ 2 + p * δ ^ 2 := by
  change ‖command dir u‖ ^ 2 + p * δ ^ 2 = _
  rw [applied, Real.norm_eq_abs, sq_abs]

theorem optimal :
    (Q n hε hp).point.IsOptimal (fun _ ↦ 1, slack n ε) := by
  refine ⟨(feasible_iff n hε hp _ _).mpr ⟨⟨le_rfl, by norm_num⟩, le_rfl⟩, ?_⟩
  rintro ⟨u, δ⟩ hz
  rw [cost, cost]
  have hu := ((feasible_iff _ _ _ _ _).mp hz).1.1
  exact add_le_add (pow_le_pow_left₀ zero_le_one hu 2)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (slack_nonneg n hε)
      (min_slack _ _ _ hz) 2) hp.le)

theorem unique (z : (Unit → ℝ) × ℝ) :
    (Q n hε hp).point.IsOptimal z ↔ z = (fun _ ↦ 1, slack n ε) := by
  refine ⟨fun hz ↦ ?_, fun hz ↦ hz.symm ▸ optimal n hε hp⟩
  obtain ⟨u, δ⟩ := z
  have hc := hz.2 _ (optimal n hε hp).1
  rw [cost, cost] at hc
  have hu := ((feasible_iff n hε hp u δ).mp hz.1).1.1
  have hd := min_slack n hε hp hz.1
  have h₀ := slack_nonneg n hε
  have hu' : u () = 1 := by
    have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ hd 2) hp.le
    change u () ^ 2 + p * δ ^ 2 ≤ 1 ^ 2 + p * slack n ε ^ 2 at hc
    nlinarith
  rw [hu'] at hc
  have hs : δ = slack n ε := by
    have hsq : p * δ ^ 2 ≤ p * slack n ε ^ 2 := le_of_add_le_add_left hc
    have := le_of_mul_le_mul_left hsq hp
    nlinarith
  exact Prod.ext (funext fun i ↦ by cases i; exact hu') hs

end

end Counterexamples.OptimalZeno
