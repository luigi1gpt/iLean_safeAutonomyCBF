module

import all Tests.DriftPlant
import ILeanSafeAutonomyCBF.EventDriven.Program
import ILeanSafeAutonomyCBF.EventDriven.RobustRow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The same command is uniquely optimal on both sides of each reset

The input lower bound minimizes both effort and the squared relaxation.
The robust row uses a lower bound valid at every center. The bound is
attained precisely while the two boxes can reach the safety boundary.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open SafeAutonomyCBF.EventDriven DriftPlant

namespace DriftOptimum

noncomputable section

def Q (t a : ℝ) : Program E ℝ Unit where
  model := model a
  y := x t
  target := 0
  ε := 1
  ε_pos := one_pos
  box := InputBox.scalar 1 2
  inputs_eq := rfl
  dir _ := 1
  R := ⟨0, 0, -1, fun _ ↦ 1, fun _ ↦ 1⟩
  ordered _ := le_rfl
  p := 1
  p_pos := one_pos

theorem physical (t a : ℝ) (u : Unit → ℝ) : command (Q t a).dir u = u () := by
  simp [Q, command]

theorem row (t a : ℝ) (u : Unit → ℝ) : (Q t a).R.row u = u () - 1 := by
  simp [Q, Envelope.row, Robust.robustRow, Robust.signedTerm]
  ring

def V (z : E) := ‖z - 0‖ ^ 2

theorem grad (z h : E) :
    fderiv ℝ V z h = 2 * (z 0 * h 0 + z 1 * h 1) := by
  unfold V
  simp only [sub_zero, fderiv_norm_sq_apply, two_smul, add_apply,
    innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply]
  ring

theorem clf (t a u : ℝ) :
    (model a).clfValue V 1 (x t) u =
      2 * ((t ^ 2 / 2 + t) * (a + u) + t * u) + V (x t) := by
  rw [clfValue, lieF, lieG, ContinuousLinearMap.comp_apply, gain, grad, grad]
  change 2 * ((t ^ 2 / 2 + t) * a + t * 0) +
    2 * ((t ^ 2 / 2 + t) * u + t * u) + 1 * V (x t) = _
  ring

def slack (t a : ℝ) := (model a).clfValue V 1 (x t) 1

theorem feasible_iff (t a : ℝ) (u : Unit → ℝ) (d : ℝ) :
    (Q t a).point.Feasible (u, d) ↔
      u () ∈ Icc (1 : ℝ) 2 ∧ (model a).clfValue V 1 (x t) (u ()) ≤ d := by
  rw [Program.feasible_iff, physical, row, sub_nonneg]
  change u () ∈ (InputBox.scalar 1 2).inputs ∧ 1 ≤ u () ∧
    (model a).clfValue V 1 (x t) (u ()) ≤ d ↔ _
  rw [InputBox.mem_scalar]
  exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, h.1.1, h.2⟩⟩

theorem cost (t a : ℝ) (u : Unit → ℝ) (d : ℝ) :
    (Q t a).point.cost (u, d) = u () ^ 2 + d ^ 2 := by
  change ‖command (Q t a).dir u‖ ^ 2 + 1 * d ^ 2 = _
  rw [physical, Real.norm_eq_abs, sq_abs, one_mul]

variable {t a : ℝ}

theorem slack_bounds (ht : 0 ≤ t) (ha : 0 ≤ a) {u : Unit → ℝ} {d : ℝ}
    (hz : (Q t a).point.Feasible (u, d)) : 0 ≤ slack t a ∧ slack t a ≤ d := by
  obtain ⟨hu, hd⟩ := (feasible_iff t a u d).mp hz
  have hx := add_nonneg (div_nonneg (sq_nonneg t) (by norm_num : (0 : ℝ) ≤ 2)) ht
  rw [slack, clf]
  rw [clf] at hd
  refine ⟨add_nonneg (mul_nonneg (by norm_num) (add_nonneg
    (mul_nonneg hx (add_nonneg ha zero_le_one)) (mul_nonneg ht zero_le_one))) (sq_nonneg _), ?_⟩
  exact le_trans (add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add_right hu.1 a) hx)
    (mul_le_mul_of_nonneg_left hu.1 ht)) (by norm_num)) _) hd

theorem optimal (ht : 0 ≤ t) (ha : 0 ≤ a) :
    (Q t a).point.IsOptimal (fun _ ↦ 1, slack t a) := by
  refine ⟨(feasible_iff _ _ _ _).mpr ⟨⟨le_rfl, by norm_num⟩, le_rfl⟩, ?_⟩
  rintro ⟨u, d⟩ hz
  have hs := slack_bounds ht ha hz
  rw [cost, cost]
  exact add_le_add (pow_le_pow_left₀ zero_le_one ((feasible_iff _ _ _ _).mp hz).1.1 2)
    (pow_le_pow_left₀ hs.1 hs.2 2)

theorem unique (ht : 0 ≤ t) (ha : 0 ≤ a) (z : (Unit → ℝ) × ℝ) :
    (Q t a).point.IsOptimal z ↔ z = (fun _ ↦ 1, slack t a) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.symm ▸ optimal ht ha⟩
  obtain ⟨u, d⟩ := z
  obtain ⟨hs, hd⟩ := slack_bounds ht ha h.1
  have hu := ((feasible_iff t a u d).mp h.1).1.1
  have hc := h.2 _ (optimal ht ha).1
  rw [cost, cost] at hc
  change u () ^ 2 + d ^ 2 ≤ 1 ^ 2 + slack t a ^ 2 at hc
  have he : u () = 1 := by nlinarith [pow_le_pow_left₀ hs hd 2]
  rw [he] at hc
  exact Prod.ext (funext fun i ↦ by cases i; exact he) (by change d = slack t a; nlinarith)

theorem command_eq_one (ht : 0 ≤ t) (ha : 0 ≤ a) {z : (Unit → ℝ) × ℝ}
    (h : (Q t a).point.IsOptimal z) : command (Q t a).dir z.1 = 1 := by
  rw [physical, (unique ht ha z).mp h]

def C (t : ℝ) : Cell E (Fin 2) where
  c := c
  X := univ
  center := x t
  s _ := 10
  w _ := 10
  v _ := 1
  b := c 1

theorem drift (t a : ℝ) (q : E × E × E) : (C t).drift (model a) q = 0 := by
  rw [Cell.drift, show (C t).b = c 1 from rfl, (c 1).hasFDerivAt.fderiv]
  rfl

theorem column (t a : ℝ) (q : E × E × E) (i : Unit) :
    (C t).col (model a) ((Q t a).dir i) q = 1 := by
  rw [Cell.col, show (C t).b = c 1 from rfl, (c 1).hasFDerivAt.fderiv, gain]
  rfl

theorem noise (t : ℝ) (q : E × E × E) : (C t).noise q = q.2.2 1 := by
  rw [Cell.noise, show (C t).b = c 1 from rfl, (c 1).hasFDerivAt.fderiv]
  rfl

theorem bound (t a : ℝ) : Bound (C t) (model a) id (Q t a).dir (Q t a).R (-1) where
  base q hq := by
    rw [Cell.base, drift, zero_add, noise]
    have hd : -1 ≤ q.2.2 1 := (abs_le.mp (hq.2.2.2 1)).1
    exact hd.trans (le_add_of_nonneg_left hq.2.2.1)
  lo q _ i := (column t a q i).ge
  hi q _ i := (column t a q i).le

/-- The model box and error box can each absorb half the center distance.
Past t = 20 the comparison lower bound is valid but no longer attained. -/
theorem exact_iff (ht : 0 ≤ t) (a : ℝ) :
    Exact (C t) (model a) id (Q t a).dir (Q t a).R ↔ t ≤ 20 := by
  constructor
  · intro h
    obtain ⟨q, hq, hzero⟩ := h.comparison.1
    have hy : t - 10 ≤ q.1 1 := (hq.1.2 1).1
    have he : -10 ≤ q.2.1 1 := (abs_le.mp (hq.2.1 1)).1
    change q.1 1 + q.2.1 1 = 0 at hzero
    linarith
  intro ht'
  let p := (vec (t ^ 2 / 2 + t) (t / 2), vec 0 (-t / 2), vec 0 (-1))
  have mem : p ∈ (C t).points := by
    refine ⟨⟨mem_univ _, ?_⟩, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · change t ^ 2 / 2 + t - 10 ≤ t ^ 2 / 2 + t ∧ t ^ 2 / 2 + t ≤ t ^ 2 / 2 + t + 10
        constructor <;> linarith
      · change t - 10 ≤ t / 2 ∧ t / 2 ≤ t + 10
        constructor <;> linarith
    · intro i
      fin_cases i
      · change |(0 : ℝ)| ≤ 10
        norm_num
      · change |(-t / 2)| ≤ 10
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    · change 0 ≤ t / 2 + -t / 2
      linarith
    · intro i
      fin_cases i
      · change |(0 : ℝ)| ≤ 1
        norm_num
      · change |(-1 : ℝ)| ≤ 1
        norm_num
  refine ⟨⟨⟨p, mem, drift t a p⟩, ?_⟩, ⟨⟨p, mem, ?_⟩, ?_⟩, ⟨⟨p, mem, noise t p⟩, ?_⟩,
    fun i ↦ ⟨⟨p, mem, column t a p i⟩, ?_⟩, fun i ↦ ⟨⟨p, mem, column t a p i⟩, ?_⟩⟩
  · rintro _ ⟨q, _, rfl⟩
    exact (drift t a q).ge
  · change t / 2 + -t / 2 = 0
    ring
  · rintro _ ⟨q, hq, rfl⟩
    exact hq.2.2.1
  · rintro _ ⟨q, hq, rfl⟩
    rw [noise]
    exact (abs_le.mp (hq.2.2.2 1)).1
  · rintro _ ⟨q, _, rfl⟩
    exact (column t a q i).ge
  · rintro _ ⟨q, _, rfl⟩
    exact (column t a q i).le

end

end DriftOptimum
