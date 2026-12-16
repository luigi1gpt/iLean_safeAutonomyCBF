module

import ILeanSafeAutonomyCBF.Synthesis.HOCBFQP
import ILeanSafeAutonomyCBF.Synthesis.HeldSafety
import Examples.DoubleIntegrator
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Sampling an optimal order-two barrier controller can miss a crossing

The first command is forced. Every subsequent command is zero. This gives
an infinite execution with an optimum at every tick, including after exit.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open SafeAutonomyCBF.SampledData Examples.DoubleIntegrator

namespace Counterexamples.HeldHOCBF

noncomputable section

abbrev Point := ℝ × ℝ × ℝ

def b : Point → ℝ := Prod.fst ∘ Prod.snd
def gain (_ : ℕ) (r : ℝ) := 80 * r

def plant : ControlAffineSystem (ℝ × ℝ) ℝ :=
  { integrator with inputs := Icc (-1) 1, closed_inputs := isClosed_Icc }

theorem first : plant.hocbfPsi b gain 1 = fun p ↦ p.2.2 + 80 * p.2.1 := by
  funext p
  change integrator.iteratedTotalF (Prod.fst ∘ Prod.snd) 1 p + 80 * p.2.1 = _
  rw [iteratedTotalF_autonomous, Function.comp_apply]
  change integrator.lieF Prod.fst p.2 + _ = _
  rw [lieF_position]

theorem row (p : Point) (u : ℝ) :
    plant.hocbfValue b gain 2 p u = u + 160 * p.2.2 + 6400 * p.2.1 := by
  have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := p.2)).add (hasFDerivAt_fst.const_mul 80)
  have d := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  rw [hocbfValue, show 2 - 1 = (1 : ℕ) by decide, hocbfPsi_succ, first, timeLieG, lieG]
  dsimp only [totalDerivative]
  erw [h.fderiv, (d.snd.add (d.fst.const_mul 80)).fderiv]
  simp [plant, timeDrift, integrator, gain]
  ring

def qp (p : Point) :=
  plant.hocbfQP b gain 2 p (Empty.elim : Empty → AffineConstraint ℝ) ⟨0, 0⟩
    (fun u ↦ u ^ 2) 1 zero_le_one

theorem feasible (p : Point) (u d : ℝ) :
    (qp p).Feasible (u, d) ↔
      (u ∈ Icc (-1 : ℝ) 1 ∧ 0 ≤ u + 160 * p.2.2 + 6400 * p.2.1) ∧ 0 ≤ d := by
  rw [qp, hocbfQP_feasible_iff]
  simp [hocbfInputs, row, show plant.inputs = Icc (-1 : ℝ) 1 by rfl]

def τ := Schedule.periodic 0 (1 / 10) (by norm_num)
def cmd : ℕ → ℝ
  | 0 => 1
  | _ + 1 => 0

def path : ℕ → ℝ → ℝ × ℝ
  | 0 => fun t ↦ (7 / 6400 - t / 20 + t ^ 2 / 2, t - 1 / 20)
  | _ + 1 => fun t ↦ (7 / 6400 + (t - 1 / 10) / 20, 1 / 20)

theorem execution : IsHeldExecution τ plant cmd path := by
  refine ⟨fun n ↦ ?_, ⟨fun n t _ ↦ ?_, fun n ↦ ?_⟩⟩
  · cases n <;> norm_num [plant, cmd]
  · have h := hasDerivAt_id' t
    cases n
    · have hq := ((hasDerivAt_const t (7 / 6400 : ℝ)).sub (h.div_const 20)).add
        ((h.pow 2).div_const 2)
      convert (hq.prodMk (h.sub_const (1 / 20))).hasDerivWithinAt using 1
      · rfl
      · ext <;> simp [closedLoop, path, cmd, plant, integrator]
        ring
    · have hq := (((h.sub_const (1 / 10)).div_const 20).const_add (7 / 6400))
      convert (hq.prodMk (hasDerivAt_const t (1 / 20 : ℝ))).hasDerivWithinAt using 1
      · rfl
      · ext <;> simp [closedLoop, path, cmd, plant, integrator]
  · cases n <;> norm_num [path, τ, Schedule.periodic]

def sample (n : ℕ) : Point := (τ.tick n, path n (τ.tick n))

theorem tick_pos (n : ℕ) : 1 / 10 ≤ τ.tick (n + 1) := by
  simp [τ, Schedule.periodic]

theorem levels (n : ℕ) : (sample n).2 ∈ plant.hocbfRegion b gain 2 (τ.tick n) := by
  rw [mem_hocbfRegion_iff]
  intro i hi
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · change 0 ≤ (sample n).2.1
    cases n with
    | zero => norm_num [sample, path, τ, Schedule.periodic]
    | succ n => simp only [sample, path]; linarith [tick_pos n]
  · rw [first]
    cases n with
    | zero => norm_num [sample, path, τ, Schedule.periodic]
    | succ n => simp only [sample, path]; linarith [tick_pos n]

theorem forced {u d : ℝ} (h : (qp (sample 0)).Feasible (u, d)) : u = 1 := by
  rw [feasible] at h
  norm_num [sample, path, τ, Schedule.periodic] at h
  linarith

theorem optimal (n : ℕ) : (qp (sample n)).IsOptimal (cmd n, 0) := by
  constructor
  · rw [feasible]
    cases n with
    | zero => norm_num [sample, path, τ, Schedule.periodic, cmd]
    | succ n => norm_num [sample, path, cmd]; linarith [tick_pos n]
  · rintro ⟨u, d⟩ h
    change cmd n ^ 2 + 1 * (0 : ℝ) ^ 2 ≤ u ^ 2 + 1 * d ^ 2
    cases n with
    | zero => rw [forced h]; simp [cmd, sq_nonneg]
    | succ => simp [cmd, add_nonneg (sq_nonneg u) (sq_nonneg d)]

theorem missed_crossing :
    (∀ n, (τ.stitch path (τ.tick n) ∈ plant.hocbfRegion b gain 2 (τ.tick n)) ∧
      (qp (τ.tick n, τ.stitch path (τ.tick n))).IsOptimal (cmd n, 0)) ∧
    (τ.stitch path (1 / 20)).1 = -1 / 6400 ∧
    plant.hocbfValue b gain 2 (1 / 40, path 0 (1 / 40)) (cmd 0) < 0 := by
  constructor
  · intro n
    rw [execution.execution.stitch_eq (n := n) ⟨le_rfl, (τ.strict n.lt_succ_self).le⟩]
    exact ⟨levels n, optimal n⟩
  · rw [execution.execution.stitch_eq (n := 0) (by norm_num [τ, Schedule.periodic]), row]
    norm_num [path, cmd]

end

end Counterexamples.HeldHOCBF
