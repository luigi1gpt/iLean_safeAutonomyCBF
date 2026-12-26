module

public import Examples.RACBFHoldBackup
import Mathlib.Tactic.NormNum

/-! # One-step restart and a robustly invariant subdomain, §6.3.3

A candidate command must admit a hold for every disturbance. The next QP
is evaluated on every actual endpoint. This test omits all intersample
constraints, so its failure also excludes stronger recursive guarantees.
The backup proves a stronger result from any state in its invariant domain.
-/

open Set SafeAutonomyCBF.PACBF
open Examples.PACBFACC (tick next_tick)
open Examples.RACBFACC (Cmd)
open Examples.RACBFFull (Noise Covers)
open Examples.RACBFHold (k backup BackupDomain BackupOK backup_segment init)
open Examples.RACBFOptimalRun

namespace Examples.RACBFContinuation

@[expose] public noncomputable section

/-- Choose before the disturbance and recompute both inputs at the next sample. -/
def CanRestart (B : ForceBounds) (t : ℝ) (y : State) : Prop :=
  ∃ z, (program k B t y).Feasible z ∧ ∀ ω, (∃ f, Flow y z ω f) ∧
    ∀ f, Flow y z ω f → (program k B (t + 1 / 10) (f (1 / 10))).IsFeasible

variable {B : ForceBounds} {t : ℝ} {y : State} {i N : ℕ}

theorem no_restart (ω : Noise) (h : ∀ z, (program k B t y).Feasible z →
    ∀ f, Flow y z ω f → ¬ (program k B (t + 1 / 10) (f (1 / 10))).IsFeasible) :
    ¬ CanRestart B t y := by
  rintro ⟨z, hz, hall⟩
  obtain ⟨f, hf⟩ := (hall ω).1
  exact h z hz f hf ((hall ω).2 f hf)

/-- Necessary even if the chosen policy has no intersample checks at all. -/
theorem restart_of_run {policy : ℕ → State → Cmd} {good : ℕ → Cmd → ℝ → State → Prop}
    (h : Program.RobustRun (fun j ↦ program k B (tick j)) policy (fun _ ↦ Flow)
      good (1 / 10) (N + 1) i y) : CanRestart B (tick i) y := by
  refine ⟨policy i y, h.1, fun ω ↦ ⟨(h.2 ω).1, ?_⟩⟩
  intro f hf
  rw [← next_tick]
  have hn := ((h.2 ω).2 f hf).2.2
  cases N with
  | zero => exact hn
  | succ n => exact ⟨_, hn.1⟩

/-- Universal recursion of the optimizer also implies this weak one-step test. -/
theorem restart_of_optimal_run (h : Run k B (N + 1) i y) : CanRestart B (tick i) y := by
  obtain ⟨z, hz⟩ := h.1
  refine ⟨z, hz.1, fun ω ↦ ⟨(h.2 z hz ω).1, ?_⟩⟩
  intro f hf
  rw [← next_tick]
  have hn := ((h.2 z hz ω).2 f hf).2
  have hex : ∃ w, (program k B (tick (i + 1)) (f (1 / 10))).IsOptimal w := by
    cases N with
    | zero => exact hn.2
    | succ n => exact hn.1
  obtain ⟨w, hw⟩ := hex
  exact ⟨w, hw.1⟩

theorem initial : BackupDomain init :=
  ⟨RACBFFull.initial.1, RACBFFull.initial.2, rfl, rfl⟩

theorem exists_flow (hy : BackupDomain y) (ω : Noise) : ∃ f, Flow y (backup y) ω f :=
  flow_exists (RACBFFull.exists_sol ω y.1 hy.1)

/-- A certified segment at its left endpoint gives feasibility of the
backup and the stronger initial reserve in `BackupOK`. -/
theorem current (hB : Covers B) (t : ℝ) (hy : BackupDomain y) :
    (program k B t y).Feasible (backup y) ∧ BackupOK B t (backup y) y := by
  let zero : Noise := ⟨fun _ ↦ 0, fun _ ↦ 0, continuous_const, continuous_const,
    fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num⟩
  obtain ⟨f, hf⟩ := exists_flow hy zero
  have hg := backup_segment hB t hy hf 0 (left_mem_Icc.mpr (by norm_num))
  rw [add_zero, hf.1] at hg
  refine ⟨?_, hg⟩
  have hz := hg.2.1.2.2.2.1
  rw [hy.2.2.1, hy.2.2.2] at hz
  exact hz

theorem ready (hB : Covers B) (t : ℝ) (hy : BackupDomain y) : Ready k B t y :=
  (current hB t hy).2.2.1.1

/-- The backup keeps both hard rows, the low-level conditions and the
positive reserve over the closed hold. Every endpoint is in the same domain. -/
theorem step (hB : Covers B) (t : ℝ) (hy : BackupDomain y) (ω : Noise) :
    (∃ f, Flow y (backup y) ω f) ∧ ∀ f, Flow y (backup y) ω f →
      (∀ s ∈ Icc (0 : ℝ) (1 / 10), BackupOK B (t + s) (backup y) (f s)) ∧
      BackupDomain (f (1 / 10)) := by
  refine ⟨exists_flow hy ω, fun f hf ↦ ?_⟩
  have hg := backup_segment hB t hy hf
  exact ⟨hg, (hg _ (right_mem_Icc.mpr (by norm_num))).2.2.1⟩

theorem restart (hB : Covers B) (t : ℝ) (hy : BackupDomain y) : CanRestart B t y := by
  refine ⟨backup y, (current hB t hy).1, fun ω ↦ ⟨exists_flow hy ω, ?_⟩⟩
  intro f hf
  exact ⟨_, (current hB _ (((step hB t hy ω).2 f hf).2)).1⟩

/-- The start state and the absolute sample index are both arbitrary. -/
theorem all_steps (hB : Covers B) (hy : BackupDomain y) (N i : ℕ) :
    Program.RobustRun (fun j ↦ program k B (tick j)) (fun _ ↦ backup) (fun _ ↦ Flow)
      (fun j z s ↦ BackupOK B (tick j + s) z) (1 / 10) N i y := by
  refine Program.robustRun_of_tube _ _ _ _ _ (fun _ ↦ {x | BackupDomain x})
    (fun j _ hx ↦ (current hB (tick j) hx).1) (fun _ _ hx ω ↦ exists_flow hx ω) ?_ N hy
  exact fun j _ hx ω f hf ↦ ⟨hf.1, (step hB (tick j) hx ω).2 f hf⟩

end

end Examples.RACBFContinuation
