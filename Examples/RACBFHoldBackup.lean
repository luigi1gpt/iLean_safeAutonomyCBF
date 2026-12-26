module

public import Examples.RACBFHoldData
public import Examples.RACBFFullPolicy
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The full-noise backup in the four-dimensional RACBF state

The existing two-force policy uses ν = 0. We prove that every augmented
solution preserves both auxiliary coordinates and that the projected
acceleration margin stays at least 1/5. Slacks are evaluated at the
current state. The policy is already suboptimal at the first sample.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.PACBF
open Examples.ACC (gap rel)
open Examples.ACCResistance (table Model desired rate)
open Examples.PACBFACC (noisyRoad tick)
open Examples.RACBFACC (Cmd command margin gained_command_iff)
open Examples.RACBFFull (Noise Covers Band force tight)
open Examples.RACBFOptimalRun

namespace Examples.RACBFHold

@[expose] public noncomputable section

def backup (y : State) : Cmd := command y.1 3 0 (force y.1.1) 0

def BackupDomain (y : State) : Prop :=
  y.1.1 ∈ Icc 3 20 ∧ tight y.1 ∧ y.2.1 = 3 ∧ y.2.2 = 0

def BackupOK (B : ForceBounds) (t : ℝ) (z : Cmd) (y : State) : Prop :=
  Held k B t z y ∧ Good k B t z y ∧ BackupDomain y ∧
    1 / 5 ≤ margin k B t 4 (9 / 10) y.1 y.2.1 y.2.2

def BackupRun (B : ForceBounds) (N : ℕ) : Prop :=
  Program.RobustRun (fun i ↦ program k B (tick i)) (fun _ ↦ backup) (fun _ ↦ Flow)
    (fun i z t ↦ BackupOK B (tick i + t) z) (1 / 10) N 0 init

variable {B : ForceBounds} {y : State} {ω : Noise} {f : ℝ → State}

private theorem start_mem : BackupDomain init :=
  ⟨RACBFFull.initial.1, RACBFFull.initial.2, rfl, rfl⟩

private theorem zero_deriv {g : ℝ → ℝ}
    (hd : ∀ t ∈ Icc (0 : ℝ) (1 / 10), HasDerivWithinAt g 0 (Icc 0 (1 / 10)) t)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 10)) : g t = g 0 := by
  have h := (convex_Icc (0 : ℝ) (1 / 10)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := 0) (f' := fun _ ↦ 0) hd (by simp) (left_mem_Icc.mpr (by norm_num)) ht
  rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at h

/-- No restriction on the choice of augmented solution is required. -/
theorem backup_auxiliary (hy : BackupDomain y) (hf : Flow y (backup y) ω f) :
    ∀ t ∈ Icc (0 : ℝ) (1 / 10), (f t).2.1 = 3 ∧ (f t).2.2 = 0 := by
  have hq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 10)) : (f t).2.2 = 0 := by
    have h := zero_deriv (g := fun s ↦ (f s).2.2) (fun s hs ↦ (hf.2.2 s hs).2) t ht
    rw [hf.1, hy.2.2.2] at h
    exact h
  intro t ht
  refine ⟨?_, hq t ht⟩
  have h := zero_deriv (g := fun s ↦ (f s).2.1)
    (fun s hs ↦ by simpa only [hq s hs] using (hf.2.2 s hs).1) t ht
  rw [hf.1, hy.2.2.1] at h
  exact h

private theorem certify (hB : Covers B) (t : ℝ) {x : State}
    (hx : BackupDomain x) (hu : Band (force y.1.1) x.1.1) :
    BackupOK B t (backup y) x := by
  have hv : x.1.1 ∈ Ioc 0 30 := by constructor <;> linarith [hx.1.1, hx.1.2]
  have hbox := RACBFFull.legal hB t y.1.1
  have hrow := RACBFFull.selected_row hu hx.2.1
  have hh : Held k B t (backup y) x := by
    refine ⟨hv, hbox, ?_, ?_⟩
    · rw [hx.2.2.1, hx.2.2.2]
      norm_num [backup, command, RACBF.Gap.aux]
    · rw [hx.2.2.1, hx.2.2.2]
      exact hrow
  have hm : 1 / 5 ≤ margin k B t 4 (9 / 10) x.1 x.2.1 x.2.2 := by
    have ha : table.acceleration x.1.1 (B.lower t) ≤ table.acceleration x.1.1 (force y.1.1) :=
      div_le_div_of_nonneg_right (sub_le_sub ((B.mem_iff t _).mp hbox).1 le_rfl) table.mass_pos.le
    rw [hx.2.2.1, hx.2.2.2]
    unfold margin RACBF.Gap.cap k
    unfold RACBFFull.residual RACBF.Gap.main at hrow
    linarith only [hrow, ha]
  refine ⟨hh, ?_, hx, hm⟩
  have hg := RACBFFull.gap_of_tight hx.2.1
  have hf := (gained_command_iff k (5 / 1000) (495 / 1000) B t 4 (9 / 10)
    x.1 x.2.1 x.2.2 (backup y).1.1 (backup y).1.2).mpr hh.2
  have hl : 0 ≤ RACBF.Gap.level k 4 (gap table.l₀ x.1) (rel table.vp x.1) x.2.1 x.2.2 := by
    rw [hx.2.2.1, hx.2.2.2]
    exact hg.2
  refine ⟨⟨hv, ?_, hl, ?_, ?_, by linarith only [hm]⟩, by linarith only [hg.1],
    hbox, hf, (RACBF.Gap.level_iff (by norm_num) _ _ _ _ _).mp hl⟩
  · rw [hx.2.2.1]
    exact hg.1
  · norm_num [hx.2.2.1]
  · norm_num [hx.2.2.1, hx.2.2.2]

private theorem choose (hB : Covers B) (t : ℝ) (hy : BackupDomain y) :
    (program k B t y).Feasible (backup y) := by
  have hu : Band (force y.1.1) y.1.1 := by
    refine ⟨hy.1, ?_⟩
    unfold force
    split
    · exact Or.inr ⟨rfl, by linarith⟩
    · exact Or.inl rfl
  have h := (certify hB t hy hu).2.1.2.2.2.1
  rw [hy.2.2.1, hy.2.2.2] at h
  exact h

/-- Both hard rows, robust safety and positive projected reserve include
the right endpoint, which can be used as the next augmented state. -/
theorem backup_segment (hB : Covers B) (t : ℝ) (hy : BackupDomain y)
    (hf : Flow y (backup y) ω f) :
    ∀ s ∈ Icc (0 : ℝ) (1 / 10), BackupOK B (t + s) (backup y) (f s) := by
  intro s hs
  have hp : RACBFFull.Sol ω y.1 (force y.1.1) (fun τ ↦ (f τ).1) := hf.2.1
  have hu := RACBFFull.band_on hy.1 hp s hs
  exact certify hB (t + s)
    ⟨hu.1, RACBFFull.gap_on hy.1 hy.2.1 hp s hs, backup_auxiliary hy hf s hs⟩ hu

theorem backup_robust (B : ForceBounds) (hB : Covers B) (N : ℕ) : BackupRun B N := by
  unfold BackupRun
  refine Program.robustRun_of_tube _ _ _ _ _ (fun _ ↦ {y | BackupDomain y})
    (fun i _ hy ↦ choose hB (tick i) hy) ?_ ?_ N start_mem
  · intro i y hy ω
    exact flow_exists (RACBFFull.exists_sol ω y.1 hy.1)
  · intro i y hy ω f hf
    have hg := backup_segment hB (tick i) hy hf
    exact ⟨hf.1, hg, (hg _ (right_mem_Icc.mpr (by norm_num))).2.2.1⟩

theorem backup_road300 : BackupRun noisyRoad 300 :=
  backup_robust _ RACBFFull.covers_noisy _

theorem backup_ramp300 : BackupRun PACBFForce.limits 300 :=
  backup_robust _ RACBFFull.covers_ramp _

/-- A disturbance sequence admits a stitched four-coordinate path.
The same feedback is feasible at the terminal sample as well. -/
theorem backup_paths (B : ForceBounds) (hB : Covers B) (N : ℕ) (ω : ℕ → Noise) :
    ∃ (x : ℕ → State) (f : ℕ → ℝ → State), x 0 = init ∧
      (∀ i < N, let z := backup (x i)
        (program k B (tick i) (x i)).Feasible z ∧ Flow (x i) z (ω i) (f i) ∧
        f i 0 = x i ∧ f i (1 / 10) = x (i + 1) ∧
        ∀ s ∈ Icc (0 : ℝ) (1 / 10), BackupOK B (tick i + s) z (f i s)) ∧
      (program k B (tick N) (x N)).Feasible (backup (x N)) := by
  obtain ⟨x, f, hx, hh, _⟩ := Program.RobustRun.paths
    (fun i ↦ program k B (tick i)) (fun _ ↦ backup) (fun _ ↦ Flow)
    (fun i z t ↦ BackupOK B (tick i + t) z) (1 / 10) (N := N) (k := 0) (y := init)
    (backup_robust B hB N) ω
  simp only [Nat.zero_add] at hh
  refine ⟨x, f, hx, hh, choose hB _ ?_⟩
  cases N with
  | zero => rw [hx]; exact start_mem
  | succ i =>
    obtain ⟨_, _, _, he, hg⟩ := hh i (Nat.lt_succ_self i)
    rw [← he]
    exact (hg _ (right_mem_Icc.mpr (by norm_num))).2.2.1

/-- Even with ν fixed at zero, a feasible weaker brake costs less at time zero. -/
theorem backup_initial : Q.Feasible (backup init) ∧ ¬Q.IsOptimal (backup init) := by
  refine ⟨choose RACBFFull.covers_noisy 0 start_mem, fun h ↦ ?_⟩
  let z := command PACBFForce.start 3 0 (-3000) 0
  have hz : Q.Feasible z := by
    apply (gained_command_iff k (5 / 1000) (495 / 1000) noisyRoad 0 4 (9 / 10)
      PACBFForce.start 3 0 (-3000) 0).mpr
    rw [noisyRoad.mem_iff]
    norm_num [ForceBounds.lower, ForceBounds.upper, noisyRoad, PACBFForce.limits,
      PACBFForce.start, gap, rel, RACBF.Gap.aux, RACBF.Gap.main, k, table,
      Model.acceleration, Model.resistance, Real.sign_of_pos]
  have hc := h.2 z hz
  change RACBFACC.cost (5 / 1000) (495 / 1000) (backup init) ≤
    RACBFACC.cost (5 / 1000) (495 / 1000) z at hc
  norm_num [RACBFACC.cost, PACBFACC.scale, backup, init, z, command, force,
    PACBFForce.start, RACBFACC.tracking, Model.soft, desired, rate, Model.acceleration,
    Model.resistance, Real.sign_of_pos, table] at hc

end

end Examples.RACBFHold
