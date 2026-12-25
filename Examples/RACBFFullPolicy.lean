module

public import Examples.RACBFFullFlow
public import Examples.RACBFACC
public import Examples.PACBFPolicy
import ILeanSafeAutonomyCBF.Foundations.Nonnegative
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A feasible selection at full noise amplitude, §6.3.3

Use 0.12 in the first main row in place of 0.1. Keep the auxiliary
state at (3, 0) with ν = 0 and the floor at 1 m. The two soft slacks
can be recomputed at each queried state. Only the actual controls are
held. This is a feasibility certificate for a specified feedback.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.PACBF
open Examples.ACC (gap rel)
open Examples.ACCResistance (table)
open Examples.RACBFACC (gained command gained_command_iff Cmd)
open Examples.PACBFACC (noisyRoad tick)

namespace Examples.RACBFFull

@[expose] public noncomputable section

def Covers (B : ForceBounds) : Prop :=
  ∀ t, B.lower t ≤ -32373 / 10 ∧ 1650 ≤ B.upper t

theorem covers_noisy : Covers noisyRoad := by
  intro t
  norm_num [ForceBounds.lower, ForceBounds.upper, noisyRoad, PACBFForce.limits, table]

theorem covers_ramp : Covers PACBFForce.limits := by
  intro t
  norm_num [ForceBounds.lower, ForceBounds.upper, PACBFForce.limits, table]
  linarith only [(PACBFForce.cd_bounds t).1]

theorem legal {B : ForceBounds} (h : Covers B) (t v : ℝ) :
    force v ∈ (B.box.atTime t).inputs := by
  apply (B.mem_iff t _).mpr
  unfold force
  split <;> constructor <;> linarith only [(h t).1, (h t).2]

def gapOK (x : ℝ × ℝ) : Prop :=
  3 ≤ gap table.l₀ x ∧ 0 ≤ RACBF.Gap.level (3/25) 4 (gap table.l₀ x) (rel table.vp x) 3 0

/-- The comparison gain gives a stronger first-level invariant. At 20 m/s
the available deceleration at c_d = 0.20 covers its derivative loss. -/
def tight (x : ℝ × ℝ) : Prop :=
  3 ≤ gap table.l₀ x ∧ 0 ≤ RACBF.Gap.level (1163/10000) 4 (gap table.l₀ x) (rel table.vp x) 3 0

def residual (x : ℝ × ℝ) (u k₁ k₂ : ℝ) :=
  RACBF.Gap.main k₁ k₂ 4 (9/10) (gap table.l₀ x) (rel table.vp x) 3 0
    (table.acceleration x.1 u) 0

variable {x : ℝ × ℝ} {ω : Noise} {f : ℝ → ℝ × ℝ}

theorem gap_of_tight (h : tight x) : gapOK x := by
  refine ⟨h.1, ?_⟩
  have ht := h.2
  unfold RACBF.Gap.level at ht ⊢
  linarith only [ht, h.1]

private theorem braking (h : x.1 ∈ Icc 3 20) :
    0 ≤ residual x (-32373/10) (1163/10000) 0 := by
  simp only [residual, RACBF.Gap.main, ACCResistance.Model.acceleration, rel,
    show table.mass = 1650 from rfl, show table.vp = 1389 / 100 from rfl]
  rw [← table.moving_eq (show 0 < x.1 by linarith [h.1])]
  simp only [ACCResistance.Model.movingResistance, table]
  linarith only [sq_nonneg (x.1 - 20), h.2]

private theorem driving (h : x.1 ∈ Icc 3 20) (hv : x.1 ≤ 31 / 5)
    (hb : 3 ≤ gap table.l₀ x) : 0 ≤ residual x 1650 (1163/10000) 1 := by
  have hd := table.resistance_pos (show 0 < x.1 by linarith [h.1])
  simp only [residual, RACBF.Gap.main, ACCResistance.Model.acceleration, rel,
    show table.mass = 1650 from rfl, show table.vp = 1389 / 100 from rfl]
  linarith only [hd, hv, hb]

/-- Transfer from the tighter invariant to the actual main row. The
change in residual is (0.12 − 0.1163) times (s − 4 + b − 3). -/
theorem selected_row {u : ℝ} (h : Band u x.1) (hg : tight x) :
    0 ≤ residual x u (3/25) 1 := by
  have h₁ := hg.2
  unfold RACBF.Gap.level at h₁
  have hc : 0 ≤ residual x u (1163/10000) 1 := by
    rcases h with ⟨hv, rfl | ⟨rfl, hu⟩⟩
    · have h₀ := braking (x := x) hv
      unfold residual RACBF.Gap.main at h₀ ⊢
      linarith only [h₀, h₁]
    · exact driving hv hu hg.1
  unfold residual RACBF.Gap.main at hc ⊢
  linarith only [hc, h₁, hg.1]

/-- The chain starts from the tightened first level. During braking its
derivative alone suffices. During acceleration b is nondecreasing. -/
theorem gap_on (h : x.1 ∈ Icc 3 20) (hg : tight x) (hf : Sol ω x (force x.1) f) :
    ∀ t ∈ Icc (0 : ℝ) (1 / 10), tight (f t) := by
  let b := fun t ↦ gap table.l₀ (f t)
  let s := fun t ↦ rel table.vp (f t)
  let u := force x.1
  let acc := fun t ↦ table.acceleration (f t).1 u
  have h₀ : tight (f 0) := by rw [hf.1]; exact hg
  have db (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 10)) :
      HasDerivWithinAt b (s t + ω.w t) (Icc (0 : ℝ) (1 / 10)) t :=
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := f t)).comp_hasDerivWithinAt t (hf.2 t ht)).sub_const _
  have ds (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 10)) :
      HasDerivWithinAt s (-acc t - ω.e t) (Icc (0 : ℝ) (1 / 10)) t := by
    rw [show -acc t - ω.e t = -(acc t + ω.e t) by linarith]
    exact ((hasFDerivAt_fst (𝕜 := ℝ) (p := f t)).comp_hasDerivWithinAt t
      (hf.2 t ht)).const_sub table.vp
  let k₂ : ℝ := if u = -32373 / 10 then 0 else 1
  have hk : 0 ≤ k₂ := by unfold k₂; split <;> norm_num
  have hu : ∀ t ∈ Icc (0 : ℝ) (1 / 10), 0 ≤ residual (f t) u (1163/10000) k₂ := by
    intro t ht
    have hb : Band u (f t).1 := band_on h hf t ht
    unfold k₂
    split
    · next he => rw [he]; exact braking hb.1
    · next he =>
        obtain ⟨hu, hv⟩ := hb.2.resolve_left he
        rw [hu]
        apply driving hb.1 hv
        apply sub_nonneg.mp
        refine nonneg_of_deriv_nonneg_of_neg_on (y := fun τ ↦ b τ - 3)
          (dy := fun τ ↦ s τ + ω.w τ) (a := 0) (b := 1 / 10) (sub_nonneg.mpr h₀.1)
          (fun τ hτ ↦ (db τ hτ).sub_const 3) ?_ t ht
        intro τ hτ _
        have hτv := ((band_on h hf τ hτ).2.resolve_left he).2
        change 0 ≤ 1389 / 100 - (f τ).1 + ω.w τ
        linarith only [hτv, (ω.hw τ hτ).1]
  have hs := RACBF.Gap.safe_on (b := b) (s := s) (a := acc)
    (r := fun _ ↦ 3) (q := fun _ ↦ 0) (ν := fun _ ↦ 0)
    (k₁ := 1163/10000) (j₁ := 1/10) (j₂ := 1) (ra := 1) (ρ := 4) (σ := 9/10)
    (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    h₀.1 h₀.2 (by norm_num) (by norm_num) db ds
    (fun _ _ ↦ hasDerivWithinAt_const _ _ _) (fun _ _ ↦ hasDerivWithinAt_const _ _ _)
    ω.hw ω.he hu (fun _ _ ↦ by norm_num [RACBF.Gap.aux])
  exact fun t ht ↦ ⟨(hs t ht).1, (hs t ht).2.1⟩

def tube (_ : ℕ) : Set (ℝ × ℝ) := {x | x.1 ∈ Icc 3 20 ∧ tight x}

theorem initial : PACBFForce.start ∈ tube 0 := by
  norm_num [tube, tight, PACBFForce.start, gap, rel, table, RACBF.Gap.level]

/-- Use the cost weights from the comparison, changing only the main gain
in the safety program and adding the two noise allowances. -/
def program (B : ForceBounds) (t : ℝ) (x : ℝ × ℝ) :=
  gained (3/25) (5/1000) (495/1000) 3 (1/10) B t 4 (9/10) x 3 0

def stages (B : ForceBounds) (k : ℕ) := program B (tick k)

def policy (_ : ℕ) (x : ℝ × ℝ) := command x 3 0 (force x.1) 0

def flow (_ : ℕ) (x : ℝ × ℝ) (z : Cmd) (ω : Noise) (f : ℝ → ℝ × ℝ) : Prop :=
  Sol ω x z.1.1 f ∧ z.1.2 = 0

theorem auxiliary {k : ℕ} {z : Cmd} (h : flow k x z ω f) (t : ℝ) :
    HasDerivWithinAt (fun _ ↦ (3 : ℝ)) 0 (Icc (0 : ℝ) (1/10)) t ∧
    HasDerivWithinAt (fun _ ↦ (0 : ℝ)) z.1.2 (Icc (0 : ℝ) (1/10)) t := by
  rw [h.2]
  exact ⟨hasDerivWithinAt_const _ _ _, hasDerivWithinAt_const _ _ _⟩

def good (B : ForceBounds) (k : ℕ) (z : Cmd) (t : ℝ) (x : ℝ × ℝ) : Prop :=
  x.1 ∈ Icc 3 20 ∧ gapOK x ∧ z.1.1 ∈ (B.box.atTime (tick k + t)).inputs ∧
  (program B (tick k + t) x).Feasible (command x 3 0 z.1.1 z.1.2) ∧
  ∀ w ∈ Icc (-4 : ℝ) 4, 0 ≤ rel table.vp x + w - 0 + 3/25 * (gap table.l₀ x - 3)

private theorem feasible {B : ForceBounds} {u t : ℝ}
    (hu : u ∈ (B.box.atTime t).inputs) (hb : Band u x.1) (hg : tight x) :
    (program B t x).Feasible (command x 3 0 u 0) :=
  (gained_command_iff _ _ _ _ _ _ _ _ _ _ _ _).mpr
    ⟨hu, by norm_num [RACBF.Gap.aux], selected_row hb hg⟩

/-- The same feedback certifies every finite horizon, for any time-varying
force bounds containing both commands over every hold. -/
theorem all_steps (B : ForceBounds) (h : Covers B) (N : ℕ) :
    Program.RobustRun (stages B) policy flow (good B) (1 / 10) N 0 PACBFForce.start := by
  refine Program.robustRun_of_tube _ _ _ _ _ tube ?_ ?_ ?_ N initial
  · intro k x hx
    refine feasible (legal h _ _) ⟨hx.1, ?_⟩ hx.2
    unfold force
    split
    · exact Or.inr ⟨rfl, by linarith⟩
    · exact Or.inl rfl
  · intro k x hx ω
    obtain ⟨f, hf⟩ := exists_sol ω x hx.1
    exact ⟨f, hf, rfl⟩
  · intro k x hx ω f hs
    have hf : Sol ω x (force x.1) f := hs.1
    have hg := gap_on hx.1 hx.2 hf
    have hend : (1 / 10 : ℝ) ∈ Icc 0 (1/10) := right_mem_Icc.mpr (by norm_num)
    refine ⟨hf.1, ?_, (band_on hx.1 hf _ hend).1, hg _ hend⟩
    intro t ht
    have hb := band_on hx.1 hf t ht
    have hu := legal h (tick k + t) x.1
    have hOK := gap_of_tight (hg t ht)
    exact ⟨hb.1, hOK, hu, feasible hu hb (hg t ht),
      (RACBF.Gap.level_iff (by norm_num) _ _ _ _ _).mp hOK.2⟩

theorem road300 :
    Program.RobustRun (stages noisyRoad) policy flow (good noisyRoad) (1 / 10)
      300 0 PACBFForce.start :=
  all_steps noisyRoad covers_noisy 300

theorem ramp300 :
    Program.RobustRun (stages PACBFForce.limits) policy flow (good PACBFForce.limits) (1 / 10)
      300 0 PACBFForce.start :=
  all_steps PACBFForce.limits covers_ramp 300

end
end Examples.RACBFFull
