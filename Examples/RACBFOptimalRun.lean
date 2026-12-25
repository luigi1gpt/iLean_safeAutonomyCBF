module

public import Examples.RACBFFullFlow
public import Examples.RACBFOptimal
public import Examples.RACBFProjection
public import Examples.PACBFPolicy
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Conditional recursion of optimized RACBF commands in §6.3.3

The state contains speed, separation, auxiliary displacement and auxiliary
velocity. At a switch the new optimization uses the actual endpoint of all
four coordinates. Every minimizer must work against every allowed disturbance.
The one-step hypotheses concern physical solvability, speed, force and the
two held terminal rows. They do not assume feasibility at the next sample.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.PACBF
open Examples.ACC (gap rel)
open Examples.ACCResistance (table)
open Examples.RACBFACC (Cmd command gained gained_command_iff margin optimum_iff feasible_iff)
open Examples.RACBFFull (Noise Sol)
open Examples.PACBFACC (tick next_tick)

namespace Examples.RACBFOptimalRun

@[expose] public noncomputable section

abbrev State := (ℝ × ℝ) × (ℝ × ℝ)

def program (k : ℝ) (B : ForceBounds) (t : ℝ) (y : State) :=
  gained k (5 / 1000) (495 / 1000) 3 (1 / 10) B t 4 (9 / 10) y.1 y.2.1 y.2.2

def Ready (k : ℝ) (B : ForceBounds) (t : ℝ) (y : State) : Prop :=
  y.1.1 ∈ Ioc 0 30 ∧ y.2.1 ≤ gap table.l₀ y.1 ∧
  0 ≤ RACBF.Gap.level k 4 (gap table.l₀ y.1) (rel table.vp y.1) y.2.1 y.2.2 ∧
  1 ≤ y.2.1 ∧ 0 ≤ y.2.2 + 1 / 10 * (y.2.1 - 1) ∧
  0 ≤ margin k B t 4 (9 / 10) y.1 y.2.1 y.2.2

def Flow (y : State) (z : Cmd) (ω : Noise) (f : ℝ → State) : Prop :=
  f 0 = y ∧ Sol ω y.1 z.1.1 (fun s ↦ (f s).1) ∧
  ∀ s ∈ Icc (0 : ℝ) (1 / 10),
    HasDerivWithinAt (fun τ ↦ (f τ).2.1) (f s).2.2 (Icc 0 (1 / 10)) s ∧
    HasDerivWithinAt (fun τ ↦ (f τ).2.2) z.1.2 (Icc 0 (1 / 10)) s

def Held (k : ℝ) (B : ForceBounds) (t : ℝ) (z : Cmd) (y : State) : Prop :=
  y.1.1 ∈ Ioc 0 30 ∧ z.1 ∈ RACBFACC.hardAt k B t 4 (9 / 10) y.1 y.2.1 y.2.2

/-- Slacks are recomputed pointwise, while the force and ν do not change. -/
def Good (k : ℝ) (B : ForceBounds) (t : ℝ) (z : Cmd) (y : State) : Prop :=
  Ready k B t y ∧ 1 ≤ gap table.l₀ y.1 ∧ z.1.1 ∈ (B.box.atTime t).inputs ∧
  (program k B t y).Feasible (command y.1 y.2.1 y.2.2 z.1.1 z.1.2) ∧
  ∀ w ∈ Icc (-4 : ℝ) 4, 0 ≤ rel table.vp y.1 + w - y.2.2 + k * (gap table.l₀ y.1 - y.2.1)

variable {k t : ℝ} {B : ForceBounds} {y : State} {z : Cmd} {ω : Noise} {f : ℝ → State}

theorem optimum (h : Ready k B t y) : ∃ z, (program k B t y).IsOptimal z :=
  (optimum_iff _ _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num)).mpr
    ((feasible_iff _ _ _ _ _ _ _ _ _ _ _ _).mpr h.2.2.2.2.2)

/-- The only existence premise needed for a hold concerns the physical ODE. -/
theorem flow_exists (h : ∃ g, Sol ω y.1 z.1.1 g) : ∃ f, Flow y z ω f := by
  obtain ⟨g, hg⟩ := h
  let q (s : ℝ) := y.2.2 + z.1.2 * s
  let r (s : ℝ) := y.2.1 + y.2.2 * s + z.1.2 / 2 * s ^ 2
  refine ⟨fun s ↦ (g s, r s, q s), by simp [r, q, hg.1], hg, ?_⟩
  intro s _
  have hi := hasDerivAt_id' s
  have hr : HasDerivAt r (q s) s := by
    convert! ((hi.const_mul y.2.2).const_add y.2.1).add
      ((hi.pow 2).const_mul (z.1.2 / 2)) using 1
    norm_num [q]
    ring
  have hq : HasDerivAt q z.1.2 s := by
    simpa only [mul_one] using (hi.const_mul z.1.2).const_add y.2.2
  exact ⟨hr.hasDerivWithinAt, hq.hasDerivWithinAt⟩

/-- A closed hold of the two rows propagates both initial chains. The
same physical and auxiliary inputs witness nonnegative margin at the end. -/
theorem guarded (hk : 0 ≤ k) (hy : Ready k B t y) (hf : Flow y z ω f)
    (hh : ∀ s ∈ Icc (0 : ℝ) (1 / 10), Held k B (t + s) z (f s)) :
    ∀ s ∈ Icc (0 : ℝ) (1 / 10), Good k B (t + s) z (f s) := by
  let b := fun s ↦ gap table.l₀ (f s).1
  let v := fun s ↦ rel table.vp (f s).1
  let a := fun s ↦ table.acceleration (f s).1.1 z.1.1
  have db (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (1 / 10)) :
      HasDerivWithinAt b (v s + ω.w s) (Icc 0 (1 / 10)) s :=
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := (f s).1)).comp_hasDerivWithinAt s
      (hf.2.1.2 s hs)).sub_const _
  have dv (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (1 / 10)) :
      HasDerivWithinAt v (-a s - ω.e s) (Icc 0 (1 / 10)) s := by
    rw [show -a s - ω.e s = -(a s + ω.e s) by ring]
    exact ((hasFDerivAt_fst (𝕜 := ℝ) (p := (f s).1)).comp_hasDerivWithinAt s
      (hf.2.1.2 s hs)).const_sub table.vp
  have h₀ : Ready k B t (f 0) := by rw [hf.1]; exact hy
  have h := RACBF.Gap.safe_on (b := b) (s := v) (a := a) (r := fun s ↦ (f s).2.1)
    (q := fun s ↦ (f s).2.2) (ν := fun _ ↦ z.1.2) (w := ω.w) (e := ω.e)
    (k₂ := 1) (j₁ := 1 / 10) (j₂ := 1) (ra := 1) (ρ := 4) (σ := 9 / 10)
    hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    h₀.2.1 h₀.2.2.1 h₀.2.2.2.1 h₀.2.2.2.2.1 db dv
    (fun s hs ↦ (hf.2.2 s hs).1) (fun s hs ↦ (hf.2.2 s hs).2)
    ω.hw ω.he (fun s hs ↦ (hh s hs).2.2.2) (fun s hs ↦ (hh s hs).2.2.1)
  intro s hs
  obtain ⟨hb, hl, hr, hq, he, _⟩ := h s hs
  have hz : (program k B (t + s) (f s)).Feasible
      (command (f s).1 (f s).2.1 (f s).2.2 z.1.1 z.1.2) :=
    (gained_command_iff _ _ _ _ _ _ _ _ _ _ _ _).mpr (hh s hs).2
  have hm := (feasible_iff k (5 / 1000) (495 / 1000) 3 (1 / 10) B (t+s) 4 (9 / 10)
    (f s).1 (f s).2.1 (f s).2.2).mp ⟨_, hz⟩
  exact ⟨⟨(hh s hs).1, hb, hl, hr, hq, hm⟩, he, (hh s hs).2.1, hz,
    (RACBF.Gap.level_iff (by norm_num) _ _ _ _ _).mp hl⟩

/-- Every actual optimal prefix, with no feasibility or safety filter
on its successors. Noise may be chosen after the command at each step. -/
inductive Reachable (k : ℝ) (B : ForceBounds) (start : State) : ℕ → State → Prop
  | initial : Reachable k B start 0 start
  | next {i : ℕ} {x : State} {z : Cmd} {ω : Noise} {f : ℝ → State}
      (prev : Reachable k B start i x) (opt : (program k B (tick i) x).IsOptimal z)
      (flow : Flow x z ω f) : Reachable k B start (i + 1) (f (1 / 10))

/-- The terminal sample has an optimizer as well. Every earlier optimizer
admits a hold for each disturbance and all such holds admit continuation. -/
def Run (k : ℝ) (B : ForceBounds) : ℕ → ℕ → State → Prop
  | 0, i, x => Ready k B (tick i) x ∧ ∃ z, (program k B (tick i) x).IsOptimal z
  | n + 1, i, x => (∃ z, (program k B (tick i) x).IsOptimal z) ∧
      ∀ z, (program k B (tick i) x).IsOptimal z → ∀ ω, (∃ f, Flow x z ω f) ∧
        ∀ f, Flow x z ω f → (∀ s ∈ Icc (0 : ℝ) (1 / 10), Good k B (tick i + s) z (f s)) ∧
          Run k B n (i + 1) (f (1 / 10))

/-- Local assumptions need only hold on states reachable by the optimizer.
No comparison with a prescribed backup policy is required. -/
theorem all_steps {N : ℕ} (hk : 0 ≤ k) (hy : Ready k B 0 y)
    (check : ∀ i < N, ∀ x, Reachable k B y i x → Ready k B (tick i) x →
      ∀ z, (program k B (tick i) x).IsOptimal z → ∀ ω,
      (∃ g, Sol ω x.1 z.1.1 g) ∧
      ∀ f, Flow x z ω f → ∀ s ∈ Icc (0 : ℝ) (1 / 10), Held k B (tick i + s) z (f s)) :
    Run k B N 0 y := by
  suffices h : ∀ n i, i + n ≤ N → ∀ x, Reachable k B y i x → Ready k B (tick i) x →
      Run k B n i x from h N 0 (by omega) y .initial (by simpa [tick] using hy)
  intro n
  induction n with
  | zero =>
    intro i _ x _ hx
    exact ⟨hx, optimum hx⟩
  | succ n ih =>
    intro i hi x hx hr
    rw [Run]
    refine ⟨optimum hr, ?_⟩
    intro z hz ω
    obtain ⟨hex, hh⟩ := check i (by omega) x hx hr z hz ω
    refine ⟨flow_exists hex, ?_⟩
    intro f hf
    have hg := guarded hk hr hf (hh f hf)
    refine ⟨hg, ih (i + 1) (by omega) _ (.next hx hz hf) ?_⟩
    rw [next_tick]
    exact (hg _ (right_mem_Icc.mpr (by norm_num))).1

theorem of_ready {N : ℕ} (hk : 0 ≤ k) (hy : Ready k B 0 y)
    (check : ∀ i < N, ∀ x, Ready k B (tick i) x →
      ∀ z, (program k B (tick i) x).IsOptimal z → ∀ ω,
      (∃ g, Sol ω x.1 z.1.1 g) ∧
      ∀ f, Flow x z ω f → ∀ s ∈ Icc (0 : ℝ) (1 / 10), Held k B (tick i + s) z (f s)) :
    Run k B N 0 y :=
  all_steps hk hy (fun i hi x _ ↦ check i hi x)

/-- Sufficient sampled reserves for a held command. Supply bounds on
increases of acceleration and speed, loss of distance, and absolute
changes of both auxiliary states. The same budgets can cover a whole
hold. The two row tests only use data at the sample y. -/
theorem held_of_losses {x : State} {da dv db dr dq : ℝ}
    (hk : 0 ≤ k) (hv : x.1.1 ∈ Ioc 0 30) (hu : z.1.1 ∈ (B.box.atTime t).inputs)
    (ha : table.acceleration x.1.1 z.1.1 - table.acceleration y.1.1 z.1.1 ≤ da)
    (hs : x.1.1 - y.1.1 ≤ dv) (hb : y.1.2 - x.1.2 ≤ db)
    (hr : |x.2.1 - y.2.1| ≤ dr) (hq : |x.2.2 - y.2.2| ≤ dq)
    (hm : da + (k + 1) * (dv + dq) + k * (db + dr) ≤
      RACBF.Gap.main k 1 4 (9 / 10) (gap table.l₀ y.1) (rel table.vp y.1) y.2.1 y.2.2
        (table.acceleration y.1.1 z.1.1) z.1.2)
    (haux : 11 / 10 * dq + 1 / 10 * dr ≤ RACBF.Gap.aux (1 / 10) 1 1 y.2.1 y.2.2 z.1.2) :
    Held k B t z x := by
  obtain ⟨hr₁, hr₂⟩ := abs_le.mp hr
  obtain ⟨hq₁, hq₂⟩ := abs_le.mp hq
  refine ⟨hv, hu, ?_, ?_⟩
  · unfold RACBF.Gap.aux at haux ⊢
    linarith only [haux, hr₁, hq₁]
  · have hs' := mul_le_mul_of_nonneg_left (add_le_add hs hq₂) (add_nonneg hk zero_le_one)
    have hb' := mul_le_mul_of_nonneg_left (add_le_add hb hr₂) hk
    unfold RACBF.Gap.main gap rel at hm ⊢
    linarith only [hm, ha, hs', hb']

end
end Examples.RACBFOptimalRun
