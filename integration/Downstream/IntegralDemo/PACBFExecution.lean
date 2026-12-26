module

import ILeanSafeAutonomyCBF
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Two different disturbed paths with the same sampled endpoint

The model specifies its exact flow on each unit interval. The commanded
auxiliary rate is one. The algebraic slack must track the growing state.
-/

open Set SafeAutonomyCBF.PACBF SafeAutonomyCBF.AdaptiveComparison

namespace IntegralDemo.PACBFExecution

noncomputable section

abbrev State := ℝ × ℝ
abbrev Cmd := Choice (ℝ × ℝ) 1

def Q (_ : ℕ) (y : State) : Program (ℝ × ℝ) 1 where
  domain := {w | 0 ≤ w.2 + y.2}
  offset := Prod.fst
  slope := y.1
  soft _ _ := y.2
  cost z := z.1.1 ^ 2 + (z.1.2 - 1) ^ 2 + (z.2.1 - 1) ^ 2 + (z.2.2 0 - y.2) ^ 2

def pick (_ : ℕ) (y : State) : Cmd := ((0, 1), 1, fun _ ↦ y.2)
def K (_ : ℕ) : Set State := {y | 1 ≤ y.1 ∧ 0 ≤ y.2}

theorem feasible {i : ℕ} {y : State} (hx : 3 / 4 ≤ y.1) (hp : 0 ≤ y.2) :
    (Q i y).Feasible (pick i y) := by
  exact ⟨show 0 ≤ 1 + y.2 by linarith, zero_le_one,
    show 0 ≤ 0 + 1 * y.1 by linarith, fun _ ↦ le_rfl⟩

theorem opt {i : ℕ} {y : State} (hy : y ∈ K i) : (Q i y).IsOptimal (pick i y) := by
  refine ⟨feasible (le_trans (by norm_num) hy.1) hy.2, fun w _ ↦ ?_⟩
  simp only [Q, pick, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero]
  exact add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
    (sq_nonneg _)

theorem unique {i : ℕ} {y : State} (hy : y ∈ K i) {z : Cmd} (hz : (Q i y).IsOptimal z) :
    z = pick i y := by
  obtain ⟨⟨u, v⟩, r, d⟩ := z
  have h := hz.2 _ (opt hy).1
  simp only [Q, pick, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero] at h
  have hs := sq_nonneg (d 0 - y.2)
  have hr := sq_nonneg (r - 1)
  have hv := sq_nonneg (v - 1)
  have hu := sq_nonneg u
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · change u = 0
    nlinarith
  · change v = 1
    nlinarith
  · change r = 1
    nlinarith
  · change d = fun _ ↦ y.2
    funext j
    rw [Subsingleton.elim j 0]
    nlinarith

def sign (ω : Bool) : ℝ := if ω then 1 else -1

def path (y : State) (z : Cmd) (ω : Bool) (t : ℝ) : State :=
  (y.1 + z.1.1 * t + sign ω * t * (1 - t), y.2 + z.1.2 * t)

theorem dynamics (y : State) (z : Cmd) (ω : Bool) (t : ℝ) :
    HasDerivAt (path y z ω) (z.1.1 + sign ω * (1 - 2 * t), z.1.2) t := by
  have d := hasDerivAt_id' t
  have a := (d.const_mul z.1.1).const_add y.1
  have b := (d.const_mul (sign ω)).mul (d.const_sub 1)
  have c := (d.const_mul z.1.2).const_add y.2
  convert (a.add b).prodMk c using 1
  · rfl
  ext <;> ring

def flow (_ : ℕ) (y : State) (z : Cmd) (ω : Bool) (f : ℝ → State) : Prop :=
  EqOn f (path y z ω) (Icc 0 1)

def good (_ : ℕ) (_ : Cmd) (_ : ℝ) (y : State) : Prop := 3 / 4 ≤ y.1 ∧ 0 ≤ y.2
def check (i : ℕ) (y : State) (z : Cmd) (_ : Bool) (f : ℝ → State) : Prop :=
  f 0 = y ∧ ∀ t ∈ Icc (0 : ℝ) 1, good i z t (f t)
def finish (_ : ℕ) (f : ℝ → State) := f 1
def step (_ : ℕ) (y : State) (_ : Cmd) (a : State) : Prop := a = (y.1, y.2 + 1)

theorem endpoint {i : ℕ} {y : State} {ω : Bool} {f : ℝ → State}
    (hf : flow i y (pick i y) ω f) : f 1 = (y.1, y.2 + 1) := by
  rw [hf (right_mem_Icc.mpr zero_le_one)]
  simp [path, pick]

theorem valid {i : ℕ} {y : State} (hy : y ∈ K i) {ω : Bool} {f : ℝ → State}
    (hf : flow i y (pick i y) ω f) : check i y (pick i y) ω f := by
  constructor
  · rw [hf (left_mem_Icc.mpr zero_le_one)]
    simp [path]
  intro t ht
  rw [hf ht]
  simp only [path, pick, good, zero_mul, add_zero, one_mul]
  obtain ⟨hx, hp⟩ := hy
  obtain ⟨h₀, h₁⟩ := ht
  refine ⟨?_, add_nonneg hp h₀⟩
  cases ω <;> norm_num [sign] <;> nlinarith [sq_nonneg (t - 1 / 2)]

/-- Endpoint equality cannot transfer the stronger lower bound x ≥ 1. -/
theorem midpoint :
    let y : State := (1, 0)
    let z := pick 0 y
    path y z true 1 = path y z false 1 ∧
      (path y z true (1/2)).1 = 5/4 ∧ (path y z false (1/2)).1 = 3/4 := by
  norm_num [path, pick, sign]

theorem along {p : ℕ → State → Cmd → Prop} {i n : ℕ} {y : State} (hy : y ∈ K i)
    (h : ∀ j a, a ∈ K j → p j a (pick j a)) : Sampled.Along Q flow finish p n i y := by
  refine Sampled.along_of_invariant K (T := i + n) ?_ ?_ le_rfl hy
  · intro j _ a ha z hz
    rw [unique ha hz]
    exact h j a ha
  · intro j _ a ha z hz ω f hf
    rw [unique ha hz] at hf
    unfold finish
    rw [endpoint hf]
    exact ⟨ha.1, add_nonneg ha.2 zero_le_one⟩

theorem robust {i : ℕ} {y : State} (hy : y ∈ K i) (n : ℕ) :
    Sampled.RobustOptimal Q flow check finish n i y := by
  refine Sampled.robustOptimal_of_coverage (step := step) ?_ ?_ ?_ ?_
  · refine Program.recursive_of_invariant Q step K (T := i + n)
      (fun j _ a ha ↦ (Q j a).isFeasible_iff.mp ⟨_, (opt ha).1⟩)
      (fun _ _ _ ha _ ↦ ⟨_, opt ha⟩) (fun _ _ a _ _ _ ↦ ⟨(a.1, a.2 + 1), rfl⟩)
      ?_ le_rfl hy
    rintro j _ a ha z _ b hb
    rw [show b = (a.1, a.2 + 1) from hb]
    exact ⟨ha.1, add_nonneg ha.2 zero_le_one⟩
  · exact along hy fun _ _ _ _ _ hf ↦ endpoint hf
  · exact along hy fun _ _ ha _ _ hf ↦ valid ha hf
  · exact along hy fun _ a _ ω ↦ ⟨path a _ ω, fun _ _ ↦ rfl⟩

def current (i : ℕ) (_ : ℝ) (y : State) := Q i y
def rebuild (i : ℕ) (_ : Cmd) (_ : ℝ) (y : State) := pick i y

theorem checked {i : ℕ} {y : State} (hy : y ∈ K i) (n : ℕ) :
    Program.RobustRun Q pick flow (Program.Checked current rebuild good) 1 n i y := by
  apply (Program.robustRun_checked_iff ?_).mpr
  · exact Sampled.RobustOptimal.robustRun (robust hy n) (along hy fun _ _ ha ↦ opt ha)
  · exact fun _ _ _ _ _ _ _ hg ↦ ⟨⟨rfl, rfl⟩, feasible hg.1 hg.2⟩

theorem execute (n : ℕ) :
    Program.RobustRun Q pick flow
      (fun i z t a ↦ good i z t a ∧ (current i t a).HeldFeasible z) 1 n 0 (1, 0) :=
  (checked ⟨le_rfl, le_rfl⟩ n).heldFeasible

theorem slack_changes (ω : Bool) {t : ℝ} (ht : 0 < t) :
    let y : State := (1, 0)
    let z := pick 0 y
    ¬ (Q 0 (path y z ω t)).Feasible z := by
  intro y z h
  have hs := h.2.2.2 0
  change 0 + 1 * t ≤ (0 : ℝ) at hs
  linarith

end

end IntegralDemo.PACBFExecution
