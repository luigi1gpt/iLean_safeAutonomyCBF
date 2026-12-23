module

import ILeanSafeAutonomyCBF.Learning.SearchPriority
import all IntegralDemo.ParameterSearch

/-! # Strict search on an actual one-step integrator experiment

From a positive gain p, the first perturbation tests zero and fails
screening. The second tests 2p. Both p and 2p attain the boundary score
zero, so a measured zero secant ends the run.
-/

open Set SafeAutonomyCBF.Learning
open IntegralDemo.ParameterSearch

namespace IntegralDemo.SearchPriority

noncomputable section

def axis (_ : Unit) : ℝ := 1

def perturb (k : ℕ) (p : ℝ) (_ : Unit) : ℝ := if k = 2 then -p else p

def L : Search ℝ where
  H := id
  β := id
  box := Icc (-1) 1
  step := 1
  positive := zero_lt_one
  estimate k _ := if k = 2 then none else some 0

variable {p : ℝ} {z : ℝ × ℝ}

/-- No coordinate is usable at budget two. A zero gain fails the original
screen even though the zero-state trajectory is still an ODE solution. -/
theorem missing (p : ℝ) : L.UsesSecants A axis (perturb 2 p) 2 (p, 0) := by
  rintro ⟨_, _, _, d, hv, _⟩
  have hf := (hv.1.1 () 0 Nat.zero_lt_one).1
  change 0 < p + (-p) • (1 : ℝ) at hf
  rw [smul_eq_mul, mul_one, add_neg_cancel] at hf
  exact lt_irrefl _ hf

/-- A successful perturbation supplies the zero slope without zero filling. -/
theorem measured (hp : 0 < p) : L.UsesSecants A axis (perturb 1 p) 1 (p, 0) := by
  have h : Secant A (p, 0) 1 p 0 := by
    refine ⟨hp.ne', 0, ?_, by simp⟩
    simpa only [smul_eq_mul, mul_one] using verified (add_pos hp hp)
  exact ⟨⟨(), 0, h⟩, fun _ ↦ .inl h⟩

theorem stops (hp : 0 < p) : L.StrictRun A axis perturb 1 (p, 0) (p, 0) :=
  .stationary (measured hp) rfl

theorem forced (h : L.StrictRun A axis perturb 1 (p, 0) z) : z = (p, 0) :=
  h.zero_result rfl

theorem skip_then_stop (hp : 0 < p) : L.StrictRun A axis perturb 2 (p, 0) (p, 0) :=
  .missing (missing p) rfl (stops hp)

private theorem best (hp : 0 < p) : Offline.Best A.Verified (p, 0) := by
  refine ⟨verified hp, fun y hy ↦ ?_⟩
  obtain ⟨t, _, he⟩ := hy.2.2
  exact (show 0 = y.2 from he).le

/-- Reuse the existing downstream physical safety proof as well as both
invariants of the strict execution. The search budget counts two rounds,
while each successful physical experiment executes one held input. -/
theorem result :
    ∃ z, L.StrictRun A axis perturb 2 (1, 0) z ∧ A.Verified z ∧
      Offline.Best A.Verified z ∧ z.2 = 0 ∧ O.Feasible z.1 ∧ O.Safe (trial z.1) := by
  have hr := skip_then_stop zero_lt_one
  have hs := returned_safe hr.toRun
  have hb := hr.preserve_best (best zero_lt_one)
  exact ⟨_, hr, (hr.verified (verified zero_lt_one)).1, hb.1, hb.2, hs.1, hs.2.1⟩

/-- Every verified gain is positive and its measured boundary margin is zero. -/
theorem consistent (k : ℕ) (x : ℝ × ℝ) (hx : A.Verified x) :
    L.UsesSecants A axis (perturb (k + 1) x.1) (k + 1) x := by
  obtain ⟨p, d⟩ := x
  have hp : 0 < p := (hx.1.1 () 0 Nat.zero_lt_one).1
  have hd : d = 0 := hx.2.2.unique (verified hp).2.2
  subst d
  by_cases he : k + 1 = 2
  · rw [he]
    exact missing p
  · have h₁ : (1 : ℕ) ≠ 2 := by decide
    simpa only [Search.UsesSecants, L, perturb, he, h₁, ite_false] using measured hp

/-- The only missing estimate occurs at budget two, where the next
measurement is available. All positive budgets return the initial pair. -/
theorem unique (n : ℕ) (hp : 0 < p) :
    ∃! y, L.StrictRun A axis perturb (n + 1) (p, 0) y := by
  have same {y} (h : L.StrictRun A axis perturb (n + 1) (p, 0) y) : y = (p, 0) := by
    by_cases he : n + 1 = 2
    · rw [he] at h
      exact forced ((Search.missing_iff (n := 1) (perturb := perturb) (missing p) rfl).mp h)
    · exact h.zero_result (ite_eq_right he)
  obtain ⟨z, hz⟩ := Search.exists_strictRun (L := L) (axis := axis) (perturb := perturb)
    consistent (n + 1) (verified hp)
  exact ⟨z, hz, fun _ hy ↦ (same hy).trans (same hz).symm⟩

end
end IntegralDemo.SearchPriority
