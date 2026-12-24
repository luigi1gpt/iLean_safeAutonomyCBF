module

import ILeanSafeAutonomyCBF
import all IntegralDemo.PACBF

/-! # A downstream implementation of the conditional Theorem 6.3

Use the existing scalar integrator, a singleton moving-box instance
and the normalized quadratic objective with no auxiliary blocks.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.PACBF IntegralDemo.ParameterAdaptive

namespace IntegralDemo.AdaptiveQP

noncomputable section

def design : Design ℝ Z ℝ Unit D where
  order := Nat.one_pos
  plant := S
  aux := A
  bounds := ⟨fun _ ↦ ContinuousLinearMap.id ℝ ℝ, fun _ _ ↦ 1, fun _ _ ↦ 1,
    fun _ ↦ ⟨_, LipschitzWith.const _⟩, fun _ ↦ ⟨_, LipschitzWith.const _⟩⟩
  error _ _ := 0
  rate _ := 1
  rate_pos _ := zero_lt_one
  objective := ⟨fun s ↦ s ^ 2, 1, 1 / 2, 0, 0, 1 / 2, 1, 0, 0, 1⟩

abbrev Cmd := Choice (ℝ × Z) 0

def Q (i : ℕ) (x : ℝ) : Program (ℝ × Z) 0 := design.point i (x, 0)

def z : Cmd := ((1, 0), 1, 0)

theorem quadratic (i : ℕ) (x : ℝ) : IsQuadraticObjective (Q i x).cost :=
  design.quadratic_cost (U := ℝ) i (x, 0) isQuadraticObjective_norm_sq

theorem allowed (i : ℕ) (x : ℝ) (hx : 0 ≤ x) : (Q i x).Feasible z := by
  refine ⟨⟨admissible i (x, 0), fun _ ↦ ⟨le_rfl, le_rfl⟩⟩, zero_le_one, ?_, fun j ↦ j.elim0⟩
  change 0 ≤ value S A D (x, 0) 0 (1, 0) + 1 * x
  rw [row, zero_mul, add_zero, one_mul]
  exact add_nonneg zero_le_one hx

theorem best (i : ℕ) (x : ℝ) (hx : 0 ≤ x) : (Q i x).IsOptimal z := by
  refine ⟨allowed i x hx, fun w hw ↦ ?_⟩
  have hu : w.1.1 = 1 := le_antisymm (hw.1.2 ()).2 (hw.1.2 ()).1
  have hv (v : Cmd) : (Q i x).cost v =
      1 / 2 * ‖v.1.1‖ ^ 2 + 1 / 2 * (v.2.1 - 1) ^ 2 := by
    change (Objective.normalized (n := 0)
      ⟨fun s ↦ s ^ 2, 1, 1 / 2, 0, 0, 1 / 2, 1, 0, 0, 1⟩ v.1.1 v.1.2 v.2.2 v.2.1) = _
    simp [Objective.normalized]
  rw [hv, hv, hu]
  change (1 : ℝ) / 2 * ‖(1 : ℝ)‖ ^ 2 + 1 / 2 * (1 - 1) ^ 2 ≤ _
  rw [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sq_nonneg _))

/-- Exact unit-time update of the scalar plant. -/
def step (_ : ℕ) (x : ℝ) (w : Cmd) (y : ℝ) : Prop := y = x + w.1.1

theorem all_depths (N : ℕ) : Program.Recursive Q step N 0 1 := by
  apply Program.recursive_of_invariant Q step (fun _ ↦ Ici 0) (T := N)
  · exact fun i _ x hx ↦ (Q i x).isFeasible_iff.mp ⟨z, allowed i x hx⟩
  · exact fun i _ x hx _ ↦ ⟨z, best i x hx⟩
  · exact fun _ _ _ _ _ _ ↦ ⟨_, rfl⟩
  · rintro i _ x hx w hw y rfl
    exact add_nonneg hx hw.1.1.1.1.1
  · omega
  · exact zero_le_one

example : Program.Recursive Q step 60 0 1 := all_depths 60

/-- A concrete continuous-time hold gives a safe interval and a feasible
endpoint even with a new (unrestricted) terminal objective. -/
theorem held (d : ℝ) (hd : 0 < d) (next : Cmd → ℝ) :
    (∀ t ∈ Icc 0 d, path t ∈ safe S A D t ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1) ∧
      (atPoint S A D d (path d) (Icc 0 1) (fun _ ↦ 0) next).IsFeasible := by
  have h (t : ℝ) (ht : t ∈ Icc 0 d) :
      z.1 ∈ PACBF.inputs S A D (value S A D) t (path t) z.2.1 ∧
      z.1.1 ∈ Icc (0 : ℝ) 1 := by
    refine ⟨⟨admissible _ _, ?_⟩, zero_le_one, le_rfl⟩
    rw [row]
    exact add_nonneg zero_le_one (mul_nonneg zero_le_one (add_nonneg ht.1 zero_le_one))
  apply certificate.held_successor (box := fun _ ↦ Icc 0 1)
    (z := z) (soft := fun _ ↦ 0) (cost := next) regular signs hd initial
  · apply (atPoint_feasible_iff S A D 0 (path 0) (Icc 0 1) (fun _ ↦ 0) next z).mpr
    exact ⟨(h 0 (left_mem_Icc.mpr hd.le)).1, ⟨zero_le_one, le_rfl⟩, zero_le_one,
      fun _ ↦ le_rfl⟩
  · exact IsSolutionOn.mono (T := Ici 0) solution Icc_subset_Ici_self
  · exact fun t ht ↦ h t (Ico_subset_Icc_self ht)
  · convert isClosed_Icc (a := (0 : ℝ)) (b := d) using 1
    exact Set.ext fun t ↦ ⟨fun ht ↦ ht.1, fun ht ↦ ⟨ht, h t ht⟩⟩

end

end IntegralDemo.AdaptiveQP
