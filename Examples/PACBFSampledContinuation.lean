module

public import Examples.PACBFSampledBoundary
import ILeanSafeAutonomyCBF.Dynamics.ConstantInput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A single amendment at the activation node of counterexample 130

The original program already forces the viable physical input at each
later boundary state. Only at the first hit (x,s) = (0,0) is an extra
constraint needed along this run. This does not restore the violated
main row on the first open sampling interval.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.PACBF

namespace Examples.PACBFSampled

@[expose] public noncomputable section

/-- Change the feasible set only at the specified sample and state. -/
def repaired (k : ℕ) (y : State) : Program W 0 :=
  if k = 1 ∧ y = path 1 then boundaryProgram else point k y

theorem repaired_cost (k : ℕ) (y : State) : (repaired k y).cost = cost := by
  unfold repaired
  split <;> rfl

/-- At any later boundary point the original row and the physical box
force u₁ = 0 and u₂ = −1, with no restriction on r beyond r ≥ 0. -/
theorem later_feasible_iff {t : ℝ} (ht : 1 < t) (z : Cmd) :
    (point t (stationary 0 t)).Feasible z ↔ boundaryProgram.Feasible z := by
  rw [boundaryProgram_feasible, feasible_iff, feasible_iff, exact_value, exact_value]
  norm_num [stationary, path]
  constructor
  · rintro ⟨hu, hr, h⟩
    have hp : 0 < 3 * (t - 1) ^ 2 :=
      mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr ht))
    have hb : z.1.1 1 = -1 := by
      apply le_antisymm _ (hu 1).1
      apply le_of_not_gt
      intro hlt
      linarith [mul_pos hp (show 0 < 1 + z.1.1 1 by linarith), (hu 0).2]
    exact ⟨⟨hu, hr, by rw [hb] at h; linarith⟩, hb⟩
  · rintro ⟨⟨hu, hr, h⟩, hb⟩
    exact ⟨hu, hr, by rw [hb]; linarith⟩

theorem repaired_feasible_iff {k : ℕ} (hk : 1 ≤ k) (z : Cmd) :
    (repaired k (stationary 0 k)).Feasible z ↔ boundaryProgram.Feasible z := by
  rcases eq_or_lt_of_le hk with h | h
  · subst k
    simp only [Nat.cast_one, repaired, boundary_continuation.1, and_self, ↓reduceIte]
  · unfold repaired
    rw [ite_eq_right (fun he ↦ h.ne he.1.symm)]
    exact later_feasible_iff (by exact_mod_cast h) z

theorem repaired_optimal_iff {k : ℕ} (hk : 1 ≤ k) (z : Cmd) :
    (repaired k (stationary 0 k)).IsOptimal z ↔ z = boundaryOpt := by
  have ho : (repaired k (stationary 0 k)).IsOptimal z ↔ boundaryProgram.IsOptimal z := by
    simp only [Program.IsOptimal, repaired_feasible_iff hk, repaired_cost]
    rfl
  exact ho.trans ⟨boundary_unique z, fun h ↦ h.symm ▸ boundary_minimum⟩

/-- The endpoint here ranges over all actual holds, including possible
unsafe ones. Uniqueness identifies every such hold with the boundary path. -/
theorem repaired_step_iff (k : ℕ) (y : State) :
    holdStep S A (fun j ↦ j) k (stationary 0 k) boundaryOpt y ↔
      y = stationary 0 (↑(k + 1 : ℕ)) := by
  have hs : IsSolution ((joint S A).closedLoop (fun _ ↦ boundaryOpt.1)) (stationary 0) := by
    have h := stationary_solution (c := 0) le_rfl
    rw [boundary_continuation.2.1] at h
    exact h
  have hh := IsSolutionOn.mono (T := Ici 0) (T' := Icc (k : ℝ) (↑(k + 1 : ℕ))) hs
    (fun _ ht ↦ (Nat.cast_nonneg k).trans ht.1)
  constructor
  · rintro ⟨p, ⟨he, hp⟩, rfl⟩
    exact constantInput_unique hp hh he (right_mem_Icc.mpr (by simp))
  · rintro rfl
    exact ⟨_, ⟨rfl, hh⟩, rfl⟩

theorem recursive_boundary (N k : ℕ) (hk : 1 ≤ k) :
    Program.Recursive repaired (holdStep S A (fun j ↦ j)) N k (stationary 0 k) := by
  induction N generalizing k with
  | zero => exact ⟨boundaryOpt, ((repaired_optimal_iff hk _).mpr rfl).1⟩
  | succ n ih =>
    refine ⟨⟨boundaryOpt, (repaired_optimal_iff hk _).mpr rfl⟩, ?_⟩
    intro z hz
    obtain rfl := (repaired_optimal_iff hk z).mp hz
    refine ⟨⟨_, (repaired_step_iff k _).mpr rfl⟩, ?_⟩
    intro y hy
    rw [(repaired_step_iff k y).mp hy]
    exact ih _ (by omega)

/-- A single local restriction suffices for any finite number of transitions
from the original state. The physical horizon in the experiment uses N=3. -/
theorem repaired_recursive (N : ℕ) :
    Program.Recursive repaired (holdStep S A (fun j ↦ j)) N 0 (path 0) := by
  have ho : (repaired 0 (path 0)).IsOptimal z₀ := by
    simpa [repaired, path] using optimal_zero
  cases N with
  | zero => exact ⟨z₀, ho.1⟩
  | succ n =>
    refine ⟨⟨z₀, ho⟩, ?_⟩
    intro z hz
    have he := unique_zero z (by simpa [repaired, path] using hz)
    subst z
    refine ⟨⟨_, path, ⟨by simp, IsSolutionOn.mono (T := Ici 0) held_solution
      (fun _ ht ↦ (Nat.cast_nonneg _).trans ht.1)⟩, rfl⟩, ?_⟩
    rintro _ ⟨p, ⟨hi, hp⟩, rfl⟩
    have h := held_unique (Nat.cast_nonneg 0) hp (by simpa using hi)
    have hend := h (right_mem_Icc.mpr (by simp))
    rw [hend]
    simpa [boundary_continuation.1] using recursive_boundary n 1 le_rfl

end

end Examples.PACBFSampled
