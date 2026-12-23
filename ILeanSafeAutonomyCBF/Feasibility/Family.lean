module

public import ILeanSafeAutonomyCBF.Feasibility.Existence
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

set_option linter.style.header false

/-!
# Common physical plans and fixed-horizon restarts (5.1, Definition 5.2)

One state trajectory and one input function witness all the rows. The
index type need not be finite and no derivative of a row is used here.
The clock of each plan starts at zero. In particular, a suffix of a
plan is generally shorter than the fresh plan required at a restart.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.ControlAffineSystem

variable {E U J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] (S : ControlAffineSystem E U)

/-- Physical feasibility along a specified classical trajectory, endpoints included. -/
def RowsPlan (b : J → E → ℝ) (T : ℝ) (z : E) (x : ℝ → E) (u : ℝ → U) : Prop :=
  x 0 = z ∧ IsSolutionOn (S.closedLoop fun p ↦ u p.1) x (Icc 0 T) ∧
    ∀ t ∈ Icc (0 : ℝ) T, u t ∈ S.inputs ∧ ∀ j, 0 ≤ b j (x t)

/-- The same plan must work for the entire family. -/
def RowsFeasible (b : J → E → ℝ) (T : ℝ) (z : E) : Prop :=
  ∃ x u, S.RowsPlan b T z x u

variable {S} {b : J → E → ℝ} {T : ℝ} {z : E} {x : ℝ → E} {u : ℝ → U}

/-- With an empty family the dynamics and input constraints still apply. -/
theorem RowsPlan.reindex {K : Type*} (h : S.RowsPlan b T z x u) (f : K → J) :
    S.RowsPlan (b ∘ f) T z x u :=
  ⟨h.1, h.2.1, fun t ht ↦ ⟨(h.2.2 t ht).1, fun j ↦ (h.2.2 t ht).2 (f j)⟩⟩

/-- Joint feasibility implies each separate feasibility, with the original witnesses. -/
theorem RowsFeasible.single (h : S.RowsFeasible b T z) (j : J) :
    S.RowsFeasible (fun _ : Unit ↦ b j) T z := by
  obtain ⟨x, u, hp⟩ := h
  exact ⟨x, u, hp.reindex (fun _ : Unit ↦ j)⟩

/-- Translate both the state and the input, retaining only the unexpired time. -/
theorem RowsPlan.suffix (h : S.RowsPlan b T z x u) {a : ℝ} (ha : a ∈ Icc 0 T) :
    S.RowsPlan b (T - a) (x a) (fun t ↦ x (a + t)) (fun t ↦ u (a + t)) := by
  have hm : MapsTo (fun t ↦ a + t) (Icc 0 (T - a)) (Icc 0 T) := fun _ ht ↦
    ⟨add_nonneg ha.1 ht.1, (add_comm _ _).le.trans (le_sub_iff_add_le.mp ht.2)⟩
  refine ⟨congrArg x (add_zero a), ?_, fun _ ht ↦ h.2.2 _ (hm ht)⟩
  intro t ht
  have hs : HasDerivWithinAt (fun r ↦ a + r) 1 (Icc 0 (T - a)) t :=
    ((hasDerivAt_id' t).const_add a).hasDerivWithinAt
  simpa only [one_smul, Function.comp_def, closedLoop] using (h.2.1 _ (hm ht)).scomp t hs hm

/-- Definition 5.2 on the physical domain. A fresh pair may be selected at
each time, but all rows within this restart share the pair and horizon. -/
theorem rows_invariant_iff (S : ControlAffineSystem E U) (b : J → E → ℝ)
    (T : ℝ) (k : ℝ × E → U) :
    IsFeasibilityForwardInvariant (S.closedLoop k) {z | S.RowsFeasible b T z} ↔
      ∀ x, IsSolution (S.closedLoop k) x → S.RowsFeasible b T (x 0) →
        ∀ t ≥ 0, ∃ y v, S.RowsPlan b T (x t) y v :=
  Iff.rfl

/-- An actual run from every feasible start additionally needs solvability on that domain. -/
theorem exists_rows_restarts_iff {k : ℝ × E → U}
    (h : IsFeasibilityForwardInvariant (S.closedLoop k) {z | S.RowsFeasible b T z}) :
    (∀ z, S.RowsFeasible b T z → ∃ x, IsSolution (S.closedLoop k) x ∧ x 0 = z ∧
        ∀ t ≥ 0, ∃ y v, S.RowsPlan b T (x t) y v) ↔
      IsForwardCompleteOn (S.closedLoop k) {z | S.RowsFeasible b T z} :=
  h.exists_feasible_iff

end SafeAutonomyCBF.ControlAffineSystem
