module

public import ILeanSafeAutonomyCBF.Feasibility.Family
public import ILeanSafeAutonomyCBF.OptimalControl.Conjunction
public import ILeanSafeAutonomyCBF.OptimalControl.PiecewiseClassical

set_option linter.style.header false

/-!
# From a family of physical rows to the classical OCP

Only the physical state constraint is replaced. The drift, input map,
input box, initial state, planning horizon and cost data stay fixed.
No correspondence between the CBF derivatives is asserted.
-/

@[expose] public noncomputable section

namespace SafeAutonomyCBF.OCP

open Set SampledData

variable {E U J ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] (P : OCP E U ι)

/-- A pointwise characterization suffices, even with an infinite index type.
The trajectory and the input function are preserved in both directions. -/
theorem feasible_iff_rowsPlan {b : J → E → ℝ} (he : ∀ z, 0 ≤ P.b z ↔ ∀ j, 0 ≤ b j z)
    (x : ℝ → E) (u : ℝ → U) :
    P.Feasible x u ↔ P.sys.RowsPlan b P.T P.initial x u := by
  constructor
  · intro h
    exact ⟨h.start, h.solution, fun t ht ↦ ⟨h.inputs t ht, (he _).mp (h.safe t ht)⟩⟩
  · rintro ⟨h0, hx, h⟩
    exact ⟨⟨h0, hx, fun t ht ↦ (h t ht).1⟩, fun t ht ↦ (he _).mpr (h t ht).2⟩

/-- When all physical rows hold on the stitched trajectory, velocity matching
at switches is precisely what is needed to use this pair as a classical plan. -/
theorem PiecewiseAdmissible.rowsPlan_iff {Q : OCP E U ι} {τ : Schedule} {N : ℕ}
    {x : ℕ → ℝ → E} {u : ℕ → ℝ → U} (h : Q.PiecewiseAdmissible τ N x u)
    {b : J → E → ℝ}
    (hs : ∀ t ∈ Icc 0 Q.T, ∀ j, 0 ≤ b j (τ.prefixStitch N x t)) :
    Q.sys.RowsPlan b Q.T Q.initial (τ.prefixStitch N x) (τ.prefixStitch N u) ↔
      Q.MatchingVelocities τ N x u := by
  rw [← h.admissible_iff]
  constructor
  · rintro ⟨h0, hx, hu⟩
    exact ⟨h0, hx, fun t ht ↦ (hu t ht).1⟩
  · intro hc
    exact ⟨hc.start, hc.solution, fun t ht ↦ ⟨hc.inputs t ht, hs t ht⟩⟩

variable [Fintype J] (b : J → E → ℝ) (hb : ∀ j, ContDiff ℝ 1 (b j))

/-- Replace the state constraint, keeping all other problem data. -/
def withRows : OCP E U ι :=
  { P with b := conjunction b, smooth := conjunction_contDiff hb }

/-- Change the starting state to the actual restart state before checking the plan. -/
theorem withRows_feasible_iff (z : E) (x : ℝ → E) (u : ℝ → U) :
    ({ P.withRows b hb with initial := z } : OCP E U ι).Feasible x u ↔
      P.sys.RowsPlan b P.T z x u :=
  feasible_iff_rowsPlan _ (conjunction_nonneg_iff b) x u

/-- The feasible starts of the replacement problem require one common plan. -/
theorem mem_withRows_iff (z : E) :
    z ∈ (P.withRows b hb).feasibleStarts ↔ P.sys.RowsFeasible b P.T z := by
  exact exists_congr fun x ↦ exists_congr fun u ↦ P.withRows_feasible_iff b hb z x u

/-- Every new plan uses local time zero and the full original horizon. -/
theorem withRows_invariant_iff (k : ℝ × E → U) :
    IsFeasibilityForwardInvariant (P.sys.closedLoop k) (P.withRows b hb).feasibleStarts ↔
      ∀ x, IsSolution (P.sys.closedLoop k) x → P.sys.RowsFeasible b P.T (x 0) →
        ∀ t ≥ 0, ∃ y v, P.sys.RowsPlan b P.T (x t) y v := by
  have he : (P.withRows b hb).feasibleStarts = {z | P.sys.RowsFeasible b P.T z} :=
    Set.ext (P.mem_withRows_iff b hb)
  rw [he, P.sys.rows_invariant_iff]

end SafeAutonomyCBF.OCP
