module

public import ILeanSafeAutonomyCBF.Recovery.PositiveDegree
public import ILeanSafeAutonomyCBF.HOCBF.Chain
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-! # Executed recursions and preservation of the upper layers, Section 8.2.3.2

Recomputing the mode at every time and freezing it for one phase are
different constructions. Both require derivatives of the actual rows.
The safety argument applies only to the upper tail initialized at restart.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.Recovery

/-- Equation (8.40) on an interval. Gain index i denotes the book's α_(i+1).
The two natural choices of mode are the instantaneous positive degree
and a constant rank measured at a phase boundary. -/
structure RecursionOn (m : ℕ) (mode : ℝ → ℕ) (ε : ℝ)
    (y ψ slope gain : ℕ → ℝ → ℝ) (a d : ℝ) : Prop where
  base : ∀ t ∈ Icc a d, ψ 0 t = y 0 t
  deriv : ∀ i < m, ∀ t ∈ Icc a d,
    HasDerivWithinAt (ψ i) (slope i t) (Icc a d) t
  row : ∀ i < m, ∀ t ∈ Icc a d,
    ψ (i + 1) t = activeLayer (mode t) (i + 1) ε (gain i) (ψ i t) (slope i t)

variable {m r i : ℕ} {a d ε t : ℝ} {y ψ slope gain : ℕ → ℝ → ℝ}

/-- The literal instantaneous reading of (8.39)–(8.40). -/
def LiveRecursion (m : ℕ) (ε : ℝ) (y ψ slope gain : ℕ → ℝ → ℝ) (a d : ℝ) : Prop :=
  RecursionOn m (positiveDegree m y) ε y ψ slope gain a d

theorem LiveRecursion.at_row (h : LiveRecursion m ε y ψ slope gain a d)
    (hi : i < m) (ht : t ∈ Icc a d) :
    ψ (i + 1) t = liveLayer m y t (i + 1) ε (gain i) (ψ i t) (slope i t) :=
  h.row i hi t ht

theorem LiveRecursion.freeze (h : LiveRecursion m ε y ψ slope gain a d)
    (hc : ∀ u ∈ Icc a d, positiveDegree m y u = r) :
    RecursionOn m (fun _ ↦ r) ε y ψ slope gain a d := by
  refine ⟨h.base, h.deriv, fun j hj u hu ↦ ?_⟩
  rw [h.row j hj u hu, hc u hu]

namespace RecursionOn

variable (h : RecursionOn m (fun _ ↦ r) ε y ψ slope gain a d)

include h

private theorem slope_eq (hj : JetOn m y a d) (had : a < d) (hi : i < m)
    (he : ∀ u ∈ Icc a d, ψ i u = y i u) (ht : t ∈ Icc a d) :
    slope i t = y (i + 1) t := by
  have hu := uniqueDiffOn_Icc had t ht
  exact ((h.deriv i hi t ht).derivWithin hu).symm.trans
    (((hj i hi t ht).congr_of_mem he ht).derivWithin hu)

/-- Below the frozen critical index the rows are actual time derivatives.
A nondegenerate interval gives uniqueness even at either endpoint. -/
theorem jet_eq_of_lt (hj : JetOn m y a d) (had : a < d) (hr : r ≤ m) (hi : i < r) :
    ∀ u ∈ Icc a d, ψ i u = y i u := by
  induction i with
  | zero => exact h.base
  | succ i ih =>
    intro u hu
    have hl : i < m := by omega
    rw [h.row i hl u hu, activeLayer, ite_eq_left hi]
    exact h.slope_eq hj had hl (ih (by omega)) hu

/-- Exact loss at the critical index, also for r = m. -/
theorem critical (hj : JetOn m y a d) (had : a < d) (hp : 0 < r)
    (hr : r ≤ m) (ht : t ∈ Icc a d) : ψ r t = y r t - ε := by
  cases r with
  | zero => omega
  | succ r =>
    have hl : r < m := by omega
    rw [h.row r hl t ht, h.slope_eq hj had hl (h.jet_eq_of_lt hj had hr (by omega)) ht]
    simp [activeLayer]

/-- The exact nonnegative restart test at the critical layer. -/
theorem restart_iff (hj : JetOn m y a d) (had : a < d) (hp : 0 < r) (hr : r ≤ m) :
    0 ≤ ψ r a ↔ ε ≤ y r a := by
  rw [h.critical hj had hp hr (left_mem_Icc.mpr had.le), sub_nonneg]

/-- Reindex the upper chain at r before applying the comparison theorem.
No nonnegativity is needed for the violated rows strictly below r. -/
theorem tail_nonneg
    (init : ∀ j, r ≤ j → j < m → 0 ≤ ψ j a)
    (sign : ∀ j, r ≤ j → j < m → ∀ u ∈ Icc a d, ψ j u < 0 → gain j (ψ j u) ≤ 0)
    (top : ∀ u ∈ Icc a d, 0 ≤ ψ m u)
    (lo : r ≤ i) (hi : i ≤ m) (ht : t ∈ Icc a d) : 0 ≤ ψ i t := by
  rcases hi.eq_or_lt with he | hl
  · exact he.symm ▸ top t ht
  have hd : ∀ j < m - r, ∀ u ∈ Icc a d,
      HasDerivWithinAt (ψ (r + j))
        (ψ (r + (j + 1)) u - gain (r + j) (ψ (r + j) u)) (Icc a d) u := by
    intro j hj u hu
    have hlt : r + j < m := by omega
    have hgt : r < r + j + 1 := by omega
    rw [← Nat.add_assoc, h.row _ hlt u hu, activeLayer, ite_eq_right hgt.not_gt,
      ite_eq_right hgt.ne', add_sub_cancel_right]
    exact h.deriv _ hlt u hu
  have hout := hobf_chain_nonneg (m := m - r) (y := fun j ↦ ψ (r + j))
    (α := fun j ↦ gain (r + j)) hd (fun j hj ↦ init _ (by omega) (by omega))
    (fun j hj ↦ sign _ (by omega) (by omega))
    (by simpa only [Nat.add_sub_of_le (show r ≤ m by omega)] using top)
    (i - r) (by omega) t ht
  simpa only [Nat.add_sub_of_le lo] using hout

end RecursionOn

end SafeAutonomyCBF.Recovery
