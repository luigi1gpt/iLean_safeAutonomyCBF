module

public import ILeanSafeAutonomyCBF.EventDriven.MultiSafety
public import ILeanSafeAutonomyCBF.EventDriven.Seven
import Mathlib.Data.Fintype.Sum

set_option linter.style.header false

/-!
# From the seven physical guards to the pairwise safety result

All pair projections here contain the same physical ego trajectory.
The ego part of the monitor must also agree across projections. A sign
guard uses the true output differential and the model input column.
-/

@[expose] public noncomputable section

open Set Filter SafeAutonomyCBF.SampledData

namespace SafeAutonomyCBF.EventDriven

variable {N E U ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [Fintype κ]

/-- The partial differential with the neighbor held fixed acts on the
ego component of the model input direction. -/
def LowPiece.egoColumn {F : E × E → U → E × E} {g : E × E → ℝ}
    {p : ℝ → E × E} {a : ℝ} {T : Set ℝ}
    (H : LowPiece ι κ F g p a T) (j : κ) (t : ℝ) : ℝ :=
  fderiv ℝ g (p t) ((H.A.g (H.y t) (H.dir j)).1, 0)

/-- Event 7 monitors the full pair coefficient if the model column has
no component in the neighboring agent. -/
theorem LowPiece.egoColumn_eq {F : E × E → U → E × E} {g : E × E → ℝ}
    {p : ℝ → E × E} {a : ℝ} {T : Set ℝ}
    (H : LowPiece ι κ F g p a T) {j : κ} {t : ℝ}
    (h : (H.A.g (H.y t) (H.dir j)).2 = 0) (d : E × E) :
    H.egoColumn j t = H.C.col H.A (H.dir j) (H.y t, p t - H.y t, d) := by
  simp only [LowPiece.egoColumn, Cell.col, add_sub_cancel, H.out]
  rw [← h]

/-- Synchronous extension of Theorem 7.1. At every update all seven
event families are checked, but only the earliest time is used.
The growth and margin estimates are per hold and cover every column. -/
theorem seven_low [Nonempty N] [Finite ι]
    {F : N → E × E → U → E × E} {g : N → E × E → ℝ}
    {x : ℝ → E} {y : N → ℝ → E} {τ : Schedule} {u : ℕ → U}
    {ego : ℕ → Monitor ι} {peers : ℕ → N → Monitor ι}
    {margin speed : ℕ → ℝ}
    (H : ∀ n i, LowPiece (ι ⊕ ι) κ (F i) (g i) (fun t ↦ (x t, y i t))
      (τ.tick n) (eventWindow τ n))
    (shared : ∀ n i, command (H n i).dir (H n i).u = u n)
    (split : ∀ n i, (H n i).monitor = (ego n).pair (peers n i))
    (hm : ∀ n, (ego n).Dwell (τ.tick n) (τ.tick (n + 1)) (margin n) (speed n))
    (hb : ∀ n i, (peers n i).Dwell (τ.tick n) (τ.tick (n + 1)) (margin n) (speed n))
    (hc : ∀ n, ColumnDwell (fun ij : N × κ ↦ (H n ij.1).egoColumn ij.2)
      (τ.tick n) (τ.tick (n + 1)) (margin n) (speed n))
    (hp : ∀ n, 0 < margin n) (hl : ∀ n, 0 < speed n)
    (hit : ∀ n, FirstAfter (seven (ego n) (peers n)
      (fun ij : N × κ ↦ (H n ij.1).egoColumn ij.2) (τ.tick n)) (τ.tick n) (τ.tick (n + 1)))
    (hs : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, margin k / speed k) atTop atTop)
    (ha : ∀ i, 0 ≤ g i (x (τ.tick 0), y i (τ.tick 0))) :
    τ.Covers (Ici (τ.tick 0)) ∧ ∀ t ∈ Ici (τ.tick 0), ∀ i, 0 ≤ g i (x t, y i t) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have cov := seven_covers hm hb hc hp hl hit hs
  refine ⟨cov, multi_low (τ := τ) (x := fun i t ↦ (x t, y i t))
    (extra := fun n ↦ switches (fun ij : N × κ ↦ (H n ij.1).egoColumn ij.2) (τ.tick n))
    H shared ?_ ha cov⟩
  intro n
  simp only [split]
  rw [← seven_eq_race]
  exact hit n

end SafeAutonomyCBF.EventDriven
