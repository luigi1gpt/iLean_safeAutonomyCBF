module

public import ILeanSafeAutonomyCBF.EventDriven.HighNetwork
public import ILeanSafeAutonomyCBF.EventDriven.PairColumn
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Tauto

set_option linter.style.header false

/-! # High-order physical pairs with one common ego monitor -/

@[expose] public noncomputable section

open Set Filter SafeAutonomyCBF.SampledData

namespace SafeAutonomyCBF.EventDriven

variable {N ι J : Type*} {m : ℕ} {t : ℝ}

def HighMonitor.pair (M B : HighMonitor ι m) : HighMonitor (ι ⊕ ι) m where
  e t := Sum.elim (M.e t) (B.e t)
  de k t := Sum.elim (M.de k t) (B.de k t)
  shift t := Sum.elim (M.shift t) (B.shift t)
  w := Sum.elim M.w B.w
  v k := Sum.elim (M.v k) (B.v k)
  s := Sum.elim M.s B.s

/-- A derivative contact on either side suffices. -/
theorem HighMonitor.pair_hit (M B : HighMonitor ι m) :
    (M.pair B).Hit t ↔ M.Hit t ∨ B.Hit t := by
  simp only [Hit, pair, Sum.exists, Sum.elim_inl, Sum.elim_inr, and_or_left, exists_or]
  simp only [or_assoc, or_left_comm, or_comm]

/-- The same margin and growth bounds must work on both sides. -/
theorem HighMonitor.pair_dwell {M B : HighMonitor ι m} {a b ρ L : ℝ}
    (hm : M.Dwell a b ρ L) (hb : B.Dwell a b ρ L) : (M.pair B).Dwell a b ρ L := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | i)
    · exact hm.1 i
    · exact hb.1 i
  · rintro k hk hk' (i | i)
    · exact hm.2.1 k hk hk' i
    · exact hb.2.1 k hk hk' i
  · rintro (i | i)
    · exact hm.2.2 i
    · exact hb.2.2 i

/-- In the high-order version, events 2 and 5 monitor every derivative
through order m. The ego is retained even when there are no peers. -/
def highSeven (M : HighMonitor ι m) (B : N → HighMonitor ι m)
    (c : J → ℝ → ℝ) (a : ℝ) : ℝ → Prop :=
  race (fun i ↦ (B i).Hit) (fun t ↦ M.Hit t ∨ switches c a t)

/-- Pair triggers represent all seven causes when a peer exists. -/
theorem highSeven_eq_race [Nonempty N] (M : HighMonitor ι m)
    (B : N → HighMonitor ι m) (c : J → ℝ → ℝ) (a : ℝ) :
    highSeven M B c a = race (fun i ↦ (M.pair (B i)).Hit) (switches c a) := by
  funext s
  apply propext
  simp only [highSeven, race, HighMonitor.pair_hit, exists_or, exists_const]
  tauto

variable {E U κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [Fintype κ]

/-- The coefficient of the full pair, including any action on the peer.
The highest error derivative is not an argument of this coefficient. -/
def HighPiece.inputColumn {F : E → U → E} {g : E → ℝ} {x : ℝ → E}
    {α : ℕ → ℝ → ℝ} {a : ℝ} {T : Set ℝ}
    (H : HighPiece ι κ F g x α m a T) (j : κ) (t : ℝ) : ℝ :=
  H.P.col j (jetAt m x H.y T t, 0)

/-- Direct physical coordinates, uniform order, common ego, and sign
guards on all full input columns. No decoupling of the peer is assumed. -/
theorem seven_high_pair [Nonempty N] [Finite ι]
    {F : N → E × E → U → E × E} {g : N → E × E → ℝ}
    {z : ℝ → E} {y : N → ℝ → E} {α : N → ℕ → ℝ → ℝ}
    {τ : Schedule} {u : ℕ → U} {margin speed : ℕ → ℝ}
    {ego : ℕ → HighMonitor ι m} {peers : ℕ → N → HighMonitor ι m}
    (hm : 1 < m)
    (H : ∀ n i, HighPiece (ι ⊕ ι) κ (F i) (g i) (fun t ↦ (z t, y i t))
      (α i) m (τ.tick n) (eventWindow τ n))
    (shared : ∀ n i, command (H n i).P.dir (H n i).u = u n)
    (split : ∀ n i, (H n i).monitor = (ego n).pair (peers n i))
    (he : ∀ n, (ego n).Dwell (τ.tick n) (τ.tick (n + 1)) (margin n) (speed n))
    (hb : ∀ n i, (peers n i).Dwell (τ.tick n) (τ.tick (n + 1)) (margin n) (speed n))
    (hc : ∀ n, ColumnDwell (fun ij : N × κ ↦ (H n ij.1).inputColumn ij.2)
      (τ.tick n) (τ.tick (n + 1)) (margin n) (speed n))
    (hp : ∀ n, 0 < margin n) (hl : ∀ n, 0 < speed n)
    (hit : ∀ n, FirstAfter (highSeven (ego n) (peers n)
      (fun ij : N × κ ↦ (H n ij.1).inputColumn ij.2) (τ.tick n))
      (τ.tick n) (τ.tick (n + 1)))
    (hs : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, margin k / speed k) atTop atTop)
    (ha : ∀ i, ∀ k < m, 0 ≤ physicalLevel (fun t ↦ g i (z t, y i t))
      (α i) (eventWindow τ 0) k (τ.tick 0))
    (join : ∀ n i, LayerLink (fun t ↦ g i (z t, y i t)) (α i) m (eventWindow τ n)
      (eventWindow τ (n + 1)) (τ.tick (n + 1))) :
    τ.Covers (Ici (τ.tick 0)) ∧ ∀ t ∈ Ici (τ.tick 0), ∀ i, 0 ≤ g i (z t, y i t) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  refine seven_high (τ := τ) (m := fun _ ↦ m) (F := F) (g := g)
    (z := z) (y := y) (x := fun i t ↦ (z t, y i t)) (project := fun _ ↦ Prod.mk)
    (cols := fun n (ij : N × κ) ↦ (H n ij.1).inputColumn ij.2)
    (fun _ ↦ hm) H shared (fun _ _ _ ↦ rfl) ?_ hc hp hl ?_ hs ha join
  · intro n i
    rw [split]
    exact HighMonitor.pair_dwell (he n) (hb n i)
  · intro n
    simp only [split]
    rw [← highSeven_eq_race]
    exact hit n

end SafeAutonomyCBF.EventDriven
