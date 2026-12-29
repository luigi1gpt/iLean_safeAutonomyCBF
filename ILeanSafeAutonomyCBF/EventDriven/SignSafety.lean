module

public import ILeanSafeAutonomyCBF.EventDriven.Network
public import ILeanSafeAutonomyCBF.EventDriven.SignBand
import Mathlib.Data.Fintype.Sum

set_option linter.style.header false

/-!
# Selecting the seventh event without changing the robust row

Only the event signals are replaceable. Each LowPiece continues to certify
both endpoints on the entire search domain for every physical input column.
The watched index type may change at every reset, including to the empty type.
-/

@[expose] public noncomputable section

open Set Filter SafeAutonomyCBF.SampledData SafeAutonomyCBF.ModelMatching

namespace SafeAutonomyCBF.EventDriven

variable {J ι N : Type*} {a b : ℝ}

/-- Restrict the sign tests, leaving all command coordinates in the controller. -/
def watchCols (S : Set J) (c : J → ℝ → ℝ) (j : S) : ℝ → ℝ := c j.val

/-- Only retained coefficients need continuous, nonzero starts. -/
theorem selected_next [Finite N] [Finite ι] {M : Monitor ι} {B : N → Monitor ι}
    {c : J → ℝ → ℝ} {S : Set J} [Finite S]
    (hm : M.Regular (Ici a)) (hi : M.Inside a)
    (hb : ∀ i, (B i).Regular (Ici a)) (hbi : ∀ i, (B i).Inside a)
    (hc : ∀ j ∈ S, ContinuousOn (c j) (Ici a)) (hz : ∀ j ∈ S, c j a ≠ 0) :
    HasNextOrNone (seven M B (watchCols S c) a) a :=
  seven_next hm hi hb hbi (fun j ↦ hc _ j.property) (fun j ↦ hz _ j.property)

/-- The other six guards still operate when no column is watched. -/
theorem seven_empty (M : Monitor ι) (B : N → Monitor ι) (c : J → ℝ → ℝ) (a : ℝ) :
    seven M B (watchCols ∅ c) a = race (fun i ↦ (B i).Hit) M.Hit := by
  funext t
  simp [seven, race, switches]

variable {E U κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [Fintype κ]
  [Nonempty N] [Finite ι] {F : N → E × E → U → E × E} {g : N → E × E → ℝ}
  {x : ℝ → E} {y : N → ℝ → E}

/-- Any additional sign signals may preempt a physical contact. Even at
that endpoint the full held command satisfies every pair's CBF inequality. -/
theorem watched_hold {M : Monitor ι} {B : N → Monitor ι} {u : U}
    (H : ∀ i, LowPiece (ι ⊕ ι) κ (F i) (g i) (fun t ↦ (x t, y i t)) a (Icc a b))
    (shared : ∀ i, command (H i).dir (H i).u = u)
    (split : ∀ i, (H i).monitor = M.pair (B i))
    {signals : J → ℝ → ℝ} (hit : FirstAfter (seven M B signals a) a b)
    (ha : ∀ i, 0 ≤ g i (x a, y i a)) :
    ∀ t ∈ Icc a b, ∀ i, 0 ≤ g i (x t, y i t) ∧
      0 ≤ rate (F i) (g i) (x t, y i t) u + (H i).α (g i (x t, y i t)) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  refine multi_low_hold (x := fun i t ↦ (x t, y i t))
    (Q := switches signals a) H shared ?_ ha
  simp only [split]
  rwa [← seven_eq_race]

/-- A silent race needs one certified permanent hold per pair. -/
theorem watched_forever {M : Monitor ι} {B : N → Monitor ι} {u : U}
    (H : ∀ i, LowPiece (ι ⊕ ι) κ (F i) (g i) (fun t ↦ (x t, y i t)) a (Ici a))
    (shared : ∀ i, command (H i).dir (H i).u = u)
    (split : ∀ i, (H i).monitor = M.pair (B i))
    {signals : J → ℝ → ℝ} (none : ∀ t ∈ Ioi a, ¬ seven M B signals a t)
    (ha : ∀ i, 0 ≤ g i (x a, y i a)) :
    (∀ t ∈ Ici a, ∀ i, 0 ≤ g i (x t, y i t)) ∧
    ∀ i, IsJointRunOn (F i) (H i).A (fun _ ↦ u) (fun s ↦ (x s, y i s)) (H i).y (Ici a) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  refine ⟨?_, fun i ↦ by rw [← shared i]; exact (H i).run⟩
  intro t ht i
  apply (H i).forever (ha i) _ t ht
  intro s hs e
  apply none s hs
  rw [seven_eq_race]
  rw [split i] at e
  exact .inl ⟨i, e⟩

variable {τ : Schedule} {u : ℕ → U}
  {ego : ℕ → Monitor ι} {peers : ℕ → N → Monitor ι}
  {margin speed : ℕ → ℝ}
  (H : ∀ n i, LowPiece (ι ⊕ ι) κ (F i) (g i) (fun t ↦ (x t, y i t))
    (τ.tick n) (eventWindow τ n))
  (shared : ∀ n i, command (H n i).dir (H n i).u = u n)
  (split : ∀ n i, (H n i).monitor = (ego n).pair (peers n i))
  (hm : ∀ n, (ego n).Dwell (τ.tick n) (τ.tick (n + 1)) (margin n) (speed n))
  (hb : ∀ n i, (peers n i).Dwell (τ.tick n) (τ.tick (n + 1)) (margin n) (speed n))
  (hp : ∀ n, 0 < margin n) (hl : ∀ n, 0 < speed n)
  (hs : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, margin k / speed k) atTop atTop)
  (ha : ∀ i, 0 ≤ g i (x (τ.tick 0), y i (τ.tick 0)))

include H shared split hm hb hp hl hs ha

private theorem watched_low {K : ℕ → Type*} {cols : ∀ n, K n → ℝ → ℝ}
    (hc : ∀ n, ColumnDwell (cols n) (τ.tick n) (τ.tick (n + 1)) (margin n) (speed n))
    (hit : ∀ n, FirstAfter (seven (ego n) (peers n) (cols n) (τ.tick n))
      (τ.tick n) (τ.tick (n + 1))) :
    τ.Covers (Ici (τ.tick 0)) ∧ ∀ t ∈ Ici (τ.tick 0), ∀ i, 0 ≤ g i (x t, y i t) := by
  have cov := τ.covers_of_tendsto (tendsto_of_dwell_sum
    (fun n ↦ seven_dwell (hm n) (hb n) (hc n) (hp n) (hl n) (hit n)) hs)
  refine ⟨cov, through_cover (S := fun _ t ↦ ∀ i, 0 ≤ g i (x t, y i t)) ha ?_
    (fun _ h ↦ h) (fun _ _ _ h ↦ h) cov⟩
  intro n h t ht i
  exact (watched_hold (F := F) (g := g) (x := x) (y := y)
    (H n) (shared n) (split n) (hit n) h t ht i).1

/-- The active set can be recomputed at each reset. No sign, margin or
growth hypothesis is imposed on the omitted coefficients. -/
theorem selected_low (S : ℕ → Set (N × κ))
    (hc : ∀ n, ColumnDwell (watchCols (S n) (fun ij ↦ (H n ij.1).egoColumn ij.2))
      (τ.tick n) (τ.tick (n + 1)) (margin n) (speed n))
    (hit : ∀ n, FirstAfter (seven (ego n) (peers n)
      (watchCols (S n) (fun ij ↦ (H n ij.1).egoColumn ij.2)) (τ.tick n))
      (τ.tick n) (τ.tick (n + 1))) :
    τ.Covers (Ici (τ.tick 0)) ∧ ∀ t ∈ Ici (τ.tick 0), ∀ i, 0 ≤ g i (x t, y i t) :=
  watched_low (K := fun n ↦ ↥(S n)) H shared split hm hb hp hl hs ha hc hit

/-- Per-hold hysteresis and full two-sided robust rows give coverage and
pairwise safety. A preempted band uses the remaining distance to the edge.
No lower bound on the magnitude of a physical column near zero is needed. -/
theorem band_low (η : ℕ → ℝ) (width : ∀ n, margin n ≤ η n)
    (hc : ∀ n i j, ContinuousOn ((H n i).egoColumn j) (eventWindow τ n))
    (gap : ∀ n i j, |(H n i).egoColumn j (τ.tick n)| < η n →
      margin n ≤ η n - |(H n i).egoColumn j (τ.tick n)|)
    (growth : ∀ n i j, ∀ t ∈ eventWindow τ n,
      |(H n i).egoColumn j t - (H n i).egoColumn j (τ.tick n)| ≤ speed n * (t - τ.tick n))
    (hit : ∀ n, FirstAfter (seven (ego n) (peers n)
      (fun ij : N × κ ↦ SignBand.signal (η n) ((H n ij.1).egoColumn ij.2) (τ.tick n))
      (τ.tick n)) (τ.tick n) (τ.tick (n + 1))) :
    τ.Covers (Ici (τ.tick 0)) ∧ ∀ t ∈ Ici (τ.tick 0), ∀ i, 0 ≤ g i (x t, y i t) :=
  watched_low (K := fun _ ↦ N × κ) H shared split hm hb hp hl hs ha
    (fun n ↦ SignBand.columnDwell (c := fun ij : N × κ ↦ (H n ij.1).egoColumn ij.2)
      (fun ij ↦ hc n ij.1 ij.2) (width n) (fun ij ↦ gap n ij.1 ij.2)
      (fun ij ↦ growth n ij.1 ij.2)) hit

end SafeAutonomyCBF.EventDriven
