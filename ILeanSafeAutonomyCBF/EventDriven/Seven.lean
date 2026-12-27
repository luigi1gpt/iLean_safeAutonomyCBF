module

public import ILeanSafeAutonomyCBF.EventDriven.Race
public import ILeanSafeAutonomyCBF.EventDriven.SignEvent
import Mathlib.Tactic.Tauto

set_option linter.style.header false

/-! # The seven events of §7.2.3
Events 1–3 monitor the ego. Events 4–6 are existential over neighbors.
The last family may index all pair/column combinations or only the
columns whose signs the chosen controller requires.
-/

@[expose] public noncomputable section

open Set Filter SafeAutonomyCBF.SampledData

namespace SafeAutonomyCBF.EventDriven

variable {N ι J : Type*} {a b t : ℝ}

/-- One monitor on the disjoint union of the two coordinate families. -/
def Monitor.pair (M B : Monitor ι) : Monitor (ι ⊕ ι) where
  e t := Sum.elim (M.e t) (B.e t)
  de t := Sum.elim (M.de t) (B.de t)
  shift t := Sum.elim (M.shift t) (B.shift t)
  w := Sum.elim M.w B.w
  v := Sum.elim M.v B.v
  s := Sum.elim M.s B.s

/-- Events 1–6 use a disjunction of contacts, never simultaneous equality. -/
theorem Monitor.pair_hit (M B : Monitor ι) : (M.pair B).Hit t ↔ M.Hit t ∨ B.Hit t := by
  simp only [Hit, pair, Sum.exists, Sum.elim_inl, Sum.elim_inr]
  tauto

/-- Event 7 with a fixed reference instant for all monitored columns. -/
def switches (c : J → ℝ → ℝ) (a t : ℝ) : Prop := ∃ j, SignEvent.Changed (c j) a t

/-- Retain the ego even if the set of neighbors is empty. -/
def seven (M : Monitor ι) (B : N → Monitor ι) (c : J → ℝ → ℝ) (a : ℝ) : ℝ → Prop :=
  race (fun i ↦ (B i).Hit) (fun t ↦ M.Hit t ∨ switches c a t)

/-- With neighbors, the same seven events are a race of pair monitors
and the monitored input columns. -/
theorem seven_eq_race [Nonempty N] (M : Monitor ι) (B : N → Monitor ι)
    (c : J → ℝ → ℝ) (a : ℝ) :
    seven M B c a = race (fun i ↦ (M.pair (B i)).Hit) (switches c a) := by
  funext s
  apply propext
  simp only [seven, race, Monitor.pair_hit, exists_or, exists_const]
  tauto

variable {M : Monitor ι} {B : N → Monitor ι} {c : J → ℝ → ℝ}

/-- A finite choice of continuous columns separated from zero at reset
admits a first sign event if it ever fires. -/
theorem switches_next [Finite J] (hc : ∀ j, ContinuousOn (c j) (Ici a))
    (hz : ∀ j, c j a ≠ 0) : HasNextOrNone (switches c a) a := by
  apply next_union (P := fun j ↦ SignEvent.Changed (c j) a)
  intro j
  rcases SignEvent.first_or_forever (hc j) (hz j) with ⟨b, h, _⟩ | h
  · exact .inl ⟨b, h⟩
  · exact .inr fun s hs e ↦ e (h s (le_of_lt hs))

private theorem monitor_next [Finite ι] (hr : M.Regular (Ici a))
    (hi : M.Inside a) : HasNextOrNone M.Hit a := by
  rcases Monitor.first_or_forever hr hi with ⟨b, h, _⟩ | h
  · exact .inl ⟨b, h⟩
  · exact .inr fun s hs ↦ (h s (le_of_lt hs)).not_hit

/-- A well-defined common update or permanent silence on the given ray.
No neighbor is required to have an event. -/
theorem seven_next [Finite N] [Finite ι] [Finite J]
    (hm : M.Regular (Ici a)) (hi : M.Inside a)
    (hb : ∀ i, (B i).Regular (Ici a)) (hbi : ∀ i, (B i).Inside a)
    (hc : ∀ j, ContinuousOn (c j) (Ici a)) (hz : ∀ j, c j a ≠ 0) :
    HasNextOrNone (seven M B c a) a := by
  have he : (fun t ↦ M.Hit t ∨ switches c a t) =
      race (fun _ : Unit ↦ M.Hit) (switches c a) := by
    funext s
    simp [race]
  unfold seven
  rw [he]
  exact next_race (fun i ↦ monitor_next (hb i) (hbi i))
    (next_race (fun _ ↦ monitor_next hm hi) (switches_next hc hz))

/-- A separate margin for the sign event is essential when it participates
in a dwell estimate. The reference is reset on every common hold. -/
structure ColumnDwell (c : J → ℝ → ℝ) (a b η L : ℝ) : Prop where
  continuous : ∀ j, ContinuousOn (c j) (Icc a b)
  margin : ∀ j, η ≤ |c j a|
  growth : ∀ j, ∀ t ∈ Icc a b, |c j t - c j a| ≤ L * (t - a)

variable {η L : ℝ}

/-- Extract the triggering column. Other columns may be silent or tied. -/
theorem ColumnDwell.dwell_le (h : ColumnDwell c a b η L)
    (hp : 0 < η) (hl : 0 < L) (hit : FirstAfter (switches c a) a b) : η / L ≤ b - a := by
  obtain ⟨j, hj⟩ := hit.2.1
  have first : FirstAfter (SignEvent.Changed (c j) a) a b :=
    ⟨hit.1, hj, fun t ht e ↦ hit.2.2 t ht ⟨j, e⟩⟩
  have nz : c j a ≠ 0 := abs_pos.mp (hp.trans_le (h.margin j))
  exact SignEvent.dwell_le (h.margin j) hl (h.growth j) hit.1.le
    ((SignEvent.first_iff_zero (h.continuous j) nz).mp first).2.1

/-- A common lower bound covers all seven causes, including a sign-only update. -/
theorem seven_dwell (hm : M.Dwell a b η L) (hb : ∀ i, (B i).Dwell a b η L)
    (hc : ColumnDwell c a b η L) (hp : 0 < η) (hl : 0 < L)
    (hit : FirstAfter (seven M B c a) a b) : η / L ≤ b - a := by
  unfold seven at hit
  rcases hit.winner with ⟨i, hi⟩ | h
  · exact (hb i).dwell_le hl hi
  rcases h.2.1 with he | he
  · exact hm.dwell_le hl ⟨h.1, he, fun t ht e ↦ h.2.2 t ht (.inl e)⟩
  · exact hc.dwell_le hp hl ⟨h.1, he, fun t ht e ↦ h.2.2 t ht (.inr e)⟩

variable {τ : Schedule} {margin speed : ℕ → ℝ} {cols : ℕ → J → ℝ → ℝ}

/-- Divergent sums of the lower bounds exclude finite accumulation of global events. -/
theorem seven_covers {ego : ℕ → Monitor ι} {peers : ℕ → N → Monitor ι}
    (hm : ∀ n, (ego n).Dwell (τ.tick n) (τ.tick (n + 1)) (margin n) (speed n))
    (hb : ∀ n i, (peers n i).Dwell (τ.tick n) (τ.tick (n + 1)) (margin n) (speed n))
    (hc : ∀ n, ColumnDwell (cols n) (τ.tick n) (τ.tick (n + 1)) (margin n) (speed n))
    (hp : ∀ n, 0 < margin n) (hl : ∀ n, 0 < speed n)
    (hit : ∀ n, FirstAfter (seven (ego n) (peers n) (cols n) (τ.tick n))
      (τ.tick n) (τ.tick (n + 1)))
    (hs : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, margin k / speed k) atTop atTop) :
    τ.Covers (Ici (τ.tick 0)) :=
  τ.covers_of_tendsto (tendsto_of_dwell_sum
    (fun n ↦ seven_dwell (hm n) (hb n) (hc n) (hp n) (hl n) (hit n)) hs)

/-- For higher orders, every derivative through each pair's order must be monitored. -/
theorem high_race_covers {m : N → ℕ} {pairs : ℕ → (i : N) → HighMonitor ι (m i)}
    (hb : ∀ n i, (pairs n i).Dwell (τ.tick n) (τ.tick (n + 1)) (margin n) (speed n))
    (hc : ∀ n, ColumnDwell (cols n) (τ.tick n) (τ.tick (n + 1)) (margin n) (speed n))
    (hp : ∀ n, 0 < margin n) (hl : ∀ n, 0 < speed n)
    (hit : ∀ n, FirstAfter (race (fun i ↦ (pairs n i).Hit) (switches (cols n) (τ.tick n)))
      (τ.tick n) (τ.tick (n + 1)))
    (hs : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, margin k / speed k) atTop atTop) :
    τ.Covers (Ici (τ.tick 0)) :=
  race_covers hit (fun n i ↦ (hb n i).dwell_le (hl n))
    (fun n ↦ (hc n).dwell_le (hp n) (hl n)) hs

end SafeAutonomyCBF.EventDriven
