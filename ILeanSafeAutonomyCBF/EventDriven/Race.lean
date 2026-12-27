module

public import ILeanSafeAutonomyCBF.EventDriven.Dwell

set_option linter.style.header false

/-!
# The common update time in §7.2.3

The union is inclusive. Several agents and several faces of a single box
can trigger at the same instant. There is no need to pick a priority.
-/

@[expose] public noncomputable section

open Set Filter SafeAutonomyCBF.SampledData

namespace SafeAutonomyCBF.EventDriven

variable {N : Type*} {a b : ℝ} {P : N → ℝ → Prop} {Q : ℝ → Prop}

/-- Pair contacts plus an additional event, such as a change in an input column. -/
def race (P : N → ℝ → Prop) (Q : ℝ → Prop) (t : ℝ) : Prop :=
  (∃ i, P i t) ∨ Q t

/-- A local contact can coincide with the global contact or be preempted. -/
theorem FirstAfter.cut (h : FirstAfter (race P Q) a b) (i : N) :
    FirstAfter (P i) a b ∨ ∀ t ∈ Ioc a b, ¬ P i t := by
  have hn : ∀ t ∈ Ioo a b, ¬ P i t := fun t ht e ↦ h.2.2 t ht (.inl ⟨i, e⟩)
  by_cases hb : P i b
  · exact .inl ⟨h.1, hb, hn⟩
  refine .inr fun t ht ↦ ?_
  rcases ht.2.eq_or_lt with rfl | lt
  · exact hb
  · exact hn _ ⟨ht.1, lt⟩

/-- At least one local first event occurs, with ties allowed. -/
theorem FirstAfter.winner (h : FirstAfter (race P Q) a b) :
    (∃ i, FirstAfter (P i) a b) ∨ FirstAfter Q a b := by
  rcases h.2.1 with ⟨i, hi⟩ | hq
  · exact .inl ⟨i, h.1, hi, fun t ht e ↦ h.2.2 t ht (.inl ⟨i, e⟩)⟩
  · exact .inr ⟨h.1, hq, fun t ht e ↦ h.2.2 t ht (.inr e)⟩

/-- A future event has a first occurrence, or there is no future event. -/
def HasNextOrNone (P : ℝ → Prop) (a : ℝ) : Prop :=
  (∃ b, FirstAfter P a b) ∨ ∀ t ∈ Ioi a, ¬ P t

private theorem before {R : ℝ → Prop} (h : HasNextOrNone R a)
    (ht : a < b) (he : R b) : ∃ t ≤ b, FirstAfter R a t := by
  rcases h with ⟨t, h⟩ | h
  · exact ⟨t, le_of_not_gt (fun lt ↦ h.2.2 b ⟨ht, lt⟩ he), h⟩
  · exact (h _ ht he).elim

/-- Only agents with an actual future contact participate in the minimum. -/
theorem next_union [Finite N] (hp : ∀ i, HasNextOrNone (P i) a) :
    HasNextOrNone (fun t ↦ ∃ i, P i t) a := by
  classical
  let S := {i | ∃ t, FirstAfter (P i) a t}
  by_cases hn : S.Nonempty
  · let f (i : S) := Classical.choose i.property
    have hf (i : S) : FirstAfter (P i) a (f i) := Classical.choose_spec i.property
    obtain ⟨i, hi⟩ := hn
    obtain ⟨j, _, hj⟩ := Set.exists_min_image univ f finite_univ ⟨⟨i, hi⟩, mem_univ _⟩
    refine .inl ⟨f j, (hf j).1, ⟨j, (hf j).2.1⟩, ?_⟩
    rintro t ht ⟨k, hk⟩
    obtain ⟨s, hs, he⟩ := before (hp k) ht.1 hk
    let p : S := ⟨k, s, he⟩
    exact ht.2.not_ge ((hj p (mem_univ _)).trans ((hf p).unique he ▸ hs : f p ≤ t))
  · refine .inr ?_
    rintro t ht ⟨i, hi⟩
    obtain ⟨s, _, he⟩ := before (hp i) ht hi
    exact hn ⟨i, s, he⟩

/-- Finite races preserve existence of a first update, including a silent family. -/
theorem next_race [Finite N] (hp : ∀ i, HasNextOrNone (P i) a)
    (hq : HasNextOrNone Q a) : HasNextOrNone (race P Q) a := by
  let G : Option N → ℝ → Prop := fun i ↦ i.elim Q P
  have hh : ∀ i, HasNextOrNone (G i) a := by
    rintro (_ | i)
    · exact hq
    · exact hp i
  have he : race P Q = (fun t ↦ ∃ i, G i t) := by
    funext t
    apply propext
    constructor
    · rintro (⟨i, hi⟩ | h)
      · exact ⟨some i, hi⟩
      · exact ⟨none, h⟩
    · rintro ⟨_ | i, hi⟩
      · exact .inr hi
      · exact .inl ⟨i, hi⟩
  rw [he]
  exact next_union hh

/-- Dwell estimates must cover every possible cause of the common update.
A bound is needed for a cause only when it actually fires. -/
theorem race_covers {τ : Schedule} {d : ℕ → ℝ}
    {localHit : ℕ → N → ℝ → Prop} {extra : ℕ → ℝ → Prop}
    (hit : ∀ n, FirstAfter (race (localHit n) (extra n)) (τ.tick n) (τ.tick (n + 1)))
    (hp : ∀ n i, FirstAfter (localHit n i) (τ.tick n) (τ.tick (n + 1)) →
      d n ≤ τ.tick (n + 1) - τ.tick n)
    (hq : ∀ n, FirstAfter (extra n) (τ.tick n) (τ.tick (n + 1)) →
      d n ≤ τ.tick (n + 1) - τ.tick n)
    (hs : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, d i) atTop atTop) :
    τ.Covers (Ici (τ.tick 0)) := by
  apply τ.covers_of_tendsto
  refine tendsto_of_dwell_sum ?_ hs
  intro n
  rcases (hit n).winner with ⟨i, h⟩ | h
  · exact hp n i h
  · exact hq n h

end SafeAutonomyCBF.EventDriven
