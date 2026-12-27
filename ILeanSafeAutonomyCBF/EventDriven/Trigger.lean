module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Compact

set_option linter.style.header false

/-!
# First boundary contact for the three monitors in §7.2.1

Each trace belongs to one hold, evaluated with that hold's input at both
ends. Coordinate thresholds are strict initially. Contact at the right
endpoint is allowed. A new hold starts with new initial conditions.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.EventDriven

/-- The first positive-delay occurrence of a predicate. No default time
is assigned when the set of occurrences is empty or has no least element. -/
def FirstAfter (P : ℝ → Prop) (a b : ℝ) : Prop :=
  a < b ∧ P b ∧ ∀ t ∈ Ioo a b, ¬ P t

/-- The first occurrence, when it exists, is unique. -/
theorem FirstAfter.unique {P : ℝ → Prop} {a b c : ℝ}
    (h : FirstAfter P a b) (k : FirstAfter P a c) : b = c := by
  rcases lt_trichotomy b c with hlt | he | hgt
  · exact (k.2.2 b ⟨h.1, hlt⟩ h.2.1).elim
  · exact he
  · exact (h.2.2 c ⟨k.1, hgt⟩ k.2.1).elim

/-- Error, rate error and model displacement, with their componentwise radii. -/
structure Monitor (ι : Type*) where
  e : ℝ → ι → ℝ
  de : ℝ → ι → ℝ
  shift : ℝ → ι → ℝ
  w : ι → ℝ
  v : ι → ℝ
  s : ι → ℝ

namespace Monitor

variable {ι : Type*} (M : Monitor ι)

/-- A single coordinate on any face triggers an update. -/
def Hit (t : ℝ) : Prop :=
  (∃ i, |M.e t i| = M.w i) ∨ (∃ i, |M.de t i| = M.v i) ∨ (∃ i, |M.shift t i| = M.s i)

/-- Literal equality of a whole vector in (7.18), kept for comparison only. -/
def VectorHit (t : ℝ) : Prop :=
  (∀ i, |M.e t i| = M.w i) ∨ (∀ i, |M.de t i| = M.v i) ∨ (∀ i, |M.shift t i| = M.s i)

/-- The open box. In particular this requires all radii to be positive. -/
def Inside (t : ℝ) : Prop :=
  (∀ i, |M.e t i| < M.w i) ∧ (∀ i, |M.de t i| < M.v i) ∧ (∀ i, |M.shift t i| < M.s i)

/-- The closed box, including the first contact. -/
def Within (t : ℝ) : Prop :=
  (∀ i, |M.e t i| ≤ M.w i) ∧ (∀ i, |M.de t i| ≤ M.v i) ∧ (∀ i, |M.shift t i| ≤ M.s i)

/-- Continuity on the hold, with no continuity assumption across a reset. -/
def Regular (T : Set ℝ) : Prop :=
  (∀ i, ContinuousOn (fun t ↦ M.e t i) T) ∧
  (∀ i, ContinuousOn (fun t ↦ M.de t i) T) ∧
  (∀ i, ContinuousOn (fun t ↦ M.shift t i) T)

variable {M} {a b t : ℝ}

/-- Membership in the open box excludes every face. -/
theorem Inside.not_hit (h : M.Inside t) : ¬ M.Hit t := by
  rintro (⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩)
  · exact (h.1 i).ne hi
  · exact (h.2.1 i).ne hi
  · exact (h.2.2 i).ne hi

/-- A simultaneous hit includes a component hit if there is a coordinate. -/
theorem VectorHit.hit [Nonempty ι] (h : M.VectorHit t) : M.Hit t := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact h.imp (fun e ↦ ⟨i, e i⟩) (Or.imp (fun d ↦ ⟨i, d i⟩) (fun y ↦ ⟨i, y i⟩))

private theorem bound_of_no_earlier {f : ℝ → ℝ} {r : ℝ}
    (h : ContinuousOn f (Icc a b)) (h₀ : |f a| < r)
    (hn : ∀ q ∈ Ioo a b, |f q| ≠ r) (ht : t ∈ Icc a b) : |f t| ≤ r := by
  by_contra! hgt
  have hc := h.abs.mono (Icc_subset_Icc le_rfl ht.2)
  obtain ⟨q, hq, he⟩ := intermediate_value_Ioo ht.1 hc (show r ∈ Ioo |f a| |f t| from ⟨h₀, hgt⟩)
  exact hn q ⟨hq.1, hq.2.trans_le ht.2⟩ he

/-- No earlier face contact implies all closed bounds, even at the final
time. Finiteness of the coordinate family is not needed for this step. -/
theorem within_of_no_earlier (hc : M.Regular (Icc a b)) (ha : M.Inside a)
    (hn : ∀ q ∈ Ioo a b, ¬ M.Hit q) (ht : t ∈ Icc a b) : M.Within t :=
  ⟨fun i ↦ bound_of_no_earlier (hc.1 i) (ha.1 i)
      (fun q hq he ↦ hn q hq (.inl ⟨i, he⟩)) ht,
    fun i ↦ bound_of_no_earlier (hc.2.1 i) (ha.2.1 i)
      (fun q hq he ↦ hn q hq (.inr (.inl ⟨i, he⟩))) ht,
    fun i ↦ bound_of_no_earlier (hc.2.2 i) (ha.2.2 i)
      (fun q hq he ↦ hn q hq (.inr (.inr ⟨i, he⟩))) ht⟩

private theorem inside_of_within (ht : M.Within t) (hn : ¬ M.Hit t) : M.Inside t :=
  ⟨fun i ↦ (ht.1 i).lt_of_ne fun he ↦ hn (.inl ⟨i, he⟩),
    fun i ↦ (ht.2.1 i).lt_of_ne fun he ↦ hn (.inr (.inl ⟨i, he⟩)),
    fun i ↦ (ht.2.2 i).lt_of_ne fun he ↦ hn (.inr (.inr ⟨i, he⟩))⟩

/-- Continuous monitoring from strict margins certifies the open box
before the event and the closed box through its pre-reset endpoint. -/
theorem bounds_until_first (hc : M.Regular (Icc a b)) (ha : M.Inside a)
    (hb : FirstAfter M.Hit a b) :
    (∀ q ∈ Ico a b, M.Inside q) ∧ (∀ q ∈ Icc a b, M.Within q) := by
  have hw := fun q (hq : q ∈ Icc a b) ↦ within_of_no_earlier hc ha hb.2.2 hq
  refine ⟨?_, hw⟩
  intro q hq
  rcases hq.1.eq_or_lt with he | hlt
  · exact he ▸ ha
  exact inside_of_within (hw q ⟨hq.1, hq.2.le⟩) (hb.2.2 q ⟨hlt, hq.2⟩)

/-- Under continuity the first face contact is exactly the first failure of
a strict bound. This also handles tangency without crossing. -/
theorem first_iff (hc : M.Regular (Icc a b)) (ha : M.Inside a) :
    FirstAfter M.Hit a b ↔ FirstAfter (fun q ↦ ¬ M.Inside q) a b := by
  constructor
  · intro h
    refine ⟨h.1, fun hi ↦ hi.not_hit h.2.1, ?_⟩
    exact fun q hq hn ↦ hn ((bounds_until_first hc ha h).1 q ⟨hq.1.le, hq.2⟩)
  · rintro ⟨hab, hb, hn⟩
    have no : ∀ q ∈ Ioo a b, ¬ M.Hit q :=
      fun q hq hh ↦ hn q hq fun hi ↦ hi.not_hit hh
    refine ⟨hab, ?_, no⟩
    by_contra h
    exact hb (inside_of_within (within_of_no_earlier hc ha no (right_mem_Icc.2 hab.le)) h)

/-- With no contact through a chosen horizon, strict bounds persist through
that horizon. This can be applied at every finite time of a permanent hold. -/
theorem inside_of_no_hit (hc : M.Regular (Icc a b)) (ha : M.Inside a)
    (hn : ∀ q ∈ Ioc a b, ¬ M.Hit q) (ht : t ∈ Icc a b) : M.Inside t := by
  rcases ht.1.eq_or_lt with he | hlt
  · exact he ▸ ha
  exact inside_of_within (within_of_no_earlier hc ha
    (fun q hq ↦ hn q ⟨hq.1, hq.2.le⟩) ht) (hn t ⟨hlt, ht.2⟩)

private theorem closed_face [Finite ι] {f : ℝ → ι → ℝ} (r : ι → ℝ)
    (hc : ∀ i, ContinuousOn (fun q ↦ f q i) (Icc a b)) :
    IsClosed {q ∈ Icc a b | ∃ i, |f q i| = r i} := by
  have h : {q ∈ Icc a b | ∃ i, |f q i| = r i} =
      ⋃ i, {q ∈ Icc a b | |f q i| = r i} := by
    ext q
    simp only [mem_ofPred_eq, mem_iUnion, exists_and_left]
  rw [h]
  exact isClosed_iUnion_of_finite fun i ↦
    isClosed_Icc.isClosed_eq (hc i).abs (continuousOn_const (c := r i))

/-- A nonempty set of future contacts up to a finite horizon has a first
member. Compactness is used on that segment only. -/
theorem exists_first [Finite ι] (hc : M.Regular (Icc a b)) (ha : M.Inside a)
    (hh : ∃ q ∈ Ioc a b, M.Hit q) : ∃ q ≤ b, FirstAfter M.Hit a q := by
  have hclosed : IsClosed {q ∈ Icc a b | M.Hit q} := by
    have h := (closed_face M.w hc.1).union
      ((closed_face M.v hc.2.1).union (closed_face M.s hc.2.2))
    simpa only [Hit, ofPred_and, ofPred_or, inter_union_distrib_left] using h
  have hk : IsCompact {q ∈ Icc a b | M.Hit q} :=
    isCompact_Icc.of_isClosed_subset hclosed (fun _ h ↦ h.1)
  obtain ⟨q, hq, he⟩ := hh
  obtain ⟨r, ⟨hr, hh'⟩, hmin⟩ := hk.exists_isLeast ⟨q, ⟨hq.1.le, hq.2⟩, he⟩
  refine ⟨r, hr.2, hr.1.lt_of_ne ?_, hh', ?_⟩
  · rintro rfl
    exact ha.not_hit hh'
  · intro z hz h
    exact hz.2.not_ge (hmin ⟨⟨hz.1.le, hz.2.le.trans hr.2⟩, h⟩)

/-- An already given continuous future trace either has a unique first
contact or stays strictly inside forever. The latter requires no artificial
terminal event. No existence of future solutions is inferred. -/
theorem first_or_forever [Finite ι] (hc : M.Regular (Ici a)) (ha : M.Inside a) :
    (∃! b, FirstAfter M.Hit a b) ∨ ∀ t ∈ Ici a, M.Inside t := by
  have reg (b : ℝ) : M.Regular (Icc a b) := by
    have hs : Icc a b ⊆ Ici a := fun _ h ↦ h.1
    exact ⟨fun i ↦ (hc.1 i).mono hs, fun i ↦ (hc.2.1 i).mono hs, fun i ↦ (hc.2.2 i).mono hs⟩
  by_cases h : ∃ q > a, M.Hit q
  · obtain ⟨q, hq, hh⟩ := h
    obtain ⟨b, _, hb⟩ := exists_first (reg q) ha ⟨q, ⟨hq, le_rfl⟩, hh⟩
    exact .inl ⟨b, hb, fun _ he ↦ he.unique hb⟩
  · exact .inr fun q hq ↦ inside_of_no_hit (reg q) ha
      (fun r hr hh ↦ h ⟨r, hr.1, hh⟩) ⟨hq, le_rfl⟩

end Monitor

end SafeAutonomyCBF.EventDriven
