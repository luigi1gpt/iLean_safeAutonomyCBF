module

public import ILeanSafeAutonomyCBF.EventDriven.Hold
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

set_option linter.style.header false

/-!
# High-order component contacts on one hold

Equation (7.22) bounds the state error and all its derivatives through order
`m`. For (7.31), contact of any one coordinate suffices. All traces and
endpoint derivatives belong to the same hold, before the next model reset.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.EventDriven

/-- Positive derivative orders are numbered from 1 through m, inclusive. -/
structure HighMonitor (ι : Type*) (m : ℕ) where
  e : ℝ → ι → ℝ
  de : ℕ → ℝ → ι → ℝ
  shift : ℝ → ι → ℝ
  w : ι → ℝ
  v : ℕ → ι → ℝ
  s : ι → ℝ

variable {ι : Type*} {m : ℕ}

namespace HighMonitor

variable (M : HighMonitor ι m)

/-- A single face, including any one of the highest-order faces. -/
def Hit (t : ℝ) : Prop :=
  (∃ i, |M.e t i| = M.w i) ∨
  (∃ k, 1 ≤ k ∧ k ≤ m ∧ ∃ i, |M.de k t i| = M.v k i) ∨
  (∃ i, |M.shift t i| = M.s i)

def Inside (t : ℝ) : Prop :=
  (∀ i, |M.e t i| < M.w i) ∧
  (∀ k, 1 ≤ k → k ≤ m → ∀ i, |M.de k t i| < M.v k i) ∧
  (∀ i, |M.shift t i| < M.s i)

def Within (t : ℝ) : Prop :=
  (∀ i, |M.e t i| ≤ M.w i) ∧
  (∀ k, 1 ≤ k → k ≤ m → ∀ i, |M.de k t i| ≤ M.v k i) ∧
  (∀ i, |M.shift t i| ≤ M.s i)

def Regular (T : Set ℝ) : Prop :=
  (∀ i, ContinuousOn (fun t ↦ M.e t i) T) ∧
  (∀ k, 1 ≤ k → k ≤ m → ∀ i, ContinuousOn (fun t ↦ M.de k t i) T) ∧
  (∀ i, ContinuousOn (fun t ↦ M.shift t i) T)

/- Reuse the order-one contact argument. The extra copy of the error
at `none` keeps both error and shift visible even when m = 0. -/
private def channels : Monitor (Option (Fin m) × ι) where
  e t j := M.e t j.2
  de t j := match j.1 with
    | none => M.e t j.2
    | some k => M.de (k.val + 1) t j.2
  shift t j := M.shift t j.2
  w j := M.w j.2
  v j := match j.1 with
    | none => M.w j.2
    | some k => M.v (k.val + 1) j.2
  s j := M.s j.2

variable {M} {a b t : ℝ} {T : Set ℝ}

private theorem channels_hit : M.channels.Hit t ↔ M.Hit t := by
  constructor
  · rintro (⟨j, h⟩ | ⟨⟨_ | k, i⟩, h⟩ | ⟨j, h⟩)
    · exact .inl ⟨j.2, h⟩
    · exact .inl ⟨i, h⟩
    · exact .inr (.inl ⟨k.val + 1, Nat.succ_pos _, k.isLt, i, h⟩)
    · exact .inr (.inr ⟨j.2, h⟩)
  · rintro (⟨i, h⟩ | ⟨_ | k, hk, hm, i, h⟩ | ⟨i, h⟩)
    · exact .inl ⟨(none, i), h⟩
    · omega
    · exact .inr (.inl ⟨(some ⟨k, hm⟩, i), h⟩)
    · exact .inr (.inr ⟨(none, i), h⟩)

private theorem channels_regular (h : M.Regular T) : M.channels.Regular T := by
  refine ⟨fun j ↦ h.1 j.2, ?_, fun j ↦ h.2.2 j.2⟩
  rintro ⟨_ | k, i⟩
  · exact h.1 i
  · exact h.2.1 (k.val + 1) (Nat.succ_pos _) k.isLt i

private theorem channels_inside : M.channels.Inside t ↔ M.Inside t := by
  constructor
  · intro h
    refine ⟨fun i ↦ h.1 (none, i), ?_, fun i ↦ h.2.2 (none, i)⟩
    rintro (_ | k) hk hm i
    · omega
    · exact h.2.1 (some ⟨k, hm⟩, i)
  · intro h
    refine ⟨fun j ↦ h.1 j.2, ?_, fun j ↦ h.2.2 j.2⟩
    rintro ⟨_ | k, i⟩
    · exact h.1 i
    · exact h.2.1 (k.val + 1) (Nat.succ_pos _) k.isLt i

private theorem channels_within (h : M.channels.Within t) : M.Within t := by
  refine ⟨fun i ↦ h.1 (none, i), ?_, fun i ↦ h.2.2 (none, i)⟩
  rintro (_ | k) hk hm i
  · omega
  · exact h.2.1 (some ⟨k, hm⟩, i)

theorem Inside.within (h : M.Inside t) : M.Within t :=
  ⟨fun i ↦ (h.1 i).le, fun k hk hm i ↦ (h.2.1 k hk hm i).le, fun i ↦ (h.2.2 i).le⟩

theorem Inside.not_hit (h : M.Inside t) : ¬ M.Hit t :=
  fun hh ↦ (channels_inside.mpr h).not_hit (channels_hit.mpr hh)

/-- Strict until the first coordinate contact, closed through that contact. -/
theorem bounds_until_first (hc : M.Regular (Icc a b)) (ha : M.Inside a)
    (hb : FirstAfter M.Hit a b) :
    (∀ q ∈ Ico a b, M.Inside q) ∧ (∀ q ∈ Icc a b, M.Within q) := by
  have hf : FirstAfter M.channels.Hit a b :=
    ⟨hb.1, channels_hit.mpr hb.2.1, fun t ht hh ↦ hb.2.2 t ht (channels_hit.mp hh)⟩
  obtain ⟨hi, hw⟩ := Monitor.bounds_until_first (channels_regular hc) (channels_inside.mpr ha) hf
  exact ⟨fun q hq ↦ channels_inside.mp (hi q hq), fun q hq ↦ channels_within (hw q hq)⟩

/-- A finite horizon without contact is included in the open box. -/
theorem inside_of_no_hit (hc : M.Regular (Icc a b)) (ha : M.Inside a)
    (hn : ∀ q ∈ Ioc a b, ¬ M.Hit q) (ht : t ∈ Icc a b) : M.Inside t :=
  channels_inside.mp (Monitor.inside_of_no_hit (channels_regular hc) (channels_inside.mpr ha)
    (fun q hq hh ↦ hn q hq (channels_hit.mp hh)) ht)

/-- For given continuous future traces with finitely many coordinates there
is a unique first contact or the monitor stays strictly inside forever. -/
theorem first_or_forever [Finite ι] (hc : M.Regular (Ici a)) (ha : M.Inside a) :
    (∃! b, FirstAfter M.Hit a b) ∨ ∀ t ∈ Ici a, M.Inside t := by
  have he : M.channels.Hit = M.Hit := funext fun _ ↦ propext channels_hit
  simpa only [he, channels_inside] using
    Monitor.first_or_forever (channels_regular hc) (channels_inside.mpr ha)

end HighMonitor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- All derivatives are taken within the specified segment, even at its endpoints. -/
def highObserve (c : ι → E →L[ℝ] ℝ) (x y : ℝ → E) (T : Set ℝ) (a : ℝ)
    (w : ι → ℝ) (v : ℕ → ι → ℝ) (s : ι → ℝ) : HighMonitor ι m where
  e t i := c i (stateError x y t)
  de k t i := c i (iteratedDerivWithin k (stateError x y) T t)
  shift t i := c i (y t - y a)
  w := w
  v := v
  s := s

variable {c : ι → E →L[ℝ] ℝ} {x y : ℝ → E} {T : Set ℝ} {a t : ℝ}
  {w s : ι → ℝ} {v : ℕ → ι → ℝ}

/-- Smooth error and continuous model state suffice on a unique-derivative domain. -/
theorem regular_highObserve (hy : ContinuousOn y T)
    (he : ContDiffOn ℝ m (stateError x y) T) (hT : UniqueDiffOn ℝ T) :
    (highObserve c x y T a w v s (m := m)).Regular T := by
  refine ⟨fun i ↦ (c i).continuous.comp_continuousOn he.continuousOn, ?_,
    fun i ↦ (c i).continuous.comp_continuousOn (hy.sub continuousOn_const)⟩
  intro k _ hk i
  exact (c i).continuous.comp_continuousOn
    (he.continuousOn_iteratedDerivWithin (by exact_mod_cast hk) hT)

/-- Strict margins at the sampled state, including all positive orders. -/
theorem inside_highObserve_iff :
    (highObserve c x y T a w v s (m := m)).Inside t ↔
      (∀ i, |c i (stateError x y t)| < w i) ∧
      (∀ k, 1 ≤ k → k ≤ m → ∀ i, |c i (iteratedDerivWithin k (stateError x y) T t)| < v k i) ∧
      (∀ i, |c i (y t - y a)| < s i) := Iff.rfl

/-- The closed bounds recover (7.22) and the model box for the same hold. -/
theorem within_highObserve_iff {X : Set E} (hy : y t ∈ X) :
    (highObserve c x y T a w v s (m := m)).Within t ↔
      (∀ i, |c i (stateError x y t)| ≤ w i) ∧
      (∀ k, 1 ≤ k → k ≤ m → ∀ i, |c i (iteratedDerivWithin k (stateError x y) T t)| ≤ v k i) ∧
      y t ∈ modelBox c X (y a) s := by
  rw [mem_modelBox_iff, and_iff_right hy]
  rfl

end SafeAutonomyCBF.EventDriven
