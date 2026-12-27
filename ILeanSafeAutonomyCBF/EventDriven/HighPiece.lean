module

public import ILeanSafeAutonomyCBF.EventDriven.Restart

set_option linter.style.header false

@[expose] public noncomputable section

open Set SafeAutonomyCBF.ModelMatching

namespace SafeAutonomyCBF.EventDriven

variable {E U ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]


/-- The physical trace, output, order and gains are shared across events.
No constrained initial value or future safety is included here. -/
structure HighPiece (ι κ : Type*) [Fintype κ] (F : E → U → E) (g : E → ℝ)
    (x : ℝ → E) (α : ℕ → ℝ → ℝ) (m : ℕ) (a : ℝ) (T : Set ℝ) where
  y : ℝ → E
  P : HighData E U ι κ m
  u : κ → ℝ
  R : Envelope κ
  out : P.b = g
  gains : P.α = α
  bound : HighBound P R
  row : 0 ≤ R.row u
  model : MapsTo y T P.X
  center : P.center = y a
  run : IsJointRunOn F P.A (fun _ ↦ command P.dir u) x y T
  smooth : ContDiffOn ℝ m (stateError x y) T
  consistent : ∀ t ∈ T, P.Consistent (jetAt m x y T t) (command P.dir u)
    (iteratedDerivWithin m (stateError x y) T t)
  strict : ∀ t ∈ T, (∃ s ∈ T, t < s) → 0 < R.row u ∨ P.highest (jetAt m x y T t) ≠ 0
  sign : ∀ i < m, ∀ z < (0 : ℝ), P.α i z ≤ 0
  zero : P.α (m - 1) 0 = 0
  inside : (highObserve (m := m) P.c x y T a P.w P.v P.s).Inside a

variable [Fintype κ] {F : E → U → E} {g : E → ℝ} {x : ℝ → E} {a b : ℝ}
  {α : ℕ → ℝ → ℝ} {m : ℕ} {T : Set ℝ}

namespace HighPiece

def monitor (H : HighPiece ι κ F g x α m a T) : HighMonitor ι m :=
  highObserve H.P.c x H.y T a H.P.w H.P.v H.P.s

/-- An initial test in physical coordinates can be used with the lifted proof. -/
theorem initial_iff (H : HighPiece ι κ F g x α m a T) (hm : 0 < m)
    (hT : UniqueDiffOn ℝ T) (ha : a ∈ T) :
    H.P.Safe (jetAt m x H.y T a) ↔ ∀ i < m, 0 ≤ physicalLevel (g ∘ x) α T i a := by
  unfold HighData.Safe
  refine forall_congr' fun i ↦ forall_congr' fun hi ↦ ?_
  have eq := H.P.trace_eq_physical hm H.run H.smooth hT H.consistent hi.le ha
  simp only [HighData.trace, ite_eq_left hi, H.out, H.gains] at eq
  rw [eq]

variable [Finite ι]

/-- Restrict the given hold to a compact prefix. All derivative slots and
the terminal derivative agree, even at the new right endpoint. -/
theorem on_closed (H : HighPiece ι κ F g x α m a T) (hm : 1 < m)
    (hT : UniqueDiffOn ℝ T) (hab : a < b) (sub : Icc a b ⊆ T)
    (ha : ∀ i < m, 0 ≤ physicalLevel (g ∘ x) α T i a)
    (hi : ∀ t ∈ Ico a b, H.monitor.Inside t) (hw : ∀ t ∈ Icc a b, H.monitor.Within t) :
    ∀ t ∈ Icc a b, ∀ i ≤ m, 0 ≤ physicalLevel (g ∘ x) α T i t := by
  have hu := uniqueDiffOn_Icc hab
  have hd (k : ℕ) (hk : k ≤ m) (s : ℝ) (hs : s ∈ Icc a b) :
      iteratedDerivWithin k (stateError x H.y) (Icc a b) s =
        iteratedDerivWithin k (stateError x H.y) T s := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_subset sub hu hT (H.smooth.of_le (by exact_mod_cast hk)) hs]
  have hj (s : ℝ) (hs : s ∈ Icc a b) :
      jetAt m x H.y (Icc a b) s = jetAt m x H.y T s :=
    Prod.ext rfl (funext fun k ↦ hd k.val k.isLt.le s hs)
  have run : IsJointRunOn F H.P.A (fun _ ↦ command H.P.dir H.u) x H.y (Icc a b) :=
    ⟨fun s hs ↦ H.run.admissible s (sub hs),
     fun s hs ↦ (H.run.plant s (sub hs)).mono sub, fun s hs ↦ (H.run.model s (sub hs)).mono sub⟩
  have hm' : 0 < m := by omega
  have hall := H.bound.on_hold hm' hab H.row (H.model.mono_left sub) H.center run
    (H.smooth.mono sub)
    (fun s hs ↦ by rw [hj s hs, hd m le_rfl s hs]; exact H.consistent s (sub hs))
    (fun s hs ↦ by
      rw [hj s (Ico_subset_Icc_self hs)]
      exact H.strict s (sub (Ico_subset_Icc_self hs)) ⟨b, sub ⟨hab.le, le_rfl⟩, hs.2⟩)
    H.sign H.zero
    (by rw [hj a ⟨le_rfl, hab.le⟩]; exact (H.initial_iff hm' hT (sub ⟨le_rfl, hab.le⟩)).mpr ha)
    (fun s hs ↦ by
      have h := hi s hs
      refine ⟨h.1, ?_, h.2.2⟩
      intro k hk hk' i
      simp only [highObserve, hd k hk' s (Ico_subset_Icc_self hs)]
      exact h.2.1 k hk hk' i)
    (fun s hs ↦ by
      have h := hw s hs
      refine ⟨h.1, ?_, h.2.2⟩
      intro k hk hk' i
      simp only [highObserve, hd k hk' s hs]
      exact h.2.1 k hk hk' i)
  intro t ht
  have h := (hall t ht).2
  rw [hj t ht, hd m le_rfl t ht] at h
  simpa only [H.out, H.gains] using
    (H.P.physical_iff hm' H.run H.smooth hT H.consistent (sub ht)).mpr h

/-- Physical levels through the first contact, including the old terminal residual. -/
theorem contact (H : HighPiece ι κ F g x α m a (Icc a b)) (hm : 1 < m)
    (hit : FirstAfter H.monitor.Hit a b)
    (ha : ∀ i < m, 0 ≤ physicalLevel (g ∘ x) α (Icc a b) i a) :
    ∀ t ∈ Icc a b, ∀ i ≤ m, 0 ≤ physicalLevel (g ∘ x) α (Icc a b) i t := by
  have hu := uniqueDiffOn_Icc hit.1
  obtain ⟨hi, hw⟩ := HighMonitor.bounds_until_first
    (regular_highObserve (fun t ht ↦ (H.run.model t ht).continuousWithinAt) H.smooth hu)
    H.inside hit
  exact H.on_closed hm hu hit.1 (Subset.refl _) ha hi hw

/-- No next event is needed when the final run lives on the whole ray. -/
theorem forever (H : HighPiece ι κ F g x α m a (Ici a)) (hm : 1 < m)
    (ha : ∀ i < m, 0 ≤ physicalLevel (g ∘ x) α (Ici a) i a)
    (hn : ∀ t ∈ Ioi a, ¬ H.monitor.Hit t) :
    ∀ t ∈ Ici a, ∀ i ≤ m, 0 ≤ physicalLevel (g ∘ x) α (Ici a) i t := by
  have hu := uniqueDiffOn_Ici a
  have reg : H.monitor.Regular (Ici a) :=
    regular_highObserve (fun t ht ↦ (H.run.model t ht).continuousWithinAt) H.smooth hu
  rcases HighMonitor.first_or_forever reg H.inside with ⟨t, ht, _⟩ | inside
  · exact (hn t ht.1 ht.2.1).elim
  intro t ht
  have h : a < t + 1 := lt_of_le_of_lt ht (lt_add_one t)
  exact H.on_closed hm hu h Icc_subset_Ici_self ha
    (fun _ hs ↦ inside _ hs.1) (fun _ hs ↦ (inside _ hs.1).within) t ⟨ht, (lt_add_one t).le⟩

end HighPiece

end SafeAutonomyCBF.EventDriven
