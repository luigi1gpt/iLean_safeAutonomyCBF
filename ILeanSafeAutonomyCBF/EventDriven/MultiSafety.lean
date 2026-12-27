module

public import ILeanSafeAutonomyCBF.EventDriven.Race
public import ILeanSafeAutonomyCBF.EventDriven.LowSequence
public import ILeanSafeAutonomyCBF.EventDriven.HighSequence

set_option linter.style.header false

/-!
# Pairwise barriers at a common update

A pair may finish strictly before its own contact. Each certificate uses the
same physical command, even when the coordinate representations differ.
In the pair model, x i is the projection of the physical network execution
onto the ego and neighbor i. No claim of existence of that execution is made.
-/

@[expose] public noncomputable section

open Set SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.SampledData

namespace SafeAutonomyCBF.EventDriven

variable {N E U ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [Finite ι] [Fintype κ]
  {F : N → E → U → E} {g : N → E → ℝ} {x : N → ℝ → E} {a b : ℝ}
  {α : N → ℕ → ℝ → ℝ} {m : N → ℕ} {Q : ℝ → Prop}

/-- Theorem 7.1 extended to a common hold. The residual at the endpoint
still uses the command of this hold, including for preempted agents. -/
theorem multi_low_hold {u : U} (H : ∀ i, LowPiece ι κ (F i) (g i) (x i) a (Icc a b))
    (shared : ∀ i, command (H i).dir (H i).u = u)
    (hit : FirstAfter (race (fun i ↦ (H i).monitor.Hit) Q) a b)
    (ha : ∀ i, 0 ≤ g i (x i a)) :
    ∀ t ∈ Icc a b, ∀ i, 0 ≤ g i (x i t) ∧
      0 ≤ rate (F i) (g i) (x i t) u + (H i).α (g i (x i t)) := by
  intro t ht i
  rw [← shared i]
  rcases hit.cut i with first | early
  · exact (H i).contact first (ha i) t ht
  · have init := ha i
    rw [← (H i).out] at init
    simpa only [(H i).out] using (H i).bound.no_hit (H i).row (H i).zero (H i).center
      (H i).degree (H i).plant (H i).model init (H i).run (H i).velocity (H i).inside early t ht

/-- Theorem 7.2 extended to a common hold. Orders and gains may differ
between pairs. All derivatives use the domain of the current hold. -/
theorem multi_high_hold {u : U} (hm : ∀ i, 1 < m i)
    (H : ∀ i, HighPiece ι κ (F i) (g i) (x i) (α i) (m i) a (Icc a b))
    (shared : ∀ i, command (H i).P.dir (H i).u = u)
    (hit : FirstAfter (race (fun i ↦ (H i).monitor.Hit) Q) a b)
    (ha : ∀ i, ∀ k < m i, 0 ≤ physicalLevel (g i ∘ x i) (α i) (Icc a b) k a) :
    (∀ i, IsJointRunOn (F i) (H i).P.A (fun _ ↦ u) (x i) (H i).y (Icc a b)) ∧
    ∀ t ∈ Icc a b, ∀ i, ∀ k ≤ m i, 0 ≤ physicalLevel (g i ∘ x i) (α i) (Icc a b) k t := by
  refine ⟨fun i ↦ by rw [← shared i]; exact (H i).run, ?_⟩
  intro t ht i
  rcases hit.cut i with first | early
  · exact (H i).contact (hm i) first (ha i) t ht
  · have hu := uniqueDiffOn_Icc hit.1
    have reg : (H i).monitor.Regular (Icc a b) :=
      regular_highObserve (fun s hs ↦ ((H i).run.model s hs).continuousWithinAt) (H i).smooth hu
    have inside := fun s (hs : s ∈ Icc a b) ↦
      HighMonitor.inside_of_no_hit reg (H i).inside early hs
    exact (H i).on_closed (hm i) hu hit.1 (Subset.refl _) (ha i)
      (fun s hs ↦ inside s (Ico_subset_Icc_self hs)) (fun s hs ↦ (inside s hs).within) t ht

variable {τ : Schedule} {I : Set ℝ} {extra : ℕ → ℝ → Prop} {u : ℕ → U}

/-- First-order physical safety at every time covered by the common clock. -/
theorem multi_low
    (H : ∀ n i, LowPiece ι κ (F i) (g i) (x i) (τ.tick n) (eventWindow τ n))
    (shared : ∀ n i, command (H n i).dir (H n i).u = u n)
    (hit : ∀ n, FirstAfter (race (fun i ↦ (H n i).monitor.Hit) (extra n))
      (τ.tick n) (τ.tick (n + 1)))
    (ha : ∀ i, 0 ≤ g i (x i (τ.tick 0))) (cov : τ.Covers I) :
    ∀ t ∈ I, ∀ i, 0 ≤ g i (x i t) :=
  through_cover (S := fun _ t ↦ ∀ i, 0 ≤ g i (x i t)) ha
    (fun n h t ht i ↦ (multi_low_hold (H n) (shared n) (hit n) h t ht i).1)
    (fun _ h ↦ h) (fun _ _ _ h ↦ h) cov

/-- Higher-order physical safety on a covered time set. Transfer only
the constrained levels at switches, not the input-dependent residual. -/
theorem multi_high (hm : ∀ i, 1 < m i)
    (H : ∀ n i, HighPiece ι κ (F i) (g i) (x i) (α i) (m i) (τ.tick n) (eventWindow τ n))
    (shared : ∀ n i, command (H n i).P.dir (H n i).u = u n)
    (hit : ∀ n, FirstAfter (race (fun i ↦ (H n i).monitor.Hit) (extra n))
      (τ.tick n) (τ.tick (n + 1)))
    (ha : ∀ i, ∀ k < m i, 0 ≤ physicalLevel (g i ∘ x i) (α i) (eventWindow τ 0) k (τ.tick 0))
    (join : ∀ n i, LayerLink (g i ∘ x i) (α i) (m i) (eventWindow τ n)
      (eventWindow τ (n + 1)) (τ.tick (n + 1))) (cov : τ.Covers I) :
    ∀ t ∈ I, ∀ i, 0 ≤ g i (x i t) := by
  refine through_cover (S := fun n t ↦ ∀ i, ∀ k < m i,
      0 ≤ physicalLevel (g i ∘ x i) (α i) (eventWindow τ n) k t) ha ?_ ?_ ?_ cov
  · exact fun n h t ht i k hk ↦ (multi_high_hold hm (H n) (shared n) (hit n) h).2 t ht i k hk.le
  · exact fun n h i ↦ (join n i).transfer (h i)
  · exact fun _ _ _ h i ↦ h i 0 (Nat.zero_lt_one.trans (hm i))

end SafeAutonomyCBF.EventDriven
