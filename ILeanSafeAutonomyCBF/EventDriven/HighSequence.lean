module

public import ILeanSafeAutonomyCBF.EventDriven.Coverage
public import ILeanSafeAutonomyCBF.EventDriven.HighPiece

set_option linter.style.header false

@[expose] public noncomputable section

open Set SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.SampledData

namespace SafeAutonomyCBF.EventDriven

variable {E U ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]


variable [Finite ι] [Fintype κ] {F : E → U → E} {g : E → ℝ} {x : ℝ → E}
  {α : ℕ → ℝ → ℝ} {m N : ℕ} {τ : Schedule} {I : Set ℝ}

/-- Each occurrence carries its own closed domain for one-sided derivatives. -/
abbrev eventWindow (τ : Schedule) (n : ℕ) := Icc (τ.tick n) (τ.tick (n + 1))

/-- For the first N+1 holds it suffices to give local data up to index N.
No link to a hypothetical next piece is needed. -/
theorem theorem72_piece (hm : 1 < m)
    (pieces : ∀ n ≤ N, ∃ H : HighPiece ι κ F g x α m (τ.tick n) (eventWindow τ n),
      FirstAfter H.monitor.Hit (τ.tick n) (τ.tick (n + 1)))
    (ha : ∀ i < m, 0 ≤ physicalLevel (g ∘ x) α (eventWindow τ 0) i (τ.tick 0))
    (join : ∀ n < N, LayerLink (g ∘ x) α m (eventWindow τ n) (eventWindow τ (n + 1))
      (τ.tick (n + 1))) :
    ∀ t ∈ eventWindow τ N, ∀ i ≤ m, 0 ≤ physicalLevel (g ∘ x) α (eventWindow τ N) i t := by
  have lower := through_piece (τ := τ) (N := N)
    (S := fun n t ↦ ∀ i < m, 0 ≤ physicalLevel (g ∘ x) α (eventWindow τ n) i t) ha
    (fun n hn h0 t ht i hi ↦ by
      obtain ⟨H, hit⟩ := pieces n hn
      exact H.contact hm hit h0 t ht i hi.le)
    (fun n hn ↦ (join n hn).transfer)
  obtain ⟨H, hit⟩ := pieces N le_rfl
  exact H.contact hm hit (lower _ ⟨le_rfl, hit.1.le⟩)

/-- Physical output safety on a finite closed prefix, including its last event. -/
theorem theorem72_prefix (hm : 1 < m)
    (pieces : ∀ n ≤ N, ∃ H : HighPiece ι κ F g x α m (τ.tick n) (eventWindow τ n),
      FirstAfter H.monitor.Hit (τ.tick n) (τ.tick (n + 1)))
    (ha : ∀ i < m, 0 ≤ physicalLevel (g ∘ x) α (eventWindow τ 0) i (τ.tick 0))
    (join : ∀ n < N, LayerLink (g ∘ x) α m (eventWindow τ n) (eventWindow τ (n + 1))
      (τ.tick (n + 1))) :
    ∀ t ∈ Icc (τ.tick 0) (τ.tick (N + 1)), 0 ≤ g (x t) := by
  intro t ht
  obtain ⟨k, hk, hkt⟩ := τ.cover_prefix N ht
  exact theorem72_piece (τ := τ) (N := k) hm (fun n hn ↦ pieces n (hn.trans hk))
    ha (fun n hn ↦ join n (hn.trans_le hk)) t hkt 0 (Nat.zero_le _)

/-- With an unbounded clock the active hold always exists. On a switch the
new input supplies its residual, with no equality imposed on old and new
residuals. Each hold retains its own physical derivatives. -/
theorem theorem72_active (hm : 1 < m)
    (H : ∀ n, HighPiece ι κ F g x α m (τ.tick n) (eventWindow τ n))
    (hit : ∀ n, FirstAfter (H n).monitor.Hit (τ.tick n) (τ.tick (n + 1)))
    (ha : ∀ i < m, 0 ≤ physicalLevel (g ∘ x) α (eventWindow τ 0) i (τ.tick 0))
    (join : ∀ n, LayerLink (g ∘ x) α m (eventWindow τ n) (eventWindow τ (n + 1))
      (τ.tick (n + 1)))
    (cov : τ.Covers (Ici (τ.tick 0))) :
    ∀ t ∈ Ici (τ.tick 0), ∀ i ≤ m, 0 ≤ physicalLevel (g ∘ x) α (eventWindow τ (τ.index t)) i t := by
  intro t ht
  exact theorem72_piece (τ := τ) (N := τ.index t) hm (fun n _ ↦ ⟨H n, hit n⟩)
    ha (fun n _ ↦ join n) t (Ico_subset_Icc_self (τ.mem_active (τ.covers_ray_iff.mp cov) ht))

/-- Conditional Theorem 7.2 on any time set covered by the event clock. -/
theorem theorem72_multi (hm : 1 < m)
    (H : ∀ n, HighPiece ι κ F g x α m (τ.tick n) (eventWindow τ n))
    (hit : ∀ n, FirstAfter (H n).monitor.Hit (τ.tick n) (τ.tick (n + 1)))
    (ha : ∀ i < m, 0 ≤ physicalLevel (g ∘ x) α (eventWindow τ 0) i (τ.tick 0))
    (join : ∀ n, LayerLink (g ∘ x) α m (eventWindow τ n) (eventWindow τ (n + 1))
      (τ.tick (n + 1)))
    (cov : τ.Covers I) : ∀ t ∈ I, 0 ≤ g (x t) := by
  intro t ht
  obtain ⟨n, hnt⟩ := cov t ht
  exact theorem72_piece (τ := τ) (N := n) hm (fun k _ ↦ ⟨H k, hit k⟩)
    ha (fun k _ ↦ join k) t hnt 0 (Nat.zero_le _)

/-- A nonempty finite prefix and an uncapped final hold. The link to the
tail is tested on the new ray. For no events use HighPiece.forever directly. -/
theorem theorem72_tail (hm : 1 < m)
    (pieces : ∀ n ≤ N, ∃ H : HighPiece ι κ F g x α m (τ.tick n) (eventWindow τ n),
      FirstAfter H.monitor.Hit (τ.tick n) (τ.tick (n + 1)))
    (ha : ∀ i < m, 0 ≤ physicalLevel (g ∘ x) α (eventWindow τ 0) i (τ.tick 0))
    (join : ∀ n < N, LayerLink (g ∘ x) α m (eventWindow τ n) (eventWindow τ (n + 1))
      (τ.tick (n + 1)))
    (last : HighPiece ι κ F g x α m (τ.tick (N + 1)) (Ici (τ.tick (N + 1))))
    (link : LayerLink (g ∘ x) α m (eventWindow τ N) (Ici (τ.tick (N + 1))) (τ.tick (N + 1)))
    (hn : ∀ t ∈ Ioi (τ.tick (N + 1)), ¬ last.monitor.Hit t) :
    ∀ t ∈ Ici (τ.tick 0), 0 ≤ g (x t) := by
  have hend := theorem72_piece (τ := τ) (N := N) hm pieces ha join (τ.tick (N + 1))
    ⟨(τ.strict N.lt_succ_self).le, le_rfl⟩
  have final := last.forever hm (link.transfer fun i hi ↦ hend i hi.le) hn
  exact through_tail (theorem72_prefix (τ := τ) (N := N) hm pieces ha join)
    (fun t ht ↦ final t ht 0 (Nat.zero_le _))

end SafeAutonomyCBF.EventDriven
