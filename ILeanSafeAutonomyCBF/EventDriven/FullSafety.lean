module

public import ILeanSafeAutonomyCBF.EventDriven.Execution
public import ILeanSafeAutonomyCBF.EventDriven.LowSequence
public import ILeanSafeAutonomyCBF.EventDriven.HighSequence

set_option linter.style.header false

/-!
# Complete physical executions from event certificates
The pieces have distinct traces. Only the physical state must be continuous
at a reset. Higher physical layers are tested separately on the new side.
-/

@[expose] public noncomputable section

open Set Filter SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.SampledData

namespace SafeAutonomyCBF.EventDriven

variable {E U ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [Finite ι] [Fintype κ]
  {F : E → U → E} {g : E → ℝ}

section Low

variable (τ : Schedule) (x : ℕ → ℝ → E)
  (H : ∀ n, LowPiece ι κ F g (x n) (τ.tick n) (eventWindow τ n))
  (hit : ∀ n, FirstAfter (H n).monitor.Hit (τ.tick n) (τ.tick (n + 1)))
  (join : ∀ n, x n (τ.tick (n + 1)) = x (n + 1) (τ.tick (n + 1)))
  (ha : 0 ≤ g (x 0 (τ.tick 0)))

include hit join ha

theorem low_full_of_localDwell (hd : LocalDwell τ) :
    FullExecution τ F g (fun n ↦ command (H n).dir (H n).u) x :=
  FullExecution.of_steps ⟨fun n ↦ (H n).run.plant, join⟩ ((localDwell_iff τ).mp hd) ha
    (fun n h t ht ↦ ((H n).contact (hit n) h t ht).1)

theorem low_full_of_uniform {η L : ℝ} (hη : 0 < η) (hL : 0 < L)
    (hd : ∀ n, (H n).monitor.Dwell (τ.tick n) (τ.tick (n + 1)) η L) :
    FullExecution τ F g (fun n ↦ command (H n).dir (H n).u) x :=
  low_full_of_localDwell τ x H hit join ha <|
    Monitor.localDwell (M := fun n ↦ (H n).monitor) hit
      (fun _ ↦ ⟨η, hη, L, hL, fun n _ ↦ hd n⟩)

theorem low_full_of_sum {η L : ℕ → ℝ} (hη : ∀ n, 0 < η n) (hL : ∀ n, 0 < L n)
    (hd : ∀ n, (H n).monitor.Dwell (τ.tick n) (τ.tick (n + 1)) (η n) (L n))
    (hs : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, η n / L n) atTop atTop) :
    FullExecution τ F g (fun n ↦ command (H n).dir (H n).u) x :=
  low_full_of_localDwell τ x H hit join ha <| (localDwell_iff τ).mpr <| τ.covers_ray_iff.mp
    (Monitor.inside_and_covers (τ := τ) (M := fun n ↦ (H n).monitor) hd hit hη hL hs).2

end Low

/-- Build a full execution without assuming an infinite event schedule.
The chosen certificates keep the user's reset/optimality predicate.
Only a successor from a ready safe state is requested. -/
theorem exists_low_full_of_step {S : Type*} (time : S → ℝ) (pos : S → E)
    (ready : ℕ → S → Prop) (next : ℕ → S → S → U → (ℝ → E) → Prop)
    (s₀ : S) (hr : ready 0 s₀) (ha : 0 ≤ g (pos s₀))
    {η L : ℕ → ℝ} (hη : ∀ n, 0 < η n) (hL : ∀ n, 0 < L n)
    (hs : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, η n / L n) atTop atTop)
    (step : ∀ n s, ready n s → 0 ≤ g (pos s) →
      ∃ w r, ∃ H : LowPiece ι κ F g r (time s) (Icc (time s) (time w)),
        ready (n + 1) w ∧ next n s w (command H.dir H.u) r ∧
        r (time s) = pos s ∧ r (time w) = pos w ∧
        FirstAfter H.monitor.Hit (time s) (time w) ∧
        H.monitor.Dwell (time s) (time w) (η n) (L n)) :
    ∃ (τ : Schedule) (s : ℕ → S) (u : ℕ → U) (x : ℕ → ℝ → E),
      s 0 = s₀ ∧ (∀ n, τ.tick n = time (s n)) ∧
      (∀ n, ready n (s n) ∧
        (next n (s n) (s (n + 1)) (u n) (x n) ∧
          ∃ H : LowPiece ι κ F g (x n) (time (s n)) (Icc (time (s n)) (time (s (n + 1)))),
            u n = command H.dir H.u ∧ FirstAfter H.monitor.Hit (time (s n)) (time (s (n + 1))) ∧
            H.monitor.Dwell (time (s n)) (time (s (n + 1))) (η n) (L n)) ∧
        x n (τ.tick n) = pos (s n) ∧ η n / L n ≤ τ.tick (n + 1) - τ.tick n) ∧
      FullExecution τ F g u x := by
  refine exists_fullExecution time pos (F := F) (g := g) ready
    (fun n s w v r ↦ next n s w v r ∧
      ∃ H : LowPiece ι κ F g r (time s) (Icc (time s) (time w)),
        v = command H.dir H.u ∧ FirstAfter H.monitor.Hit (time s) (time w) ∧
        H.monitor.Dwell (time s) (time w) (η n) (L n))
    s₀ hr ha (d := fun n ↦ η n / L n) (fun n ↦ div_pos (hη n) (hL n)) hs ?_
  intro n s h hx
  obtain ⟨w, r, H, hw, hn, h₀, h₁, hf, hd⟩ := step n s h hx
  rw [← h₀] at hx
  exact ⟨w, _, r, hw, ⟨hn, H, rfl, hf, hd⟩, hd.dwell_le (hL n) hf, h₀, h₁, H.run.plant,
    fun t ht ↦ (H.contact hf hx t ht).1⟩

section High

variable {α : ℕ → ℝ → ℝ} {m : ℕ} (τ : Schedule) (x : ℕ → ℝ → E) (hm : 1 < m)
  (H : ∀ n, HighPiece ι κ F g (x n) α m (τ.tick n) (eventWindow τ n))
  (hit : ∀ n, FirstAfter (H n).monitor.Hit (τ.tick n) (τ.tick (n + 1)))
  (ha : ∀ i < m, 0 ≤ physicalLevel (g ∘ x 0) α (eventWindow τ 0) i (τ.tick 0))
  (link : ∀ n, (∀ i < m, 0 ≤ physicalLevel (g ∘ x n) α (eventWindow τ n) i (τ.tick (n + 1))) →
    ∀ i < m, 0 ≤ physicalLevel (g ∘ x (n + 1)) α (eventWindow τ (n + 1)) i (τ.tick (n + 1)))
  (join : ∀ n, x n (τ.tick (n + 1)) = x (n + 1) (τ.tick (n + 1)))

include hm H hit ha link

/-- Separate traces allow different one-sided derivatives at a switch. -/
theorem high_piece_levels (n : ℕ) :
    ∀ t ∈ eventWindow τ n, ∀ i ≤ m, 0 ≤ physicalLevel (g ∘ x n) α (eventWindow τ n) i t := by
  induction n with
  | zero => exact (H 0).contact hm (hit 0) ha
  | succ n ih =>
    exact (H (n + 1)).contact hm (hit (n + 1))
      (link n fun i hi ↦ ih _ ⟨(hit n).1.le, le_rfl⟩ i hi.le)

include join

theorem high_full_of_localDwell (hd : LocalDwell τ) :
    FullExecution τ F g (fun n ↦ command (H n).P.dir (H n).u) x :=
  FullExecution.of_steps ⟨fun n ↦ (H n).run.plant, join⟩ ((localDwell_iff τ).mp hd)
    (ha 0 (by omega))
    (fun n _ t ht ↦ high_piece_levels τ x hm H hit ha link n t ht 0 (Nat.zero_le _))

theorem high_full_of_uniform {η L : ℝ} (hη : 0 < η) (hL : 0 < L)
    (hd : ∀ n, (H n).monitor.Dwell (τ.tick n) (τ.tick (n + 1)) η L) :
    FullExecution τ F g (fun n ↦ command (H n).P.dir (H n).u) x :=
  high_full_of_localDwell τ x hm H hit ha link join <|
    HighMonitor.localDwell (M := fun n ↦ (H n).monitor) hit
      (fun _ ↦ ⟨η, hη, L, hL, fun n _ ↦ hd n⟩)

theorem high_full_of_sum {η L : ℕ → ℝ} (hη : ∀ n, 0 < η n) (hL : ∀ n, 0 < L n)
    (hd : ∀ n, (H n).monitor.Dwell (τ.tick n) (τ.tick (n + 1)) (η n) (L n))
    (hs : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, η n / L n) atTop atTop) :
    FullExecution τ F g (fun n ↦ command (H n).P.dir (H n).u) x :=
  high_full_of_localDwell τ x hm H hit ha link join <| (localDwell_iff τ).mpr <| τ.covers_ray_iff.mp
    (HighMonitor.inside_and_covers (τ := τ) (M := fun n ↦ (H n).monitor) hd hit hη hL hs).2

end High

end SafeAutonomyCBF.EventDriven
