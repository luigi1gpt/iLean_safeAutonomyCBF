module

public import ILeanSafeAutonomyCBF.EventDriven.Compatibility
public import ILeanSafeAutonomyCBF.EventDriven.MultiSafety
public import ILeanSafeAutonomyCBF.EventDriven.Seven

set_option linter.style.header false

/-!
# One physical ego trajectory for high-order pairs

The event clock is obtained from all pair monitors (including the highest
error derivatives) and the selected sign signals. Coordinate changes are
checked on the whole ray. Derivatives and layer links stay in the original
certificate coordinates, so no regularity of an arbitrary projection is inferred.
-/

@[expose] public noncomputable section

open Set Filter SafeAutonomyCBF.SampledData

namespace SafeAutonomyCBF.EventDriven

variable {N E U ι κ J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [Finite ι] [Fintype κ]
  {τ : Schedule} {F : N → E → U → E} {g : N → E → ℝ}
  {x : N → ℝ → E} {m : N → ℕ} {α : N → ℕ → ℝ → ℝ}
  {u : ℕ → U} {margin speed : ℕ → ℝ} {cols : ℕ → J → ℝ → ℝ}

/-- Each physical pair is represented using the same ego trajectory.
The sign family may be selected independently of the full robust rows. -/
theorem seven_high {X Y : Type*} {z : ℝ → X} {y : N → ℝ → Y}
    {project : N → X → Y → E}
    (hm : ∀ i, 1 < m i)
    (H : ∀ n i, HighPiece ι κ (F i) (g i) (x i) (α i) (m i) (τ.tick n) (eventWindow τ n))
    (shared : ∀ n i, command (H n i).P.dir (H n i).u = u n)
    (projection : ∀ i t, t ∈ Ici (τ.tick 0) → x i t = project i (z t) (y i t))
    (hb : ∀ n i, (H n i).monitor.Dwell (τ.tick n) (τ.tick (n + 1)) (margin n) (speed n))
    (hc : ∀ n, ColumnDwell (cols n) (τ.tick n) (τ.tick (n + 1)) (margin n) (speed n))
    (hp : ∀ n, 0 < margin n) (hl : ∀ n, 0 < speed n)
    (hit : ∀ n, FirstAfter (race (fun i ↦ (H n i).monitor.Hit) (switches (cols n) (τ.tick n)))
      (τ.tick n) (τ.tick (n + 1)))
    (hs : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, margin k / speed k) atTop atTop)
    (ha : ∀ i, ∀ k < m i, 0 ≤ physicalLevel (g i ∘ x i) (α i) (eventWindow τ 0) k (τ.tick 0))
    (join : ∀ n i, LayerLink (g i ∘ x i) (α i) (m i) (eventWindow τ n)
      (eventWindow τ (n + 1)) (τ.tick (n + 1))) :
    τ.Covers (Ici (τ.tick 0)) ∧
      ∀ t ∈ Ici (τ.tick 0), ∀ i, 0 ≤ g i (project i (z t) (y i t)) := by
  have cov := high_race_covers (τ := τ) (m := m) (pairs := fun n i ↦ (H n i).monitor)
    (cols := cols) hb hc hp hl hit hs
  refine ⟨cov, ?_⟩
  intro t ht i
  rw [← projection i t ht]
  exact multi_high (τ := τ) (extra := fun n ↦ switches (cols n) (τ.tick n))
    hm H shared hit ha join cov t ht i

variable (hm : ∀ i, 1 < m i)
  (H : ∀ n i, HighPiece ι κ (F i) (g i) (x i) (α i) (m i) (τ.tick n) (eventWindow τ n))
  (shared : ∀ n i, command (H n i).P.dir (H n i).u = u n)
  (hb : ∀ n i, (H n i).monitor.Dwell (τ.tick n) (τ.tick (n + 1)) (margin n) (speed n))
  (hc : ∀ n, ColumnDwell (cols n) (τ.tick n) (τ.tick (n + 1)) (margin n) (speed n))
  (hp : ∀ n, 0 < margin n) (hl : ∀ n, 0 < speed n)
  (hit : ∀ n, FirstAfter (race (fun i ↦ (H n i).monitor.Hit) (switches (cols n) (τ.tick n)))
    (τ.tick n) (τ.tick (n + 1)))
  (hs : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, margin k / speed k) atTop atTop)
  (ha : ∀ i, ∀ k < m i, 0 ≤ physicalLevel (g i ∘ x i) (α i) (eventWindow τ 0) k (τ.tick 0))
  (join : ∀ n i, LayerLink (g i ∘ x i) (α i) (m i) (eventWindow τ n)
    (eventWindow τ (n + 1)) (τ.tick (n + 1)))

include hm H shared hb hc hp hl hit hs ha join in
/-- Exact test for an absolute ego reconstruction compatible with both
the certificates and its own dynamics under the common command.
Restore the per-pair clearance before adding the neighbor state. -/
theorem relative_high_iff (y : N → ℝ → E) (offset : N → E)
    (V : ℝ × E → U → E) (j : N) :
    (∃ z : ℝ → E,
      IsRelativeOn (fun i t ↦ x i t + offset i) y z (Ici (τ.tick 0)) ∧
      (∀ n, IsSolutionOn (fun p ↦ V p (u n)) z (eventWindow τ n)) ∧
      τ.Covers (Ici (τ.tick 0)) ∧
      ∀ t ∈ Ici (τ.tick 0), ∀ i, 0 ≤ g i (z t - y i t - offset i)) ↔
    ConsistentOn (fun i t ↦ x i t + offset i) y (Ici (τ.tick 0)) ∧
      ∀ n, IsSolutionOn (fun p ↦ V p (u n)) (fun t ↦ x j t + offset j + y j t)
        (eventWindow τ n) := by
  constructor
  · rintro ⟨z, hz, run, _⟩
    refine ⟨hz.consistent, fun n ↦ ?_⟩
    have proj : IsRelativeOn (fun i t ↦ x i t + offset i) y z (eventWindow τ n) :=
      fun i t ht ↦ hz i t ((τ.strict.monotone (Nat.zero_le n)).trans ht.1)
    exact ((exists_relative_solution_iff _ _ _ _ j).mp ⟨z, proj, run n⟩).2
  · rintro ⟨hcst, run⟩
    let z := fun t ↦ x j t + offset j + y j t
    have hz : IsRelativeOn (fun i t ↦ x i t + offset i) y z (Ici (τ.tick 0)) := hcst.relative j
    refine ⟨z, hz, run, seven_high (F := F) (g := g) (z := z) (y := y)
      (project := fun i e p ↦ e - p - offset i) (τ := τ) (cols := cols)
      hm H shared ?_ hb hc hp hl hit hs ha join⟩
    intro i t ht
    exact eq_sub_iff_add_eq.mpr (hz i t ht)

end SafeAutonomyCBF.EventDriven
