module

public import ILeanSafeAutonomyCBF.EventDriven.Dwell
public import ILeanSafeAutonomyCBF.SampledData.IntervalSafety

set_option linter.style.header false

/-!
# Progress of event clocks and continuation of the physical solution

An infinite list of finite pieces may accumulate. Conversely a divergent
sequence of times need not come with any solutions. We keep the two
requirements separate and construct the clock from a local continuation
rule when even the next update time is part of the choice.
-/

@[expose] public noncomputable section

open Set Filter SafeAutonomyCBF.SampledData

namespace SafeAutonomyCBF.EventDriven

variable {τ : Schedule} {ι : Type*} {m : ℕ}

/-- A positive lower bound is needed only among holds *starting* before
the chosen finite deadline. It can deteriorate as the deadline increases. -/
def LocalDwell (τ : Schedule) : Prop :=
  ∀ T : ℝ, ∃ δ > 0, ∀ n, τ.tick n ≤ T → δ ≤ τ.tick (n + 1) - τ.tick n

/-- Local-in-time separation exactly characterizes full coverage for an
infinite, strictly increasing clock. -/
theorem localDwell_iff (τ : Schedule) :
    LocalDwell τ ↔ Tendsto τ.tick atTop atTop := by
  constructor
  · intro h
    apply tendsto_atTop.2
    intro T
    by_cases hb : ∀ n, τ.tick n ≤ T
    · obtain ⟨δ, hδ, hd⟩ := h T
      exact (tendsto_of_uniform_dwell (τ := τ) hδ (fun n ↦ hd n (hb n))).eventually
        (eventually_ge_atTop T)
    push Not at hb
    obtain ⟨n, hn⟩ := hb
    exact (eventually_ge_atTop n).mono fun _ hi ↦ hn.le.trans (τ.strict.monotone hi)
  · intro h T
    obtain ⟨N, hN⟩ := (h.eventually (eventually_gt_atTop T)).exists
    obtain ⟨j, _, hj⟩ := Finset.exists_min_image (Finset.range (N + 1))
      (fun i ↦ τ.tick (i + 1) - τ.tick i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    refine ⟨_, sub_pos.mpr (τ.strict j.lt_succ_self), fun n hn ↦ hj n ?_⟩
    have hlt := τ.strict.lt_iff_lt.mp (lt_of_le_of_lt hn hN)
    exact Finset.mem_range.mpr (by omega)

/-- The constants need not be uniform on an unbounded operating region. -/
theorem Monitor.localDwell {M : ℕ → Monitor ι}
    (hf : ∀ n, FirstAfter (M n).Hit (τ.tick n) (τ.tick (n + 1)))
    (h : ∀ T : ℝ, ∃ η > 0, ∃ L > 0, ∀ n, τ.tick n ≤ T →
      (M n).Dwell (τ.tick n) (τ.tick (n + 1)) η L) : LocalDwell τ := by
  intro T
  obtain ⟨η, hη, L, hL, hd⟩ := h T
  exact ⟨η / L, div_pos hη hL, fun n hn ↦ (hd n hn).dwell_le hL (hf n)⟩

/-- Include the growth of every monitored derivative through order m. -/
theorem HighMonitor.localDwell {M : ℕ → HighMonitor ι m}
    (hf : ∀ n, FirstAfter (M n).Hit (τ.tick n) (τ.tick (n + 1)))
    (h : ∀ T : ℝ, ∃ η > 0, ∃ L > 0, ∀ n, τ.tick n ≤ T →
      (M n).Dwell (τ.tick n) (τ.tick (n + 1)) η L) : LocalDwell τ := by
  intro T
  obtain ⟨η, hη, L, hL, hd⟩ := h T
  exact ⟨η / L, div_pos hη hL, fun n hn ↦ (hd n hn).dwell_le hL (hf n)⟩

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → U → E} {g : E → ℝ} {u : ℕ → U} {x : ℕ → ℝ → E}

/-- Full forward execution for the physical plant. Commands and model
states need not agree across a switch. Input constraints can be retained
in the local step predicate below. -/
structure FullExecution (τ : Schedule) (F : E → U → E) (g : E → ℝ)
    (u : ℕ → U) (x : ℕ → ℝ → E) : Prop where
  execution : IsExecution τ (fun n p ↦ F p.2 (u n)) x
  unbounded : Tendsto τ.tick atTop atTop
  safe : ∀ t ∈ Ici (τ.tick 0), 0 ≤ g (τ.stitch x t)

namespace FullExecution

theorem covers (h : FullExecution τ F g u x) : τ.Covers (Ici (τ.tick 0)) :=
  τ.covers_of_tendsto h.unbounded

theorem continuous (h : FullExecution τ F g u x) :
    ContinuousOn (τ.stitch x) (Ici (τ.tick 0)) :=
  h.execution.continuousOn_of_tendsto h.unbounded

/-- In particular an escaping component precludes such a continuation. -/
theorem bounded_prefix (h : FullExecution τ F g u x) (T : ℝ) :
    ∃ B : ℝ, ∀ t ∈ Icc (τ.tick 0) T, ‖τ.stitch x t‖ ≤ B :=
  isCompact_Icc.exists_bound_of_continuousOn (h.continuous.mono Icc_subset_Ici_self)

/-- The new command applies from the left endpoint. A global two-sided
derivative at a switching instant is not required. -/
theorem solution_hold (h : FullExecution τ F g u x) (n : ℕ) :
    IsSolutionOn (fun p ↦ F p.2 (τ.hold u p.1)) (τ.stitch x)
      (Ico (τ.tick n) (τ.tick (n + 1))) := by
  intro t ht
  have hd := (h.execution.solution_stitch n).mono Ico_subset_Icc_self t ht
  simpa only [τ.hold_eq u ht] using hd

/-- Every forward time belongs to an actual finite hold, with a physical
solution on the closed interval and the new input on the half-open one. -/
theorem active (h : FullExecution τ F g u x) {t : ℝ} (ht : τ.tick 0 ≤ t) :
    t ∈ Ico (τ.tick (τ.index t)) (τ.tick (τ.index t + 1)) ∧
    HasDerivWithinAt (τ.stitch x) (F (τ.stitch x t) (τ.hold u t))
      (Ico (τ.tick (τ.index t)) (τ.tick (τ.index t + 1))) t ∧
      0 ≤ g (τ.stitch x t) :=
  ⟨τ.mem_active h.unbounded ht, h.solution_hold _ t (τ.mem_active h.unbounded ht), h.safe t ht⟩

/-- Local safety propagation and joined solutions give a full run once
the clock has been checked separately. -/
theorem of_steps (run : IsExecution τ (fun n p ↦ F p.2 (u n)) x)
    (clock : Tendsto τ.tick atTop atTop) (ha : 0 ≤ g (x 0 (τ.tick 0)))
    (step : ∀ n, 0 ≤ g (x n (τ.tick n)) →
      ∀ t ∈ Icc (τ.tick n) (τ.tick (n + 1)), 0 ≤ g (x n t)) :
    FullExecution τ F g u x :=
  ⟨run, clock, run.safe_of_step (C := {z | 0 ≤ g z}) (τ.covers_of_tendsto clock) ha step⟩

end FullExecution

/-- An event state can carry the model, accumulated innovations, or
other memory. A local rule selects a successor, a held command and an
actual solution; it need not provide an a priori schedule. The relation
is retained so that reset or optimality facts survive the construction. -/
theorem exists_fullExecution {S : Type*} (time : S → ℝ) (pos : S → E)
    (ready : ℕ → S → Prop) (next : ℕ → S → S → U → (ℝ → E) → Prop)
    (s₀ : S) (hr : ready 0 s₀) (ha : 0 ≤ g (pos s₀))
    {d : ℕ → ℝ} (hd : ∀ n, 0 < d n)
    (hsum : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, d n) atTop atTop)
    (step : ∀ n s, ready n s → 0 ≤ g (pos s) →
      ∃ w v r, ready (n + 1) w ∧ next n s w v r ∧ d n ≤ time w - time s ∧
        r (time s) = pos s ∧ r (time w) = pos w ∧
        IsSolutionOn (fun p ↦ F p.2 v) r (Icc (time s) (time w)) ∧
        ∀ t ∈ Icc (time s) (time w), 0 ≤ g (r t)) :
    ∃ (τ : Schedule) (s : ℕ → S) (u : ℕ → U) (x : ℕ → ℝ → E),
      s 0 = s₀ ∧ (∀ n, τ.tick n = time (s n)) ∧
      (∀ n, ready n (s n) ∧ next n (s n) (s (n + 1)) (u n) (x n) ∧
        x n (τ.tick n) = pos (s n) ∧ d n ≤ τ.tick (n + 1) - τ.tick n) ∧
      FullExecution τ F g u x := by
  let A (n : ℕ) := {s : S // ready n s ∧ 0 ≤ g (pos s)}
  choose w v r h using fun n (s : A n) ↦ step n s.val s.property.1 s.property.2
  have inc (n) (s : A n) : time s.val < time (w n s) :=
    sub_pos.mp ((hd n).trans_le (h n s).2.2.1)
  let go (n) (s : A n) : A (n + 1) :=
    ⟨w n s, (h n s).1, by
      rw [← (h n s).2.2.2.2.1]
      exact (h n s).2.2.2.2.2.2 _ ⟨(inc n s).le, le_rfl⟩⟩
  let states (n) : A n := Nat.rec (motive := A) ⟨s₀, hr, ha⟩ go n
  let σ : Schedule := ⟨fun n ↦ time (states n).val, strictMono_nat_of_lt_succ
    (fun n ↦ inc n (states n))⟩
  have lower (n) : d n ≤ σ.tick (n + 1) - σ.tick n := (h n (states n)).2.2.1
  have start (n) : r n (states n) (σ.tick n) = pos (states n).val :=
    (h n (states n)).2.2.2.1
  refine ⟨σ, fun n ↦ (states n).val, fun n ↦ v n (states n), fun n ↦ r n (states n),
    rfl, fun _ ↦ rfl, fun n ↦ ⟨(states n).property.1, (h n (states n)).2.1, start n, lower n⟩,
    FullExecution.of_steps ?_ (tendsto_of_dwell_sum lower hsum) ?_ ?_⟩
  · exact ⟨fun n ↦ (h n (states n)).2.2.2.2.2.1,
      fun n ↦ ((h n (states n)).2.2.2.2.1).trans (start (n + 1)).symm⟩
  · rw [start]
    exact ha
  · exact fun n _ ↦ (h n (states n)).2.2.2.2.2.2

end SafeAutonomyCBF.EventDriven
