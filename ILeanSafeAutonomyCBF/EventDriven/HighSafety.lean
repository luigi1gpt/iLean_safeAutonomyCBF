module

public import ILeanSafeAutonomyCBF.EventDriven.HighBoundary
public import ILeanSafeAutonomyCBF.EventDriven.HighChain
public import ILeanSafeAutonomyCBF.EventDriven.HighRow
public import ILeanSafeAutonomyCBF.EventDriven.HighTrigger

set_option linter.style.header false

@[expose] public noncomputable section

open Set SafeAutonomyCBF.ModelMatching

namespace SafeAutonomyCBF.EventDriven

variable {E U ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

variable {m : ℕ} {P : HighData E U ι κ m} {x y : ℝ → E} {T : Set ℝ} {t : ℝ}
  {F : E → U → E} {u : U}

variable {a b : ℝ}

/-- The safe-domain restriction in (7.23) is a separate local hypothesis. -/
theorem HighData.mem_points (hm : 0 < m) (hy : y t ∈ P.X) (hc : P.center = y a)
    (hw : (highObserve (m := m) P.c x y T a P.w P.v P.s).Within t)
    (hs : P.Safe (jetAt m x y T t)) :
    (jetAt m x y T t, iteratedDerivWithin m (stateError x y) T t) ∈ P.points := by
  obtain ⟨hw, hv, hb⟩ := (within_highObserve_iff hy).mp hw
  refine ⟨?_, ?_, fun k hk ↦ hv k.val hk k.isLt.le, hs, hv m hm le_rfl⟩
  · rw [hc]
    exact hb
  · simpa only [errorZero_jetAt hm] using hw

/-- All lower levels, plus the final inequality, are exactly the physical
HOCBF recursion. The identification also applies outside the safe domain. -/
theorem HighData.physical_iff (hm : 0 < m)
    (run : IsJointRunOn F P.A (fun _ ↦ u) x y T)
    (he : ContDiffOn ℝ m (stateError x y) T) (hT : UniqueDiffOn ℝ T)
    (hl : ∀ s ∈ T, P.Consistent (jetAt m x y T s) u (iteratedDerivWithin m (stateError x y) T s))
    (ht : t ∈ T) :
    (∀ i ≤ m, 0 ≤ physicalLevel (P.b ∘ x) P.α T i t) ↔
      P.Safe (jetAt m x y T t) ∧
        0 ≤ P.terminal (jetAt m x y T t) u (iteratedDerivWithin m (stateError x y) T t) := by
  have heq (i : ℕ) (hi : i ≤ m) := P.trace_eq_physical hm run he hT hl hi ht
  constructor
  · intro h
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · simpa only [← heq i hi.le, trace, ite_eq_left hi] using h i hi.le
    · simpa only [← heq m le_rfl, trace, lt_self_iff_false, ite_false] using h m le_rfl
  · rintro ⟨hs, hf⟩ i hi
    rw [← heq i hi, trace]
    split
    · exact hs i ‹_›
    · exact hf

variable [Finite ι] [Fintype κ] {R : Envelope κ} {r : ℝ}

/-- Core single-hold implication. Only a currently safe point enters the
search domain. At a potential exit the strict row or the interior highest
derivative supplies strict inward motion. No future safety is assumed. -/
theorem HighBound.on_hold {u : κ → ℝ} (hm : 0 < m) (hab : a < b)
    (h : HighBound P R) (hr : 0 ≤ R.row u)
    (hy : MapsTo y (Icc a b) P.X) (hc : P.center = y a)
    (run : IsJointRunOn F P.A (fun _ ↦ command P.dir u) x y (Icc a b))
    (he : ContDiffOn ℝ m (stateError x y) (Icc a b))
    (hl : ∀ t ∈ Icc a b, P.Consistent (jetAt m x y (Icc a b) t) (command P.dir u)
      (iteratedDerivWithin m (stateError x y) (Icc a b) t))
    (hL : ∀ t ∈ Ico a b, 0 < R.row u ∨ P.highest (jetAt m x y (Icc a b) t) ≠ 0)
    (hs : ∀ i < m, ∀ z < (0 : ℝ), P.α i z ≤ 0) (hz : P.α (m - 1) 0 = 0)
    (hinit : P.Safe (jetAt m x y (Icc a b) a))
    (hi : ∀ t ∈ Ico a b, (highObserve (m := m) P.c x y (Icc a b) a P.w P.v P.s).Inside t)
    (hw : ∀ t ∈ Icc a b, (highObserve (m := m) P.c x y (Icc a b) a P.w P.v P.s).Within t) :
    ∀ t ∈ Icc a b, 0 ≤ P.b (x t) ∧ P.Safe (jetAt m x y (Icc a b) t) ∧
      0 ≤ P.terminal (jetAt m x y (Icc a b) t) (command P.dir u)
        (iteratedDerivWithin m (stateError x y) (Icc a b) t) := by
  have hT := uniqueDiffOn_Icc hab
  have hsaf := high_chain_nonneg (y := P.trace x y (Icc a b) (command P.dir u)) hm
    (fun _ hi t ht ↦ P.trace_deriv run he hT ht (hl t ht) hi)
    (fun i hi ↦ by simpa only [HighData.trace, ite_eq_left hi] using hinit i hi) hs hz
  have safe : ∀ t ∈ Icc a b, P.Safe (jetAt m x y (Icc a b) t) := by
    suffices ht : ∀ t ∈ Ico a b, P.Safe (jetAt m x y (Icc a b) t) →
        0 < P.terminal (jetAt m x y (Icc a b) t) (command P.dir u)
          (iteratedDerivWithin m (stateError x y) (Icc a b) t) by
      have hall := hsaf (fun s hs' hnow _ ↦ by
        simp only [HighData.trace, lt_self_iff_false, ite_false]
        exact ht s hs' (fun i hii ↦ by
          simpa only [HighData.trace, ite_eq_left hii] using hnow i hii))
      exact fun t htc i hii ↦ by
        simpa only [HighData.trace, ite_eq_left hii] using hall t htc i hii
    intro t ht hs'
    have htc := Ico_subset_Icc_self ht
    have hp := HighData.mem_points hm (hy htc) hc (hw t htc) hs'
    rcases hL t ht with hpos | hne
    · exact lt_of_lt_of_le hpos (h.row_le hp u)
    · exact lt_of_le_of_lt hr (h.row_lt hp ((hi t ht).2.1 m hm le_rfl) hne u)
  intro t ht
  have hs' := safe t ht
  refine ⟨?_, hs', hr.trans (h.row_le (HighData.mem_points hm (hy ht) hc (hw t ht) hs') u)⟩
  have hh := hs' 0 hm
  rw [(hl t ht).root, errorZero_jetAt hm] at hh
  exact (congrArg P.b (add_stateError x y t)) ▸ hh

/-- Corrected Theorem 7.2 on one hold, through the first face contact.
The lower-level identities replace any implicit mixed-point cancellation. -/
theorem theorem72_on_hold {u : κ → ℝ} (hm : 1 < m) (h : HighExact P R r)
    (hr : 0 ≤ (R.withRemainder r).row u)
    (hy : MapsTo y (Icc a b) P.X) (hc : P.center = y a)
    (run : IsJointRunOn F P.A (fun _ ↦ command P.dir u) x y (Icc a b))
    (he : ContDiffOn ℝ m (stateError x y) (Icc a b))
    (hl : ∀ t ∈ Icc a b, P.Consistent (jetAt m x y (Icc a b) t) (command P.dir u)
      (iteratedDerivWithin m (stateError x y) (Icc a b) t))
    (hL : ∀ t ∈ Ico a b, P.highest (jetAt m x y (Icc a b) t) ≠ 0)
    (hs : ∀ i < m, ∀ z < (0 : ℝ), P.α i z ≤ 0) (hz : P.α (m - 1) 0 = 0)
    (hinit : P.Safe (jetAt m x y (Icc a b) a))
    (hi : (highObserve (m := m) P.c x y (Icc a b) a P.w P.v P.s).Inside a)
    (first : FirstAfter (highObserve (m := m) P.c x y (Icc a b) a P.w P.v P.s).Hit a b) :
    ∀ t ∈ Icc a b, 0 ≤ P.b (x t) ∧ P.Safe (jetAt m x y (Icc a b) t) ∧
      0 ≤ P.terminal (jetAt m x y (Icc a b) t) (command P.dir u)
        (iteratedDerivWithin m (stateError x y) (Icc a b) t) := by
  obtain ⟨hi', hw⟩ := HighMonitor.bounds_until_first
    (regular_highObserve (fun t ht ↦ (run.model t ht).continuousWithinAt) he
      (uniqueDiffOn_Icc first.1)) hi first
  exact h.bound.on_hold (by omega) first.1 hr hy hc run he hl (fun t ht ↦ .inr (hL t ht))
    hs hz hinit hi' hw

/-- A finite horizon ending without contact uses the same segment derivatives. -/
theorem theorem72_no_hit {u : κ → ℝ} (hm : 1 < m) (hab : a < b) (h : HighBound P R)
    (hr : 0 ≤ R.row u)
    (hy : MapsTo y (Icc a b) P.X) (hc : P.center = y a)
    (run : IsJointRunOn F P.A (fun _ ↦ command P.dir u) x y (Icc a b))
    (he : ContDiffOn ℝ m (stateError x y) (Icc a b))
    (hl : ∀ t ∈ Icc a b, P.Consistent (jetAt m x y (Icc a b) t) (command P.dir u)
      (iteratedDerivWithin m (stateError x y) (Icc a b) t))
    (hL : ∀ t ∈ Ico a b, 0 < R.row u ∨ P.highest (jetAt m x y (Icc a b) t) ≠ 0)
    (hs : ∀ i < m, ∀ z < (0 : ℝ), P.α i z ≤ 0) (hz : P.α (m - 1) 0 = 0)
    (hinit : P.Safe (jetAt m x y (Icc a b) a))
    (hi : (highObserve (m := m) P.c x y (Icc a b) a P.w P.v P.s).Inside a)
    (hn : ∀ t ∈ Ioc a b, ¬ (highObserve (m := m) P.c x y (Icc a b) a P.w P.v P.s).Hit t) :
    ∀ t ∈ Icc a b, 0 ≤ P.b (x t) ∧ P.Safe (jetAt m x y (Icc a b) t) ∧
      0 ≤ P.terminal (jetAt m x y (Icc a b) t) (command P.dir u)
        (iteratedDerivWithin m (stateError x y) (Icc a b) t) := by
  have hreg := regular_highObserve (c := P.c) (w := P.w) (v := P.v) (s := P.s) (a := a)
    (fun t ht ↦ (run.model t ht).continuousWithinAt) he (uniqueDiffOn_Icc hab)
  have hall := fun t ht ↦ HighMonitor.inside_of_no_hit (t := t) hreg hi hn ht
  exact h.on_hold (by omega) hab hr hy hc run he hl hL hs hz hinit
    (fun t ht ↦ hall t (Ico_subset_Icc_self ht)) (fun t ht ↦ (hall t ht).within)

end SafeAutonomyCBF.EventDriven
