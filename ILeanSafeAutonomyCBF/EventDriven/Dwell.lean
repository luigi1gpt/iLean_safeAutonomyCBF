module

public import ILeanSafeAutonomyCBF.EventDriven.HighTrigger
public import ILeanSafeAutonomyCBF.SampledData.Schedule
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-!
# Dwell times from monitor margins

Every bound starts at the right side of a reset and runs up to the old
command's final observation. A bound on the change from that starting value
suffices. It need not hold across switches. In particular, bounding the
highest observed derivative in magnitude alone gives no bound on its rate.
-/

@[expose] public noncomputable section

open Set Filter SafeAutonomyCBF.SampledData

namespace SafeAutonomyCBF.EventDriven

/-- Quantitative margin and growth for one scalar observation on one hold. -/
structure FaceDwell (f : ℝ → ℝ) (r a b η L : ℝ) : Prop where
  margin : |f a| + η ≤ r
  growth : ∀ t ∈ Icc a b, |f t - f a| ≤ L * (t - a)

variable {f : ℝ → ℝ} {r a b η L : ℝ} {ι : Type*} {m : ℕ}

/-- A Lipschitz bound on this closed hold implies the needed growth bound. -/
theorem FaceDwell.of_lipschitzOnWith {K : NNReal} (hm : |f a| + η ≤ r)
    (hl : LipschitzOnWith K f (Icc a b)) : FaceDwell f r a b η K := by
  refine ⟨hm, fun t ht ↦ ?_⟩
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  simpa only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)] using
    hl.dist_le_mul t ht a ha

/-- At contact the monitored quantity must have moved by at least the margin. -/
theorem FaceDwell.dwell_le (h : FaceDwell f r a b η L) (hL : 0 < L)
    (hab : a ≤ b) (hit : |f b| = r) : η / L ≤ b - a := by
  rw [div_le_iff₀ hL, mul_comm]
  linarith only [h.margin, hit, h.growth b ⟨hab, le_rfl⟩,
    abs_sub_abs_le_abs_sub (f b) (f a)]

namespace Monitor

/-- The same margin and growth constant work for all three families of faces. -/
def Dwell (M : Monitor ι) (a b η L : ℝ) : Prop :=
  (∀ i, FaceDwell (fun t ↦ M.e t i) (M.w i) a b η L) ∧
  (∀ i, FaceDwell (fun t ↦ M.de t i) (M.v i) a b η L) ∧
  ∀ i, FaceDwell (fun t ↦ M.shift t i) (M.s i) a b η L

variable {M : Monitor ι}

theorem Dwell.inside (h : M.Dwell a b η L) (hη : 0 < η) : M.Inside a :=
  ⟨fun i ↦ (lt_add_of_pos_right _ hη).trans_le (h.1 i).margin,
    fun i ↦ (lt_add_of_pos_right _ hη).trans_le (h.2.1 i).margin,
    fun i ↦ (lt_add_of_pos_right _ hη).trans_le (h.2.2 i).margin⟩

theorem Dwell.dwell_le (h : M.Dwell a b η L) (hL : 0 < L)
    (hf : FirstAfter M.Hit a b) : η / L ≤ b - a := by
  rcases hf.2.1 with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩
  · exact (h.1 i).dwell_le hL hf.1.le hi
  · exact (h.2.1 i).dwell_le hL hf.1.le hi
  · exact (h.2.2 i).dwell_le hL hf.1.le hi

end Monitor

namespace HighMonitor

/-- Include every positive error derivative through the highest order. -/
def Dwell (M : HighMonitor ι m) (a b η L : ℝ) : Prop :=
  (∀ i, FaceDwell (fun t ↦ M.e t i) (M.w i) a b η L) ∧
  (∀ k, 1 ≤ k → k ≤ m → ∀ i, FaceDwell (fun t ↦ M.de k t i) (M.v k i) a b η L) ∧
  ∀ i, FaceDwell (fun t ↦ M.shift t i) (M.s i) a b η L

variable {M : HighMonitor ι m}

theorem Dwell.inside (h : M.Dwell a b η L) (hη : 0 < η) : M.Inside a :=
  ⟨fun i ↦ (lt_add_of_pos_right _ hη).trans_le (h.1 i).margin,
    fun k hk hm i ↦ (lt_add_of_pos_right _ hη).trans_le (h.2.1 k hk hm i).margin,
    fun i ↦ (lt_add_of_pos_right _ hη).trans_le (h.2.2 i).margin⟩

theorem Dwell.dwell_le (h : M.Dwell a b η L) (hL : 0 < L)
    (hf : FirstAfter M.Hit a b) : η / L ≤ b - a := by
  rcases hf.2.1 with ⟨i, hi⟩ | ⟨k, hk, hm, i, hi⟩ | ⟨i, hi⟩
  · exact (h.1 i).dwell_le hL hf.1.le hi
  · exact (h.2.1 k hk hm i).dwell_le hL hf.1.le hi
  · exact (h.2.2 i).dwell_le hL hf.1.le hi

end HighMonitor

/-- On an infinite schedule of finite holds, full forward coverage is
equivalent to divergence of the partial sums of the actual durations. -/
theorem covers_iff_duration_sum (τ : Schedule) :
    τ.Covers (Ici (τ.tick 0)) ↔
      Tendsto (fun N ↦ ∑ n ∈ Finset.range N, (τ.tick (n + 1) - τ.tick n)) atTop atTop := by
  simp only [τ.covers_ray_iff, Finset.sum_range_sub]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-τ.tick 0) h
  · simpa only [sub_add_cancel] using tendsto_atTop_add_const_right atTop (τ.tick 0) h

/-- The lower bounds may tend to zero provided their partial sums diverge. -/
theorem tendsto_of_dwell_sum {τ : Schedule} {d : ℕ → ℝ}
    (h : ∀ n, d n ≤ τ.tick (n + 1) - τ.tick n)
    (hs : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, d n) atTop atTop) :
    Tendsto τ.tick atTop atTop :=
  τ.covers_ray_iff.mp <| (covers_iff_duration_sum τ).mpr <|
    tendsto_atTop_mono (fun _ ↦ Finset.sum_le_sum fun n _ ↦ h n) hs

/-- A common positive dwell time excludes finite accumulation. -/
theorem tendsto_of_uniform_dwell {τ : Schedule} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ n, δ ≤ τ.tick (n + 1) - τ.tick n) : Tendsto τ.tick atTop atTop := by
  apply tendsto_of_dwell_sum (d := fun _ ↦ δ) h
  simpa using (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hδ

variable {τ : Schedule} {margin speed : ℕ → ℝ}

/-- Each reset starts strictly inside. A divergent sum of the first-order
monitor dwell bounds also guarantees full coverage of the time axis. -/
theorem Monitor.inside_and_covers {M : ℕ → Monitor ι}
    (hd : ∀ n, (M n).Dwell (τ.tick n) (τ.tick (n + 1)) (margin n) (speed n))
    (hf : ∀ n, FirstAfter (M n).Hit (τ.tick n) (τ.tick (n + 1)))
    (hm : ∀ n, 0 < margin n) (hl : ∀ n, 0 < speed n)
    (hs : Tendsto (fun N ↦ ∑ i ∈ Finset.range N, margin i / speed i) atTop atTop) :
    (∀ n, (M n).Inside (τ.tick n)) ∧ τ.Covers (Ici (τ.tick 0)) :=
  ⟨fun n ↦ (hd n).inside (hm n), τ.covers_of_tendsto <|
    tendsto_of_dwell_sum (d := fun n ↦ margin n / speed n)
      (fun n ↦ (hd n).dwell_le (hl n) (hf n)) hs⟩

/-- The same criterion for higher-order contacts with bounds through order m. -/
theorem HighMonitor.inside_and_covers {M : ℕ → HighMonitor ι m}
    (hd : ∀ n, (M n).Dwell (τ.tick n) (τ.tick (n + 1)) (margin n) (speed n))
    (hf : ∀ n, FirstAfter (M n).Hit (τ.tick n) (τ.tick (n + 1)))
    (hm : ∀ n, 0 < margin n) (hl : ∀ n, 0 < speed n)
    (hs : Tendsto (fun N ↦ ∑ i ∈ Finset.range N, margin i / speed i) atTop atTop) :
    (∀ n, (M n).Inside (τ.tick n)) ∧ τ.Covers (Ici (τ.tick 0)) :=
  ⟨fun n ↦ (hd n).inside (hm n), τ.covers_of_tendsto <|
    tendsto_of_dwell_sum (d := fun n ↦ margin n / speed n)
      (fun n ↦ (hd n).dwell_le (hl n) (hf n)) hs⟩

end SafeAutonomyCBF.EventDriven
