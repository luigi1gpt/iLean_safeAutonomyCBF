module

public import ILeanSafeAutonomyCBF.OptimalControl.Piecewise

set_option linter.style.header false

/-! # When a finite piecewise trajectory solves the classical OCP

Matching states give continuity. Matching velocities give a classical solution,
even if the inputs themselves differ by a direction in the kernel of the gain.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace SafeAutonomyCBF

/-- Two closed-interval solutions for the same field and path glue across the
common endpoint. At the join, both one-sided derivatives equal the same velocity. -/
theorem IsSolutionOn.union_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × E → E} {x : ℝ → E} {a b c : ℝ}
    (hl : IsSolutionOn F x (Icc a b)) (hr : IsSolutionOn F x (Icc b c))
    (hab : a ≤ b) (hbc : b ≤ c) : IsSolutionOn F x (Icc a c) := by
  intro t ht
  rcases lt_trichotomy t b with h | rfl | h
  · apply (hl t ⟨ht.1, h.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)]
      with s hs hsb
    exact ⟨hs.1, le_of_lt hsb⟩
  · rw [← Icc_union_Icc_eq_Icc hab hbc]
    exact (hl t ⟨hab, le_rfl⟩).union (hr t ⟨le_rfl, hbc⟩)
  · apply (hr t ⟨h.le, ht.2⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)]
      with s hs hsb
    exact ⟨le_of_lt hsb, hs.2⟩

namespace OCP

open SampledData

variable {E U ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {P : OCP E U ι} {D : P.CBFData}
  {τ : Schedule} {N : ℕ} {x : ℕ → ℝ → E} {u : ℕ → ℝ → U} {δ : ℕ → ℝ → ℝ}

/-- Equality of the incoming and outgoing state velocities at each internal
switch. There is no switch to a further control at the horizon. -/
def MatchingVelocities (P : OCP E U ι) (τ : Schedule) (N : ℕ)
    (x : ℕ → ℝ → E) (u : ℕ → ℝ → U) : Prop :=
  ∀ i < N, let t := τ.tick (i + 1)
           let z := τ.prefixStitch N x t
           P.sys.closedLoop (fun p ↦ u i p.1) (t, z) =
             P.sys.closedLoop (fun p ↦ u (i + 1) p.1) (t, z)

namespace PiecewiseAdmissible

private theorem active_mem (h : P.PiecewiseAdmissible τ N x u) {t : ℝ} (ht : t ∈ Icc 0 P.T) :
    t ∈ Icc (τ.tick (min (τ.index t) N)) (τ.tick (min (τ.index t) N + 1)) := by
  rw [← h.zero, ← h.finish] at ht
  obtain ⟨i, hi, hi'⟩ := τ.cover_prefix N ht
  rcases hi'.2.eq_or_lt with he | hl
  · subst t
    rw [τ.index_eq (n := i + 1) ⟨le_rfl, τ.strict (i + 1).lt_succ_self⟩]
    rcases hi.eq_or_lt with rfl | hn
    · rw [min_eq_right i.le_succ]
      exact hi'
    · rw [min_eq_left (Nat.succ_le_of_lt hn)]
      exact ⟨le_rfl, (τ.strict (i + 1).lt_succ_self).le⟩
  · rw [τ.index_eq (n := i) ⟨hi'.1, hl⟩, min_eq_left hi]
    exact hi'

/-- Every active control is admissible, including the final left-hand trace. -/
theorem inputs_stitch (h : P.PiecewiseAdmissible τ N x u) :
    ∀ t ∈ Icc 0 P.T, τ.prefixStitch N u t ∈ P.sys.inputs :=
  fun _ ht ↦ h.inputs _ (min_le_right _ _) _ (h.active_mem ht)

/-- Only the finite trajectory and its internal joins are used for continuity. -/
theorem continuousOn (h : P.PiecewiseAdmissible τ N x u) :
    ContinuousOn (τ.prefixStitch N x) (Icc 0 P.T) := by
  have part (i : ℕ) (hi : i ≤ N) :
      ContinuousOn (τ.prefixStitch N x) (Icc (τ.tick i) (τ.tick (i + 1))) :=
    fun t ht ↦ (h.solution_stitch i hi t ht).continuousWithinAt
  have pre (i : ℕ) (hi : i ≤ N) :
      ContinuousOn (τ.prefixStitch N x) (Icc (τ.tick 0) (τ.tick (i + 1))) := by
    induction i with
    | zero => exact part 0 hi
    | succ i ih =>
      rw [← Icc_union_Icc_eq_Icc (τ.strict.monotone (Nat.zero_le (i + 1)))
        (τ.strict (i + 1).lt_succ_self).le]
      exact (ih (i.le_succ.trans hi)).union_of_isClosed (part _ hi) isClosed_Icc isClosed_Icc
  rw [← h.zero, ← h.finish]
  exact pre N le_rfl

/-- The precise obstruction to using a piecewise witness in the classical OCP. -/
theorem admissible_iff (h : P.PiecewiseAdmissible τ N x u) :
    P.Admissible (τ.prefixStitch N x) (τ.prefixStitch N u) ↔
      P.MatchingVelocities τ N x u := by
  let F := P.sys.closedLoop (fun p ↦ τ.prefixStitch N u p.1)
  constructor
  · intro hc i hi
    have old := h.solution_stitch i hi.le
    have restrict := hc.solution.mono (T' := Icc (τ.tick i) (τ.tick (i + 1)))
      (Icc_subset_Icc (h.zero ▸ τ.strict.monotone (Nat.zero_le i))
        (h.finish ▸ τ.strict.monotone (Nat.succ_le_succ hi.le)))
    have he := right_mem_Icc.mpr (τ.strict i.lt_succ_self).le
    have hu := uniqueDiffOn_Icc (τ.strict i.lt_succ_self) _ he
    have hv := ((old _ he).derivWithin hu).symm.trans ((restrict _ he).derivWithin hu)
    simpa only [ControlAffineSystem.closedLoop,
      τ.prefixStitch_eq (x := u) (Nat.succ_le_of_lt hi)
        ⟨le_rfl, τ.strict (i + 1).lt_succ_self⟩] using hv
  · intro hm
    have part (i : ℕ) (hi : i ≤ N) :
        IsSolutionOn F (τ.prefixStitch N x) (Icc (τ.tick i) (τ.tick (i + 1))) := by
      intro t ht
      apply (h.solution_stitch i hi t ht).congr_deriv
      rcases ht.2.eq_or_lt with he | hl
      · subst t
        rcases hi.eq_or_lt with rfl | hn
        · simp only [F, ControlAffineSystem.closedLoop, τ.prefixStitch_end]
        · simpa only [F, ControlAffineSystem.closedLoop,
            τ.prefixStitch_eq (x := u) (Nat.succ_le_of_lt hn)
              ⟨le_rfl, τ.strict (i + 1).lt_succ_self⟩] using hm i hn
      · simp only [F, ControlAffineSystem.closedLoop, τ.prefixStitch_eq (x := u) hi ⟨ht.1, hl⟩]
    have pre (i : ℕ) (hi : i ≤ N) :
        IsSolutionOn F (τ.prefixStitch N x) (Icc (τ.tick 0) (τ.tick (i + 1))) := by
      induction i with
      | zero => exact part 0 hi
      | succ i ih =>
        exact (ih (i.le_succ.trans hi)).union_Icc (part _ hi)
          (τ.strict.monotone (Nat.zero_le _)) (τ.strict (i + 1).lt_succ_self).le
    refine ⟨?_, ?_, h.inputs_stitch⟩
    · rw [← h.zero, τ.prefixStitch_eq (Nat.zero_le N) ⟨le_rfl, τ.strict Nat.zero_lt_one⟩]
      exact h.start
    · rw [← h.zero, ← h.finish]
      exact pre N le_rfl

end PiecewiseAdmissible

/-- With matched velocities the original state constraint is already global. -/
theorem PiecewiseFeasible.toClassical (h : P.PiecewiseFeasible τ N x u)
    (hm : P.MatchingVelocities τ N x u) :
    P.Feasible (τ.prefixStitch N x) (τ.prefixStitch N u) :=
  ⟨h.toPiecewiseAdmissible.admissible_iff.mpr hm, h.safe⟩

/-- The active rows use the new control and slack at a switch, even when
the stitched state is not differentiable there. -/
theorem CBFData.PiecewiseFeasible.rows (h : D.PiecewiseFeasible τ N x u δ)
    (t : ℝ) (ht : t ∈ Icc 0 P.T) :
    0 ≤ P.sys.cbfValue P.b D.α (τ.prefixStitch N x t) (τ.prefixStitch N u t) ∧
    P.sys.clfValue D.V D.ε (τ.prefixStitch N x t) (τ.prefixStitch N u t) ≤
      τ.prefixStitch N δ t := by
  have hs := h.toPiecewiseAdmissible.active_mem ht
  exact ⟨h.barrier _ (min_le_right _ _) t hs, h.relaxed _ (min_le_right _ _) t hs⟩

/-- Transfer both active constraints to the classical OCP-CBF. -/
theorem CBFData.PiecewiseFeasible.toClassical (h : D.PiecewiseFeasible τ N x u δ)
    (hm : P.MatchingVelocities τ N x u) :
    D.Feasible (τ.prefixStitch N x) (τ.prefixStitch N u) (τ.prefixStitch N δ) :=
  ⟨h.toPiecewiseAdmissible.admissible_iff.mpr hm,
    fun t ht ↦ (h.rows t ht).1, fun t ht ↦ (h.rows t ht).2⟩

end OCP

end SafeAutonomyCBF
