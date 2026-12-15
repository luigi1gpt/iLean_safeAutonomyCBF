module

public import ILeanSafeAutonomyCBF.SampledData.IntervalSafety
public import ILeanSafeAutonomyCBF.OptimalControl.CBF
public import ILeanSafeAutonomyCBF.CBF.Interval

set_option linter.style.header false

/-! # Finite piecewise executions for (2.17)–(2.20)

There are N+1 closed pieces, numbered 0 through N. State traces join, while
controls and slacks may jump. The incoming piece owns each interior switch.
At the horizon we use the last piece, with no equation or join beyond it.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF

namespace SampledData.Schedule

variable {A : Type*} (τ : Schedule) {x : ℕ → ℝ → A} {N i : ℕ} {t : ℝ}

/-- Read the new trace at switches and stop at the final trace at the horizon. -/
def prefixStitch (N : ℕ) (x : ℕ → ℝ → A) (t : ℝ) : A :=
  x (min (τ.index t) N) t

/-- The actual input, slack or state on each half-open piece. -/
theorem prefixStitch_eq (hi : i ≤ N) (ht : t ∈ Ico (τ.tick i) (τ.tick (i + 1))) :
    τ.prefixStitch N x t = x i t := by
  rw [prefixStitch, τ.index_eq ht, min_eq_left hi]

/-- No sample beyond the last piece is read at the final time. -/
theorem prefixStitch_end (N : ℕ) (x : ℕ → ℝ → A) :
    τ.prefixStitch N x (τ.tick (N + 1)) = x N (τ.tick (N + 1)) := by
  rw [prefixStitch, τ.index_eq (n := N + 1) ⟨le_rfl, τ.strict (N + 1).lt_succ_self⟩,
    min_eq_right N.le_succ]

end SampledData.Schedule

open SampledData

namespace OCP

variable {E U ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] (P : OCP E U ι)

/-- Classical equations on each closed piece, not across the interior joins.
Both endpoint values of a local input must satisfy the box. -/
structure PiecewiseAdmissible (τ : Schedule) (N : ℕ)
    (x : ℕ → ℝ → E) (u : ℕ → ℝ → U) : Prop where
  zero : τ.tick 0 = 0
  finish : τ.tick (N + 1) = P.T
  start : x 0 (τ.tick 0) = P.initial
  join : ∀ i < N, x i (τ.tick (i + 1)) = x (i + 1) (τ.tick (i + 1))
  solution : ∀ i ≤ N, IsSolutionOn (P.sys.closedLoop fun p ↦ u i p.1)
    (x i) (Icc (τ.tick i) (τ.tick (i + 1)))
  inputs : ∀ i ≤ N, ∀ t ∈ Icc (τ.tick i) (τ.tick (i + 1)), u i t ∈ P.sys.inputs

/-- Piecewise version of the state constraint, including both endpoints. -/
structure PiecewiseFeasible (τ : Schedule) (N : ℕ) (x : ℕ → ℝ → E) (u : ℕ → ℝ → U) : Prop
    extends P.PiecewiseAdmissible τ N x u where
  safe : ∀ t ∈ Icc 0 P.T, 0 ≤ P.b (τ.prefixStitch N x t)

variable {P}

/-- The two rows of (2.20) are checked with each piece's own endpoint data.
The slack need not join. Integrability and state safety are separate questions. -/
structure CBFData.PiecewiseFeasible (D : P.CBFData) (τ : Schedule) (N : ℕ)
    (x : ℕ → ℝ → E) (u : ℕ → ℝ → U) (δ : ℕ → ℝ → ℝ) : Prop
    extends P.PiecewiseAdmissible τ N x u where
  barrier : ∀ i ≤ N, ∀ t ∈ Icc (τ.tick i) (τ.tick (i + 1)),
    0 ≤ P.sys.cbfValue P.b D.α (x i t) (u i t)
  relaxed : ∀ i ≤ N, ∀ t ∈ Icc (τ.tick i) (τ.tick (i + 1)),
    P.sys.clfValue D.V D.ε (x i t) (u i t) ≤ δ i t

variable {τ : Schedule} {N i : ℕ} {x : ℕ → ℝ → E} {u : ℕ → ℝ → U}
  {δ : ℕ → ℝ → ℝ} {D : P.CBFData} {t : ℝ}

namespace PiecewiseAdmissible

/-- State continuity at a join makes both closed-piece readings agree. -/
theorem stitch_eq (h : P.PiecewiseAdmissible τ N x u) (hi : i ≤ N)
    (ht : t ∈ Icc (τ.tick i) (τ.tick (i + 1))) : τ.prefixStitch N x t = x i t := by
  rcases ht.2.eq_or_lt with he | hl
  · subst t
    rcases hi.eq_or_lt with rfl | hn
    · exact τ.prefixStitch_end _ _
    · exact (τ.prefixStitch_eq (x := x) (Nat.succ_le_of_lt hn)
        ⟨le_rfl, τ.strict (i + 1).lt_succ_self⟩).trans (h.join i hn).symm
  · exact τ.prefixStitch_eq hi ⟨ht.1, hl⟩

/-- The state satisfies each segment equation, with the local input at both ends. -/
theorem solution_stitch (h : P.PiecewiseAdmissible τ N x u) (i : ℕ) (hi : i ≤ N) :
    IsSolutionOn (P.sys.closedLoop fun p ↦ u i p.1) (τ.prefixStitch N x)
      (Icc (τ.tick i) (τ.tick (i + 1))) := by
  intro t ht
  rw [h.stitch_eq hi ht]
  exact (h.solution i hi t ht).congr (fun _ hs ↦ h.stitch_eq hi hs) (h.stitch_eq hi ht)

end PiecewiseAdmissible

/-- Apply the interval barrier theorem on each piece, then SD-010 on the
finite prefix. The extra trace read by SD-010 is the last trace itself. -/
theorem CBFData.PiecewiseFeasible.toOCP (h : D.PiecewiseFeasible τ N x u δ)
    (h₀ : 0 ≤ P.b P.initial) (hα : ∀ r : ℝ, r < 0 → D.α r ≤ 0) :
    P.PiecewiseFeasible τ N x u := by
  refine ⟨h.toPiecewiseAdmissible, ?_⟩
  change ∀ t ∈ Icc 0 P.T, τ.prefixStitch N x t ∈ safeSet P.b
  rw [← h.zero, ← h.finish]
  refine safe_prefix (τ := τ) (x := fun i ↦ x (min i N)) (C := safeSet P.b) (N := N) ?_ ?_ ?_
  · rw [min_eq_left (Nat.zero_le N), h.start]
    exact h₀
  · intro i hi
    rcases hi.eq_or_lt with rfl | hn
    · rw [min_self, min_eq_right i.le_succ]
    · rw [min_eq_left hi, min_eq_left (Nat.succ_le_of_lt hn)]
      exact h.join i hn
  · intro i hi hs
    rw [min_eq_left hi] at hs ⊢
    exact (h.solution i hi).safe_of_cbf P.smooth hα hs (h.barrier i hi)

end OCP

end SafeAutonomyCBF
