module

public import ILeanSafeAutonomyCBF.EventDriven.HighJet
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod

set_option linter.style.header false

@[expose] public noncomputable section

open Set SafeAutonomyCBF.ModelMatching

namespace SafeAutonomyCBF.EventDriven

variable {E U ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

variable {m : ℕ} {P : HighData E U ι κ m} {x y : ℝ → E} {T : Set ℝ} {t : ℝ}
  {F : E → U → E} {u : U}

/-- The zero slot recovers the actual state error at positive order. -/
theorem errorZero_jetAt (hm : 0 < m) :
    errorZero (jetAt m x y T t) = stateError x y t := by
  simp [errorZero, hm, jetAt]

/-- All derivatives are computed on this segment, so jumps on either side
of an event are immaterial. Only the tracking error needs m derivatives. -/
theorem hasDerivWithinAt_jetAt (run : IsJointRunOn F P.A (fun _ ↦ u) x y T)
    (he : ContDiffOn ℝ m (stateError x y) T) (hT : UniqueDiffOn ℝ T) (ht : t ∈ T) :
    HasDerivWithinAt (jetAt m x y T)
      (P.velocity (jetAt m x y T t) u (iteratedDerivWithin m (stateError x y) T t)) T t := by
  have hd (i : Fin m) : HasDerivWithinAt (iteratedDerivWithin i.val (stateError x y) T)
      (iteratedDerivWithin (i.val + 1) (stateError x y) T t) T t := by
    rw [iteratedDerivWithin_succ]
    exact ((contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hT).mp he).2
      i i.isLt t ht |>.hasDerivWithinAt
  have hv : P.velocity (jetAt m x y T t) u (iteratedDerivWithin m (stateError x y) T t) =
      (field P.A (y t) u,
        fun i : Fin m ↦ iteratedDerivWithin (i.val + 1) (stateError x y) T t) := by
    refine Prod.ext ?_ (funext fun i ↦ ?_)
    · simp [HighData.velocity, HighData.driftVec, HighData.inputVec, injectLast, jetAt, field]
    · by_cases hi : i.val + 1 < m
      · simp [HighData.velocity, HighData.driftVec, HighData.inputVec, injectLast, jetAt, hi]
      · have hi' : i.val + 1 = m := by omega
        simp [HighData.velocity, HighData.driftVec, HighData.inputVec, injectLast, jetAt, hi']
  rw [hv]
  have herr : HasDerivWithinAt (fun s i ↦ iteratedDerivWithin (Fin.val (n := m) i)
      (stateError x y) T s)
      (fun i : Fin m ↦ iteratedDerivWithin (i.val + 1) (stateError x y) T t) T t :=
    hasDerivWithinAt_pi.mpr hd
  exact (run.model t ht).prodMk herr

namespace HighData

/-- The drift recursion is one possible construction of the lower levels.
Its use needs a separate check on input and highest-error contributions. -/
def tower (P : HighData E U ι κ m) : ℕ → Jet E m → ℝ
  | 0 => fun z ↦ P.b (z.1 + errorZero z)
  | i + 1 => fun z ↦ fderiv ℝ (tower P i) z (P.driftVec z) + P.α i (tower P i z)

/-- A sufficient condition allowing both omitted contributions to cancel
as a sum. It does not follow merely from matching output degrees. -/
theorem consistent_of_tower {z : Jet E m} {d : E} (hl : P.level = P.tower)
    (hs : ∀ i < m, DifferentiableAt ℝ (P.level i) z)
    (hc : ∀ i, i + 1 < m → fderiv ℝ (P.level i) z (P.inputVec z u + injectLast E m d) = 0) :
    P.Consistent z u d := by
  refine ⟨by rw [hl, tower], hs, ?_⟩
  intro i hi
  rw [velocity, add_assoc, map_add, hc i hi, add_zero, hl, tower]

/-- Levels evaluated on the actual hold, including the terminal residual. -/
def trace (P : HighData E U ι κ m) (x y : ℝ → E) (T : Set ℝ) (u : U) (i : ℕ) (t : ℝ) : ℝ :=
  if i < m then P.level i (jetAt m x y T t)
  else P.terminal (jetAt m x y T t) u (iteratedDerivWithin m (stateError x y) T t)

/-- Verify every link of the scalar HOCBF chain without a safety premise. -/
theorem trace_deriv (run : IsJointRunOn F P.A (fun _ ↦ u) x y T)
    (he : ContDiffOn ℝ m (stateError x y) T) (hT : UniqueDiffOn ℝ T)
    (ht : t ∈ T)
    (hl : P.Consistent (jetAt m x y T t) u (iteratedDerivWithin m (stateError x y) T t))
    {i : ℕ} (hi : i < m) :
    HasDerivWithinAt (P.trace x y T u i)
      (P.trace x y T u (i+1) t - P.α i (P.trace x y T u i t)) T t := by
  have hd := (hl.smooth i hi).hasFDerivAt.comp_hasDerivWithinAt t
    (hasDerivWithinAt_jetAt (P := P) run he hT ht)
  have ht' : P.trace x y T u i = P.level i ∘ jetAt m x y T := by
    funext s
    simp only [trace, ite_eq_left hi, Function.comp_apply]
  rw [ht']
  by_cases hn : i + 1 < m
  · simp only [trace, Function.comp_apply, ite_eq_left hn, hl.lower i hn, add_sub_cancel_right]
    exact hd
  · simp only [trace, Function.comp_apply, ite_eq_right hn, terminal, grad, show m - 1 = i by omega,
      add_sub_cancel_right]
    exact hd

end HighData

/-- The physical HOCBF levels computed directly from the output signal. -/
def physicalLevel (h : ℝ → ℝ) (α : ℕ → ℝ → ℝ) (T : Set ℝ) : ℕ → ℝ → ℝ
  | 0 => h
  | i + 1 => fun t ↦ derivWithin (physicalLevel h α T i) T t + α i (physicalLevel h α T i t)

/-- The lifted levels really are the recursively differentiated plant output,
including the last constrained level and the final inequality. -/
theorem HighData.trace_eq_physical (hm : 0 < m)
    (run : IsJointRunOn F P.A (fun _ ↦ u) x y T)
    (he : ContDiffOn ℝ m (stateError x y) T) (hT : UniqueDiffOn ℝ T)
    (hl : ∀ s ∈ T, P.Consistent (jetAt m x y T s) u (iteratedDerivWithin m (stateError x y) T s))
    {i : ℕ} (hi : i ≤ m) :
    EqOn (P.trace x y T u i) (physicalLevel (P.b ∘ x) P.α T i) T := by
  induction i with
  | zero =>
    intro s hs
    rw [HighData.trace, ite_eq_left hm, (hl s hs).root, errorZero_jetAt hm]
    exact congrArg P.b (add_stateError x y s)
  | succ i ih =>
    intro s hs
    have h := ih (by omega)
    have hd := (P.trace_deriv run he hT hs (hl s hs) (show i < m by omega)).derivWithin (hT s hs)
    simp only [physicalLevel]
    rw [← derivWithin_congr h (h hs), ← h hs, hd, sub_add_cancel]

end SafeAutonomyCBF.EventDriven
