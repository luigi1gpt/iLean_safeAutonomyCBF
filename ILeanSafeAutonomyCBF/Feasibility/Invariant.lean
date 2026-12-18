module

public import ILeanSafeAutonomyCBF.Feasibility.Barrier
public import ILeanSafeAutonomyCBF.Constraints.ConflictFree
public import ILeanSafeAutonomyCBF.CBF.Interval

set_option linter.style.header false

/-!
# Exact row tests and the continuous-time part of Theorem 4.2

Initial feasibility refers to the CBF row with the input constraints.
The auxiliary row is imposed along the actual solution, including between
sampling instants. A second constraint requires a common input.
-/

public section

open Set

namespace SafeAutonomyCBF.ControlAffineSystem

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

section Box

variable {ι : Type*} [Fintype ι] {A : ControlAffineSystem E (EuclideanSpace ℝ ι)}
  {l h : ι → ℝ} {b : E → ℝ} {X : Set E}

/-- Lemma 4.1 for the actual CBF row, in both directions. -/
theorem safeInputs_nonempty_iff_slab (ha : A.inputs = (InputBox.euclidean l h).inputs)
    (hl : l ≤ h) (b : E → ℝ) (α : ℝ → ℝ) (x : E) :
    (A.safeInputs b α x).Nonempty ↔
      ((A.cbfRow b α x).boxSlab l h ∩ (A.cbfRow b α x).inputs).Nonempty := by
  rw [AffineConstraint.boxSlab_feasible_iff _ hl, ← ha]
  simp only [Set.nonempty_def, Set.mem_inter_iff, mem_cbfRow_iff]
  rfl

/-- Under the sign convention of (4.9), the minimizing corner of the
negated row is the lower input vector, independent of the state. -/
theorem isFeasibilityCorner_of_nonpos (ha : A.inputs = (InputBox.euclidean l h).inputs)
    (hl : l ≤ h)
    (hg : ∀ x ∈ X, ∀ i, A.lieG b x (EuclideanSpace.basisFun ι ℝ i) ≤ 0) :
    A.IsFeasibilityCorner b X (WithLp.toLp 2 l) := by
  constructor
  · rw [ha]
    exact fun i ↦ ⟨le_rfl, hl i⟩
  · intro x hx u hu
    rw [ha] at hu
    let r := A.cbfRow b id x
    have hs := r.euclidean_subset_boxSlab hu
    have hsign (i) : 0 ≤ r.linear (EuclideanSpace.basisFun ι ℝ i) :=
      neg_nonneg.mpr (hg x hx i)
    rw [r.boxSlab_of_nonneg hsign] at hs
    exact neg_le_neg_iff.mp hs.1

end Box

variable {S : ControlAffineSystem E U} {b ψ : E → ℝ} {α αf αu : ℝ → ℝ}
  {lo u : U} {X : Set E} {x : E}
variable {a c : ℝ} {k : ℝ × E → U} {y : ℝ → E}

/-- Theorem 4.2, row preservation. The selected input only enforces
(4.13) here. The conclusion gives a witness for (4.7), not membership
of the selected input in K or in the input box. -/
theorem safeInputs_nonempty_on_of_feasibilityBarrier
    (hc : S.IsFeasibilityCorner b X lo)
    (hy : IsSolutionOn (S.closedLoop k) y (Icc a c))
    (hX : ∀ t ∈ Icc a c, y t ∈ X)
    (hi : (S.safeInputs b α (y a)).Nonempty)
    (hs : ContDiff ℝ 1 (S.feasibilityBarrier b α lo))
    (hn : ∀ r : ℝ, r < 0 → αf r ≤ 0)
    (hrow : ∀ t ∈ Icc a c,
      0 ≤ S.cbfValue (S.feasibilityBarrier b α lo) αf (y t) (k (t, y t))) :
    ∀ t ∈ Icc a c, (S.safeInputs b α (y t)).Nonempty := by
  intro t ht
  have ha := hX a (left_mem_Icc.mpr (ht.1.trans ht.2))
  exact (hc.feasible_iff (hX t ht)).mpr
    (hy.safe_of_cbf hs hn ((hc.feasible_iff ha).mp hi) hrow t ht)

/-- A direct input constraint (4.15) plus the original row enforces the
feasibility row. No relative degree of the residual is needed here. -/
theorem feasible_on_of_residual (hc : S.IsFeasibilityCorner b X lo)
    (hy : IsSolutionOn (S.closedLoop k) y (Icc a c))
    (hX : ∀ t ∈ Icc a c, y t ∈ X)
    (hi : (S.safeInputs b α (y a)).Nonempty)
    (hs : ContDiff ℝ 1 (S.feasibilityBarrier b α lo))
    (hn : ∀ r : ℝ, r < 0 → αf r ≤ 0)
    (hk : ∀ t ∈ Icc a c, 0 ≤ S.cbfValue b α (y t) (k (t, y t)))
    (hr : ∀ t ∈ Icc a c, 0 ≤ S.feasibilityResidual b α lo αf (y t) (k (t, y t))) :
    ∀ t ∈ Icc a c, y t ∈ safeSet (S.feasibilityBarrier b α lo) := by
  intro t ht
  exact (hc.feasible_iff (hX t ht)).mp
    (safeInputs_nonempty_on_of_feasibilityBarrier hc hy hX hi hs hn
      (fun s h ↦ cbfValue_feasibilityBarrier_nonneg (hk s h) (hr s h)) t ht)

end SafeAutonomyCBF.ControlAffineSystem
