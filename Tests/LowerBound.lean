module

import ILeanSafeAutonomyCBF.Feasibility.LowerBound
import ILeanSafeAutonomyCBF.Constraints.SymmetricBox
import all Tests.Counterexamples.BarrierDegree
import Mathlib.Tactic.NormNum

/-! # Specialization to the original interfaces and checks on the quantifiers -/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

namespace LowerBoundTests

section General

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  {S : ControlAffineSystem E U} {b L : E → ℝ} {α β : ℝ → ℝ}
  {X : Set E} {σ : ℝ} {lo : U} {γ : ℕ → ℝ → ℝ} {n : ℕ}
  {k : ℝ × E → U} {y : ℝ → E} {a d : ℝ}

/-- Recover the original first-order statement, including its weaker-looking
initial condition, by taking the exact maximum as the auxiliary level. -/
theorem recover_first (hc : S.IsFeasibilityCorner b X lo)
    (hy : IsSolutionOn (S.closedLoop k) y (Icc a d))
    (hX : ∀ t ∈ Icc a d, y t ∈ X)
    (hi : (S.safeInputs b α (y a)).Nonempty)
    (hs : ContDiff ℝ 1 (S.feasibilityBarrier b α lo))
    (hn : ∀ r : ℝ, r < 0 → β r ≤ 0)
    (hr : ∀ t ∈ Icc a d,
      0 ≤ S.cbfValue (S.feasibilityBarrier b α lo) β (y t) (k (t, y t))) :
    ∀ t ∈ Icc a d, (S.safeInputs b α (y t)).Nonempty := by
  intro t ht
  have h : S.HasFeasibilityLowerBound b α X (S.feasibilityBarrier b α lo) 1 :=
    hc.lowerBound_iff.mpr ⟨zero_le_one, fun _ _ ↦ (one_mul _).le⟩
  have ha := hX a (left_mem_Icc.mpr (ht.1.trans ht.2))
  exact (h.along hy hX ((hc.feasible_iff ha).mp hi) hs hn hr t ht).2

/-- Recover the previous high-order comparison statement without calling it. -/
theorem recover_high (hc : S.IsFeasibilityCorner (S.autonomousPsi b γ n) X lo)
    (hσ : 0 ≤ σ) (hb : ∀ z ∈ X, σ * L z ≤ S.highFeasibilityBarrier b γ n lo z)
    (hy : IsSolutionOn (S.closedLoop k) y (Icc a d)) (hX : ∀ t ∈ Icc a d, y t ∈ X)
    (hi : 0 ≤ L (y a)) (hs : ContDiff ℝ 1 L)
    (hn : ∀ r : ℝ, r < 0 → β r ≤ 0)
    (hr : ∀ t ∈ Icc a d, 0 ≤ S.cbfValue L β (y t) (k (t, y t))) :
    ∀ t ∈ Icc a d, (S.hocbfInputs (b ∘ Prod.snd) γ (n + 1) (t, y t)).Nonempty := by
  have h : S.HasFeasibilityLowerBound (S.autonomousPsi b γ n) (γ n) X L σ :=
    hc.lowerBound_iff.mpr ⟨hσ, hb⟩
  exact fun t ht ↦ (h.high_along hy hX hi hs hn hr t ht).2

/-- Construct the certificate directly from the recursive row at one time. -/
theorem from_last (t : ℝ) (hσ : 0 ≤ σ)
    (hw : ∀ z ∈ X, ∃ u ∈ S.inputs,
      σ * L z ≤ S.hocbfValue (b ∘ Prod.snd) γ (n + 1) (t, z) u)
    {x : E} (hx : x ∈ X) (hl : 0 ≤ L x) (s : ℝ) :
    (S.hocbfInputs (b ∘ Prod.snd) γ (n + 1) (s, x)).Nonempty := by
  have h : S.HasFeasibilityLowerBound (S.autonomousPsi b γ n) (γ n) X L σ :=
    (HasFeasibilityLowerBound.high_iff t).mpr ⟨hσ, hw⟩
  rw [hocbfInputs_eq_safeInputs_last]
  exact h.feasible hx hl

/-- Direct check against the absolute-value formula in (4.18)–(4.21).
There is no differentiability hypothesis on that formula. -/
theorem from_symmetric {ι : Type*} [Fintype ι] {r : ι → ℝ}
    {A : ControlAffineSystem E (EuclideanSpace ℝ ι)}
    (hu : A.inputs = (InputBox.euclidean (-r) r).inputs) (hr : 0 ≤ r)
    (hc : IsCompact A.inputs) (hne : A.inputs.Nonempty) (hσ : 0 ≤ σ)
    (hl : ∀ z ∈ X, let row := A.cbfRow b α z
      σ * L z ≤ row.bound + ∑ i, |row.linear (EuclideanSpace.basisFun ι ℝ i)| * r i) :
    A.HasFeasibilityLowerBound b α X L σ := by
  refine (HasFeasibilityLowerBound.compact_iff hc hne).mpr ⟨hσ, fun z hz ↦ ?_⟩
  rw [hu, AffineConstraint.margin_symmetric _ hr]
  exact hl z hz

end General

open Counterexamples.BarrierDegree

/-- At x = -2 the true maximum is -1. Both an illegal input and a negative
scale can pass a numerical comparison with L = 1 despite infeasibility. -/
theorem guards :
    (¬ ((S 0).safeInputs id id (-2)).Nonempty) ∧
    ((-3 : ℝ) ∉ (S 0).inputs ∧ 1 * 1 ≤ (S 0).cbfValue id id (-2) (-3)) ∧
    ((-1 : ℝ) ∈ (S 0).inputs ∧ (-1) * 1 ≤ (S 0).cbfValue id id (-2) (-1)) ∧
    ¬ (S 0).HasFeasibilityLowerBound id id {-2} (fun _ ↦ 1) 0 := by
  have hn : ¬ ((S 0).safeInputs id id (-2)).Nonempty := by
    rw [(corner 0).feasible_iff (mem_univ _), barrier_shift]
    norm_num
  refine ⟨hn, ?_, ?_, fun h ↦ hn (HasFeasibilityLowerBound.zero_iff.mp h _ rfl)⟩ <;>
    norm_num [S, cbfValue, lieF, lieG, fderiv_id]

/-- Even a negative constant level gives a zero-scale certificate exactly
where the original row is already feasible, including its boundary. -/
theorem zero_scale :
    (S 0).HasFeasibilityLowerBound id id (Ici (-1)) (fun _ ↦ -1) 0 := by
  apply HasFeasibilityLowerBound.zero_iff.mpr
  intro z hz
  rw [(corner 0).feasible_iff (mem_univ _), barrier_shift]
  exact neg_le_iff_add_nonneg.mp (show -1 ≤ z from hz)

end LowerBoundTests
