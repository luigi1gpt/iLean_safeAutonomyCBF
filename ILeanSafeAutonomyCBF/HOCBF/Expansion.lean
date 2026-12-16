module

public import ILeanSafeAutonomyCBF.HOCBF.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add

set_option linter.style.header false

/-!
# Spatial and temporal expansions of a high order control barrier constraint

The two derivatives in (3.6) are evaluated separately, at fixed time and
fixed state respectively. No mixed derivative is included in the printed
expression. The recursive expression differentiates along the full drift.
We compare the two without exchanging the order of differentiation.
-/

@[expose] public noncomputable section

namespace SafeAutonomyCBF.ControlAffineSystem

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Differentiate the time coordinate while keeping the state fixed. -/
def timePartial (b : ℝ × E → ℝ) (p : ℝ × E) : ℝ :=
  fderiv ℝ (fun t ↦ b (t, p.2)) p.1 1

/-- The bracket in (3.6) with purely spatial and purely temporal iterates.
For positive order m, gain index i ranges from 0 to m − 2, corresponding
to derivative order j = m − 1 − i in the book's sum. -/
def bookValue (S : ControlAffineSystem E U) (b : ℝ × E → ℝ) (α : ℕ → ℝ → ℝ)
    (m : ℕ) (p : ℝ × E) (u : U) : ℝ :=
  S.iteratedLieF (fun z ↦ b (p.1, z)) m p.2 +
    S.lieG (S.iteratedLieF (fun z ↦ b (p.1, z)) (m - 1)) p.2 u +
    (timePartial^[m]) b p +
    (∑ i ∈ Finset.range (m - 1),
      let h := α i ∘ S.hocbfPsi b α i
      S.iteratedLieF (fun z ↦ h (p.1, z)) (m - 1 - i) p.2 +
        (timePartial^[m - 1 - i]) h p) +
    α (m - 1) (S.hocbfPsi b α (m - 1) p)

/-- The order-one bracket includes the time partial exactly once. -/
theorem bookValue_one (S : ControlAffineSystem E U) (b : ℝ × E → ℝ)
    (α : ℕ → ℝ → ℝ) (p : ℝ × E) (u : U) :
    S.bookValue b α 1 p u =
      S.timeLieF b p + S.timeLieG b p u + timePartial b p + α 0 (b p) := by
  rw [bookValue, Nat.sub_self, Finset.sum_range_zero, add_zero]
  rfl

/-- The spatial and time derivatives of the first gain occur separately. -/
theorem bookValue_two (S : ControlAffineSystem E U) (b : ℝ × E → ℝ)
    (α : ℕ → ℝ → ℝ) (p : ℝ × E) (u : U) :
    S.bookValue b α 2 p u =
      S.timeLieF (S.timeLieF b) p + S.timeLieG (S.timeLieF b) p u +
        timePartial (timePartial b) p +
        (S.timeLieF (α 0 ∘ b) p + timePartial (α 0 ∘ b) p) +
        α 1 (S.hocbfPsi b α 1 p) := by
  rw [bookValue, show (2 : ℕ) - 1 = 1 by rfl, Finset.sum_range_one]
  rfl

variable {S : ControlAffineSystem E U} {b : ℝ × E → ℝ} {α : ℕ → ℝ → ℝ} {p : ℝ × E}

private theorem split_drift (S : ControlAffineSystem E U) (hb : DifferentiableAt ℝ b p) :
    totalDerivative S.timeDrift b p = timePartial b p + S.timeLieF b p :=
  totalDerivative_eq _ hb

private theorem drift_add (S : ControlAffineSystem E U) {c : ℝ × E → ℝ}
    (hb : DifferentiableAt ℝ b p) (hc : DifferentiableAt ℝ c p) :
    totalDerivative S.timeDrift (b + c) p =
      totalDerivative S.timeDrift b p + totalDerivative S.timeDrift c p := by
  unfold totalDerivative
  rw [fderiv_add hb hc]
  rfl

/-- First-order agreement holds for time-dependent outputs as well. -/
theorem hocbfValue_one_eq_bookValue (S : ControlAffineSystem E U) (α : ℕ → ℝ → ℝ)
    (hb : DifferentiableAt ℝ b p) (u : U) :
    S.hocbfValue b α 1 p u = S.bookValue b α 1 p u := by
  rw [bookValue_one]
  change totalDerivative S.timeDrift b p + α 0 (b p) + S.timeLieG b p u = _
  rw [split_drift S hb]
  ac_rfl

/-- At order two the two mixed derivatives enter with multiplicity one
each. The hypothesis on the input row is separate from the drift calculation.
No commutation of mixed derivatives is assumed. -/
theorem hocbfValue_two_eq_bookValue_add_mixed (hb : Differentiable ℝ b)
    (ht : DifferentiableAt ℝ (timePartial b) p)
    (hf : DifferentiableAt ℝ (S.timeLieF b) p)
    (ha : DifferentiableAt ℝ (α 0 ∘ b) p)
    (hg : S.timeLieG (S.hocbfPsi b α 1) p = S.timeLieG (S.timeLieF b) p) (u : U) :
    S.hocbfValue b α 2 p u = S.bookValue b α 2 p u +
      timePartial (S.timeLieF b) p + S.timeLieF (timePartial b) p := by
  have h₁ : S.hocbfPsi b α 1 = timePartial b + S.timeLieF b + α 0 ∘ b := by
    funext q
    change totalDerivative S.timeDrift b q + α 0 (b q) = _
    rw [split_drift S (hb q)]
    rfl
  have hd : totalDerivative S.timeDrift (S.hocbfPsi b α 1) p =
      (timePartial (timePartial b) p + S.timeLieF (timePartial b) p) +
      (timePartial (S.timeLieF b) p + S.timeLieF (S.timeLieF b) p) +
      (timePartial (α 0 ∘ b) p + S.timeLieF (α 0 ∘ b) p) := by
    rw [h₁, drift_add S (ht.add hf) ha, drift_add S ht hf,
      split_drift S ht, split_drift S hf, split_drift S ha]
  change totalDerivative S.timeDrift (S.hocbfPsi b α 1) p + α 1 (S.hocbfPsi b α 1 p) +
    S.timeLieG (S.hocbfPsi b α 1) p u = _
  rw [hd, hg, bookValue_two]
  ac_rfl

/-- Autonomous recursion underlying (3.8), without any time coordinate. -/
def autonomousPsi (S : ControlAffineSystem E U) (c : E → ℝ) (α : ℕ → ℝ → ℝ) : ℕ → E → ℝ
  | 0 => c
  | i + 1 => fun z ↦ S.lieF (autonomousPsi S c α i) z + α i (autonomousPsi S c α i z)

/-- State-only bracket in (3.8), with the same indexing as `bookValue`. -/
def autonomousValue (S : ControlAffineSystem E U) (c : E → ℝ) (α : ℕ → ℝ → ℝ)
    (m : ℕ) (z : E) (u : U) : ℝ :=
  S.iteratedLieF c m z + S.lieG (S.iteratedLieF c (m - 1)) z u +
    (∑ i ∈ Finset.range (m - 1), S.iteratedLieF (α i ∘ S.autonomousPsi c α i) (m - 1 - i) z) +
    α (m - 1) (S.autonomousPsi c α (m - 1) z)

variable {c : E → ℝ} {m i : ℕ}

/-- Linear gains in (3.9). The identity is algebraic. Class K requires positive gains. -/
theorem autonomousPsi_linear_succ (S : ControlAffineSystem E U) (c : E → ℝ)
    (k : ℕ → ℝ) (i : ℕ) (z : E) :
    S.autonomousPsi c (fun j s ↦ k j * s) (i + 1) z =
      S.lieF (S.autonomousPsi c (fun j s ↦ k j * s) i) z +
      k i * S.autonomousPsi c (fun j s ↦ k j * s) i z := rfl

/-- Full drift recursion reduces to the spatial recursion on a time-independent output. -/
theorem hocbfPsi_autonomous :
    S.hocbfPsi (c ∘ Prod.snd) α i = S.autonomousPsi c α i ∘ Prod.snd := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h : totalDerivative S.timeDrift (S.autonomousPsi c α i ∘ Prod.snd) =
        S.lieF (S.autonomousPsi c α i) ∘ Prod.snd :=
      iteratedTotalF_autonomous (i := 1) (S := S) (c := S.autonomousPsi c α i)
    rw [hocbfPsi_succ, ih, h]
    rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem timePartial_iterate_autonomous (c : E → ℝ) (hm : 0 < m) :
    (timePartial^[m]) (c ∘ Prod.snd) = 0 := by
  induction m with
  | zero => contradiction
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    cases m with
    | zero =>
      funext p
      simp [timePartial, Function.comp_def]
    | succ m =>
      rw [ih (Nat.succ_pos _)]
      funext p
      simp [timePartial]

/-- For every positive order the printed expression (3.6) becomes (3.8).
This comparison of expressions alone does not use differentiability. -/
theorem bookValue_autonomous (S : ControlAffineSystem E U) (c : E → ℝ) (α : ℕ → ℝ → ℝ)
    (hm : 0 < m) (p : ℝ × E) (u : U) :
    S.bookValue (c ∘ Prod.snd) α m p u = S.autonomousValue c α m p.2 u := by
  rw [bookValue, autonomousValue, timePartial_iterate_autonomous c hm, Pi.zero_apply, add_zero,
    hocbfPsi_autonomous (i := m - 1)]
  refine congrArg (· + α (m - 1) (S.autonomousPsi c α (m - 1) p.2)) ?_
  refine congrArg (S.iteratedLieF c m p.2 + S.lieG (S.iteratedLieF c (m - 1)) p.2 u + ·) ?_
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hpos := Nat.sub_pos_of_lt (Finset.mem_range.mp hi)
  dsimp only
  rw [hocbfPsi_autonomous, ← Function.comp_assoc, timePartial_iterate_autonomous _ hpos,
    Pi.zero_apply, add_zero]
  rfl

/-- Distribute drift differentiation over the gain terms up to the requested order.
A gain introduced at index i needs only the iterates through order m − i − 2
to be differentiable. -/
theorem autonomousPsi_expansion
    (hc : ∀ j < m, Differentiable ℝ (S.iteratedLieF c j))
    (ha : ∀ i j, i + j + 1 < m →
      Differentiable ℝ (S.iteratedLieF (α i ∘ S.autonomousPsi c α i) j)) :
    S.autonomousPsi c α m = S.iteratedLieF c m +
      ∑ i ∈ Finset.range m, S.iteratedLieF (α i ∘ S.autonomousPsi c α i) (m - 1 - i) := by
  induction m with
  | zero => rw [Finset.sum_range_zero, add_zero]; rfl
  | succ m ih =>
    have he := ih (fun j hj ↦ hc j (by omega)) (fun i j hij ↦ ha i j (by omega))
    funext z
    have hsum : ∀ i ∈ Finset.range m, DifferentiableAt ℝ
        (S.iteratedLieF (α i ∘ S.autonomousPsi c α i) (m - 1 - i)) z := by
      intro i hi
      have := Finset.mem_range.mp hi
      exact ha i _ (by omega) z
    have hd : S.lieF (S.autonomousPsi c α m) z =
        S.iteratedLieF c (m + 1) z +
          ∑ i ∈ Finset.range m, S.iteratedLieF (α i ∘ S.autonomousPsi c α i) (m - i) z := by
      rw [lieF, he, fderiv_add (hc m (by omega) z) (DifferentiableAt.sum hsum),
        fderiv_sum hsum, add_apply, sum_apply]
      refine congrArg (S.iteratedLieF c (m + 1) z + ·) ?_
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have := Finset.mem_range.mp hi
      rw [show m - i = m - 1 - i + 1 by omega]
      rfl
    change S.lieF (S.autonomousPsi c α m) z + α m (S.autonomousPsi c α m z) = _
    rw [hd, Nat.add_sub_cancel, Finset.sum_range_succ, Nat.sub_self, iteratedLieF_zero,
      Pi.add_apply, Pi.add_apply, Finset.sum_apply, ← add_assoc]
    rfl

/-- In the autonomous case the full recursion and (3.6) agree at every order,
provided the drift expansion is differentiable term by term and the last
input coefficient agrees with the leading row from the relative degree. -/
theorem hocbfValue_autonomous_eq_bookValue
    (hc : ∀ j < m, Differentiable ℝ (S.iteratedLieF c j))
    (ha : ∀ i j, i + j + 1 < m →
      Differentiable ℝ (S.iteratedLieF (α i ∘ S.autonomousPsi c α i) j))
    (hg : S.timeLieG (S.hocbfPsi (c ∘ Prod.snd) α (m - 1)) p =
      S.lieG (S.iteratedLieF c (m - 1)) p.2)
    (hm : 0 < m) (u : U) :
    S.hocbfValue (c ∘ Prod.snd) α m p u = S.bookValue (c ∘ Prod.snd) α m p u := by
  rw [hocbfValue, hg, hocbfPsi_autonomous, Function.comp_apply, autonomousPsi_expansion hc ha,
    bookValue_autonomous _ _ _ hm, autonomousValue, Pi.add_apply, Finset.sum_apply]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel, Finset.sum_range_succ, Nat.sub_self,
    iteratedLieF_zero, Function.comp_apply]
  ac_rfl

end SafeAutonomyCBF.ControlAffineSystem
