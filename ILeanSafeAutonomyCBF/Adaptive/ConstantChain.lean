module

public import ILeanSafeAutonomyCBF.Adaptive.WeightSelection
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations

set_option linter.style.header false

/-!
# Constant weights for a prescribed scalar trajectory (Theorem 6.2)

Choose one positive constant at each level of (6.6) with identity gains.
Each choice is uniform on the specified compact interval. Realizing these
constants in the auxiliary dynamics is a separate control problem.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.PACBF

/-- Scalar time recursion. Index j uses the book's weight p_{j+1}. -/
def constantLevel (y : ℝ → ℝ) (p : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0 => y
  | j + 1 => fun t ↦ deriv (constantLevel y p j) t + p j * constantLevel y p j t

variable {a d : ℝ} {y : ℝ → ℝ} {p : ℕ → ℝ} {m : ℕ}

private theorem identity_gain : ClassKOn id (Ici 0) :=
  ⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩, strictMono_id.strictMonoOn _, rfl⟩

/-- On a compact interval, a strictly positive C^m output admits constant
positive weights making every level strictly positive. Each derivative
used in the recursion is genuinely defined, including at the endpoints. -/
theorem exists_constantChain (hc : ContDiff ℝ m y) (hy : ∀ t ∈ Icc a d, 0 < y t) :
    ∃ p : ℕ → ℝ, (∀ j, 0 < p j) ∧
      (∀ j < m, Differentiable ℝ (constantLevel y p j)) ∧
      ∀ j ≤ m, ∀ t ∈ Icc a d, 0 < constantLevel y p j t := by
  induction m generalizing y with
  | zero =>
    refine ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, fun j hj ↦ by omega, ?_⟩
    intro j hj
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact hy
  | succ m ih =>
    have hc' : ContDiff ℝ m y := hc.of_le (Nat.cast_le.mpr m.le_succ)
    rw [Nat.cast_add_one] at hc
    have hd := hc.deriv'
    obtain ⟨c, hpos, hz⟩ :=
      exists_constant_weight identity_gain hy hc.continuous.continuousOn hd.continuous.continuousOn
    let z := fun t ↦ deriv y t + c * y t
    obtain ⟨q, hq, hdiff, hstrict⟩ :=
      ih (y := z) (hd.add (contDiff_const.mul hc')) hz
    let w : ℕ → ℝ := fun j ↦ Nat.casesOn j c q
    have shift (j : ℕ) : constantLevel y w (j + 1) = constantLevel z q j := by
      induction j with
      | zero => rfl
      | succ j hj =>
        rw [constantLevel, hj]
        rfl
    refine ⟨w, ?_, ?_, ?_⟩
    · rintro (_ | j)
      · exact hpos
      · exact hq j
    · rintro (_ | j) hj
      · exact (contDiff_succ_iff_deriv.mp hc).1
      · rw [shift]
        exact hdiff j (Nat.lt_of_succ_lt_succ hj)
    · rintro (_ | j) hj
      · exact hy
      · rw [shift]
        exact hstrict j (Nat.le_of_succ_le_succ hj)

/-- A nonnegative terminal level suffices with nonnegative constants
and strict initial data at all lower levels. -/
theorem positive_of_constantChain (hp : ∀ j < m, 0 ≤ p j)
    (hd : ∀ j < m, Differentiable ℝ (constantLevel y p j))
    (hi : ∀ j < m, 0 < constantLevel y p j a)
    (htop : ∀ t ∈ Icc a d, 0 ≤ constantLevel y p m t) :
    ∀ j < m, ∀ t ∈ Icc a d, 0 < constantLevel y p j t := by
  have step (j : ℕ) (hj : j < m)
      (hs : ∀ t ∈ Icc a d, 0 ≤ constantLevel y p (j + 1) t) :
      ∀ t ∈ Icc a d, 0 < constantLevel y p j t :=
    positive_on (α := id) (p := fun _ ↦ p j) (hi j hj)
      (fun t _ ↦ ((hd j hj t).hasDerivAt).hasDerivWithinAt)
      identity_gain
      (fun _ _ ↦ hp j hj) ⟨p j, fun _ _ ↦ le_rfl⟩ hs
  intro j hj
  apply step j hj
  change j + 1 ≤ m at hj
  generalize j + 1 = k at hj ⊢
  induction hj using Nat.decreasingInduction with
  | self => exact htop
  | of_succ i hi ih => exact fun t ht ↦ (step i hi ih t ht).le

/-- Finite-horizon scalar equivalence with existential constant weights.
The witness may depend on the trajectory, horizon and required order. -/
theorem positive_iff_exists_constantChain (hm : 0 < m) (had : a ≤ d)
    (hc : ContDiff ℝ m y) :
    (∀ t ∈ Icc a d, 0 < y t) ↔
    ∃ p : ℕ → ℝ, (∀ j, 0 < p j) ∧
      (∀ j < m, Differentiable ℝ (constantLevel y p j)) ∧
      (∀ j < m, 0 < constantLevel y p j a) ∧
      ∀ t ∈ Icc a d, 0 ≤ constantLevel y p m t := by
  constructor
  · intro hy
    obtain ⟨q, hq, hd, hs⟩ := exists_constantChain hc hy
    exact ⟨q, hq, hd, fun j hj ↦ hs j hj.le a (left_mem_Icc.mpr had),
      fun t ht ↦ (hs m le_rfl t ht).le⟩
  · rintro ⟨q, hq, hd, hi, htop⟩
    exact positive_of_constantChain (fun j _ ↦ (hq j).le) hd hi htop 0 hm

end SafeAutonomyCBF.PACBF
