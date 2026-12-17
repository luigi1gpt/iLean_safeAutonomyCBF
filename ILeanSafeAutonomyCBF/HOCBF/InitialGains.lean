module

public import ILeanSafeAutonomyCBF.HOCBF.HOBF
import Mathlib.Analysis.Normed.MulAction

set_option linter.style.header false

/-!
# Choosing initial gains in Remark 3.1

At a fixed space-time point, the gains can be chosen successively when the
initial output is strictly positive. This choice does not establish the top
inequality, HOBF certification, or feasibility at other points.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : ℝ × E → E} {b : ℝ × E → ℝ} {α β : ℕ → ℝ → ℝ} {p : ℝ × E}
  {t : ℝ} {z : E} {m i : ℕ}

/-- Changing gains from index i onwards preserves the entire function ψᵢ,
so it also preserves the derivative used to select gain i. -/
theorem hobfPsi_congr_of_lt (h : ∀ j < i, α j = β j) :
    hobfPsi F b α i = hobfPsi F b β i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have he := ih (fun j hj ↦ h j (Nat.lt_succ_of_lt hj))
    rw [hobfPsi_succ, hobfPsi_succ, he, h i i.lt_succ_self]

/-- A zero level cancels any gain normalized at zero. -/
theorem hobfPsi_succ_of_eq_zero (hα : α i 0 = 0) (hy : hobfPsi F b α i p = 0) :
    hobfPsi F b α (i + 1) p = totalDerivative F (hobfPsi F b α i) p := by
  simp only [hobfPsi_succ, hy, hα, add_zero]

/-- A negative derivative at a zero level excludes membership whenever
the next level is among the required initial inequalities. -/
theorem notMem_hobfIntersection_of_zero_of_neg (hi : i + 1 < m)
    (hα : α i 0 = 0) (hy : hobfPsi F b α i (t, z) = 0)
    (hd : totalDerivative F (hobfPsi F b α i) (t, z) < 0) :
    z ∉ hobfIntersection F b α m t := by
  intro h
  have he := mem_hobfIntersection_iff.mp h _ hi
  rw [hobfPsi_succ_of_eq_zero hα hy] at he
  exact hd.not_ge he

/-- Sharp strict threshold for a positive slope at a positive level. -/
theorem linearGain_pos_iff {y d k : ℝ} (hy : 0 < y) :
    max 0 (-d / y) < k ↔ 0 < k ∧ 0 < d + k * y := by
  rw [max_lt_iff, div_lt_iff₀ hy, neg_lt_iff_pos_add']

/-- A linear gain of positive slope meets the class K conditions on any domain. -/
theorem classKOn_linearGain {k : ℝ} (hk : 0 < k) (D : Set ℝ) :
    ClassKOn (fun r ↦ k * r) D :=
  ⟨⟨_, (lipschitzWith_smul (β := ℝ) k).lipschitzOnWith⟩,
    fun _ _ _ _ h ↦ mul_lt_mul_of_pos_left h hk, mul_zero _⟩

/-- Given a strictly positive output at p, select positive linear slopes for
all m initial levels. Only levels differentiated to form the next initial
level need to be differentiable at p. The slopes may depend on p and m. -/
theorem exists_strict_initial_gains (hb : 0 < b p)
    (hd : ∀ k : ℕ → ℝ, (∀ j, 0 < k j) → ∀ i, i + 1 < m →
      DifferentiableAt ℝ (hobfPsi F b (fun j r ↦ k j * r) i) p) :
    ∃ k : ℕ → ℝ, (∀ j, 0 < k j) ∧
      (∀ i, i + 1 < m → DifferentiableAt ℝ (hobfPsi F b (fun j r ↦ k j * r) i) p) ∧
      ∀ i < m, 0 < hobfPsi F b (fun j r ↦ k j * r) i p := by
  have prefix_pos (n : ℕ) : ∃ k : ℕ → ℝ, (∀ j, 0 < k j) ∧
      ∀ i ≤ n, 0 < hobfPsi F b (fun j r ↦ k j * r) i p := by
    induction n with
    | zero =>
      refine ⟨fun _ ↦ 1, fun _ ↦ one_pos, fun i hi ↦ ?_⟩
      obtain rfl := Nat.eq_zero_of_le_zero hi
      exact hb
    | succ n ih =>
      obtain ⟨k, hk, hpos⟩ := ih
      let ψ := hobfPsi F b (fun j r ↦ k j * r) n
      let d := totalDerivative F ψ p
      let w := max 0 (-d / ψ p) + 1
      have hw : 0 < w ∧ 0 < d + w * ψ p :=
        (linearGain_pos_iff (hpos n le_rfl)).mp (lt_add_one _)
      let k' : ℕ → ℝ := fun j ↦ if j = n then w else k j
      have he (i : ℕ) (hi : i ≤ n) :
          hobfPsi F b (fun j r ↦ k' j * r) i = hobfPsi F b (fun j r ↦ k j * r) i :=
        hobfPsi_congr_of_lt fun j hj ↦ by simp [k', (lt_of_lt_of_le hj hi).ne]
      refine ⟨k', fun j ↦ ?_, fun i hi ↦ ?_⟩
      · unfold k'
        split
        · exact hw.1
        · exact hk j
      · rcases Nat.eq_or_lt_of_le hi with rfl | hlt
        · rw [hobfPsi_succ, he n le_rfl]
          simpa only [k', ite_true] using hw.2
        · rw [he i (Nat.le_of_lt_succ hlt)]
          exact hpos i (Nat.le_of_lt_succ hlt)
  obtain ⟨k, hk, hpos⟩ := prefix_pos (m - 1)
  exact ⟨k, hk, hd k hk, fun i hi ↦ hpos i (by omega)⟩

end SafeAutonomyCBF
