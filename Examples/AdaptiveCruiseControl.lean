module

public import ILeanSafeAutonomyCBF.HOCBF.Book
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Ring

/-! # Adaptive cruise control with a constant lead speed

The state is (v, z) in Examples 3.1 and 3.2. Equation (2.8) gives
v' = u and z' = vp - v. The admissible accelerations form the interval
[lo, hi]. The equations are defined on the ambient plane, independently
of any physical state restrictions or existence assumptions.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

namespace Examples.ACC

@[expose] public noncomputable section

/-- Equation (2.8) with bounded acceleration. -/
def sys (vp lo hi : ℝ) : ControlAffineSystem (ℝ × ℝ) ℝ where
  f := fun x ↦ (0, vp - x.1)
  g := fun _ ↦ ContinuousLinearMap.inl ℝ ℝ ℝ
  inputs := Icc lo hi
  closed_inputs := isClosed_Icc
  drift_lip := ((LipschitzWith.const _).prodMk
    ((LipschitzWith.const vp).sub LipschitzWith.prod_fst)).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

/-- Distance in excess of the required separation δ. -/
def gap (δ : ℝ) (x : ℝ × ℝ) : ℝ := x.2 - δ

/-- Relative speed of the lead car with respect to the ego car. -/
def rel (vp : ℝ) (x : ℝ × ℝ) : ℝ := vp - x.1

/-- State output lifted to time-state pairs. -/
def output (δ : ℝ) : ℝ × ℝ × ℝ → ℝ := gap δ ∘ Prod.snd

/-- Equal linear gains in the two steps. -/
def linear (p : ℝ) (_ : ℕ) (r : ℝ) : ℝ := p * r

/-- Equal quadratic gains, evaluated literally even below zero. -/
def quadratic (p : ℝ) (_ : ℕ) (r : ℝ) : ℝ := p * r ^ 2

/-- Maximum acceleration allowed by the linear HOCBF row alone. -/
def linearBound (vp δ p : ℝ) (x : ℝ × ℝ) : ℝ :=
  2 * p * rel vp x + p ^ 2 * gap δ x

/-- Maximum acceleration allowed by the quadratic HOCBF row alone. -/
def quadraticBound (vp δ p : ℝ) (x : ℝ × ℝ) : ℝ :=
  2 * p * gap δ x * rel vp x + p * (rel vp x + p * (gap δ x) ^ 2) ^ 2

variable (vp lo hi δ p : ℝ)

theorem dynamics (k : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) :
    (sys vp lo hi).closedLoop k q = (k q, rel vp q.2) := by
  simp [closedLoop, sys, rel]

/-- Equation (3.1) as a superlevel set. -/
theorem mem_safeSet (x : ℝ × ℝ) : x ∈ safeSet (gap δ) ↔ δ ≤ x.2 :=
  sub_nonneg

theorem lieF_gap : (sys vp lo hi).lieF (gap δ) = rel vp := by
  funext x
  unfold gap
  rw [lieF, fderiv_sub_const, fderiv_snd]
  rfl

theorem lieG_gap (x : ℝ × ℝ) : (sys vp lo hi).lieG (gap δ) x = 0 := by
  unfold gap
  rw [lieG, fderiv_sub_const, fderiv_snd]
  rfl

theorem lieF_rel : (sys vp lo hi).lieF (rel vp) = 0 := by
  funext x
  unfold rel
  simp [lieF, fderiv_const_sub, fderiv_fst, sys]

theorem lieG_rel (x : ℝ × ℝ) :
    (sys vp lo hi).lieG (rel vp) x = -ContinuousLinearMap.id ℝ ℝ := by
  unfold rel
  rw [lieG, fderiv_const_sub, fderiv_fst]
  rfl

/-- Equation (3.2) does not depend on the choice of acceleration. -/
theorem first_order (x : ℝ × ℝ) (u : ℝ) :
    (sys vp lo hi).cbfValue (gap δ) id x u = rel vp x + gap δ x := by
  rw [cbfValue, lieF_gap, lieG_gap, zero_apply, add_zero]
  rfl

/-- The input row is zero even on the distance boundary. -/
theorem not_cbf (α : ℝ → ℝ) : ¬ (sys vp lo hi).IsCBFWith (gap δ) α := by
  intro h
  exact h.regular (1, δ) (sub_self _) (lieG_gap vp lo hi δ _)

/-- The first nonzero input coefficient is −1, independently of the bounds. -/
theorem degree : (sys vp lo hi).HasRelativeDegreeOn (gap δ) univ 2 := by
  refine ⟨univ_nonempty, by decide, ?_, ?_, ?_⟩
  · intro i hi' x _
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact differentiableAt_snd.sub_const δ
    · change DifferentiableAt ℝ ((sys vp lo hi).lieF (gap δ)) x
      rw [lieF_gap]
      exact differentiableAt_fst.const_sub vp
  · intro i hi' x _
    obtain rfl : i = 0 := by omega
    exact lieG_gap vp lo hi δ x
  · intro x _
    change (sys vp lo hi).lieG ((sys vp lo hi).lieF (gap δ)) x ≠ 0
    rw [lieF_gap, lieG_rel]
    intro h
    exact (neg_ne_zero.mpr (one_ne_zero (α := ℝ))) (DFunLike.congr_fun h 1)

theorem time_degree (a : ℝ) :
    (sys vp lo hi).HasTimeRelativeDegreeOn (output δ) (Ici a ×ˢ univ) 2 :=
  hasTimeRelativeDegreeOn_autonomous_iff.mpr ((degree vp lo hi δ).mono (subset_univ _)
    ((nonempty_Ici.prod univ_nonempty).image _))

section Solution

variable {vp lo hi δ : ℝ} {k : ℝ × ℝ × ℝ → ℝ} {x : ℝ → ℝ × ℝ} {T : Set ℝ} {t : ℝ}

/-- The distance margin changes at the relative speed. -/
theorem gap_deriv (hx : IsSolutionOn ((sys vp lo hi).closedLoop k) x T) (ht : t ∈ T) :
    HasDerivWithinAt (fun s ↦ gap δ (x s)) (rel vp (x t)) T t := by
  have h := hasDerivWithinAt_output (b := gap δ) hx ht (differentiableAt_snd.sub_const δ)
  rw [lieF_gap, lieG_gap, zero_apply, add_zero] at h
  exact h

/-- The constant speed of the lead car makes the relative acceleration −u. -/
theorem rel_deriv (hx : IsSolutionOn ((sys vp lo hi).closedLoop k) x T) (ht : t ∈ T) :
    HasDerivWithinAt (fun s ↦ rel vp (x s)) (-(k (t, x t))) T t := by
  have h := hasDerivWithinAt_output (b := rel vp) hx ht (differentiableAt_fst.const_sub vp)
  rw [lieF_rel, lieG_rel, Pi.zero_apply, zero_add] at h
  exact h

end Solution

theorem first (α : ℕ → ℝ → ℝ) :
    (sys vp lo hi).hocbfPsi (output δ) α 1 = fun q ↦ rel vp q.2 + α 0 (gap δ q.2) := by
  funext q
  change (sys vp lo hi).iteratedTotalF (gap δ ∘ Prod.snd) 1 q + α 0 (gap δ q.2) = _
  rw [iteratedTotalF_autonomous, Function.comp_apply]
  change (sys vp lo hi).lieF (gap δ) q.2 + _ = _
  rw [lieF_gap]

theorem linear_first :
    (sys vp lo hi).hocbfPsi (output δ) (linear p) 1 =
      fun q ↦ rel vp q.2 + p * gap δ q.2 :=
  first vp lo hi δ (linear p)

theorem quadratic_first :
    (sys vp lo hi).hocbfPsi (output δ) (quadratic p) 1 =
      fun q ↦ rel vp q.2 + p * (gap δ q.2) ^ 2 :=
  first vp lo hi δ (quadratic p)

/-- At order two, a differentiable gain on the distance margin cannot
change the coefficient of the acceleration in the final constraint. -/
theorem input_row (α : ℕ → ℝ → ℝ) (hd : Differentiable ℝ (α 0))
    (t : ℝ) (x : ℝ × ℝ) :
    (sys vp lo hi).timeLieG ((sys vp lo hi).hocbfPsi (output δ) α 1) (t, x) =
      -ContinuousLinearMap.id ℝ ℝ := by
  have h := time_degree vp lo hi δ t
  have hp0 : DifferentiableAt ℝ (fun v : Fin 1 → ℝ ↦ v 0)
      (fun j ↦ (sys vp lo hi).iteratedTotalF (output δ) j.val (t, x)) :=
    differentiableAt_apply 0 _
  have he := h.row_of_lower_terms (α := α) (t := t) (z := x)
    ⟨le_rfl, mem_univ _⟩ (by decide : 1 < 2) (fun v ↦ α 0 (v 0))
    ((hd _).comp (f := fun v : Fin 1 → ℝ ↦ v 0) _ hp0) rfl
  rw [he, output, iteratedTotalF_autonomous]
  change (sys vp lo hi).lieG ((sys vp lo hi).lieF (gap δ)) x = _
  rw [lieF_gap, lieG_rel]

/-- The two interpretations of (3.6) agree for the time-independent gap. -/
theorem value_eq_book (α : ℕ → ℝ → ℝ) (hd : Differentiable ℝ (α 0))
    (t : ℝ) (x : ℝ × ℝ) (u : ℝ) :
    (sys vp lo hi).hocbfValue (output δ) α 2 (t, x) u =
      (sys vp lo hi).bookValue (output δ) α 2 (t, x) u := by
  unfold output
  refine hocbfValue_autonomous_eq_bookValue ?_ ?_ ?_ (by decide) u
  · exact fun j hj z ↦ (degree vp lo hi δ).smooth j hj z (mem_univ _)
  · intro i j hij
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    exact hd.comp (show Differentiable ℝ (gap δ) from differentiable_snd.sub_const δ)
  · change (sys vp lo hi).timeLieG ((sys vp lo hi).hocbfPsi (output δ) α 1) (t, x) =
      (sys vp lo hi).lieG ((sys vp lo hi).lieF (gap δ)) x
    rw [input_row vp lo hi δ α hd, lieF_gap, lieG_rel]

private theorem book_two (α : ℕ → ℝ → ℝ) (t : ℝ) (x : ℝ × ℝ) (u : ℝ) :
    (sys vp lo hi).bookValue (output δ) α 2 (t, x) u =
      -u + (sys vp lo hi).lieF (α 0 ∘ gap δ) x + α 1 (rel vp x + α 0 (gap δ x)) := by
  rw [output, bookValue_autonomous _ _ _ (by decide), autonomousValue,
    show 2 - 1 = (1 : ℕ) by decide, Finset.sum_range_one]
  let S := sys vp lo hi
  change S.lieF (S.lieF (gap δ)) x + S.lieG (S.lieF (gap δ)) x u +
    S.lieF (α 0 ∘ gap δ) x + α 1 (S.lieF (gap δ) x + α 0 (gap δ x)) = _
  dsimp only [S]
  rw [lieF_gap, lieF_rel, lieG_rel, Pi.zero_apply, zero_add]
  rfl

/-- The linear acceleration bound corresponds to ψ₂ with equal gain p. -/
theorem linear_book_value (t : ℝ) (x : ℝ × ℝ) (u : ℝ) :
    (sys vp lo hi).bookValue (output δ) (linear p) 2 (t, x) u =
      linearBound vp δ p x - u := by
  have hg : (sys vp lo hi).lieF (linear p 0 ∘ gap δ) x = p * rel vp x := by
    unfold lieF
    erw [((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).sub_const δ |>.const_mul p).fderiv]
    rfl
  rw [book_two, hg, linearBound, linear, linear]
  ring

/-- Equation (3.10) with the weight p used at both quadratic steps. -/
theorem quadratic_book_value (t : ℝ) (x : ℝ × ℝ) (u : ℝ) :
    (sys vp lo hi).bookValue (output δ) (quadratic p) 2 (t, x) u =
      quadraticBound vp δ p x - u := by
  have hg : (sys vp lo hi).lieF (quadratic p 0 ∘ gap δ) x =
      2 * p * gap δ x * rel vp x := by
    unfold lieF
    erw [(((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).sub_const δ).pow 2 |>.const_mul p).fderiv]
    simp [sys, gap, rel]
    ring
  rw [book_two, hg, quadraticBound, quadratic, quadratic]
  ring

theorem linear_value (t : ℝ) (x : ℝ × ℝ) (u : ℝ) :
    (sys vp lo hi).hocbfValue (output δ) (linear p) 2 (t, x) u =
      linearBound vp δ p x - u := by
  rw [value_eq_book vp lo hi δ (linear p) (differentiable_id.const_mul p), linear_book_value]

theorem quadratic_value (t : ℝ) (x : ℝ × ℝ) (u : ℝ) :
    (sys vp lo hi).hocbfValue (output δ) (quadratic p) 2 (t, x) u =
      quadraticBound vp δ p x - u := by
  have hd : Differentiable ℝ (quadratic p 0) := (differentiable_id.pow 2).const_mul p
  rw [value_eq_book vp lo hi δ (quadratic p) hd, quadratic_book_value]

/-- The unweighted specialization as expanded in Example 3.2. -/
theorem equation_3_10 (t : ℝ) (x : ℝ × ℝ) (u : ℝ) :
    (sys vp lo hi).bookValue (output δ) (quadratic 1) 2 (t, x) u =
      -u + 2 * gap δ x * rel vp x + (rel vp x) ^ 2 +
        2 * (gap δ x) ^ 2 * rel vp x + (gap δ x) ^ 4 := by
  rw [quadratic_book_value, quadraticBound]
  ring

end

end Examples.ACC
