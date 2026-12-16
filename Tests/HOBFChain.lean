module

import ILeanSafeAutonomyCBF.HOCBF.Chain
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Scalar HOBF chains and the need for intermediate initial conditions -/

open Set SafeAutonomyCBF

namespace HOBFChainTests

noncomputable section

/-- Both the left endpoint and zero are in the interval of the sign lemma. -/
example {α : ℝ → ℝ} {a b : ℝ} (h : IsExtendedClassK α a b) :
    α (-b) ≤ 0 ∧ α 0 ≤ 0 :=
  ⟨h.nonpos_of_nonpos le_rfl (neg_nonpos.mpr h.2.1.le),
    h.nonpos_of_nonpos (neg_nonpos.mpr h.2.1.le) le_rfl⟩

/-- The identity gain sends the affine level t + i to t + (i + 1). -/
theorem affine_chain (m : ℕ) (T : ℝ) :
    ∀ i < m, ∀ t ∈ Icc 0 T, 0 ≤ t + (i : ℝ) := by
  refine hobf_chain_nonneg (y := fun i t ↦ t + i) (α := fun _ ↦ id)
    ?_ (fun i _ ↦ by simp) (fun _ _ _ _ h ↦ h.le) ?_
  · intro i _ t _
    simpa using ((hasDerivAt_id' t).add_const (i : ℝ)).hasDerivWithinAt (s := Icc 0 T)
  · exact fun _ ht ↦ add_nonneg ht.1 (Nat.cast_nonneg _)

/-- A negative forcing at the right endpoint is harmless if the output
never becomes negative on the chosen interval. -/
theorem forcing_at_zero :
    let y := fun (i : ℕ) (t : ℝ) ↦ if i = 0 then 1 - t else -t
    (∀ t ∈ Icc 0 1, 0 ≤ y 0 t) ∧ y 0 1 = 0 ∧ y 1 1 < 0 := by
  intro y
  refine ⟨hobf_chain_nonneg_of_top_on_neg (m := 1) (y := y) (α := fun _ ↦ id)
    ?_ ?_ (fun _ _ _ _ h ↦ h.le) ?_ 0 zero_lt_one, sub_self _, neg_one_lt_zero⟩
  · intro i hi t _
    obtain rfl : i = 0 := by omega
    change HasDerivWithinAt (fun s ↦ 1 - s) (-t - (1 - t)) (Icc 0 1) t
    rw [show -t - (1 - t) = -1 by simp [sub_eq_add_neg, add_comm]]
    exact ((hasDerivAt_id' t).const_sub 1).hasDerivWithinAt
  · intro i hi
    obtain rfl : i = 0 := by omega
    simp [y]
  · intro t ht hn
    exact False.elim (hn.not_ge (sub_nonneg.mpr ht.2))

def levels : ℕ → ℝ → ℝ
  | 0 => fun t ↦ Real.exp (-t) * (1 - t)
  | 1 => fun t ↦ -Real.exp (-t)
  | _ + 2 => fun _ ↦ 0

/-- Both recursive equations with identity gains hold for every real time. -/
theorem levels_deriv (i : ℕ) (hi : i < 2) (t : ℝ) :
    HasDerivAt (levels i) (levels (i + 1) t - id (levels i t)) t := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · simpa [levels, Pi.mul_def, sub_eq_add_neg, add_comm] using!
      ((hasDerivAt_id' t).neg.exp.mul ((hasDerivAt_id' t).const_sub 1))
  · simpa [levels] using! (hasDerivAt_id' t).neg.exp.neg

/-- Counterexample 35. Despite strictly positive initial output and a top
level identically zero, the negative middle initial value permits exit. -/
theorem missing_middle_initial :
    (∀ i < 2, ∀ t : ℝ, HasDerivAt (levels i) (levels (i + 1) t - id (levels i t)) t) ∧
      0 < levels 0 0 ∧ levels 1 0 < 0 ∧ (∀ t : ℝ, levels 2 t = 0) ∧
      levels 0 2 < 0 := by
  refine ⟨levels_deriv, by simp [levels], by simp [levels], fun _ ↦ rfl, ?_⟩
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) (sub_neg.mpr one_lt_two)

/-- This extension agrees with the identity on the entire class K domain. -/
def gain (s : ℝ) : ℝ := if 0 ≤ s then s else 2 * Real.sqrt (-s)

theorem gain_nonneg_side {s : ℝ} (hs : 0 ≤ s) : gain s = s := ite_eq_left hs

theorem gain_classK : ClassKOn gain (Ici 0) := by
  refine ⟨⟨1, ?_⟩, ?_, gain_nonneg_side le_rfl⟩
  · intro a ha b hb
    rw [gain_nonneg_side ha, gain_nonneg_side hb]
    exact LipschitzWith.id a b
  · intro a ha b hb hab
    rwa [gain_nonneg_side ha, gain_nonneg_side hb]

theorem gain_differentiableOn : DifferentiableOn ℝ gain (Ici 0) :=
  differentiableOn_id.congr fun _ hs ↦ gain_nonneg_side hs

def falling (t : ℝ) : ℝ := -(t * t)

theorem gain_falling (t : ℝ) (ht : 0 ≤ t) : gain (falling t) = 2 * t := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [falling, gain]
  · have hn : falling t < 0 := neg_neg_of_pos (mul_pos ht ht)
    rw [gain, ite_eq_right hn.not_ge, falling, neg_neg, Real.sqrt_mul_self ht.le]

theorem falling_deriv (t : ℝ) : HasDerivAt falling (-(2 * t)) t := by
  simpa [falling, Pi.mul_def, Pi.neg_def, two_mul] using!
    ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).neg

/-- On the right the composed function has derivative 2. A two-sided
derivative of the extension at zero would give derivative 0 instead. -/
theorem gain_not_differentiableAt_zero : ¬ DifferentiableAt ℝ gain 0 := by
  intro h
  have h0 : DifferentiableAt ℝ gain (falling 0) := by simpa [falling] using h
  have hd : HasDerivAt (gain ∘ falling) 0 0 := by
    simpa using h0.hasDerivAt.comp 0 (falling_deriv 0)
  have hr : HasDerivWithinAt (gain ∘ falling) 2 (Ici 0) 0 := by
    have he : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_mul 2
    exact he.hasDerivWithinAt.congr (fun t ht ↦ gain_falling t ht) (gain_falling _ le_rfl)
  have hu : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) 0 := uniqueDiffOn_Ici _ _ self_mem_Ici
  exact zero_lt_two.ne ((hd.hasDerivWithinAt.derivWithin hu).symm.trans (hr.derivWithin hu))

/-- Counterexample 36. With a merely one-sided class K gain the top level
can vanish throughout the trajectory without preserving nonnegativity. -/
theorem bad_extension :
    ClassKOn gain (Ici 0) ∧ DifferentiableOn ℝ gain (Ici 0) ∧
      falling 0 = 0 ∧ (∀ t ≥ 0, HasDerivAt falling (0 - gain (falling t)) t) ∧
      falling 1 < 0 ∧ 0 < gain (falling 1) := by
  refine ⟨gain_classK, gain_differentiableOn, by simp [falling], ?_, by simp [falling], ?_⟩
  · intro t ht
    rw [gain_falling t ht, zero_sub]
    exact falling_deriv t
  · rw [gain_falling 1 zero_le_one, mul_one]
    exact zero_lt_two

end

end HOBFChainTests
