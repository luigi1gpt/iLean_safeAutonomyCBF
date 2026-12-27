module

import ILeanSafeAutonomyCBF.Dynamics.ModelMatching
import ILeanSafeAutonomyCBF.EventDriven.Trigger
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 146. Simultaneous equalities in (7.18) miss a face of the box

For the held unit input the plant and its model have matching coordinate
degrees and start with zero error and zero error derivative. The first
derivative component hits its bound at 1/2. Requiring a whole vector of
equalities delays the first trigger to 2. Only the trigger is tested here.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven

namespace Counterexamples.VectorTrigger

noncomputable section

abbrev State := ℝ × ℝ

/-- The plant uses a = 2 and the model uses a = 0. -/
def system (a : ℝ) : ControlAffineSystem State ℝ where
  f z := (-a * z.2, 0)
  g _ := (ContinuousLinearMap.id ℝ ℝ).prod (ContinuousLinearMap.id ℝ ℝ)
  inputs := Icc (-1) 1
  closed_inputs := isClosed_Icc
  drift_lip := (((lipschitzWith_smul (β := ℝ) (-a)).comp
    LipschitzWith.prod_snd).prodMk (LipschitzWith.const 0)).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def coord : Bool → State →L[ℝ] ℝ
  | false => ContinuousLinearMap.fst ℝ ℝ ℝ
  | true => ContinuousLinearMap.snd ℝ ℝ ℝ

theorem degree (a : ℝ) (i : Bool) : (system a).HasRelativeDegreeOn (coord i) univ 1 := by
  refine hasRelativeDegreeOn_one_iff.mpr
    ⟨univ_nonempty, fun z _ ↦ (coord i).differentiableAt, ?_⟩
  intro z _ h
  rw [lieG, (coord i).hasFDerivAt.fderiv] at h
  have hu := DFunLike.congr_fun h 1
  cases i <;> exact one_ne_zero hu

theorem coordinates :
    CoordinatesMatch (field (system 2)) (system 0) coord univ univ (fun _ ↦ 1) := by
  refine ⟨⟨inferInstance, inferInstance, ⟨?_, ?_⟩, ?_⟩, degree 0⟩
  · intro x y h
    exact Prod.ext (congrFun h false) (congrFun h true)
  · intro w
    refine ⟨(w false, w true), ?_⟩
    funext i
    cases i <;> rfl
  · exact fun i ↦ hasInputDegreeOn_field_iff.mpr (degree 2 i)

theorem matched : MatchesOutput (field (system 2)) (system 0) Prod.fst univ univ 1 :=
  coordinates.output false

def x (t : ℝ) : State := (t - t ^ 2, t)

def y (t : ℝ) : State := (t, t)

theorem dx (t : ℝ) : HasDerivAt x (field (system 2) (x t) 1) t := by
  have h := hasDerivAt_id' t
  have hfst : HasDerivAt (fun s : ℝ ↦ s - s ^ 2) (-2 * t + 1) t := by
    simpa only [sq, one_mul, mul_one, show 1 - (t + t) = -2 * t + 1 by ring]
      using h.fun_sub (h.fun_mul h)
  change HasDerivAt x (-2 * t + 1, 0 + 1) t
  rw [zero_add]
  exact hfst.prodMk h

theorem dy (t : ℝ) : HasDerivAt y (field (system 0) (y t) 1) t := by
  change HasDerivAt y (-(0 : ℝ) * t + 1, 0 + 1) t
  rw [neg_zero, zero_mul, zero_add]
  exact (hasDerivAt_id' t).prodMk (hasDerivAt_id' t)

theorem run : IsJointRunOn (field (system 2)) (system 0) (fun _ ↦ 1) x y (Ici 0) :=
  ⟨fun _ _ ↦ ⟨by norm_num, le_rfl⟩, fun t _ ↦ (dx t).hasDerivWithinAt,
    fun t _ ↦ (dy t).hasDerivWithinAt⟩

theorem error (t : ℝ) : x t - y t = (-(t ^ 2), 0) := by
  ext <;> simp [x, y]

theorem rate_error (t : ℝ) : HasDerivAt (fun s ↦ x s - y s) (-2 * t, 0) t := by
  have h := (dx t).fun_sub (dy t)
  change HasDerivAt _ ((-2 * t + 1, (0 : ℝ) + 1) - (-(0 : ℝ) * t + 1, (0 : ℝ) + 1)) t at h
  simpa using h

theorem safe_iff {t : ℝ} (ht : 0 ≤ t) : 0 ≤ (x t).1 ↔ t ≤ 1 := by
  change 0 ≤ t - t ^ 2 ↔ t ≤ 1
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- All three traces are computed from the two trajectories and the actual derivative. -/
def M : Monitor Bool where
  e t i := coord i (x t - y t)
  de t i := coord i (deriv (fun s ↦ x s - y s) t)
  shift t i := coord i (y t - y 0)
  w _ := 1
  v _ := 1
  s _ := 2

theorem traces (t : ℝ) :
    M.e t false = -(t ^ 2) ∧ M.e t true = 0 ∧
    M.de t false = -2 * t ∧ M.de t true = 0 ∧
    M.shift t false = t ∧ M.shift t true = t := by
  simp only [M, (rate_error t).deriv]
  simp only [error]
  simp [coord, y]

theorem initial : x 0 = 0 ∧ y 0 = 0 ∧ M.Inside 0 := by
  refine ⟨by simp [x], by simp [y], ?_, ?_, ?_⟩ <;>
    rintro (_ | _) <;> simp only [M, (rate_error 0).deriv] <;> norm_num [coord, x, y]

theorem vector_hit_iff {t : ℝ} (ht : 0 ≤ t) : M.VectorHit t ↔ t = 2 := by
  obtain ⟨_, e', _, de', s, s'⟩ := traces t
  constructor
  · rintro (h | h | h)
    · have hz := h true
      rw [e'] at hz
      norm_num [M] at hz
    · have hz := h true
      rw [de'] at hz
      norm_num [M] at hz
    · have hz := h false
      rw [s, abs_of_nonneg ht] at hz
      exact hz
  · intro h
    right; right
    rintro (_ | _)
    · rw [s, abs_of_nonneg ht, h]; rfl
    · rw [s', abs_of_nonneg ht, h]; rfl

theorem first_vector : FirstAfter M.VectorHit 0 2 := by
  refine ⟨by norm_num, (vector_hit_iff (by norm_num : (0 : ℝ) ≤ 2)).mpr rfl, ?_⟩
  exact fun _ ht h ↦ ht.2.ne ((vector_hit_iff ht.1.le).mp h)

theorem regular (T : Set ℝ) : M.Regular T := by
  have hd (t : ℝ) := (rate_error t).deriv
  refine ⟨?_, ?_, ?_⟩ <;> rintro (_ | _) <;> simp only [M, hd] <;>
    simp only [coord, x, y] <;> fun_prop

theorem first_component : FirstAfter M.Hit 0 (1 / 2) := by
  refine ⟨by norm_num, Or.inr (Or.inl ⟨false, ?_⟩), ?_⟩
  · rw [(traces _).2.2.1]
    norm_num [M]
  · intro t ht
    apply Monitor.Inside.not_hit
    obtain ⟨e, e', de, de', s, s'⟩ := traces t
    have ht0 := ht.1
    have ht1 := ht.2
    refine ⟨?_, ?_, ?_⟩ <;> rintro (_ | _)
    · rw [e, abs_neg, abs_of_nonneg (sq_nonneg _)]
      change t ^ 2 < 1
      nlinarith
    · rw [e']
      norm_num [M]
    · rw [de, abs_of_neg (by linarith)]
      change -(-2 * t) < 1
      linarith
    · rw [de']
      norm_num [M]
    · rw [s, abs_of_pos ht0]
      change t < 2
      linarith
    · rw [s', abs_of_pos ht0]
      change t < 2
      linarith

/-- The closed box (7.9)–(7.11) is respected exactly through the first component hit. -/
theorem within_iff {t : ℝ} (ht : 0 ≤ t) : M.Within t ↔ t ≤ 1 / 2 := by
  constructor
  · intro h
    have hv := h.2.1 false
    rw [(traces _).2.2.1, abs_of_nonpos (by linarith)] at hv
    change -(-2 * t) ≤ 1 at hv
    linarith
  · exact fun h ↦
      (Monitor.bounds_until_first (regular _) initial.2.2 first_component).2 t ⟨ht, h⟩

/-- The two interpretations of (7.18) give different times on the same input.
The literal interpretation misses both a bound violation and a negative output. -/
theorem counterexample146 :
    CoordinatesMatch (field (system 2)) (system 0) coord univ univ (fun _ ↦ 1) ∧
    MatchesOutput (field (system 2)) (system 0) Prod.fst univ univ 1 ∧
    IsJointRunOn (field (system 2)) (system 0) (fun _ ↦ 1) x y (Ici 0) ∧
    x 0 = 0 ∧ y 0 = 0 ∧ M.Inside 0 ∧
    FirstAfter M.Hit 0 (1 / 2) ∧ FirstAfter M.VectorHit 0 2 ∧
    (∀ t ≥ 0, M.Within t ↔ t ≤ 1 / 2) ∧
    (∀ t ∈ Ioo (1 : ℝ) 2, (x t).1 < 0 ∧ 0 < (y t).1) := by
  refine ⟨coordinates, matched, run, initial.1, initial.2.1, initial.2.2, first_component,
    first_vector, fun _ ht ↦ within_iff ht, ?_⟩
  intro t ht
  have ht0 := zero_lt_one.trans ht.1
  exact ⟨lt_of_not_ge fun h ↦ ht.1.not_ge ((safe_iff ht0.le).mp h), ht0⟩

end

end Counterexamples.VectorTrigger
