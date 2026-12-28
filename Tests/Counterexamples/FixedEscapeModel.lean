module

import ILeanSafeAutonomyCBF.EventDriven.HighUniform
import ILeanSafeAutonomyCBF.EventDriven.HighSequence
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Fixed plant and exact event decision for counterexample 155

Use the Euclidean norm in the tracking cost. The position output has
relative degree two. The third component does not appear in either
constrained level but affects the CLF slack at every decision.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven

namespace Counterexamples.FixedEscape

noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev J := Jet E 2

def vec (p v r : ℝ) : E := WithLp.toLp 2 ![p, v, r]
def c (i : Fin 3) : E →L[ℝ] ℝ := EuclideanSpace.proj i
def box := InputBox.scalar 0 1
def center (r : ℝ) := vec 2 0 r

def sys : ControlAffineSystem E ℝ where
  f z := vec (z 1) 0 (z 2 ^ 2)
  g _ := (ContinuousLinearMap.id ℝ ℝ).smulRight (vec 0 1 1)
  inputs := box.inputs
  closed_inputs := box.isClosed_inputs
  drift_lip := by
    have h : ContDiff ℝ 1 (fun z : E ↦ vec (z 1) 0 (z 2 ^ 2)) := by
      apply (contDiff_piLp 2).mpr
      intro i
      fin_cases i
      · exact (c 1).contDiff
      · exact contDiff_const
      · exact (c 2).contDiff.pow 2
    exact h.locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

theorem field_eq (z : E) (u : ℝ) : field sys z u = vec (z 1) u (z 2 ^ 2 + u) := by
  ext i
  fin_cases i <;> simp [field, sys, vec]

theorem position : sys.lieF (c 0) = c 1 := by
  funext z
  rw [lieF, (c 0).hasFDerivAt.fderiv]
  rfl

theorem degree : sys.HasRelativeDegreeOn (c 0) univ 2 := by
  refine ⟨univ_nonempty, by decide, ?_, ?_, ?_⟩
  · intro i hi z _
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact (c 0).differentiableAt
    · change DifferentiableAt ℝ (sys.lieF (c 0)) z
      rw [position]
      exact (c 1).differentiableAt
  · intro i hi z _
    obtain rfl : i = 0 := by omega
    rw [iteratedLieF_zero, lieG, (c 0).hasFDerivAt.fderiv]
    apply ContinuousLinearMap.ext
    intro u
    change u * 0 = 0
    exact mul_zero _
  · intro z _ h
    change sys.lieG (sys.lieF (c 0)) z = 0 at h
    rw [position, lieG, (c 1).hasFDerivAt.fderiv] at h
    have h1 := DFunLike.congr_fun h 1
    change (1 : ℝ) * 1 = 0 at h1
    norm_num at h1

theorem matched : MatchesOutput (field sys) sys (c 0) univ univ 2 :=
  ⟨hasInputDegreeOn_field_iff.mpr degree, degree⟩

def order (i : Fin 3) : ℕ := if i = 0 then 2 else 1

theorem coordinates : CoordinatesMatch (field sys) sys c univ univ order := by
  have hd (i : Fin 3) : sys.HasRelativeDegreeOn (c i) univ (order i) := by
    by_cases hi : i = 0
    · subst i
      exact degree
    rw [order, ite_eq_right hi, hasRelativeDegreeOn_one_iff]
    refine ⟨univ_nonempty, fun z _ ↦ (c i).differentiableAt, ?_⟩
    intro z _ h
    rw [lieG, (c i).hasFDerivAt.fderiv] at h
    have h1 := DFunLike.congr_fun h 1
    fin_cases i
    · exact hi rfl
    · norm_num [sys, c, vec] at h1
    · norm_num [sys, c, vec] at h1
  refine ⟨⟨inferInstance, inferInstance, ⟨?_, ?_⟩,
    fun i ↦ hasInputDegreeOn_field_iff.mpr (hd i)⟩, hd⟩
  · intro x y h
    ext i
    exact congrFun h i
  · exact fun v ↦ ⟨WithLp.toLp 2 v, rfl⟩

def base (z : J) : ℝ := z.1 0 + z.2 0 0
def upper (z : J) : ℝ := z.1 1 + z.2 1 0 + base z

def P (r : ℝ) : HighData E ℝ (Fin 3) Unit 2 where
  A := sys
  b := c 0
  α _ := id
  dir _ := 1
  c := c
  X := univ
  center := center r
  w _ := 1 / 8
  v _ _ := 1 / 8
  s i := if i = 2 then 1 else 1 / 8
  level i := if i = 0 then base else upper

def R : Envelope Unit := ⟨0, 3 / 2, -(1 / 8), fun _ ↦ 1, fun _ ↦ 1⟩

def modelState : J →L[ℝ] E := ContinuousLinearMap.fst ℝ _ _
def slot (i : Fin 2) : J →L[ℝ] E :=
  (ContinuousLinearMap.proj i : (Fin 2 → E) →L[ℝ] E).comp (ContinuousLinearMap.snd ℝ _ _)
def baseMap : J →L[ℝ] ℝ := (c 0).comp modelState + (c 0).comp (slot 0)
def upperMap : J →L[ℝ] ℝ := (c 1).comp modelState + (c 0).comp (slot 1) + baseMap

theorem grad (r : ℝ) (z h : J) : (P r).grad z h = upper h := by
  change fderiv ℝ (⇑upperMap) z h = _
  rw [upperMap.hasFDerivAt.fderiv]
  rfl

theorem consistent (r : ℝ) (z : J) (u : ℝ) (d : E) : (P r).Consistent z u d := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact baseMap.differentiableAt
    · exact upperMap.differentiableAt
  · intro i hi
    obtain rfl : i = 0 := by omega
    change upper z = fderiv ℝ (⇑baseMap) z ((P r).velocity z u d) + base z
    rw [baseMap.hasFDerivAt.fderiv]
    change upper z = ((z.1 1 + u * 0 + 0) + (z.2 1 0 + 0 + 0)) + base z
    simp [upper]

theorem frozen (r : ℝ) (p : J × E) : (P r).drift p = 0 := by
  have hf : sys.lieF (fun z ↦ c 0 (z + errorZero p.1)) = c 1 := by
    funext z
    simp only [map_add]
    rw [lieF, ((c 0).hasFDerivAt.add_const _).fderiv]
    rfl
  change sys.lieF (sys.lieF (fun z ↦ c 0 (z + errorZero p.1))) p.1.1 = 0
  rw [hf, lieF, (c 1).hasFDerivAt.fderiv]
  rfl

theorem highest_term (r : ℝ) (p : J × E) : (P r).noise p = p.2 0 := by
  rw [HighData.noise, HighData.highest, ContinuousLinearMap.comp_apply, grad]
  change (0 : ℝ) + p.2 0 + (0 + 0) = _
  simp

theorem remainder_value (r : ℝ) (p : J × E) :
    (P r).remainder p = p.1.1 1 + p.1.2 1 0 := by
  rw [HighData.remainder, grad, frozen, sub_zero]
  change (0 : ℝ) + 0 + (p.1.1 1 + p.1.2 1 0) = _
  simp

theorem column (r : ℝ) (i : Unit) (p : J × E) : (P r).col i p = 1 := by
  rw [HighData.col, grad]
  change (1 : ℝ) * 1 + 0 + (1 * 0 + 0) = 1
  norm_num

def corner (r : ℝ) : J × E :=
  ((vec (15/8) (-(1/8)) r, fun _ ↦ vec (-(1/8)) 0 0), vec (-(1/8)) 0 0)

theorem corner_mem (r : ℝ) : corner r ∈ (P r).points := by
  refine ⟨⟨mem_univ _, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [P, c, center, vec, corner]
  · intro i
    fin_cases i <;> norm_num [P, c, vec, corner, errorZero]
  · intro k _ i
    fin_cases i <;> norm_num [P, c, vec, corner]
  · intro i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals norm_num [P, base, upper, corner, vec]
  · intro i
    fin_cases i <;> norm_num [P, c, vec, corner]

theorem exact_bounds (r : ℝ) : HighExact (P r) R (-(1 / 4)) := by
  refine ⟨⟨⟨_, corner_mem r, frozen _ _⟩, ?_⟩, ⟨⟨_, corner_mem r, ?_⟩, ?_⟩,
    ⟨⟨_, corner_mem r, highest_term _ _⟩, ?_⟩, ⟨⟨_, corner_mem r, ?_⟩, ?_⟩,
    fun i ↦ ⟨⟨_, corner_mem r, column _ i _⟩, ?_⟩,
    fun i ↦ ⟨⟨_, corner_mem r, column _ i _⟩, ?_⟩⟩
  · rintro _ ⟨q, _, rfl⟩
    exact (frozen _ q).ge
  · norm_num [HighData.comparison, R, P, base, upper, corner, vec]
  · rintro _ ⟨q, hq, rfl⟩
    have hp : 2 - 1 / 8 ≤ q.1.1 0 := (hq.1.2 0).1
    have he : -(1 / 8) ≤ q.1.2 0 0 := (abs_le.mp (hq.2.1 0)).1
    have hv : 0 - 1 / 8 ≤ q.1.1 1 := (hq.1.2 1).1
    have hd : -(1 / 8) ≤ q.1.2 1 0 := (abs_le.mp (hq.2.2.1 1 (by decide) 0)).1
    change 3 / 2 ≤ upper q.1
    unfold upper base
    linarith
  · rintro _ ⟨q, hq, rfl⟩
    rw [highest_term]
    exact (abs_le.mp (hq.2.2.2.2 0)).1
  · rw [remainder_value]
    norm_num [corner, vec]
  · rintro _ ⟨q, hq, rfl⟩
    rw [remainder_value]
    have hv : 0 - 1 / 8 ≤ q.1.1 1 := (hq.1.2 1).1
    have hd : -(1 / 8) ≤ q.1.2 1 0 := (abs_le.mp (hq.2.2.1 1 (by decide) 0)).1
    linarith
  · rintro _ ⟨q, _, rfl⟩
    exact (column _ i q).ge
  · rintro _ ⟨q, _, rfl⟩
    exact (column _ i q).le

theorem row (u : Unit → ℝ) :
    (R.withRemainder (-(1 / 4))).row u = u () + 9 / 8 := by
  simp [Envelope.withRemainder, R, Envelope.row, Robust.robustRow, Robust.signedTerm]
  ring

def Q (r : ℝ) := (exact_bounds r).program box rfl (center 0) zero_lt_one zero_lt_one

theorem physical (r : ℝ) (u : Unit → ℝ) : command (Q r).dir u = u () := by
  change command (fun _ : Unit ↦ (1 : ℝ)) u = _
  simp [command, smul_eq_mul]

theorem hard_iff (r : ℝ) (u : Unit → ℝ) : u ∈ (Q r).point.hard ↔ u () ∈ Icc (0 : ℝ) 1 := by
  change (command (Q r).dir u ∈ box.inputs ∧ 0 ≤ (R.withRemainder (-(1/4))).row u) ↔ _
  rw [physical, box, InputBox.mem_scalar, row]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, add_nonneg h.1 (by norm_num)⟩⟩

def slack (r : ℝ) := 2 * r ^ 3 + r ^ 2

theorem residual (r : ℝ) (u : Unit → ℝ) :
    (Q r).point.residual u = slack r + 2 * r * u () := by
  change sys.clfValue (fun z ↦ ‖z - center 0‖ ^ 2) 1 (center r) (command (Q r).dir u) = _
  have hd := ((hasFDerivAt_id (𝕜 := ℝ) (center r)).sub_const (center 0)).norm_sq
  simp only [id_eq] at hd
  rw [physical, clfValue, lieF, lieG, ContinuousLinearMap.comp_apply, hd.fderiv,
    EuclideanSpace.real_norm_sq_eq]
  simp [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_three,
    center, vec, sys, slack]
  ring

theorem cost (r : ℝ) (u : Unit → ℝ) (δ : ℝ) :
    (Q r).point.cost (u, δ) = u () ^ 2 + δ ^ 2 := by
  change ‖command (Q r).dir u‖ ^ 2 + 1 * δ ^ 2 = _
  rw [physical, Real.norm_eq_abs, sq_abs, one_mul]

theorem feasible (r : ℝ) : (Q r).point.Feasible (0, slack r) := by
  refine ⟨(hard_iff _ _).mpr ⟨le_rfl, zero_le_one⟩, ?_⟩
  change (Q r).point.residual 0 ≤ slack r
  rw [residual, Pi.zero_apply, mul_zero, add_zero]

theorem slack_bound {r : ℝ} (hr : 0 ≤ r) {u : Unit → ℝ} {δ : ℝ}
    (h : (Q r).point.Feasible (u, δ)) : 0 ≤ slack r ∧ slack r ≤ δ := by
  have hδ : (Q r).point.residual u ≤ δ := h.2
  rw [residual] at hδ
  exact ⟨by unfold slack; positivity, le_trans
    (le_add_of_nonneg_right (mul_nonneg (by positivity) ((hard_iff _ _).mp h.1).1)) hδ⟩

theorem optimum {r : ℝ} (hr : 0 ≤ r) : (Q r).point.IsOptimal (0, slack r) := by
  refine ⟨feasible r, ?_⟩
  rintro ⟨u, δ⟩ hu
  rw [cost, cost, Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), zero_add]
  obtain ⟨h, hδ⟩ := slack_bound hr hu
  exact le_trans (pow_le_pow_left₀ h hδ 2) (le_add_of_nonneg_left (sq_nonneg _))

theorem unique {r : ℝ} (hr : 0 ≤ r) (z : (Unit → ℝ) × ℝ) :
    (Q r).point.IsOptimal z ↔ z = (0, slack r) := by
  refine ⟨?_, fun h ↦ h.symm ▸ optimum hr⟩
  obtain ⟨u, δ⟩ := z
  intro h
  have hcost := h.2 _ (feasible r)
  rw [cost, cost, Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), zero_add] at hcost
  obtain ⟨hs, hδ⟩ := slack_bound hr h.1
  have hu : u () = 0 := by nlinarith [pow_le_pow_left₀ hs hδ 2]
  have he : δ = slack r := by nlinarith [sq_nonneg (δ - slack r)]
  exact Prod.ext (funext fun i ↦ by cases i; exact hu) he

end

end Counterexamples.FixedEscape
