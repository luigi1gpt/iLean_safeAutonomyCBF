module

import ILeanSafeAutonomyCBF.Feasibility.Barrier
import ILeanSafeAutonomyCBF.HOCBF.InitialGains
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 62: selecting an arbitrary input from (4.16)

On the actual orbit all actuator and candidate inequalities hold, and x stays
strictly positive. At t = 1/4 the original safety row admits no actuator input.
This tests sufficiency of enforcing the candidate row alone, without assuming
a certificate for the original safety row relative to the bounded input set.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

namespace Counterexamples.Candidate

noncomputable section

abbrev State := ℝ × ℝ

def S : ControlAffineSystem State ℝ where
  f z := (2 * z.2 - 3, 1)
  g _ := -ContinuousLinearMap.inl ℝ ℝ ℝ
  inputs := Icc (-1) 1
  closed_inputs := isClosed_Icc
  drift_lip := ((((lipschitzWith_smul (β := ℝ) (2 : ℝ)).comp LipschitzWith.prod_snd).sub
    (LipschitzWith.const 3)).prodMk (LipschitzWith.const 1)).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def X : Set State := {z | 0 ≤ z.2}

def b : State → ℝ := Prod.fst

def level (k : ℝ) (z : State) : ℝ := z.1 + k * z.2 - 2

def φ := level 4

def αf (s : ℝ) := 2 * s

def initial : State := (2, 0)

theorem drift (k : ℝ) (z : State) : S.lieF (level k) z = 2 * z.2 - 3 + k := by
  have hd := ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).add
    (hasFDerivAt_snd.const_mul k)).sub_const 2
  unfold lieF level
  erw [hd.fderiv]
  simp [S]

theorem input (k : ℝ) (z : State) :
    S.lieG (level k) z = -ContinuousLinearMap.id ℝ ℝ := by
  have hd := ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).add
    (hasFDerivAt_snd.const_mul k)).sub_const 2
  unfold lieG level
  erw [hd.fderiv]
  ext
  simp [S]

theorem input_b (z : State) : S.lieG b z = -ContinuousLinearMap.id ℝ ℝ := by
  ext
  simp [lieG, b, S, fderiv_fst]

theorem degree_b : S.HasRelativeDegreeOn b X 1 := by
  refine hasRelativeDegreeOn_one_iff.mpr
    ⟨⟨initial, show (0 : ℝ) ≤ 0 from le_rfl⟩, fun _ _ ↦ differentiableAt_fst, ?_⟩
  intro z _ h
  have h' := DFunLike.congr_fun h 1
  simp [input_b] at h'

theorem degree (k : ℝ) : S.HasRelativeDegreeOn (level k) X 1 := by
  refine hasRelativeDegreeOn_one_iff.mpr ⟨⟨initial, show (0 : ℝ) ≤ 0 from le_rfl⟩, ?_, ?_⟩
  · intro z _
    exact ((hasFDerivAt_fst.add (hasFDerivAt_snd.const_mul k)).sub_const 2).differentiableAt
  · intro z _ h
    have h' := DFunLike.congr_fun h 1
    simp [input] at h'

theorem safety_row (z : State) (u : ℝ) :
    S.cbfValue b id z u = 2 * z.2 - 3 - u + z.1 := by
  rw [cbfValue, input_b]
  simp [b, lieF, fderiv_fst, S, sub_eq_add_neg]

theorem candidate_row (z : State) (u : ℝ) :
    S.cbfValue φ id z u = 2 * z.2 + 1 - u + φ z := by
  simp only [cbfValue, φ, drift, input, id_eq, neg_apply, ContinuousLinearMap.id_apply]
  ring

theorem corner : S.IsFeasibilityCorner b X (-1) := by
  refine ⟨⟨le_rfl, neg_one_lt_zero.le.trans zero_le_one⟩, fun z _ u hu ↦ ?_⟩
  rw [input_b]
  exact neg_le_neg hu.1

theorem barrier : S.feasibilityBarrier b id (-1) = level 2 := by
  funext z
  rw [feasibilityBarrier, safety_row, level]
  ring

theorem residual (z : State) (u : ℝ) :
    φ z = S.feasibilityResidual b id (-1) αf z u := by
  rw [feasibilityResidual, barrier, safety_row, cbfValue, drift, input]
  simp only [φ, level, αf, neg_apply, ContinuousLinearMap.id_apply]
  ring

theorem candidate : S.IsCandidateOn b id (-1) αf X (fun z _ ↦ φ z) :=
  ⟨fun z _ ↦ residual z, Or.inr ⟨φ, rfl, degree 4⟩⟩

theorem gains : IsClassKFor id b ∧ IsClassKFor αf (S.feasibilityBarrier b id (-1)) ∧
    IsClassKFor id φ := by
  have h : ClassKOn id (Ici 0) :=
    ⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩, fun _ _ _ _ h ↦ h, rfl⟩
  exact ⟨Or.inr h, Or.inr (classKOn_linearGain (by norm_num : (0 : ℝ) < 2) _), Or.inr h⟩

theorem alignment (z : State) (hz : z ∈ X) :
    0 ≤ S.lieF φ z ∧ S.lieG φ z = (1 : ℝ) • S.lieG b z := by
  change 0 ≤ z.2 at hz
  rw [φ, drift, input, input_b, one_smul]
  exact ⟨by linarith, rfl⟩

def signal (t : ℝ) := -1 + min (3 * t) (3 / 4)

def controller (w : ℝ × State) : ℝ := signal w.1

theorem regular : LocallyLipschitz controller :=
  ((LipschitzWith.const (-1 : ℝ)).add
    (((lipschitzWith_smul (β := ℝ) (3 : ℝ)).comp LipschitzWith.prod_fst).min_const
      (3 / 4))).locallyLipschitz

theorem bounds {t : ℝ} (ht : 0 ≤ t) : signal t ∈ S.inputs ∧ signal t ≤ 0 := by
  have hn : 0 ≤ min (3 * t) (3 / 4) := le_min (by linarith) (by norm_num)
  have hm : min (3 * t) (3 / 4) ≤ (3 / 4 : ℝ) := min_le_right _ _
  change (-1 ≤ signal t ∧ signal t ≤ 1) ∧ signal t ≤ 0
  unfold signal
  exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

def early (t : ℝ) := 2 - 2 * t - t * t / 2

def late (t : ℝ) := 67 / 32 - 11 / 4 * t + t * t

def pos (t : ℝ) := if t ≤ 1 / 4 then early t else late t

def path (t : ℝ) : State := (pos t, t)

theorem pos_left {t : ℝ} (ht : t ≤ 1 / 4) : pos t = early t := ite_eq_left ht

theorem pos_right {t : ℝ} (ht : 1 / 4 ≤ t) : pos t = late t := by
  rcases ht.eq_or_lt with rfl | h
  · norm_num [pos, early, late]
  · exact ite_eq_right h.not_ge

theorem velocity (t : ℝ) : HasDerivAt pos (2 * t - 3 - signal t) t := by
  have hi := hasDerivAt_id' t
  have hleft (ht : t ≤ 1 / 4) :
      HasDerivWithinAt pos (2 * t - 3 - signal t) (Iic (1 / 4)) t := by
    have hd : HasDerivAt early (2 * t - 3 - signal t) t := by
      convert! (((hi.const_mul 2).const_sub 2).sub ((hi.mul hi).div_const 2)) using 1
      rw [signal, min_eq_left (by linarith : 3 * t ≤ 3 / 4)]
      ring
    exact hd.hasDerivWithinAt.congr_of_mem (fun _ hs ↦ pos_left hs) ht
  have hright (ht : 1 / 4 ≤ t) :
      HasDerivWithinAt pos (2 * t - 3 - signal t) (Ici (1 / 4)) t := by
    have hd : HasDerivAt late (2 * t - 3 - signal t) t := by
      convert! (((hi.const_mul (11 / 4)).const_sub (67 / 32)).add (hi.mul hi)) using 1
      rw [signal, min_eq_right (by linarith : 3 / 4 ≤ 3 * t)]
      ring
    exact hd.hasDerivWithinAt.congr_of_mem (fun _ hs ↦ pos_right hs) ht
  rcases lt_trichotomy t (1 / 4) with ht | ht | ht
  · exact (hleft ht.le).hasDerivAt (Iic_mem_nhds ht)
  · have h := (hleft ht.le).union (hright ht.ge)
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at h
  · exact (hright ht.le).hasDerivAt (Ici_mem_nhds ht)

theorem dynamics (w : ℝ × State) (k : ℝ × State → ℝ) :
    S.closedLoop k w = (2 * w.2.2 - 3 - k w, 1) := by
  simp [closedLoop, S, sub_eq_add_neg]

theorem solution : IsSolution (S.closedLoop controller) path := by
  intro t _
  rw [dynamics]
  exact ((velocity t).prodMk (hasDerivAt_id' t)).hasDerivWithinAt

theorem levels {t : ℝ} (ht : 0 ≤ t) : 0 < b (path t) ∧ 0 ≤ φ (path t) := by
  change 0 < pos t ∧ 0 ≤ pos t + 4 * t - 2
  rcases le_total t (1 / 4) with h | h
  · rw [pos_left h, early]
    have := mul_le_mul_of_nonneg_left h ht
    constructor <;> linarith
  · rw [pos_right h, late]
    constructor
    · nlinarith [sq_nonneg (t - 11 / 8)]
    · nlinarith [sq_nonneg t]

theorem admissible {t : ℝ} (ht : 0 ≤ t) : signal t ∈ S.safeInputs φ id (path t) := by
  obtain ⟨hu, hn⟩ := bounds ht
  refine ⟨hu, ?_⟩
  rw [candidate_row]
  exact add_nonneg (by change 0 ≤ 2 * t + 1 - signal t; linarith) (levels ht).2

theorem lost : ¬ (S.safeInputs b id (path (1 / 4))).Nonempty := by
  rintro ⟨u, hu, hc⟩
  rw [safety_row] at hc
  change -1 ≤ u ∧ u ≤ 1 at hu
  norm_num [path, pos, early] at hc
  linarith [hu.1]

theorem start : path 0 = initial ∧ φ initial = 0 ∧
    S.feasibilityBarrier b id (-1) initial = 0 ∧
    signal 0 ∈ S.safeInputs b id initial ∧
    signal 0 ∈ S.safeInputs (S.feasibilityBarrier b id (-1)) αf initial ∧
    signal 0 ∈ S.safeInputs φ id initial := by
  have h : path 0 = initial := by norm_num [path, pos, early, initial]
  refine ⟨h, by norm_num [φ, level, initial], by rw [barrier]; norm_num [level, initial],
    ⟨(bounds le_rfl).1, ?_⟩, ⟨(bounds le_rfl).1, ?_⟩, h ▸ admissible le_rfl⟩
  · norm_num [safety_row, initial, signal]
  · rw [barrier, cbfValue, drift, input]
    norm_num [level, αf, initial, signal]

theorem margin : S.feasibilityBarrier b id (-1) (path (1 / 4)) = -1 / 32 := by
  rw [barrier]
  norm_num [level, path, pos, early]

/-- Theorem 4.3 tested as a claim about *every* actuator-admissible
controller satisfying (4.16) all along its trajectory. Even the initial
value of this controller belongs to all three rows. -/
theorem counterexample62 :
    S.HasRelativeDegreeOn b X 1 ∧ S.HasRelativeDegreeOn (S.feasibilityBarrier b id (-1)) X 1 ∧
    S.IsFeasibilityCorner b X (-1) ∧ S.IsCandidateOn b id (-1) αf X (fun z _ ↦ φ z) ∧
    IsClassKFor id b ∧ IsClassKFor αf (S.feasibilityBarrier b id (-1)) ∧ IsClassKFor id φ ∧
    (0 : ℝ) ∈ S.inputs ∧
    (∃ γ : ℝ, 0 < γ ∧ ∀ z ∈ X, 0 ≤ S.lieF φ z ∧ S.lieG φ z = γ • S.lieG b z) ∧
    path 0 = initial ∧ φ initial = 0 ∧ S.feasibilityBarrier b id (-1) initial = 0 ∧
    signal 0 ∈ S.safeInputs b id initial ∧
    signal 0 ∈ S.safeInputs (S.feasibilityBarrier b id (-1)) αf initial ∧
    LocallyLipschitz controller ∧ IsSolution (S.closedLoop controller) path ∧
    (∀ t ≥ 0, path t ∈ X ∧ 0 < b (path t) ∧ 0 ≤ φ (path t) ∧
      controller (t, path t) ∈ S.safeInputs φ id (path t)) ∧
    S.feasibilityBarrier b id (-1) (path (1 / 4)) = -1 / 32 ∧
    ¬ (S.safeInputs b id (path (1 / 4))).Nonempty := by
  obtain ⟨hp, hφ, hf, hu, hfu, _⟩ := start
  obtain ⟨hk, hkf, hku⟩ := gains
  exact ⟨degree_b, by rw [barrier]; exact degree 2, corner, candidate, hk, hkf, hku,
    ⟨neg_one_lt_zero.le, zero_le_one⟩, ⟨1, one_pos, alignment⟩,
    hp, hφ, hf, hu, hfu, regular, solution, fun t ht ↦
      ⟨ht, (levels ht).1, (levels ht).2, admissible ht⟩, margin, lost⟩

/-- Starting at the same state, the constant common input −1 works. -/
def other (t : ℝ) : State := (2 - 2 * t + t * t, t)

theorem common :
    other 0 = initial ∧ IsSolution (S.closedLoop (fun _ ↦ -1)) other ∧
    ∀ t ≥ 0, (other t) ∈ X ∧ 0 < b (other t) ∧
      (-1 : ℝ) ∈ S.safeInputs b id (other t) ∧
      (-1 : ℝ) ∈ S.safeInputs (S.feasibilityBarrier b id (-1)) αf (other t) ∧
      (-1 : ℝ) ∈ S.safeInputs φ id (other t) := by
  refine ⟨by norm_num [other, initial], ?_, ?_⟩
  · intro t _
    rw [dynamics]
    have hi := hasDerivAt_id' t
    have hp : HasDerivAt (fun s : ℝ ↦ 2 - 2 * s + s * s) (2 * t - 3 - -1) t := by
      convert! (((hi.const_mul 2).const_sub 2).add (hi.mul hi)) using 1
      ring
    exact (hp.prodMk hi).hasDerivWithinAt
  · intro t ht
    refine ⟨ht, ?_, ⟨corner.1, ?_⟩, ⟨corner.1, ?_⟩, ⟨corner.1, ?_⟩⟩
    · change 0 < 2 - 2 * t + t * t
      nlinarith [sq_nonneg (t - 1)]
    · rw [safety_row]
      dsimp [other]
      nlinarith [sq_nonneg t]
    · rw [barrier, cbfValue, drift, input]
      simp only [level, αf, neg_apply, ContinuousLinearMap.id_apply, other]
      nlinarith [sq_nonneg t]
    · rw [candidate_row]
      dsimp [φ, level, other]
      nlinarith [sq_nonneg t]

end

end Counterexamples.Candidate
