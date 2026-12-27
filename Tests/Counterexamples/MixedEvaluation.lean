module

import ILeanSafeAutonomyCBF.EventDriven.Error
import ILeanSafeAutonomyCBF.EventDriven.HighChain
import ILeanSafeAutonomyCBF.EventDriven.HighRow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 148. Cancellation at one state need not hold at two

Both systems have the same coordinate and output orders. The state where the
output differential is evaluated and the state where the model input field
is evaluated nevertheless drift apart on an actual synchronized hold.
The example tests a cancellation step, not safety of the full controller.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven

namespace Counterexamples.MixedEvaluation

noncomputable section

abbrev State := ℝ × ℝ

/-- The offset c is one half for the plant and zero for the model. -/
def S (c : ℝ) : ControlAffineSystem State ℝ where
  f z := (z.2, c)
  g z := (ContinuousLinearMap.id ℝ ℝ).smulRight (-2 * z.2, 1)
  inputs := Icc (-1) 1
  closed_inputs := isClosed_Icc
  drift_lip := (LipschitzWith.prod_snd.prodMk (LipschitzWith.const _)).locallyLipschitz
  gain_lip := by
    have h : ContDiff ℝ 1 (fun z : State ↦ (-2 * z.2, (1 : ℝ))) := by fun_prop
    let L := ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ State (ContinuousLinearMap.id ℝ ℝ)
    exact (L.contDiff.comp h).locallyLipschitz

abbrev plant := S (1 / 2)
abbrev model := S 0

def D : Set State := {z | 0 < z.2}

def coord : Bool → State →L[ℝ] ℝ
  | false => ContinuousLinearMap.fst ℝ ℝ ℝ
  | true => ContinuousLinearMap.snd ℝ ℝ ℝ

def b (z : State) : ℝ := z.1 + z.2 ^ 2

theorem field_eq (c : ℝ) (z : State) (u : ℝ) :
    field (S c) z u = ((1 - 2 * u) * z.2, u + c) := by
  apply Prod.ext
  · change z.2 + u * (-2 * z.2) = (1 - 2 * u) * z.2
    ring
  · change c + u * 1 = u + c
    ring

theorem coord_degree (c : ℝ) (i : Bool) : (S c).HasRelativeDegreeOn (coord i) D 1 := by
  refine hasRelativeDegreeOn_one_iff.mpr
    ⟨⟨(0, 1), by change (0 : ℝ) < 1; exact one_pos⟩, fun _ _ ↦ (coord i).differentiableAt, ?_⟩
  intro z hz h
  rw [lieG, (coord i).hasFDerivAt.fderiv] at h
  have hu := DFunLike.congr_fun h 1
  cases i
  · change 1 * (-2 * z.2) = 0 at hu
    change 0 < z.2 at hz
    linarith
  · change (1 : ℝ) * 1 = 0 at hu
    norm_num at hu

theorem coordinates :
    CoordinatesMatch (field plant) model coord D D (fun _ ↦ 1) := by
  refine ⟨⟨inferInstance, inferInstance, ⟨?_, ?_⟩,
    fun i ↦ hasInputDegreeOn_field_iff.mpr (coord_degree _ i)⟩, coord_degree _⟩
  · intro z w h
    exact Prod.ext (congrFun h false) (congrFun h true)
  · intro f
    refine ⟨(f false, f true), ?_⟩
    funext i
    cases i <;> rfl

theorem db (z v : State) : fderiv ℝ b z v = v.1 + 2 * z.2 * v.2 := by
  erw [((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).add (hasFDerivAt_snd.pow 2)).fderiv]
  simp

theorem same (c : ℝ) (z : State) : (S c).lieG b z = 0 := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  rw [lieG, ContinuousLinearMap.comp_apply, db]
  change u * (-2 * z.2) + 2 * z.2 * (u * 1) = 0
  ring

theorem drift (c : ℝ) : (S c).lieF b = fun z ↦ (1 + 2 * c) * z.2 := by
  funext z
  rw [lieF, db]
  change z.2 + 2 * z.2 * c = (1 + 2 * c) * z.2
  ring

theorem second (c : ℝ) (z : State) (u : ℝ) :
    rate (field (S c)) ((S c).lieF b) z u = (1 + 2 * c) * (u + c) := by
  rw [rate, drift, field_eq]
  erw [((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).const_mul (1 + 2 * c)).fderiv]
  rfl

theorem degree (c : ℝ) (hc : 0 ≤ c) : (S c).HasRelativeDegreeOn b univ 2 := by
  refine ⟨univ_nonempty, by decide, ?_, ?_, ?_⟩
  · intro i hi z _
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact differentiableAt_fst.add (differentiableAt_snd.pow 2)
    · change DifferentiableAt ℝ ((S c).lieF b) z
      rw [drift]
      exact differentiableAt_snd.const_mul _
  · intro i hi z _
    obtain rfl : i = 0 := by omega
    exact same c z
  · intro z _ h
    change (S c).lieG ((S c).lieF b) z = 0 at h
    rw [lieG, drift] at h
    erw [((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).const_mul (1 + 2 * c)).fderiv] at h
    have hu := DFunLike.congr_fun h 1
    change (1 + 2 * c) * (1 * 1) = 0 at hu
    linarith

theorem matched : MatchesOutput (field plant) model b univ univ 2 :=
  ⟨hasInputDegreeOn_field_iff.mpr (degree _ (by norm_num)), degree _ le_rfl⟩

def x (t : ℝ) : State := (0, 1 + t)
def y (t : ℝ) : State := (0, 1 + t / 2)

theorem initial : x 0 = (0, 1) ∧ y 0 = (0, 1) := by norm_num [x, y]

theorem dx (t : ℝ) : HasDerivAt x (field plant (x t) (1 / 2)) t := by
  rw [field_eq]
  norm_num
  exact (hasDerivAt_const t (0 : ℝ)).prodMk ((hasDerivAt_id' t).const_add 1)

theorem dy (t : ℝ) : HasDerivAt y (field model (y t) (1 / 2)) t := by
  rw [field_eq]
  norm_num
  exact (hasDerivAt_const t (0 : ℝ)).prodMk (((hasDerivAt_id' t).div_const 2).const_add 1)

theorem joint_run :
    IsJointRunOn (field plant) model (fun _ ↦ 1 / 2) x y (Ici 0) :=
  ⟨fun _ _ ↦ by change (1 / 2 : ℝ) ∈ Icc (-1) 1; norm_num,
    fun t _ ↦ (dx t).hasDerivWithinAt, fun t _ ↦ (dy t).hasDerivWithinAt⟩

theorem domain (t : ℝ) (ht : 0 ≤ t) : x t ∈ D ∧ y t ∈ D := by
  change 0 < 1 + t ∧ 0 < 1 + t / 2
  constructor <;> linarith

theorem rates (t : ℝ) :
    deriv (b ∘ x) t = 2 * (1 + t) ∧ deriv (b ∘ y) t = 1 + t / 2 := by
  have hb (z) : DifferentiableAt ℝ b z := differentiableAt_fst.add (differentiableAt_snd.pow 2)
  rw [((hb _).hasFDerivAt.comp_hasDerivAt t (dx t)).deriv,
    ((hb _).hasFDerivAt.comp_hasDerivAt t (dy t)).deriv, db, db, field_eq, field_eq]
  norm_num [x, y]
  ring

theorem accelerations (t : ℝ) :
    deriv (deriv (b ∘ x)) t = 2 ∧ deriv (deriv (b ∘ y)) t = 1 / 2 := by
  have h₁ : deriv (b ∘ x) = fun q ↦ 2 * (1 + q) := funext fun q ↦ (rates q).1
  have h₂ : deriv (b ∘ y) = fun q ↦ 1 + q / 2 := funext fun q ↦ (rates q).2
  rw [h₁, h₂, (((hasDerivAt_id' t).const_add 1).const_mul 2).deriv,
    (((hasDerivAt_id' t).div_const 2).const_add 1).deriv]
  norm_num

theorem safe_chain (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ b (x t) ∧ 0 ≤ deriv (b ∘ x) t + b (x t) ∧
    0 ≤ b (y t) ∧ 0 ≤ deriv (b ∘ y) t + b (y t) := by
  rw [(rates t).1, (rates t).2]
  simp only [b, x, y, zero_add]
  exact ⟨sq_nonneg _, add_nonneg (by linarith) (sq_nonneg _),
    sq_nonneg _, add_nonneg (by linarith) (sq_nonneg _)⟩

theorem errors (t : ℝ) :
    stateError x y t = (0, t / 2) ∧ deriv (stateError x y) t = (0, 1 / 2) ∧
    deriv (deriv (stateError x y)) t = 0 := by
  have h₁ : stateError x y = fun q ↦ (0, q / 2) := by
    funext q
    apply Prod.ext <;> simp [stateError, x, y]
    ring
  have h₂ : deriv (stateError x y) = fun _ ↦ (0, 1 / 2) := by
    rw [h₁]
    funext q
    have hd : HasDerivAt (fun s : ℝ ↦ ((0 : ℝ), s / 2)) (0, 1 / 2) q :=
      (hasDerivAt_const q (0 : ℝ)).prodMk ((hasDerivAt_id' q).div_const 2)
    exact hd.deriv
  rw [h₂, h₁]
  simp

def Inside (t : ℝ) : Prop :=
  (∀ i, |coord i (stateError x y t)| < 1) ∧
  (∀ i, |coord i (deriv (stateError x y) t)| < 1) ∧
  (∀ i, |coord i (deriv (deriv (stateError x y)) t)| < 1) ∧
  ∀ i, |coord i (y t - y 0)| < 1

theorem inside (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Inside t := by
  have h : |t / 2| < 1 := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  unfold Inside
  rw [(errors t).2.2, (errors t).2.1, (errors t).1]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals rintro (_ | _) <;> norm_num [coord, y, h]

/-- The unit input direction is evaluated at the model state, while Db is
evaluated at the reconstructed true state. -/
theorem mixed (t u : ℝ) : fderiv ℝ b (x t) (model.g (y t) u) = t * u := by
  rw [db]
  change u * (-2 * (1 + t / 2)) + 2 * (1 + t) * (u * 1) = t * u
  ring

/-- The velocity error depends on the command when both fields are evaluated
at the same pair of states. Its input term cancels exactly the mixed term. -/
theorem cancellation (t u : ℝ) :
    fderiv ℝ b (x t) (errorRate (field plant) model (x t) (y t) u) =
      1 + 3 * t / 2 - t * u ∧
    fderiv ℝ b (x t) (model.g (y t) u) +
      fderiv ℝ b (x t) (errorRate (field plant) model (x t) (y t) u) =
      1 + 3 * t / 2 := by
  rw [mixed, db, errorRate, field_eq, field_eq]
  simp only [Prod.fst_sub, Prod.snd_sub, x, y]
  constructor <;> ring

/-- The mixed coefficient is nonzero even in the strict interior of the
monitoring boxes. The actual physical and model traces both stay safe. -/
theorem counterexample148 :
    CoordinatesMatch (field plant) model coord D D (fun _ ↦ 1) ∧
    MatchesOutput (field plant) model b univ univ 2 ∧
    (∀ z, plant.lieG b z = 0 ∧ model.lieG b z = 0) ∧
    x 0 = (0, 1) ∧ y 0 = (0, 1) ∧
    IsJointRunOn (field plant) model (fun _ ↦ 1 / 2) x y (Ici 0) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, x t ∈ D ∧ y t ∈ D ∧ Inside t ∧
      0 ≤ b (x t) ∧ 0 ≤ deriv (b ∘ x) t + b (x t) ∧
      0 ≤ b (y t) ∧ 0 ≤ deriv (b ∘ y) t + b (y t)) ∧
    (∀ t, fderiv ℝ b (x t) (model.g (y t) 1) = t) ∧
    fderiv ℝ b (x 1) (model.g (y 1) (1 / 2)) ≠ 0 := by
  refine ⟨coordinates, matched, fun z ↦ ⟨same _ z, same _ z⟩, initial.1, initial.2, joint_run,
    fun t ht ↦ ⟨(domain t ht.1).1, (domain t ht.1).2, inside t ht, safe_chain t ht.1⟩,
    fun t ↦ by rw [mixed, mul_one], ?_⟩
  rw [mixed]
  norm_num

/-! The same mismatch in the second-order lifted representation. -/

abbrev J := Jet State 2

def modelPart : J →L[ℝ] State := ContinuousLinearMap.fst ℝ _ _

def slot (i : Fin 2) : J →L[ℝ] State :=
  (ContinuousLinearMap.proj i : (Fin 2 → State) →L[ℝ] State).comp (ContinuousLinearMap.snd ℝ _ _)

def total : J →L[ℝ] State := modelPart + slot 0

def lower (z : J) := b (total z)

def upper (z : J) :=
  z.1.2 + (z.2 1).1 + 2 * (total z).2 * (z.2 1).2 + lower z

def P : HighData State ℝ Bool Unit 2 where
  A := model
  b := b
  α _ := id
  dir _ := 1
  c := coord
  X := univ
  center := y 0
  w _ := 1
  v _ _ := 1
  s _ := 1
  level i := if i = 0 then lower else upper

def snapshot (t : ℝ) := jetAt 2 x y univ t

theorem true_state (t : ℝ) : total (snapshot t) = x t := by
  change y t + iteratedDerivWithin 0 (stateError x y) univ t = x t
  rw [iteratedDerivWithin_zero, add_stateError]

theorem rate_slot (t : ℝ) : (snapshot t).2 1 = (0, 1 / 2) := by
  change iteratedDerivWithin 1 (stateError x y) univ t = _
  rw [iteratedDerivWithin_one, derivWithin_univ, (errors t).2.1]

theorem smooth_b (z : State) : DifferentiableAt ℝ b z :=
  differentiableAt_fst.add (differentiableAt_snd.pow 2)

theorem lower_grad (z h : J) : fderiv ℝ lower z h = fderiv ℝ b (total z) (total h) :=
  DFunLike.congr_fun ((smooth_b _).hasFDerivAt.comp z total.hasFDerivAt).fderiv h

/-- These are exactly the levels of the drift-only tower through order one. -/
theorem drift_level (z : J) : P.level 1 z = P.tower 1 z := by
  change upper z = fderiv ℝ lower z (P.driftVec z) + lower z
  rw [lower_grad, db]
  change upper z = z.1.2 + (z.2 1).1 + 2 * (total z).2 * (0 + (z.2 1).2) + lower z
  rw [zero_add]
  rfl

/-- Dropping the mixed input contribution loses t/2 on this actual hold. -/
theorem lower_gap (t : ℝ) :
    deriv (b ∘ x) t + b (x t) - P.level 1 (snapshot t) = t / 2 := by
  change _ - upper (snapshot t) = _
  rw [(rates t).1, upper, lower, rate_slot, true_state]
  change 2 * (1 + t) + b (x t) - (1 + t / 2 + 0 + 2 * (1 + t) * (1 / 2) + b (x t)) = _
  ring

theorem upper_grad (z h : J) :
    fderiv ℝ upper z h =
      h.1.2 + (h.2 1).1 + (2 * (total z).2 * (h.2 1).2 +
        (z.2 1).2 * (2 * (total h).2)) + fderiv ℝ b (total z) (total h) := by
  let Y := (coord true).comp modelPart
  let X := (coord false).comp (slot 1)
  let V := (coord true).comp total
  let W := (coord true).comp (slot 1)
  have hd := ((Y.hasFDerivAt.add X.hasFDerivAt).add
    ((V.hasFDerivAt.const_mul 2).mul W.hasFDerivAt)).add
      ((smooth_b _).hasFDerivAt.comp z total.hasFDerivAt)
  exact DFunLike.congr_fun hd.fderiv h

/-- The translated frozen output has drift y₂, so its leading column is 1. -/
theorem frozen (p : J × State) : P.frozenCol () p = 1 := by
  have hf : model.lieF (fun q ↦ b (q + errorZero p.1)) = Prod.snd := by
    funext q
    have hd := (smooth_b _).hasFDerivAt.comp q
      ((hasFDerivAt_id (𝕜 := ℝ) q).add_const (errorZero p.1))
    erw [lieF, hd.fderiv, ContinuousLinearMap.comp_apply, db]
    change q.2 + 2 * _ * 0 = q.2
    ring
  change model.lieG (model.lieF (fun q ↦ b (q + errorZero p.1))) p.1.1 1 = 1
  rw [hf, lieG, fderiv_snd]
  change (1 : ℝ) * 1 = 1
  ring

/-- The augmented column differentiates the whole upper level. It cannot
be replaced by the frozen column, even at a synchronized initial state. -/
theorem lifted (t : ℝ) : P.col () (snapshot t, 0) = 2 + t := by
  change fderiv ℝ upper (snapshot t) (P.inputVec (snapshot t) 1) = _
  rw [upper_grad, rate_slot, true_state]
  have hinput : total (P.inputVec (snapshot t) 1) = model.g (y t) 1 := add_zero _
  rw [hinput, mixed]
  change 1 * 1 + 0 + (2 * _ * 0 + 1 / 2 * (2 * (1 * 1))) + t * 1 = _
  ring

theorem physical_col (t : ℝ) : plant.lieG (plant.lieF b) (x t) 1 = 2 := by
  rw [lieG, drift]
  erw [((hasFDerivAt_snd (𝕜 := ℝ) (p := x t)).const_mul (1 + 2 * (1 / 2))).fderiv]
  change (1 + 2 * (1 / 2 : ℝ)) * (1 * 1) = 2
  norm_num

/-- The same error data are obtained by differentiating inside a segment. -/
theorem snapshot_within {t : ℝ} {T : Set ℝ} (hu : UniqueDiffWithinAt ℝ T t) :
    jetAt 2 x y T t = snapshot t := by
  refine Prod.ext rfl ?_
  funext i
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · simp [jetAt, snapshot]
  · have hd : HasDerivAt (stateError x y) _ t := (dx t).sub (dy t)
    change iteratedDerivWithin 1 (stateError x y) T t =
      iteratedDerivWithin 1 (stateError x y) univ t
    rw [iteratedDerivWithin_one, hd.hasDerivWithinAt.derivWithin hu,
      iteratedDerivWithin_one, derivWithin_univ, hd.deriv]

theorem in_search {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (snapshot t, 0) ∈ P.points := by
  obtain ⟨he, hv, _, hs⟩ := inside t ht
  refine ⟨mem_modelBox_iff.mpr ⟨mem_univ _, fun i ↦ (hs i).le⟩, ?_, ?_, ?_, ?_⟩
  · intro i
    change |coord i (errorZero (jetAt 2 x y univ t))| ≤ 1
    rw [errorZero_jetAt (by decide : 0 < 2)]
    exact (he i).le
  · intro k hk i
    obtain rfl : k = 1 := by omega
    change |coord i ((snapshot t).2 1)| ≤ 1
    rw [rate_slot, ← (errors t).2.1]
    exact (hv i).le
  · intro i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · change 0 ≤ b (total (snapshot t))
      rw [true_state]
      exact (safe_chain t ht.1).1
    · change 0 ≤ P.level 1 (snapshot t)
      have hg := lower_gap t
      rw [(rates t).1] at hg
      linarith [(safe_chain t ht.1).1, ht.1]
  · intro i
    change |coord i 0| ≤ 1
    simp

/-- A different highest derivative cannot repair the missing lower term. -/
theorem inconsistent {t : ℝ} (ht : 0 < t) (d : State) :
    ¬ P.Consistent (snapshot t) (1 / 2) d := by
  intro h
  have hlo := h.lower 0 (by decide)
  have hd := drift_level (snapshot t)
  change P.level 1 (snapshot t) =
    fderiv ℝ lower (snapshot t) (P.velocity (snapshot t) (1 / 2) d) + lower (snapshot t) at hlo
  change P.level 1 (snapshot t) =
    fderiv ℝ lower (snapshot t) (P.driftVec (snapshot t)) + lower (snapshot t) at hd
  have hi : fderiv ℝ lower (snapshot t) (P.inputVec (snapshot t) (1 / 2)) = t * (1 / 2) := by
    rw [lower_grad, true_state]
    have hinput : total (P.inputVec (snapshot t) (1 / 2)) = model.g (y t) (1 / 2) := add_zero _
    rw [hinput, mixed]
  have hz : fderiv ℝ lower (snapshot t) (injectLast State 2 d) = 0 := by
    rw [lower_grad, show total (injectLast State 2 d) = 0 from zero_add _, map_zero]
  rw [HighData.velocity, map_add, map_add, hi, hz] at hlo
  linarith

/-- At t=1 the frozen, physical and lifted columns are 1, 2 and 3.
The observed jet is in the search domain, but violates the lower recursion. -/
theorem column_mismatch :
    (snapshot 1, 0) ∈ P.points ∧ P.frozenCol () (snapshot 1, 0) = 1 ∧
      plant.lieG (plant.lieF b) (x 1) 1 = 2 ∧ P.col () (snapshot 1, 0) = 3 ∧
      ∀ d, ¬ P.Consistent (snapshot 1) (1 / 2) d :=
  ⟨in_search ⟨zero_le_one, le_rfl⟩, frozen _, physical_col _, by norm_num [lifted],
    inconsistent one_pos⟩

end

end Counterexamples.MixedEvaluation
