module

import all Tests.Counterexamples.HalfOpenOCP
import ILeanSafeAutonomyCBF.Learning.CertifiedRegion
import ILeanSafeAutonomyCBF.Invariance.Interval
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Smooth inner scores for the half-open feasible set in counterexample 110

The score accepts only feasible starts. Its input coefficient vanishes at
the midpoint and the learned row excludes every input at the upper boundary.
The zero-input physical plan exits the accepted set on a closed interval.
No global solution past the pole is assumed.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.Learning SafeAutonomyCBF.ControlAffineSystem
open HalfOpenOCP

namespace ConservativeScore

noncomputable section

def H (a x : ℝ) := x * (a - x)

def C (a : ℝ) : StateClassifier ℝ Unit := ⟨fun _ ↦ H a, fun _ ↦ 1, fun _ _ ↦ id⟩

theorem smooth (a : ℝ) (n) : ContDiff ℝ n (H a) :=
  contDiff_id.mul (contDiff_const.sub contDiff_id)

variable {a : ℝ}

theorem accepted (ha : 0 < a) : (C a).accepted = Icc 0 a := by
  ext x
  constructor
  · intro hx
    have h : 0 ≤ x * (a - x) := hx ()
    rcases mul_nonneg_iff.mp h with hp | hn
    · exact ⟨hp.1, sub_nonneg.mp hp.2⟩
    · linarith [hn.1, hn.2]
  · intro hx _
    exact mul_nonneg hx.1 (sub_nonneg.mpr hx.2)

theorem sound (ha : a ∈ Ioo (0 : ℝ) 1) : (C a).Sound P.feasibleStarts := by
  rw [StateClassifier.Sound, accepted ha.1, starts]
  exact fun _ hx ↦ ⟨hx.1, hx.2.trans_lt ha.2⟩

theorem strict (ha : a ∈ Ioo (0 : ℝ) 1) : (C a).accepted ⊂ P.feasibleStarts := by
  refine ⟨sound ha, ?_⟩
  rw [accepted ha.1, starts]
  obtain ⟨b, hab, hb⟩ := exists_between ha.2
  exact fun h ↦ hab.not_ge (h (show b ∈ Ico (0 : ℝ) 1 from ⟨ha.1.le.trans hab.le, hb⟩)).2

theorem not_exact (ha : a ∈ Ioo (0 : ℝ) 1) : ¬ (C a).Exact P.feasibleStarts :=
  fun he ↦ (strict ha).2 (show (C a).accepted = P.feasibleStarts from he).ge

theorem derivative (a x : ℝ) : HasDerivAt (H a) (a - 2 * x) x := by
  convert (hasDerivAt_id' x).mul ((hasDerivAt_id' x).const_sub a) using 1
  · rfl
  ring

theorem coefficient (a x u : ℝ) : S.lieG (H a) x u = u * (a - 2 * x) := by
  rw [lieG, ContinuousLinearMap.comp_apply, fderiv_eq_smul_deriv, (derivative a x).deriv]
  rfl

theorem midpoint (a : ℝ) : S.lieG (H a) (a / 2) = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  rw [coefficient, zero_apply]
  ring

/-- The midpoint excludes degree one. The nonzero row at zero excludes
every higher uniform degree on the same accepted interval. -/
theorem no_degree (ha : 0 < a) (m : ℕ) :
    ¬ S.HasRelativeDegreeOn (H a) (C a).accepted m := by
  rw [accepted ha]
  intro h
  have h0 : (0 : ℝ) ∈ Icc 0 a := left_mem_Icc.mpr ha.le
  have hn : S.lieG (H a) 0 ≠ 0 := by
    intro he
    have hh : S.lieG (H a) 0 1 = 0 := DFunLike.congr_fun he 1
    rw [coefficient] at hh
    linarith
  have hm : 1 = m := (h.input_ne_zero_iff h0 h.pos).mp hn
  subst m
  exact h.leading (a / 2) ⟨by linarith, by linarith⟩ (midpoint a)

theorem not_regular (a : ℝ) : ¬ (C a).Regular S := by
  intro h
  have hd := hasTimeRelativeDegreeOn_autonomous_iff.mp (h.chain ()).degree
  exact hd.leading (a / 2) ⟨(0, a / 2), ⟨le_rfl, mem_univ _⟩, rfl⟩ (midpoint a)

/-- The gain contributes zero at the upper boundary because H(a) = 0. -/
theorem upper_row (a u : ℝ) :
    S.autonomousValue (H a) (fun _ ↦ id) 1 a u = -a * (a ^ 2 + u) := by
  simp only [autonomousValue, Nat.sub_self, Finset.sum_range_zero, add_zero,
    iteratedLieF_succ, iteratedLieF_zero, autonomousPsi, id_eq]
  rw [coefficient, lieF, fderiv_eq_smul_deriv, (derivative a a).deriv]
  change a ^ 2 * (a - 2 * a) + u * (a - 2 * a) + a * (a - a) = _
  ring

theorem upper_negative (ha : 0 < a) {u : ℝ} (hu : u ∈ S.inputs) :
    S.autonomousValue (H a) (fun _ ↦ id) 1 a u < 0 := by
  rw [upper_row]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr ha)
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (InputBox.mem_scalar.mp hu).1)

theorem no_joint (ha : 0 < a) : (C a).jointInputs S a = ∅ :=
  eq_empty_of_forall_notMem fun _ hu ↦ (upper_negative ha hu.1).not_ge (hu.2 ()).2

theorem rejected_after (ha : a ∈ Ioo (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    path a t ∉ (C a).accepted := by
  rw [accepted ha.1]
  exact fun hx ↦ (leaves ha ht).not_ge hx.2

theorem not_invariant_on (ha : a ∈ Ioo (0 : ℝ) 1) :
    ¬ IsForwardInvariantOn (S.closedLoop fun _ ↦ 0) (C a).accepted 0 1 := by
  have hp := plan (show a ∈ Ico (0 : ℝ) 1 from ⟨ha.1.le, ha.2⟩)
  have h0 : path a 0 ∈ (C a).accepted := by
    rw [hp.start, accepted ha.1]
    exact right_mem_Icc.mpr ha.1.le
  exact fun h ↦ rejected_after ha (right_mem_Ioc.mpr zero_lt_one)
    (h (path a) hp.solution h0 1 (right_mem_Icc.mpr zero_le_one))

/-- For smaller inner intervals the physical trajectory even admits
a new unit plan at every point of the original segment. -/
theorem still_feasible (ha : a ∈ Ioo (0 : ℝ) (1 / 2)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    path a t ∈ P.feasibleStarts := by
  have h : a * t ≤ a := mul_le_of_le_one_right ha.1.le ht.2
  have hden : 0 < 1 - a * t := by linarith [ha.2]
  rw [feasible_iff, path]
  exact ⟨div_nonneg ha.1.le hden.le, (div_lt_iff₀ hden).mpr (by linarith [ha.2])⟩

/-- The threshold is sharp for this particular zero-input trajectory.
At a = 1/2 its final state is the excluded initial value 1. -/
theorem restart_iff (ha : a ∈ Ioo (0 : ℝ) 1) :
    (∀ t ∈ Icc (0 : ℝ) 1, path a t ∈ P.feasibleStarts) ↔ a < 1 / 2 := by
  constructor
  · intro h
    have hlast := (feasible_iff.mp (h 1 (right_mem_Icc.mpr zero_le_one))).2
    rw [path, mul_one, div_lt_iff₀ (sub_pos.mpr ha.2)] at hlast
    linarith
  · exact fun h _ ht ↦ still_feasible ⟨ha.1, h⟩ ht

theorem conservative (ha : a ∈ Ioo (0 : ℝ) 1) :
    (∀ n, ContDiff ℝ n (H a)) ∧ (C a).accepted = Icc 0 a ∧
    (C a).Sound P.feasibleStarts ∧ (C a).accepted ⊂ P.feasibleStarts ∧
    ¬ (C a).Regular S ∧ (C a).jointInputs S a = ∅ ∧
    ({ P with initial := a } : OCP ℝ ℝ Unit).Feasible (path a) (fun _ ↦ 0) ∧
    (∀ t ∈ Ioc (0 : ℝ) 1, path a t ∉ (C a).accepted) ∧
    ¬ IsForwardInvariantOn (S.closedLoop fun _ ↦ 0) (C a).accepted 0 1 :=
  ⟨smooth a, accepted ha.1, sound ha, strict ha, not_regular a, no_joint ha.1,
    plan ⟨ha.1.le, ha.2⟩, fun _ ht ↦ rejected_after ha ht, not_invariant_on ha⟩

end
end ConservativeScore
