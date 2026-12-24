module

public import Examples.PACBFAdaptivity
public import Mathlib.Analysis.SpecialFunctions.Exp
import ILeanSafeAutonomyCBF.Adaptive.WeightSelection
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

/-! # A realizable auxiliary trajectory for Example 6.2

Fix a nominal SACC trajectory on a closed segment and retain its physical
input throughout. The auxiliary initial value and input are free to choose.
The constants selected below can depend on the entire segment.
-/

open Set SafeAutonomyCBF

namespace Examples.ACC.PACBF

@[expose] public noncomputable section

/-- The first weight is a dynamic state. Its initial value is K. -/
def expWeight (a K L t : ℝ) : ℝ := K * Real.exp (L * (t - a))

theorem expWeight_deriv (a K L t : ℝ) :
    HasDerivAt (expWeight a K L) (L * expWeight a K L t) t := by
  have h := ((((hasDerivAt_id' t).sub_const a).const_mul L).exp).const_mul K
  simpa only [expWeight, mul_one, mul_assoc, mul_left_comm, mul_comm] using! h

variable {vp lo hi δ a d : ℝ} {x : ℝ → ℝ × ℝ} {k : ℝ × ℝ × ℝ → ℝ}

/-- On a strictly safe segment one exponential weight works for the
entire trajectory. Both executed rows have strict slack. In particular
ν = Lp is the derivative of the selected weight at every point. -/
theorem exists_exp_weight_on
    (hx : IsSolutionOn ((sys vp lo hi).closedLoop k) x (Icc a d))
    (hu : ∀ t ∈ Icc a d, k (t, x t) ∈ Icc lo hi)
    (hb : ∀ t ∈ Icc a d, δ < (x t).2) :
    ∃ K L : ℝ, 0 < K ∧ 0 < L ∧ ∀ t ∈ Icc a d,
      let p := expWeight a K L t
      HasDerivAt (expWeight a K L) (L * p) t ∧
      0 < p ∧ 1 < level vp δ (x t) p ∧ 0 < L * p + p ∧
        0 < row vp δ (x t) p (L * p) 1 (k (t, x t)) := by
  have hg : ContinuousOn (fun t ↦ gap δ (x t)) (Icc a d) :=
    fun _ ht ↦ (gap_deriv hx ht).continuousWithinAt
  have hr : ContinuousOn (fun t ↦ rel vp (x t)) (Icc a d) :=
    fun _ ht ↦ (rel_deriv hx ht).continuousWithinAt
  have hid : ClassKOn id (Ici (0 : ℝ)) :=
    ⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩, strictMono_id.strictMonoOn _, rfl⟩
  obtain ⟨L, hL, hlevel⟩ := SafeAutonomyCBF.PACBF.exists_constant_weight
    (y := fun t ↦ gap δ (x t)) (dy := fun t ↦ rel vp (x t) - 1)
    hid (fun t ht ↦ sub_pos.mpr (hb t ht))
    hg (hr.sub continuousOn_const)
  let K := max L (hi + 1)
  have hK : 0 < K := hL.trans_le (le_max_left _ _)
  refine ⟨K, L, hK, hL, ?_⟩
  intro t ht p
  have hKp : K ≤ p :=
    le_mul_of_one_le_right hK.le (Real.one_le_exp (mul_nonneg hL.le (sub_nonneg.mpr ht.1)))
  have hp := hK.trans_le hKp
  have hup := (hu t ht).2.trans_lt ((lt_add_one hi).trans_le
    ((le_max_right _ _).trans hKp))
  have hbase : 1 < rel vp (x t) + L * gap δ (x t) := by
    have h := hlevel t ht
    simp only [id_eq] at h
    linarith
  have hψ : 1 < level vp δ (x t) p :=
    hbase.trans_le (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans hKp) (sub_pos.mpr (hb t ht)).le))
  refine ⟨expWeight_deriv .., hp, hψ, add_pos (mul_pos hL hp) hp, ?_⟩
  unfold row
  linarith [mul_lt_mul_of_pos_left hbase hp]

/-- Finite-horizon equivalence for a specified physical solution, with
the same box-constrained input on both sides. The reverse implication
also allows weak initial and execution inequalities. -/
theorem strict_gap_iff_selection (had : a ≤ d)
    (hx : IsSolutionOn ((sys vp lo hi).closedLoop k) x (Icc a d))
    (hu : ∀ t ∈ Icc a d, k (t, x t) ∈ Icc lo hi) (h₀ : δ < (x a).2) :
    (∀ t ∈ Icc a d, δ < (x t).2) ↔
      ∃ p ν : ℝ → ℝ, 0 ≤ p a ∧ 0 ≤ level vp δ (x a) (p a) ∧
        (∀ t ∈ Icc a d, HasDerivWithinAt p (ν t) (Icc a d) t) ∧
        ∀ t ∈ Icc a d, accepts vp lo hi δ (x t) (p t) (ν t) 1 (k (t, x t)) := by
  constructor
  · intro hb
    obtain ⟨K, L, _, _, hw⟩ := exists_exp_weight_on hx hu hb
    obtain ⟨_, hp, hψ, _, _⟩ := hw a (left_mem_Icc.mpr had)
    refine ⟨expWeight a K L, fun t ↦ L * expWeight a K L t, hp.le,
      zero_le_one.trans hψ.le, fun t ht ↦ (hw t ht).1.hasDerivWithinAt, ?_⟩
    intro t ht
    obtain ⟨_, _, _, hν, hrow⟩ := hw t ht
    exact ⟨hu t ht, hν.le, zero_le_one, hrow.le⟩
  · rintro ⟨p, ν, hp, hψ, hd, hac⟩ t ht
    exact (strict_nominal_on hx hd hp h₀ hψ hac t ht).2.2

end

end Examples.ACC.PACBF
