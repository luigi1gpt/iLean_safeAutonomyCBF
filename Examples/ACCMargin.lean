module

public import Examples.ACCResistance
public import ILeanSafeAutonomyCBF.Feasibility.HighOrder
import ILeanSafeAutonomyCBF.HOCBF.InitialGains
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Ring

/-! # Example 4.4: force bounds and two ACC feasibility margins

The structural chain is for the smooth system of Example 4.3. On the
positive-speed domain, its row at the lower force limit is exactly (4.29).
Dropping resistance gives the strictly smaller margin (4.30).
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open Examples.ACC (gap rel output)

namespace Examples.ACCResistance.Model

@[expose] public noncomputable section

variable (A : Model) (p₁ p₂ : ℝ) {x : ℝ × ℝ}

/-- (4.28) divides the force limits by mass. -/
theorem force_iff (u : ℝ) :
    u ∈ A.system.inputs ↔
      -A.cd * A.gravity ≤ u / A.mass ∧ u / A.mass ≤ A.ca * A.gravity := by
  rw [le_div_iff₀ A.mass_pos, div_le_iff₀ A.mass_pos, mul_right_comm _ A.gravity A.mass,
    mul_right_comm A.ca A.gravity A.mass]
  rfl

theorem resistance_pos {v : ℝ} (hv : 0 < v) : 0 < A.resistance v := by
  rw [← A.moving_eq hv]
  exact add_pos (add_pos A.coulomb_pos (mul_pos A.viscous_pos hv))
    (mul_pos A.drag_pos (pow_pos hv 2))

/-- The exact margin (4.29), measured in acceleration units. -/
def margin (x : ℝ × ℝ) := A.cap p₁ p₂ x + A.cd * A.gravity

/-- The affine lower bound (4.30). -/
def reduced (x : ℝ × ℝ) :=
  (p₁ + p₂) * rel A.vp x + p₁ * p₂ * gap A.l₀ x + A.cd * A.gravity

theorem first :
    A.system.autonomousPsi (gap A.l₀) (gains p₁ p₂) 1 =
      fun y ↦ rel A.vp y + p₁ * gap A.l₀ y := by
  funext y
  change A.system.lieF (gap A.l₀) y + p₁ * gap A.l₀ y = _
  rw [A.lieF_gap]

/-- The first gain leaves the leading input coefficient unchanged. -/
theorem lieG_first (y : ℝ × ℝ) (u : ℝ) :
    A.system.lieG (A.system.autonomousPsi (gap A.l₀) (gains p₁ p₂) 1) y u =
      -(u / A.mass) := by
  rw [A.first, lieG]
  unfold rel gap
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := y)).const_sub A.vp
  erw [(h.add ((hasFDerivAt_snd.sub_const A.l₀).const_mul p₁)).fderiv]
  simp [system, div_eq_mul_inv, mul_comm]

/-- Structural hypotheses for the smooth extension. They impose no
global feasibility assumption under the bounded force interval. -/
theorem chain (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    A.system.HasHOCBFChain (output A.l₀) (gains p₁ p₂) 2 0 := by
  unfold output
  refine ⟨?_, fun _ _ _ ↦ ?_, ?_, ?_, ?_, ?_⟩
  · exact hasTimeRelativeDegreeOn_autonomous_iff.mpr (A.degree.mono (subset_univ _)
      ((nonempty_Ici.prod univ_nonempty).image _))
  · exact (contDiff_snd.snd.sub contDiff_const).contDiffAt
  · intro i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact Or.inr ⟨classKOn_linearGain hp₁ _, (differentiable_id.const_mul p₁).differentiableOn⟩
    · exact Or.inr ⟨classKOn_linearGain hp₂ _, (differentiable_id.const_mul p₂).differentiableOn⟩
  · intro i hi t _ y
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact differentiableAt_snd.snd.sub_const A.l₀
    · rw [hocbfPsi_autonomous, A.first]
      exact (differentiableAt_snd.fst.const_sub A.vp).add
        ((differentiableAt_snd.snd.sub_const A.l₀).const_mul p₁)
  · intro i hi t _ y
    obtain rfl : i = 0 := by omega
    exact A.lieG_gap y
  · intro t _ y
    rw [show 2 - 1 = (1 : ℕ) by decide, hocbfPsi_autonomous, iteratedTotalF_autonomous]
    change A.system.lieG (A.system.autonomousPsi (gap A.l₀) (gains p₁ p₂) 1) y =
      A.system.lieG (A.system.lieF (gap A.l₀)) y
    apply ContinuousLinearMap.ext
    intro u
    rw [A.lieG_first, A.lieF_gap, A.lieG_rel]

/-- Maximum braking maximizes the original high-order row. -/
theorem corner : A.system.IsFeasibilityCorner
    (A.system.autonomousPsi (gap A.l₀) (gains p₁ p₂) 1) univ A.lower := by
  refine ⟨⟨le_rfl, A.ordered⟩, fun y _ u hu ↦ ?_⟩
  rw [A.lieG_first, A.lieG_first]
  exact neg_le_neg (div_le_div_of_nonneg_right hu.1 A.mass_pos.le)

theorem margin_eq (hv : 0 < x.1) :
    A.margin p₁ p₂ x =
      A.system.highFeasibilityBarrier (gap A.l₀) (gains p₁ p₂) 1 A.lower x := by
  have h : A.lower / A.mass = -A.cd * A.gravity := by
    rw [div_eq_iff A.mass_pos.ne', lower, mul_right_comm]
  rw [highFeasibilityBarrier, feasibilityBarrier, ← hocbfValue_eq_cbfValue_last _ _ _ _ 0]
  have he := (A.values p₁ p₂ 0 hv A.lower).1
  unfold output at he
  rw [he, h, neg_mul, sub_neg_eq_add]
  rfl

/-- At equality the lower endpoint is still an admissible witness. -/
theorem margin_iff (t : ℝ) (hv : 0 < x.1) :
    0 ≤ A.margin p₁ p₂ x ↔
      (A.system.hocbfInputs (output A.l₀) (gains p₁ p₂) 2 (t, x)).Nonempty := by
  rw [A.margin_eq p₁ p₂ hv]
  exact ((A.corner p₁ p₂).high_iff (mem_univ x) t).symm

theorem margin_sub_reduced (y : ℝ × ℝ) :
    A.margin p₁ p₂ y - A.reduced p₁ p₂ y = A.resistance y.1 / A.mass := by
  unfold margin reduced cap
  ring

theorem reduced_lt_margin (hv : 0 < x.1) :
    A.reduced p₁ p₂ x < A.margin p₁ p₂ x := by
  rw [← sub_pos, A.margin_sub_reduced]
  exact div_pos (A.resistance_pos hv) A.mass_pos

/-- The conservative margin is sufficient on the positive-speed domain. -/
theorem feasible_of_reduced (t : ℝ) (hv : 0 < x.1) (h : 0 ≤ A.reduced p₁ p₂ x) :
    (A.system.hocbfInputs (output A.l₀) (gains p₁ p₂) 2 (t, x)).Nonempty :=
  (A.margin_iff p₁ p₂ t hv).mp (h.trans (A.reduced_lt_margin p₁ p₂ hv).le)

end

end Examples.ACCResistance.Model
