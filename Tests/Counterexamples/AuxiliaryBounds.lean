module

import ILeanSafeAutonomyCBF.HOCBF.AuxiliaryBounds
import Examples.DoubleIntegrator
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 42: strict input bounds at the initial time do not suffice

In (3.15) use the double integrator z'' = ν. Both last inequalities in
(3.18) hold everywhere under ν = -2z' - z. The initial input is strictly
inside [0,2], but the first lower auxiliary level is negative.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem Examples.DoubleIntegrator

namespace AuxiliaryBoundsCounterexample

noncomputable section

abbrev Point := ℝ × ℝ × ℝ

def B : AuxiliaryBounds (ℝ × ℝ) Unit where
  coord _ := Prod.fst
  lo _ := 0
  hi _ := 2
  order _ := 2
  gain _ _ _ := id

def feedback (p : Point) : ℝ := -2 * p.2.2 - p.2.1

def path (t : ℝ) : ℝ × ℝ :=
  ((1 - 2 * t) * Real.exp (-t), (2 * t - 3) * Real.exp (-t))

/-! Both signs use the same derivative calculation for the affine output a z + c. -/

def line (a c : ℝ) (p : Point) := a * p.2.1 + c
def unitGain (_ : ℕ) : ℝ → ℝ := id

variable (a c : ℝ)

theorem drift :
    integrator.iteratedTotalF (line a c) 1 = fun p ↦ a * p.2.2 := by
  funext p
  change totalDerivative integrator.timeDrift (line a c) p = _
  have h := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  unfold totalDerivative line
  erw [((h.fst.const_mul a).add_const c).fderiv]
  rfl

theorem first :
    integrator.hocbfPsi (line a c) unitGain 1 =
      fun p ↦ a * p.2.2 + (a * p.2.1 + c) := by
  funext p
  change integrator.iteratedTotalF (line a c) 1 p + (a * p.2.1 + c) = _
  rw [drift]

theorem zero_row (p : Point) : integrator.timeLieG (line a c) p = 0 := by
  rw [timeLieG, lieG]
  have h := hasFDerivAt_fst (𝕜 := ℝ) (p := p.2)
  unfold line
  erw [((h.const_mul a).add_const c).fderiv]
  ext
  simp [integrator]

theorem drift_row (p : Point) (u : ℝ) :
    integrator.timeLieG (integrator.iteratedTotalF (line a c) 1) p u = a * u := by
  rw [drift, timeLieG, lieG]
  have h := hasFDerivAt_snd (𝕜 := ℝ) (p := p.2)
  erw [(h.const_mul a).fderiv]
  rfl

theorem first_row (p : Point) (u : ℝ) :
    integrator.timeLieG (integrator.hocbfPsi (line a c) unitGain 1) p u = a * u := by
  rw [first, timeLieG, lieG]
  have h := hasFDerivAt_snd (𝕜 := ℝ) (p := p.2)
  have g := hasFDerivAt_fst (𝕜 := ℝ) (p := p.2)
  erw [((h.const_mul a).add ((g.const_mul a).add_const c)).fderiv]
  simp [integrator]

theorem value (p : Point) (u : ℝ) :
    integrator.hocbfValue (line a c) unitGain 2 p u =
      a * (u + 2 * p.2.2 + p.2.1) + c := by
  rw [hocbfValue, show 2 - 1 = (1 : ℕ) by decide, first_row, hocbfPsi_succ, first]
  have h := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  dsimp only [totalDerivative]
  erw [((h.snd.const_mul a).add ((h.fst.const_mul a).add_const c)).fderiv]
  simp [integrator, timeDrift, unitGain]
  ring

/-- The discrepancy does not come from expanding the derivatives. Each
autonomous bound gives exactly the same test in the printed expansion. -/
theorem printed_eq (p : Point) (u : ℝ) :
    integrator.bookValue (line a c) unitGain 2 p u =
      integrator.hocbfValue (line a c) unitGain 2 p u := by
  let b : ℝ × ℝ → ℝ := fun z ↦ a * z.1 + c
  have hb : Differentiable ℝ b := (differentiable_fst.const_mul a).add_const c
  have hd : integrator.iteratedLieF b 1 = fun z ↦ a * z.2 := by
    funext z
    have h : integrator.iteratedTotalF (b ∘ Prod.snd) 1 (0, z) = a * z.2 :=
      congrFun (drift a c) (0, z)
    rw [iteratedTotalF_autonomous] at h
    exact h
  symm
  refine hocbfValue_autonomous_eq_bookValue (c := b) ?_ ?_ ?_ (by decide) u
  · intro j hj
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact hb
    · rw [hd]
      exact differentiable_snd.const_mul a
  · intro i j hij
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    exact hb
  · have h : integrator.timeLieG (integrator.hocbfPsi (line a c) unitGain 1) p =
        integrator.timeLieG (integrator.iteratedTotalF (b ∘ Prod.snd) 1) p := by
      apply ContinuousLinearMap.ext
      intro v
      exact (first_row a c p v).trans (drift_row a c p v).symm
    rw [iteratedTotalF_autonomous] at h
    exact h

theorem chain (ha : a ≠ 0) : integrator.HasHOCBFChain (line a c) unitGain 2 0 := by
  have hd : ContDiff ℝ 2 (line a c) :=
    (contDiff_const.mul contDiff_snd.fst).add contDiff_const
  have hreg : Differentiable ℝ (line a c) := hd.differentiable (by decide)
  refine ⟨?_, fun _ _ _ ↦ hd.contDiffAt, ?_, ?_, ?_, ?_⟩
  · refine ⟨nonempty_Ici.prod univ_nonempty, by decide, ?_, ?_, ?_⟩
    · intro i hi p _
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact hreg p
      · rw [drift]
        exact differentiableAt_snd.snd.const_mul a
    · intro i hi p _
      obtain rfl : i = 0 := by omega
      exact zero_row a c p
    · intro p _ h
      have h₁ := drift_row a c p 1
      rw [show 2 - 1 = (1 : ℕ) by decide] at h
      rw [h, zero_apply, mul_one] at h₁
      exact ha h₁.symm
  · intro i _
    exact Or.inr ⟨⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩,
      strictMono_id.strictMonoOn _, rfl⟩, differentiableOn_id⟩
  · intro i hi t _ z
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact hreg (t, z)
    · rw [first]
      exact (differentiableAt_snd.snd.const_mul a).add (hreg (t, z))
  · intro i hi t _ z
    obtain rfl : i = 0 := by omega
    exact zero_row a c _
  · intro t _ z
    rw [show 2 - 1 = (1 : ℕ) by decide]
    apply ContinuousLinearMap.ext
    intro u
    rw [first_row, drift_row]

theorem lower : B.margin () false = line 1 0 := by
  funext p
  simp [B, AuxiliaryBounds.margin, line]

theorem upper : B.margin () true = line (-1) 2 := by
  funext p
  simp [B, AuxiliaryBounds.margin, line, sub_eq_add_neg, add_comm]

theorem chains : B.HasChains integrator 0 := by
  rintro ⟨⟩ s
  cases s
  · rw [lower]
    exact chain 1 0 one_ne_zero
  · rw [upper]
    exact chain (-1) 2 (by norm_num)

theorem sign : B.SignCondition := fun _ _ _ _ _ hr ↦ hr.le

theorem smooth : ContDiff ℝ 1 feedback :=
  (contDiff_const.mul contDiff_snd.snd).sub contDiff_snd.fst

/-- The lower terminal expression vanishes and the upper one equals two,
for every state and time, even after violating the input bound. -/
theorem feasible (p : Point) : feedback p ∈ B.inputs integrator p := by
  refine ⟨mem_univ _, ?_⟩
  rintro ⟨⟩ s
  change 0 ≤ integrator.hocbfValue (B.margin () s) unitGain 2 p (feedback p)
  have h : feedback p + 2 * p.2.2 + p.2.1 = 0 := by unfold feedback; ring
  cases s
  · rw [lower, value, h]
    norm_num
  · rw [upper, value, h]
    norm_num

theorem printed_feasible (p : Point) (s : Bool) :
    feedback p ∈ integrator.bookInputs (B.margin () s) (B.gain () s) (B.order ()) p := by
  refine ⟨mem_univ _, ?_⟩
  have h := (feasible p).2 () s
  change 0 ≤ integrator.bookValue (B.margin () s) unitGain 2 p (feedback p)
  cases s
  · rw [lower, printed_eq, ← lower]
    exact h
  · rw [upper, printed_eq, ← upper]
    exact h

theorem solution : IsSolutionFrom (integrator.closedLoop feedback) path 0 := by
  intro t _
  have ht := (hasDerivAt_id' t).const_mul 2
  have he := (hasDerivAt_id' t).neg.exp
  have h₁ := (ht.const_sub 1).mul he
  have h₂ := (ht.sub_const 3).mul he
  convert (h₁.prodMk h₂).hasDerivWithinAt using 1
  · rfl
  · ext <;> simp [closedLoop, feedback, path, integrator] <;> ring

theorem interior : (path 0).1 ∈ Ioo (0 : ℝ) 2 := by norm_num [path]

theorem missing_level :
    integrator.hocbfPsi (B.margin () false) (B.gain () false) 1 (0, path 0) = -2 := by
  rw [lower]
  change integrator.hocbfPsi (line 1 0) unitGain 1 (0, path 0) = _
  rw [first]
  norm_num [path]

theorem upper_level :
    integrator.hocbfPsi (B.margin () true) (B.gain () true) 1 (0, path 0) = 4 := by
  rw [upper]
  change integrator.hocbfPsi (line (-1) 2) unitGain 1 (0, path 0) = _
  rw [first]
  norm_num [path]

theorem not_in_region : path 0 ∉ B.region integrator 0 := by
  intro hr
  have h := hr () false 1 (show 1 < 2 by decide)
  change 0 ≤ integrator.hocbfPsi (B.margin () false) (B.gain () false) 1 (0, path 0) at h
  rw [missing_level] at h
  norm_num at h

theorem exit : path 1 ∉ B.box := by
  intro h
  have hn : 0 ≤ (path 1).1 := (h ()).1
  exact (not_lt_of_ge hn) (mul_neg_of_neg_of_pos (by norm_num) (Real.exp_pos _))

/-- Counterexample 42. The initial box cannot replace the initial intersection
in the preservation result for a second-order extension. -/
theorem strict_box_insufficient :
    B.HasChains integrator 0 ∧ B.SignCondition ∧ ContDiff ℝ 1 feedback ∧
    IsSolutionFrom (integrator.closedLoop feedback) path 0 ∧
    (path 0).1 ∈ Ioo (0 : ℝ) 2 ∧ path 0 ∈ B.box ∧ path 0 ∉ B.region integrator 0 ∧
    (∀ t ≥ (0 : ℝ), feedback (t, path t) ∈ B.inputs integrator (t, path t)) ∧
    path 1 ∉ B.box :=
  ⟨chains, sign, smooth, solution, interior, fun _ ↦ ⟨interior.1.le, interior.2.le⟩,
    not_in_region, fun _ _ ↦ feasible _, exit⟩

end

end AuxiliaryBoundsCounterexample
