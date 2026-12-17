module

import ILeanSafeAutonomyCBF.HOCBF.AuxiliaryBounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 51: two valid second-order bounds leave a hidden state unbounded

For z′ = −exp(−w), w′ = 1 + ν, the measured coordinate is z. Both margins
z and 3 − z have order two at every finite state. The feedback ν = 0 works
on the full auxiliary intersection, including along (1 + exp(−t), t).
-/

open Set Filter SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

namespace AuxiliaryUnbounded

noncomputable section

abbrev Point := ℝ × ℝ × ℝ

def S : ControlAffineSystem (ℝ × ℝ) ℝ where
  f x := (-Real.exp (-x.2), 1)
  g _ := ContinuousLinearMap.inr ℝ ℝ ℝ
  inputs := Icc (-1) 1
  closed_inputs := isClosed_Icc
  drift_lip := by
    have h : ContDiff ℝ 1 (fun x : ℝ × ℝ ↦ (-Real.exp (-x.2), (1 : ℝ))) :=
      contDiff_snd.neg.exp.neg.prodMk contDiff_const
    exact h.locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def B : AuxiliaryBounds (ℝ × ℝ) Unit where
  coord _ := Prod.fst
  lo _ := 0
  hi _ := 3
  order _ := 2
  gain _ _ _ := id

def feedback (_ : Point) : ℝ := 0
def path (t : ℝ) : ℝ × ℝ := (1 + Real.exp (-t), t)

theorem compact_inputs : IsCompact S.inputs := isCompact_Icc

theorem smooth : ContDiff ℝ 1 feedback := contDiff_const

/-! Both margins are of the form a z + c. -/

def line (a c : ℝ) (p : Point) := a * p.2.1 + c
def gains (_ : ℕ) : ℝ → ℝ := id

variable (a c : ℝ)

theorem drift :
    S.iteratedTotalF (line a c) 1 = fun p ↦ a * -Real.exp (-p.2.2) := by
  funext p
  change totalDerivative S.timeDrift (line a c) p = _
  have h := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  unfold totalDerivative line
  erw [((h.fst.const_mul a).add_const c).fderiv]
  rfl

theorem first :
    S.hocbfPsi (line a c) gains 1 =
      fun p ↦ a * -Real.exp (-p.2.2) + (a * p.2.1 + c) := by
  funext p
  change S.iteratedTotalF (line a c) 1 p + (a * p.2.1 + c) = _
  rw [drift]

theorem zero_row (p : Point) : S.timeLieG (line a c) p = 0 := by
  rw [timeLieG, lieG]
  have h := hasFDerivAt_fst (𝕜 := ℝ) (p := p.2)
  unfold line
  erw [((h.const_mul a).add_const c).fderiv]
  ext
  simp [S]

theorem drift_row (p : Point) (u : ℝ) :
    S.timeLieG (S.iteratedTotalF (line a c) 1) p u = a * Real.exp (-p.2.2) * u := by
  rw [drift, timeLieG, lieG]
  have h := hasFDerivAt_snd (𝕜 := ℝ) (p := p.2)
  erw [(h.neg.exp.neg.const_mul a).fderiv]
  simp [S, mul_assoc]

theorem first_row (p : Point) (u : ℝ) :
    S.timeLieG (S.hocbfPsi (line a c) gains 1) p u = a * Real.exp (-p.2.2) * u := by
  rw [first, timeLieG, lieG]
  have h := hasFDerivAt_snd (𝕜 := ℝ) (p := p.2)
  have g := hasFDerivAt_fst (𝕜 := ℝ) (p := p.2)
  erw [((h.neg.exp.neg.const_mul a).add ((g.const_mul a).add_const c)).fderiv]
  simp [S, mul_assoc]

theorem value (p : Point) (u : ℝ) :
    S.hocbfValue (line a c) gains 2 p u =
      S.hocbfPsi (line a c) gains 1 p + a * Real.exp (-p.2.2) * u := by
  rw [hocbfValue, show 2 - 1 = (1 : ℕ) by decide, first_row, hocbfPsi_succ, first]
  have h := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  dsimp only [totalDerivative]
  erw [((h.snd.neg.exp.neg.const_mul a).add ((h.fst.const_mul a).add_const c)).fderiv]
  simp [S, timeDrift, gains]

theorem chain (ha : a ≠ 0) : S.HasHOCBFChain (line a c) gains 2 0 := by
  have hd : ContDiff ℝ 2 (line a c) :=
    (contDiff_const.mul contDiff_snd.fst).add contDiff_const
  have hreg : Differentiable ℝ (line a c) := hd.differentiable (by decide)
  refine ⟨?_, fun _ _ _ ↦ hd.contDiffAt, ?_, ?_, ?_, ?_⟩
  · refine ⟨nonempty_Ici.prod univ_nonempty, by decide, ?_, ?_, ?_⟩
    · intro i hi p _
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact hreg p
      · rw [drift]
        exact differentiableAt_snd.snd.neg.exp.neg.const_mul a
    · intro i hi p _
      obtain rfl : i = 0 := by omega
      exact zero_row a c p
    · intro p _ h
      have h₁ := drift_row a c p 1
      rw [show 2 - 1 = (1 : ℕ) by decide] at h
      rw [h, zero_apply, mul_one] at h₁
      exact (mul_ne_zero ha (Real.exp_pos _).ne') h₁.symm
  · intro i _
    exact Or.inr ⟨⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩,
      strictMono_id.strictMonoOn _, rfl⟩, differentiableOn_id⟩
  · intro i hi t _ z
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact hreg (t, z)
    · rw [first]
      exact (differentiableAt_snd.snd.neg.exp.neg.const_mul a).add (hreg (t, z))
  · intro i hi t _ z
    obtain rfl : i = 0 := by omega
    exact zero_row a c _
  · intro t _ z
    rw [show 2 - 1 = (1 : ℕ) by decide]
    apply ContinuousLinearMap.ext
    intro u
    rw [first_row, drift_row]

theorem printed_eq (p : Point) (u : ℝ) :
    S.bookValue (line a c) gains 2 p u = S.hocbfValue (line a c) gains 2 p u := by
  let b : ℝ × ℝ → ℝ := fun z ↦ a * z.1 + c
  have hb : Differentiable ℝ b := (differentiable_fst.const_mul a).add_const c
  have hd : S.iteratedLieF b 1 = fun z ↦ a * -Real.exp (-z.2) := by
    funext z
    have h : S.iteratedTotalF (b ∘ Prod.snd) 1 (0, z) = a * -Real.exp (-z.2) :=
      congrFun (drift a c) (0, z)
    rw [iteratedTotalF_autonomous] at h
    exact h
  symm
  refine hocbfValue_autonomous_eq_bookValue (c := b) ?_ ?_ ?_ (by decide) u
  · intro j hj
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact hb
    · rw [hd]
      exact differentiable_snd.neg.exp.neg.const_mul a
  · intro i j hij
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    exact hb
  · have h : S.timeLieG (S.hocbfPsi (line a c) gains 1) p =
        S.timeLieG (S.iteratedTotalF (b ∘ Prod.snd) 1) p := by
      apply ContinuousLinearMap.ext
      intro v
      exact (first_row a c p v).trans (drift_row a c p v).symm
    rw [iteratedTotalF_autonomous] at h
    exact h

theorem lower : B.margin () false = line 1 0 := by
  funext p
  simp [B, AuxiliaryBounds.margin, line]

theorem upper : B.margin () true = line (-1) 3 := by
  funext p
  simp [B, AuxiliaryBounds.margin, line, sub_eq_add_neg, add_comm]

theorem chains : B.HasChains S 0 := by
  rintro ⟨⟩ s
  cases s
  · rw [lower]
    exact chain 1 0 one_ne_zero
  · rw [upper]
    exact chain (-1) 3 (by norm_num)

theorem sign : B.SignCondition := fun _ _ _ _ _ hr ↦ hr.le

/-- The actual terminal value equals the first constrained level at zero control. -/
theorem terminal (p : Point) (s : Bool) :
    S.hocbfValue (B.margin () s) (B.gain () s) (B.order ()) p (feedback p) =
      S.hocbfPsi (B.margin () s) (B.gain () s) 1 p := by
  change S.hocbfValue (B.margin () s) gains 2 p 0 =
    S.hocbfPsi (B.margin () s) gains 1 p
  cases s
  · rw [lower, value, mul_zero, add_zero]
  · rw [upper, value, mul_zero, add_zero]

theorem feasible_on_region (t : ℝ) (x : ℝ × ℝ) (hx : x ∈ B.region S t) :
    feedback (t, x) ∈ B.inputs S (t, x) := by
  refine ⟨show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num, ?_⟩
  rintro ⟨⟩ s
  rw [terminal]
  exact hx () s 1 (show 1 < 2 by decide)

theorem first_values (t : ℝ) :
    S.hocbfPsi (B.margin () false) (B.gain () false) 1 (t, path t) = 1 ∧
    S.hocbfPsi (B.margin () true) (B.gain () true) 1 (t, path t) = 2 := by
  rw [lower, upper]
  change S.hocbfPsi (line 1 0) gains 1 (t, path t) = 1 ∧
    S.hocbfPsi (line (-1) 3) gains 1 (t, path t) = 2
  rw [first, first]
  simp only [path]
  constructor <;> ring

theorem terminal_values (t : ℝ) :
    S.hocbfValue (B.margin () false) (B.gain () false) (B.order ()) (t, path t)
        (feedback (t, path t)) = 1 ∧
    S.hocbfValue (B.margin () true) (B.gain () true) (B.order ()) (t, path t)
        (feedback (t, path t)) = 2 := by
  rw [terminal, terminal]
  exact first_values t

theorem feasible (t : ℝ) : feedback (t, path t) ∈ B.inputs S (t, path t) := by
  refine ⟨show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num, ?_⟩
  rintro ⟨⟩ s
  cases s
  · rw [(terminal_values t).1]
    exact zero_le_one
  · rw [(terminal_values t).2]
    exact zero_le_two

theorem printed_feasible (t : ℝ) (s : Bool) :
    feedback (t, path t) ∈
      S.bookInputs (B.margin () s) (B.gain () s) (B.order ()) (t, path t) := by
  refine ⟨(feasible t).1, ?_⟩
  change 0 ≤ S.bookValue (B.margin () s) gains 2 (t, path t) (feedback (t, path t))
  cases s
  · rw [lower, printed_eq, ← lower]
    exact (feasible t).2 () false
  · rw [upper, printed_eq, ← upper]
    exact (feasible t).2 () true

theorem initial_state : path 0 = (2, 0) := by norm_num [path]

theorem strict_initial (s : Bool) (i : ℕ) (hi : i < 2) :
    0 < S.hocbfPsi (B.margin () s) (B.gain () s) i (0, path 0) := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · rw [hocbfPsi_zero, initial_state]
    cases s <;> norm_num [AuxiliaryBounds.margin, B]
  · cases s
    · rw [(first_values 0).1]
      exact zero_lt_one
    · rw [(first_values 0).2]
      exact zero_lt_two

theorem initial : path 0 ∈ B.region S 0 := by
  rintro ⟨⟩ s i hi
  exact (strict_initial s i hi).le

theorem field (p : Point) : S.closedLoop feedback p = (-Real.exp (-p.2.2), 1) := by
  simp [closedLoop, S, feedback]

theorem solution : IsSolutionFrom (S.closedLoop feedback) path 0 := by
  intro t _
  rw [field]
  have ht := hasDerivAt_id' t
  simpa [path] using!
    (((ht.neg.exp.const_add 1).prodMk ht).hasDerivWithinAt (s := Ici 0))

/-- Any initial state admits a global trajectory under this same feedback. -/
theorem complete : IsForwardComplete (S.closedLoop feedback) := by
  intro x
  refine ⟨fun t ↦ (x.1 - Real.exp (-x.2) + Real.exp (-(x.2 + t)), x.2 + t), ?_, ?_⟩
  · intro t _
    rw [field]
    have hw := (hasDerivAt_id' t).const_add x.2
    simpa using! (((hw.neg.exp.const_add (x.1 - Real.exp (-x.2))).prodMk hw).hasDerivWithinAt
      (s := Ici 0))
  · simp

theorem physical {t : ℝ} (ht : 0 ≤ t) : (path t).1 ∈ Icc (1 : ℝ) 2 := by
  change 1 + Real.exp (-t) ∈ Icc (1 : ℝ) 2
  have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  exact ⟨le_add_of_nonneg_right (Real.exp_pos _).le, by linarith⟩

theorem margins {t : ℝ} (ht : 0 ≤ t) (s : Bool) :
    B.margin () s (t, path t) ∈ Icc (1 : ℝ) 2 := by
  obtain ⟨hl, hu⟩ := physical ht
  cases s
  · simpa [B, AuxiliaryBounds.margin] using physical ht
  · change 3 - (path t).1 ∈ Icc (1 : ℝ) 2
    constructor <;> linarith

theorem hidden : Tendsto (fun t ↦ (path t).2) atTop atTop := tendsto_id

end
end AuxiliaryUnbounded
