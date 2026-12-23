module

public import ILeanSafeAutonomyCBF
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-! # A second-order plant for Theorem 5.1

The input first appears with coefficient exp(v) > 0. Identity gains leave
ψ₁ = exp(v) and the learned row exp(v)(1 + u), both strictly positive
for every physical input. Global existence under k = 0 is proved separately
by differentiating an explicit solution from an arbitrary initial state.
-/

@[expose] public noncomputable section

open Set SafeAutonomyCBF SafeAutonomyCBF.Learning SafeAutonomyCBF.ControlAffineSystem

namespace IntegralDemo.PositivePlant

abbrev State := ℝ × ℝ

def S : ControlAffineSystem State ℝ where
  f := fun z ↦ (Real.exp z.2 - z.1, 0)
  g := fun _ ↦ ContinuousLinearMap.inr ℝ ℝ ℝ
  inputs := (InputBox.scalar 0 1).inputs
  closed_inputs := (InputBox.scalar 0 1).isClosed_inputs
  drift_lip := by
    apply ContDiff.locallyLipschitz (𝕂 := ℝ)
    fun_prop
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def k (_ : ℝ × State) : ℝ := 0
def H : State → ℝ := Prod.fst
def α (_ : ℕ) : ℝ → ℝ := id
def C : StateClassifier State Unit := ⟨fun _ ↦ H, fun _ ↦ 2, fun _ ↦ α⟩

theorem dynamics (j : ℝ × State → ℝ) (p : ℝ × State) :
    S.closedLoop j p = (Real.exp p.2.2 - p.2.1, j p) := by
  simp [S, closedLoop]

theorem zero_mem : (0 : ℝ) ∈ S.inputs := InputBox.mem_scalar.mpr ⟨le_rfl, zero_le_one⟩

/-! ## The learned constraint and its order -/

theorem drift : S.lieF H = fun z ↦ Real.exp z.2 - z.1 := by
  funext z
  rw [lieF, H, fderiv_fst]
  rfl

theorem lower (z : State) : S.lieG H z = 0 := by
  rw [lieG, H, fderiv_fst]
  rfl

theorem leading (z : State) (u : ℝ) : S.lieG (S.lieF H) z u = Real.exp z.2 * u := by
  rw [drift, lieG]
  erw [((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).exp.sub hasFDerivAt_fst).fderiv]
  simp [S]

theorem smooth (i : ℕ) (hi : i < 2) : Differentiable ℝ (S.iteratedLieF H i) := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact differentiable_fst
  · change Differentiable ℝ (S.lieF H)
    rw [drift]
    exact differentiable_snd.exp.sub differentiable_fst

theorem degree : S.HasRelativeDegreeOn H univ 2 := by
  refine ⟨univ_nonempty, zero_lt_two, fun i hi z _ ↦ smooth i hi z, ?_, ?_⟩
  · intro i hi z _
    obtain rfl : i = 0 := by omega
    exact lower z
  · intro z _ h
    have he : S.lieG (S.lieF H) z 1 = 0 := DFunLike.congr_fun h 1
    rw [leading, mul_one] at he
    exact (Real.exp_pos _).ne' he

theorem first (z : State) : S.autonomousPsi H α 1 z = Real.exp z.2 := by
  change S.lieF H z + z.1 = _
  rw [drift, sub_add_cancel]

theorem higher (z : State) (j : Unit) (i : ℕ) (hi : 0 < i) (hlt : i < C.order j) :
    0 ≤ S.autonomousPsi (C.H j) (C.gain j) i z := by
  change i < 2 at hlt
  obtain rfl : i = 1 := by omega
  exact (Real.exp_pos _).le.trans_eq (first z).symm

theorem d_first (z v : State) :
    fderiv ℝ (S.autonomousPsi H α 1) z v = Real.exp z.2 * v.2 := by
  rw [show S.autonomousPsi H α 1 = fun p ↦ Real.exp p.2 from funext first]
  erw [(hasFDerivAt_snd (𝕜 := ℝ) (p := z)).exp.fderiv]
  simp

theorem match_input (p : ℝ × State) :
    S.timeLieG (S.hocbfPsi (H ∘ Prod.snd) α (2 - 1)) p =
      S.lieG (S.iteratedLieF H (2 - 1)) p.2 := by
  rw [hocbfPsi_autonomous]
  change S.lieG (S.autonomousPsi H α 1) p.2 = S.lieG (S.lieF H) p.2
  apply ContinuousLinearMap.ext
  intro u
  rw [leading]
  exact d_first p.2 (0, u)

theorem chain : S.HasHOCBFChain (H ∘ Prod.snd) α 2 0 := by
  refine ⟨hasTimeRelativeDegreeOn_autonomous_iff.mpr (degree.mono (subset_univ _)
    ((nonempty_Ici.prod univ_nonempty).image _)), fun _ _ _ ↦ contDiff_snd.fst.contDiffAt,
    fun _ _ ↦ Or.inr ⟨⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩,
      strictMono_id.strictMonoOn _, rfl⟩, differentiable_id.differentiableOn⟩, ?_, ?_, ?_⟩
  · intro i hi t _ z
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact differentiableAt_snd.fst
    · rw [hocbfPsi_autonomous, show S.autonomousPsi H α 1 = fun p ↦ Real.exp p.2 from funext first]
      exact differentiableAt_snd.snd.exp
  · intro i hi _ _ z
    obtain rfl : i = 0 := by omega
    exact lower z
  · intro t _ z
    rw [iteratedTotalF_autonomous]
    exact match_input (t, z)

theorem regular : C.Regular S := by
  refine ⟨fun _ ↦ chain, ?_, fun _ _ _ _ h ↦ h.le⟩
  intro j i l h
  change i + l + 1 < 2 at h
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ l = 0 := by omega
  exact differentiable_fst

theorem recursive (p : ℝ × State) (u : ℝ) :
    S.hocbfValue (H ∘ Prod.snd) α 2 p u = Real.exp p.2.2 * (1 + u) := by
  rw [hocbfValue, match_input, hocbfPsi_autonomous]
  change fderiv ℝ (S.autonomousPsi H α 1) p.2 (Real.exp p.2.2 - p.2.1, 0) +
    S.autonomousPsi H α 1 p.2 + S.lieG (S.lieF H) p.2 u = _
  rw [d_first, first, leading]
  ring

/-- The actual expanded expression (5.21). -/
theorem row (z : State) (u : ℝ) :
    S.autonomousValue H α 2 z u = Real.exp z.2 * (1 + u) := by
  have he := hocbfValue_autonomous_eq_bookValue (α := α) smooth
    (regular.terms ()) (match_input (0, z)) zero_lt_two u
  rw [recursive, bookValue_autonomous _ _ _ zero_lt_two] at he
  exact he.symm

theorem inputs (z : State) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : u ∈ C.jointInputs S z := by
  have hm : u ∈ S.inputs := InputBox.mem_scalar.mpr hu
  refine ⟨hm, fun _ ↦ ⟨hm, ?_⟩⟩
  change 0 ≤ S.autonomousValue H α 2 z u
  rw [row]
  exact (mul_pos (Real.exp_pos _) (add_pos_of_pos_of_nonneg zero_lt_one hu.1)).le

/-! ## Global existence and a physical witness for any horizon -/

def path (z : State) (t : ℝ) : State :=
  (z.1 * Real.exp (-t) + Real.exp z.2 * (1 - Real.exp (-t)), z.2)

theorem start (z : State) : path z 0 = z := by simp [path]

theorem path_on (z : State) (I : Set ℝ) : IsSolutionOn (S.closedLoop k) (path z) I := by
  intro t _
  rw [dynamics]
  have hd := (hasDerivAt_id' t).neg.exp
  have hq := (hd.const_mul z.1).add ((hd.const_sub 1).const_mul (Real.exp z.2))
  convert (hq.prodMk (hasDerivAt_const t z.2)).hasDerivWithinAt using 1
  · rfl
  simp [path, k]
  ring

theorem solution (z : State) : IsSolution (S.closedLoop k) (path z) :=
  path_on z (Ici 0)

theorem complete : IsForwardComplete (S.closedLoop k) :=
  fun z ↦ ⟨path z, solution z, start z⟩

theorem nonneg {z : State} (hz : 0 ≤ z.1) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ (path z t).1 :=
  add_nonneg (mul_nonneg hz (Real.exp_pos _).le)
    (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))))

end IntegralDemo.PositivePlant
