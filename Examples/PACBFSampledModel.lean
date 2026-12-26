module

public import ILeanSafeAutonomyCBF.Adaptive.PACBF
public import ILeanSafeAutonomyCBF.Constraints.InputBox
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A relative-degree-one plant for sampled activation in Theorem 6.3

The clock is a plant coordinate. With no auxiliary blocks, both the
auxiliary state and the command have dimension zero. The two physical
inputs carry the Euclidean norm used by the normalized objective.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.PACBF

namespace Examples.PACBFSampled

@[expose] public noncomputable section

abbrev U := EuclideanSpace ℝ (Fin 2)
abbrev E := ℝ × ℝ
abbrev Z := Fin 0 → ℝ
abbrev State := E × Z
abbrev W := U × Z

def vec (a b : ℝ) : U := !₂[a, b]

@[simp] theorem vec_zero (a b : ℝ) : vec a b 0 = a := rfl
@[simp] theorem vec_one (a b : ℝ) : vec a b 1 = b := rfl

def box : Set U := {u | ∀ i, u i ∈ Icc (-1) 0}

def S : ControlAffineSystem E U where
  f y := (-3 * y.2 ^ 2, 1)
  g y := (EuclideanSpace.proj 0).prod 0 -
    (3 * y.2 ^ 2 * (1 + y.1)) • (EuclideanSpace.proj 1).prod 0
  inputs := box
  closed_inputs := (InputBox.euclidean (fun _ : Fin 2 ↦ -1) (fun _ ↦ 0)).isClosed_inputs
  drift_lip := by
    apply ContDiff.locallyLipschitz (𝕂 := ℝ)
    fun_prop
  gain_lip := by
    apply ContDiff.locallyLipschitz (𝕂 := ℝ)
    fun_prop

theorem dynamics (y : E) (u : U) :
    S.f y + S.g y u = (-3 * y.2 ^ 2 + u 0 - 3 * y.2 ^ 2 * (1 + y.1) * u 1, 1) := by
  simp [S, add_sub_assoc]

def A : ControlAffineSystem Z Z where
  f _ := 0
  g _ := 0
  inputs := univ
  closed_inputs := isClosed_univ
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def D : Data E Z where
  m := 1
  b := Prod.fst
  p _ _ := 0
  α _ := id
  β _ _ := id

def O (_ : State) : ℝ := 0

theorem decisions_iff (t : ℝ) (z : Z) (w : W) :
    w ∈ decisions S A D t z ↔ w.1 ∈ box :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, mem_univ _, fun j hj ↦ by change j + 1 < 1 at hj; omega⟩⟩

theorem degree : S.HasRelativeDegreeOn D.b univ 1 := by
  apply hasRelativeDegreeOn_one_iff.mpr
  refine ⟨univ_nonempty, fun _ _ ↦ differentiableAt_fst, ?_⟩
  intro x _ h
  have hx := DFunLike.congr_fun h (vec 1 0)
  simp [lieG, D, S, fderiv_fst] at hx

theorem regular : Regular S A D := by
  constructor
  · intro j hj
    change j < 1 at hj
    obtain rfl : j = 0 := by omega
    exact differentiable_fst.fst
  · intro j hj
    change j + 1 < 1 at hj
    omega

theorem signs : Signs D :=
  ⟨fun _ _ _ h ↦ h.le, fun j hj ↦ by change j + 1 < 1 at hj; omega⟩

theorem exact_value (y : State) (r : ℝ) (w : W) :
    value S A D y r w = -3 * y.1.2 ^ 2 + w.1 0 - 3 * y.1.2 ^ 2 * (1 + y.1.1) * w.1 1 +
      r * y.1.1 := by
  change (joint S A).lieF (fun a ↦ a.1.1) y +
    (joint S A).lieG (fun a ↦ a.1.1) y w + r * y.1.1 = _
  rw [lieF, lieG]
  erw [(hasFDerivAt_fst (𝕜 := ℝ) (p := y)).fst.fderiv]
  simp [joint, augment, S, add_sub_assoc]

theorem expansion : printed S A D O = value S A D := by
  funext y r w
  rw [exact_value]
  change S.lieF Prod.fst y.1 + (∑ j ∈ Finset.range 0,
    A.iteratedLieF (D.p j) (D.m - (j + 1)) y.2 * D.α j (psi S A D j y)) +
    leadingInput S A D y w + 0 + r * y.1.1 = _
  simp [leadingInput, D, lieF, lieG, S, fderiv_fst, add_sub_assoc]

/-- At x ≥ 0 the largest row uses the second input's lower bound.
The formula also applies when the slope or the chosen terminal weight vanishes. -/
theorem exact_sup (t : ℝ) (y : State) (r : ℝ) (hx : 0 ≤ y.1.1) :
    (⨆ w : decisions S A D t y.2, (printed S A D O y r w : EReal)) =
      (((3 * y.1.2 ^ 2 + r) * y.1.1 : ℝ) : EReal) := by
  rw [expansion]
  apply le_antisymm
  · refine iSup_le fun w ↦ EReal.coe_le_coe_iff.mpr ?_
    rw [exact_value]
    have hw := (decisions_iff t y.2 w).mp w.property
    have hc : 0 ≤ 3 * y.1.2 ^ 2 * (1 + y.1.1) :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (add_nonneg zero_le_one hx)
    linarith [(hw 0).2, mul_le_mul_of_nonneg_left (hw 1).1 hc]
  · have hw : (vec 0 (-1), (0 : Z)) ∈ decisions S A D t y.2 := by
      rw [decisions_iff]
      intro i
      fin_cases i
      · exact right_mem_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 0)
      · exact left_mem_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 0)
    refine le_iSup_of_le ⟨_, hw⟩ (EReal.coe_le_coe_iff.mpr ?_)
    rw [exact_value]
    simp only [vec_zero, vec_one]
    exact le_of_eq (by ring)

theorem printed_certificate : IsBookPACBFWith S A D O 0 := by
  refine ⟨degree, ?_, ?_, ?_, ?_⟩
  · intro j hj
    change j + 1 < 1 at hj
    omega
  · intro j _
    exact ⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩, strictMono_id.strictMonoOn _, rfl⟩
  · intro j hj
    change j + 1 < 1 at hj
    omega
  · intro t _ y hy r hr
    have hx : 0 ≤ y.1.1 := hy 0 (by decide)
    rw [exact_sup t y r hx, EReal.coe_nonneg]
    exact mul_nonneg (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hr) hx

end

end Examples.PACBFSampled
