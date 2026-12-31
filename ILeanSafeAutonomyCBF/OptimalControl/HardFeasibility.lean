module

public import ILeanSafeAutonomyCBF.OptimalControl.HardRows
public import ILeanSafeAutonomyCBF.OptimalControl.ScalarIntersection

set_option linter.style.header false

/-! # Common-input feasibility for (8.24)–(8.26)

The last recursive input coefficient governs instantaneous feasibility.
A declared order is not a proof that this coefficient is nonzero.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.FreeOCP

variable {E U ι κ σ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] (P : FreeOCP E U ι κ σ)
  (R : HardSpec σ κ)

/-- Slope on the actual command space, before input restrictions. -/
def hardSlope (j : HardRow σ κ) (t : ℝ) (x : E) : U →L[ℝ] ℝ :=
  (P.hardGradient R j t x).comp (P.sys.g x)

theorem hardValue_affine (j : HardRow σ κ) (t : ℝ) (x : E) (u : U) :
    P.hardValue R j t x u = P.hardSlope R j t x u + P.hardValue R j t x 0 := by
  unfold hardValue ControlAffineSystem.hocbfValue
  rw [map_zero, add_zero, add_comm]
  rfl

/-- Detecting a nonzero slope requires the relative degree and the leading
coefficient identity. It says nothing about attainment within the input box. -/
theorem hardSlope_ne_zero (j : HardRow σ κ) (t : ℝ) {x : E} {X : Set E}
    (hx : x ∈ X) (hd : P.sys.HasRelativeDegreeOn (P.hardBarrier j) X (R.order j))
    (he : P.ExpansionAt R j t x) : P.hardSlope R j t x ≠ 0 :=
  fun hz ↦ hd.leading x hx (he.leading.symm.trans hz)

/-- Tightened rows on a scalar input interval. The arithmetic test is valid
even for zero slopes, an empty family or infinitely many rows. -/
theorem scalar_hardInputs_iff (Q : FreeOCP E ℝ ι κ σ) {l h : ℝ}
    (hU : Q.sys.inputs = Icc l h) (M t : ℝ) (x : E) :
    let a := fun j ↦ Q.hardSlope R j t x 1
    let b := fun j ↦ Q.hardValue R j t x 0
    let c := fun j ↦ ‖Q.hardGradient R j t x‖
    (Q.hardInputs R M t x).Nonempty ↔
      l ≤ h ∧ (∀ i, a i = 0 → c i * M ≤ b i) ∧
      (∀ i, 0 < a i → c i * M ≤ a i * h + b i) ∧
      (∀ i, a i < 0 → c i * M ≤ a i * l + b i) ∧
      ∀ i j, 0 < a i → a j < 0 →
        (a i * c j - a j * c i) * M ≤ a i * b j - a j * b i := by
  have he (j : HardRow σ κ) (u : ℝ) :
      Q.hardValue R j t x u = Q.hardSlope R j t x 1 * u + Q.hardValue R j t x 0 := by
    rw [Q.hardValue_affine R j t x u, mul_comm, ← smul_eq_mul, ← map_smul,
      smul_eq_mul, mul_one]
  change (∃ u, u ∈ Q.sys.inputs ∧ ∀ j, ‖Q.hardGradient R j t x‖ * M ≤
    Q.hardValue R j t x u) ↔ _
  rw [hU]
  refine Iff.trans ?_ (scalar_budget_iff (a := fun j ↦ Q.hardSlope R j t x 1)
    (b := fun j ↦ Q.hardValue R j t x 0) (c := fun j ↦ ‖Q.hardGradient R j t x‖) (M := M))
  exact exists_congr fun u ↦ and_congr_right' (forall_congr' fun j ↦ by rw [he j u])

end SafeAutonomyCBF.FreeOCP
