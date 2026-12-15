module

import ILeanSafeAutonomyCBF.Constraints.InputBox
import ILeanSafeAutonomyCBF.Constraints.BarrierRows

/-! # Componentwise bounds and simultaneous CBF–CLF inequalities (2.19)–(2.20) -/

open SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

-- Equal endpoints are allowed. Reversing the limits leaves no input.
example : (2 : ℝ) ∈ (InputBox.scalar 2 2).inputs := by simp

example : (InputBox.scalar 1 0).inputs = ∅ := by
  ext u
  simp only [InputBox.mem_scalar, Set.mem_empty_iff_false, iff_false]
  exact fun h ↦ zero_lt_one.not_ge (h.1.trans h.2)

example {ι : Type*} [Fintype ι] (l h : ι → ℝ) (u : EuclideanSpace ℝ ι)
    (hu : ∀ i, l i ≤ u i ∧ u i ≤ h i) :
    IsClosed (InputBox.euclidean l h).inputs ∧ u ∈ (InputBox.euclidean l h).inputs :=
  ⟨(InputBox.euclidean l h).isClosed_inputs, InputBox.mem_euclidean.mpr hu⟩

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] (S : ControlAffineSystem E U)
  (b V : E → ℝ) (α : ℝ → ℝ) (ε : ℝ) (x : E) (u : U)

-- Both affine rows use one admissible input. Only the CLF row has a slack.
example (δ : ℝ) :
    u ∈ S.barrierInputs b α V ε x δ ↔
      u ∈ S.inputs ∧ u ∈ (S.cbfRow b α x).inputs ∧
        u ∈ (S.relaxedCLFRow V ε x δ).inputs := by
  rw [mem_barrierInputs_iff, mem_cbfRow_iff, mem_relaxedCLFRow_iff]

-- Zero slack recovers the two original input predicates with the same witnesses.
example :
    u ∈ S.barrierInputs b α V ε x 0 ↔
      u ∈ S.safeInputs b α x ∧ u ∈ S.clfInputs V ε x := by
  rw [mem_barrierInputs_iff]
  exact ⟨fun h ↦ ⟨⟨h.1, h.2.1⟩, h.1, h.2.2⟩, fun h ↦ ⟨h.1.1, h.1.2, h.2.2⟩⟩
