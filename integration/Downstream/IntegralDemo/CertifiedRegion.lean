module

import all IntegralDemo.Feasibility
import all IntegralDemo.HighOrder
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! # Theorem 5.1 through the public API

Use two earlier models of this downstream package. A learned half-line
is exact for restarts of the scalar OCP. For the second-order plant
we retain an extra level and use the actual nonconstant trajectory.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.Learning SafeAutonomyCBF.ControlAffineSystem
namespace IntegralDemo.CertifiedRegion

noncomputable section

def C : StateClassifier ℝ Unit := ⟨fun _ ↦ id, fun _ ↦ 1, fun _ ↦ gains⟩

theorem regular : C.Regular plant := by
  refine ⟨fun _ ↦ ?_, ?_, fun _ _ _ _ h ↦ h.le⟩
  · change plant.HasHOCBFChain (id ∘ Prod.snd) gains 1 0
    refine ⟨?_, fun _ _ _ ↦ contDiff_snd.contDiffAt, ?_, ?_, ?_, fun _ _ _ ↦ rfl⟩
    · apply hasTimeRelativeDegreeOn_autonomous_iff.mpr
      refine ⟨(nonempty_Ici.prod univ_nonempty).image _, Nat.one_pos, ?_, ?_, ?_⟩
      · intro i hi z _
        obtain rfl : i = 0 := by omega
        exact differentiableAt_id
      · intro i hi
        omega
      · intro z _ he
        have hh : plant.lieG id z 1 = 0 := DFunLike.congr_fun he 1
        simp [lieG, plant, fderiv_id] at hh
    · exact fun _ _ ↦ Or.inr ⟨⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩,
        strictMono_id.strictMonoOn _, rfl⟩, differentiable_id.differentiableOn⟩
    · intro i hi t _ z
      obtain rfl : i = 0 := by omega
      exact differentiableAt_snd
    · intro i hi
      omega
  · intro j i l h
    change i + l + 1 < 1 at h
    omega

variable (T : ℝ) (hT : 0 < T)

/-- On every fixed positive horizon u = 0 witnesses feasibility of a
restart. The controller used for (5.21) below instead applies u = 1. -/
theorem exact_region : C.Exact (Feasibility.problem T hT).feasibleStarts := by
  apply Set.ext
  intro z
  constructor
  · intro hz
    refine ⟨fun _ ↦ z, fun _ ↦ 0, ⟨rfl, ?_, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩,
      fun _ _ ↦ hz ()⟩
    intro t _
    change HasDerivWithinAt (fun _ ↦ z) ((0 : ℝ) + 0) (Icc 0 T) t
    rw [zero_add]
    exact (hasDerivAt_const t _).hasDerivWithinAt
  · intro hz _
    exact OCP.IsFeasible.initial_safe
      (P := { Feasibility.problem T hT with initial := z }) hz

theorem keeps_restarts :
    IsFeasibilityForwardInvariant (plant.closedLoop (control 1))
      (Feasibility.problem T hT).feasibleStarts := by
  apply regular.forwardInvariant_one (exact_region T hT) (fun _ ↦ rfl)
  intro y hy h0 t ht
  have hp : 0 ≤ y 0 := ((C.exact_iff _).mp (exact_region T hT)).2 h0 ()
  have hyt : 0 ≤ y t :=
    (IntegralDemo.invariant 0 (r := 1) ⟨zero_le_one, le_rfl⟩).1 y hy hp t ht
  refine ⟨⟨zero_le_one, le_rfl⟩, fun j ↦ ?_⟩
  rw [C.inputs_eq_bookInputs plant j Nat.one_pos t]
  refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
  change 0 ≤ plant.bookValue (id ∘ Prod.snd) gains 1 (t, y t) 1
  rw [bookValue_one_autonomous]
  simpa [cbfValue, lieF, lieG, plant, gains] using add_nonneg zero_le_one hyt

example (z : ℝ) (hz : 0 ≤ z) :
    ∃ y, IsSolution (plant.closedLoop (control 1)) y ∧ y 0 = z ∧
      ∀ t ≥ 0, y t ∈ (Feasibility.problem T hT).feasibleStarts := by
  apply (keeps_restarts T hT).exists_feasible
  · intro a
    obtain ⟨hs, he⟩ := trajectory 0 a 1
    exact ⟨_, hs, he⟩
  · exact ((C.exact_iff _).mp (exact_region T hT)).1 (fun _ ↦ hz)

section SecondOrder
open HighOrder

def second : StateClassifier State Unit := ⟨fun _ ↦ b, fun _ ↦ 2, fun _ ↦ α⟩

theorem preserves_both (t : ℝ) (ht : 0 ≤ t) : 0 ≤ (path t).1 ∧ 0 ≤ (path t).2 := by
  have reg : second.Regular S := by
    refine ⟨fun _ ↦ chain, ?_, fun _ _ _ _ h ↦ h.le⟩
    intro j i l h
    change i + l + 1 < 2 at h
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ l = 0 := by omega
    exact differentiable_fst
  have h0 : path 0 ∈ second.core S := by
    intro j
    refine ⟨Nat.zero_lt_succ 1, ?_⟩
    intro i hi
    have h := mem_hocbfRegion_iff.mp initial i hi
    rw [hocbfPsi_autonomous] at h
    exact h
  have hs := reg.core_on le_rfl (solution t) h0 (by
    intro s hs
    have hc := (controller s hs.1).2.1.1
    refine ⟨hc.1, fun j ↦ ?_⟩
    rw [reg.inputs_eq_hocbfInputs j hs.1]
    exact hc) t (right_mem_Icc.mpr ht)
  have hy : 0 ≤ S.autonomousPsi b α 1 (path t) := (hs ()).2 1 (by decide)
  rw [first] at hy
  exact ⟨second.core_subset S hs (), hy⟩

end SecondOrder
end
end IntegralDemo.CertifiedRegion
