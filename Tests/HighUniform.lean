module

import all Tests.Counterexamples.MixedEvaluation
import all Tests.Counterexamples.MovingSearch
import ILeanSafeAutonomyCBF.EventDriven.HighFamily
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Test both uniform constructions on the same input-dependent example. -/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.EventDriven
open Counterexamples.MixedEvaluation Counterexamples.MovingSearch

namespace HighUniformTests

noncomputable section

theorem drift_certificate : P.DriftOn := by
  apply HighData.DriftOn.of_tower (by decide)
  · intro i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rfl
    · exact funext drift_level
  intro q _ i hi
  have h := (consistent 0 q.1 q.2).smooth i hi
  have he : (corrected 0).level i = P.level i := by
    funext z
    by_cases hi' : i = 0 <;> simp [corrected, P, hi']
  rwa [he] at h

/-- For this example the entire admissible command interval cannot be
certified with the drift tower. Its largest consistent subset is {0}. -/
theorem drift_domain (D : Set ℝ) : P.UniformOn D ↔ D ⊆ {0} := by
  rw [drift_certificate.uniformOn_iff_separate]
  constructor
  · intro h v hv
    have hmix := (h v hv witness (HighData.mem_points_iff_box_safe.mp original).1 0
      (by decide)).1
    change fderiv ℝ lower witness.1 (P.inputVec witness.1 v) = 0 at hmix
    rw [mixed_term] at hmix
    change 2 * (1 / 4 : ℝ) * v = 0 at hmix
    exact show v = 0 by linarith
  · intro h v hv q _ i hi
    obtain rfl : v = 0 := h hv
    obtain rfl : i = 0 := by omega
    constructor
    · rw [show P.inputVec q.1 0 = 0 from Prod.ext (map_zero _) rfl, map_zero]
    · change fderiv ℝ lower q.1 (injectLast State 2 q.2) = 0
      rw [lower_grad, show total (injectLast State 2 q.2) = 0 from zero_add _, map_zero]

def levels (v : ℝ) := (corrected v).level

/-- Each repaired recursion is valid for its own command, even though
the set of safe points is not constant. -/
theorem repaired :
    (∀ v ∈ P.A.inputs, (P.forInput levels v).UniformOn {v}) ∧
    ¬ (∀ v ∈ P.A.inputs, ∀ w ∈ P.A.inputs, ∀ q ∈ P.monitorBox,
      ((∀ i < 2, 0 ≤ levels v i q.1) ↔ ∀ i < 2, 0 ≤ levels w i q.1)) := by
  refine ⟨?_, fun h ↦ no_fixed_domain ((P.fixed_points_iff levels).mpr h)⟩
  intro v _ u hu q _
  obtain rfl : u = v := hu
  exact consistent u q.1 q.2

def corner (s : ℝ) : J × State := (((s, 1 + s), fun _ ↦ (s, s)), (s, s))

theorem compact_box : IsCompact P.monitorBox := by
  have bounds (z : State) : (∀ i, |coord i z| ≤ 1) ↔
      ((-1 : ℝ), (-1 : ℝ)) ≤ z ∧ z ≤ ((1 : ℝ), (1 : ℝ)) := by
    constructor
    · intro h
      obtain ⟨hl, hr⟩ := abs_le.mp (h false)
      obtain ⟨kl, kr⟩ := abs_le.mp (h true)
      exact ⟨⟨hl, kl⟩, ⟨hr, kr⟩⟩
    · rintro ⟨⟨hl, kl⟩, ⟨hr, kr⟩⟩ (_ | _)
      · exact abs_le.mpr ⟨hl, hr⟩
      · exact abs_le.mpr ⟨kl, kr⟩
  suffices P.monitorBox = Icc (corner (-1)) (corner 1) by rw [this]; exact isCompact_Icc
  ext q
  constructor
  · rintro ⟨hy, he, hv, hd⟩
    have hb (i : Fin 2) := (bounds (q.1.2 i)).mp (by
      by_cases hi : i.val = 0
      · obtain rfl : i = 0 := Fin.ext hi
        exact he
      · exact hv i (Nat.pos_of_ne_zero hi))
    have h₁ := hy.2 false
    have h₂ := hy.2 true
    norm_num [P, coord, y] at h₁ h₂
    obtain ⟨hl, hr⟩ := (bounds q.2).mp hd
    refine ⟨⟨⟨⟨h₁.1, ?_⟩, fun i ↦ (hb i).1⟩, hl⟩,
      ⟨⟨⟨h₁.2, ?_⟩, fun i ↦ (hb i).2⟩, hr⟩⟩ <;> norm_num [corner] <;> linarith
  · rintro ⟨⟨⟨⟨hx, hy⟩, h⟩, l⟩, ⟨⟨⟨hx', hy'⟩, k⟩, r⟩⟩
    refine ⟨⟨mem_univ _, ?_⟩, (bounds _).mpr ⟨h 0, k 0⟩,
      fun i _ ↦ (bounds _).mpr ⟨h i, k i⟩, (bounds _).mpr ⟨l, r⟩⟩
    rintro (_ | _) <;> norm_num [corner, P, coord, y] at * <;> constructor <;> linarith

theorem drift_zero (v : ℝ) (q : J × State) : (P.forInput levels v).drift q = 0 := by
  have hf : model.lieF (fun z ↦ b (z + errorZero q.1)) = Prod.snd := by
    funext z
    have hd := (smooth_b _).hasFDerivAt.comp z
      ((hasFDerivAt_id (𝕜 := ℝ) z).add_const (errorZero q.1))
    erw [lieF, hd.fderiv, ContinuousLinearMap.comp_apply, db]
    change z.2 + 2 * _ * 0 = z.2
    ring
  change model.lieF (model.lieF (fun z ↦ b (z + errorZero q.1))) q.1.1 = 0
  rw [hf, lieF, fderiv_snd]
  rfl

theorem gradient (v : ℝ) (z h : J) :
    (P.forInput levels v).grad z h =
      h.1.2 + (h.2 1).1 + (2 * (total z).2 * (h.2 1).2 +
        (z.2 1).2 * (2 * (total h).2)) +
        ((total h).1 + 2 * (total z).2 * (total h).2) + 2 * (h.2 0).2 * v := by
  let e := (coord true).comp (slot 0)
  have hu : DifferentiableAt ℝ upper z := by
    have h₁ := (consistent 0 z 0).smooth 1 (by decide)
    simpa [corrected] using h₁
  have he := hu.hasFDerivAt.add ((e.hasFDerivAt.const_mul 2).mul_const v)
  change fderiv ℝ (fun x ↦ upper x + 2 * e x * v) z h = _
  erw [he.fderiv, add_apply, upper_grad, db]
  congr 1
  exact mul_comm v (2 * (h.2 0).2)

/-- There is a common envelope despite the lack of a common exact domain.
This does not assert that its robust row is feasible. -/
theorem common : ∃ (R : Envelope Unit) (r : ℝ), CommonBound P levels R r := by
  apply CommonBound.exists_of_compact
  · exact ⟨(1, witness), by norm_num [P, model, S],
      (HighData.mem_points_iff_box_safe.mp original).1⟩
  · exact isCompact_Icc.prod compact_box
  · simp_rw [drift_zero]
    exact continuousOn_const
  · change ContinuousOn (fun t : ℝ × J × State ↦
      upper t.2.1 + 2 * (t.2.1.2 0).2 * t.1) _
    unfold upper lower b
    fun_prop
  · simp only [HighData.noise, HighData.highest, ContinuousLinearMap.comp_apply, gradient]
    fun_prop
  · simp only [HighData.remainder, drift_zero, gradient]
    have ht (v : ℝ) (z : J) : total ((P.forInput levels v).driftVec z) =
        (z.1.2, (0 : ℝ)) + z.2 1 := rfl
    have h₁ (v : ℝ) (z : J) : ((P.forInput levels v).driftVec z).1.2 = 0 := rfl
    have h₂ (v : ℝ) (z : J) : ((P.forInput levels v).driftVec z).2 1 = 0 := rfl
    have h₃ (v : ℝ) (z : J) : ((P.forInput levels v).driftVec z).2 0 = z.2 1 := rfl
    simp only [ht, h₁, h₂, h₃, sub_zero]
    fun_prop
  · intro i
    have h (v : ℝ) (z : J) :
        (P.forInput levels v).inputVec z ((P.forInput levels v).dir i) =
          ((1 * (-2 * z.1.2), 1 * 1), 0) := rfl
    simp only [HighData.col, gradient, h]
    fun_prop

end

end HighUniformTests
