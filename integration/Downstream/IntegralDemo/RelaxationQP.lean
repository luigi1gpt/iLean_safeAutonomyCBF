module

import ILeanSafeAutonomyCBF
import all IntegralDemo.RACBF

/-! # An independent downstream (6.33) problem

Use the previously built downstream integrators with a new physical box.
Every feasible process pays at least one unit per unit time. The same
control realizes this lower bound on every finite positive horizon.
-/

open Set MeasureTheory SafeAutonomyCBF SafeAutonomyCBF.RACBF
open IntegralDemo.RelaxationAdaptive (D S certificate signs row aux_row)

namespace IntegralDemo.RelaxationQP

noncomputable section

def box : PACBF.TimedBox ℝ Unit where
  coord _ := ContinuousLinearMap.id ℝ ℝ
  lower _ _ := 1
  upper _ _ := 2
  lower_lip _ := ⟨_, LipschitzWith.const _⟩
  upper_lip _ := ⟨_, LipschitzWith.const _⟩

def B : Design ℝ ℝ ℝ Unit D where
  plant := S
  aux := S
  bounds := box
  error := RACBF.error (n := 0) (fun _ ↦ id) (fun _ ↦ 0) 1
  rate := 1
  rate_pos := zero_lt_one
  C s := s ^ 2
  weight := 1
  weight_pos := zero_lt_one

def y (t : ℝ) := (t + 2, (1 : ℝ))
def w (_ : ℝ) : (ℝ × ℝ) × ℝ := ((1, 0), 0)

theorem qp (t : ℝ) :
    (B.point t (y t)).IsQuadraticProgram (Option (Option (Option (Unit × Bool)))) :=
  (B.isQP_iff t (y t) rfl rfl).mpr isQuadraticObjective_norm_sq

/-- Strict increase of C alone is insufficient even with exactly the same rows. -/
theorem not_qp (t : ℝ) :
    ¬ (({ B with C := id } : Design ℝ ℝ ℝ Unit D).point t (y t)).IsQuadraticProgram
      (Option (Option (Option (Unit × Bool)))) :=
  fun h ↦ PACBF.Objective.strictMono_not_quadratic.2
    ((({ B with C := id } : Design ℝ ℝ ℝ Unit D).isQP_iff t (y t) rfl rfl).mp h)

theorem projected (t : ℝ) (ht : 0 ≤ t) : (B.point t (y t)).IsFeasible := by
  apply (B.projected_iff t (y t) certificate ht rfl).mpr
  refine ⟨1, ⟨mem_univ _, fun _ ↦ ⟨le_rfl, one_le_two⟩⟩, ?_⟩
  change 0 ≤ combined S S D t (y t) 1
  rw [combined, row, aux_row]
  simp only [y]
  linarith

theorem attained (t : ℝ) (ht : 0 ≤ t) : (B.point t (y t)).HasOptimum := by
  refine (B.optimum_iff t (y t) certificate ht ?_ (continuous_norm.pow 2)).mpr (projected t ht)
  change IsCompact (univ ∩ (InputBox.scalar 1 2).inputs)
  rw [univ_inter]
  exact InputBox.isCompact_scalar _ _

theorem admissible (T : ℝ) : B.Admissible (2, 1) T y w := by
  refine ⟨⟨by simp [y], ?_, ?_⟩, ?_⟩
  · apply ControlAffineSystem.solutionOn_augment_iff.mpr
    constructor
    · intro t _
      change HasDerivWithinAt (fun t : ℝ ↦ t + 2) (0 + (1 + 0)) (Icc 0 T) t
      rw [add_zero, zero_add]
      exact ((hasDerivAt_id' t).add_const 2).hasDerivWithinAt
    · intro t _
      change HasDerivWithinAt (fun _ : ℝ ↦ (1 : ℝ)) (0 + 0) (Icc 0 T) t
      rw [add_zero]
      exact (hasDerivAt_const t _).hasDerivWithinAt
  · intro t ht
    refine ⟨⟨⟨⟨mem_univ _, mem_univ _, ?_⟩, ?_⟩, fun _ ↦ ⟨le_rfl, one_le_two⟩⟩, ?_⟩
    · change 0 ≤ S.hocbfValue _ _ _ (t, 1) 0
      rw [aux_row]
      norm_num
    · change 0 ≤ value S S D t (y t) (1, 0)
      rw [row]
      simp only [y]
      linarith [ht.1]
    · have hn : NormalAt S (n := 0) (fun _ ↦ id) 1 :=
        ⟨fun _ ↦ differentiableAt_id, fun j ↦ Fin.elim0 j, fun ν ↦ by simp [S, fderiv_id]⟩
      change S.clfValue (fun r ↦ B.error r ^ 2) 1 1 0 ≤ 0
      rw [show B.error = RACBF.error (n := 0) (fun _ ↦ id) (fun _ ↦ 0) 1 from rfl,
        hn.residual]
      simp [error_one]
  · change IntervalIntegrable (fun _ : ℝ ↦ (B.point 0 (y 0)).cost (w 0)) volume 0 T
    exact intervalIntegrable_const

theorem lower (t : ℝ) (x : ℝ × ℝ) (z : (ℝ × ℝ) × ℝ)
    (hz : (B.point t x).Feasible z) : (B.point t (y t)).cost (w t) ≤ (B.point t x).cost z := by
  have hu : 1 ≤ z.1.1 := (hz.1.2 ()).1
  change ‖(1 : ℝ)‖ ^ 2 + 1 * 0 ^ 2 + 1 * 0 ^ 2 ≤
    ‖z.1.1‖ ^ 2 + 1 * z.1.2 ^ 2 + 1 * z.2 ^ 2
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg z.1.2, sq_nonneg z.2]

theorem point_optimal (t : ℝ) (ht : 0 ≤ t) : (B.point t (y t)).IsOptimal (w t) :=
  ⟨(admissible t).1.rows t (right_mem_Icc.mpr ht), lower t (y t)⟩

/-- A separate comparison against every admissible trajectory proves (6.33). -/
theorem horizon_optimal (T : ℝ) (hT : 0 < T) : B.IsOptimal (2, 1) T y w := by
  refine ⟨hT, admissible T, fun z v hv ↦ ?_⟩
  exact intervalIntegral.integral_mono_on hT.le (admissible T).2 hv.2
    (fun t ht ↦ lower t (z t) (v t) (hv.1.rows t ht))

theorem guaranteed (T : ℝ) : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ (y t).1 := by
  intro t ht
  have hinit : ((2, 1) : ℝ × ℝ) ∈ safe S S D 0 := by
    simpa [IntegralDemo.RelaxationAdaptive.path] using IntegralDemo.RelaxationAdaptive.initial
  exact ((admissible T).1.safe_on certificate signs hinit t ht).2.2

end

end IntegralDemo.RelaxationQP
