module

import ILeanSafeAutonomyCBF.EventDriven.GapResample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Recompute the two readings at fixed old force before solving again -/

open Set SafeAutonomyCBF SafeAutonomyCBF.EventDriven
open SafeAutonomyCBF.EventDriven.GapReset

namespace GapResampleTests

noncomputable section

def car : Data := ⟨1, by norm_num, 2, 1, 0, 1, 1, 1 / 10, fun _ ↦ 3, fun _ ↦ 3⟩
def incoming : Noise := ⟨3 / 20, 0, 19 / 20, 0⟩
def h : ℝ × ℝ := (1 / 10, 1 / 2)
def fresh := car.withNoise incoming

/-- Both speed and physical clearance are unchanged. The physical layer is
still positive on each side, even though the old reading cannot restart. -/
theorem transition :
    car.σ₂ + car.vp - car.v + 5 = 7 ∧ fresh.σ₂ + fresh.vp - fresh.v + 5 = 6 ∧
    car.sample car.v h 3 = (1 / 2, 1 / 5) ∧
    car.noiseJump incoming 3 = (-1, -(1 / 10)) ∧
    car.resample incoming h 3 = (0, 0) := by
  rw [car.resample_eq]
  norm_num [Data.sample, Data.noiseJump, car, incoming, fresh, h, Data.withNoise, update]

theorem stale :
    fresh.sample car.v (update h (car.sample car.v h 3)) (7 / 2) = (-1, -(3 / 40)) ∧
    ∀ w, ¬ Inside (fresh.sample car.v (update h (car.sample car.v h 3)) w)
      (1 / 20) (1 / 20) := by
  unfold fresh
  constructor
  · rw [car.jump_residual incoming h _ car.v 3 (7 / 2)]
    norm_num [Data.noiseJump, Data.mismatch, car, incoming, Data.withNoise]
  · intro w
    rw [car.stale_inside_iff]
    norm_num [car, incoming]

/-- Rate equality is insufficient for strict entry, even with no force
change and no change in the second derivative. -/
theorem rate_face :
    let n := Noise.mk 0 (19 / 20) 1 (1 / 10)
    ¬ Inside ((car.withNoise n).sample car.v (update h (car.sample car.v h 3)) 3)
      (1 / 20) (1 / 20) := by
  intro n
  rw [car.stale_inside_iff]
  norm_num [car, n]

def box : Gap.Box := ⟨1, 5, 1 / 20, 1 / 20, 1 / 20, 1 / 20, 1 / 20, by norm_num⟩

def Q : Gap.Decision where
  A := car.resampledModel incoming h 3
  B := box
  vertex := 21 / 20
  minimum := by
    refine ⟨by norm_num [Gap.Box.speeds, box], fun y hy ↦ ?_⟩
    have hu := hy.2
    norm_num [box] at hu
    norm_num [Data.resampledModel, car]
    linarith
  lo := -10
  hi := 10
  ordered := by norm_num
  reference := 4
  target := 1
  ε := 1
  ε_pos := by norm_num
  penalty := 1
  positive := by norm_num

/-- Without a window the optimum hits the acceleration threshold exactly. -/
theorem unrestricted :
    Q.qp.IsOptimal (4, 0) ∧
    ¬ Inside (fresh.sample car.v (car.resample incoming h 3) 4) Q.B.ν Q.B.μ := by
  refine ⟨⟨⟨?_, by norm_num [Q, Gap.Decision.qp, box]⟩, fun z _ ↦ ?_⟩, ?_⟩
  · rw [Gap.Decision.hard_iff, Q.minimum.robust_iff]
    simp only [Q, Data.resampledModel, transition.2.2.2.2]
    norm_num [box, Gap.Box.corner, Gap.Reading.gap, Gap.Model.row, Gap.Model.second,
      Gap.Model.rate, car]
  · norm_num [PointProblem.cost, Q, Gap.Decision.qp, Data.resampledModel, car]
    positivity
  · rw [transition.2.2.2.2]
    norm_num [Inside, Q, box, Data.sample, car, fresh, Data.withNoise, incoming]

theorem limited :
    (Q.limited 3 (1 / 2)).IsOptimal (7 / 2, 0) := by
  refine ⟨(Q.limited_feasible_iff _ _ _).mpr ⟨⟨?_, ?_⟩, by norm_num⟩,
    fun z hz ↦ ?_⟩
  · change (7 / 2 : ℝ) ∈ Icc Q.lo (min Q.hi Q.cap)
    have hu := unrestricted.1.1.1.2
    exact ⟨by norm_num [Q], le_trans (by norm_num : (7 / 2 : ℝ) ≤ 4) hu⟩
  · norm_num [Q, Gap.Decision.qp, box]
  · have hj := ((Q.limited_feasible_iff _ _ _).mp hz).2
    have hu : z.1 ≤ 7 / 2 := by linarith [(abs_le.mp hj).2]
    norm_num [PointProblem.cost, Q, Gap.Decision.limited, Gap.Decision.qp,
      Data.resampledModel, car]
    nlinarith [sq_nonneg z.2, sq_nonneg (z.1 - 7 / 2)]

theorem tight_margin :
    (∀ w, |w - 3| ≤ 1 / 2 →
      |(fresh.sample car.v (car.resample incoming h 3) w).2| + 1 / 40 ≤ Q.B.μ) ∧
    (fresh.sample car.v (car.resample incoming h 3) (7 / 2)).2 = 1 / 40 := by
  constructor
  · exact (car.resampled_margin_iff incoming h 3 Q.B.μ (1 / 40)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr (by norm_num [Q, incoming, car, box])
  · rw [transition.2.2.2.2]
    norm_num [fresh, car, Data.sample, Data.withNoise, incoming]

theorem safe_choice :
    Inside (fresh.sample car.v (car.resample incoming h 3) (7 / 2)) Q.B.ν Q.B.μ ∧
    |(fresh.sample car.v (car.resample incoming h 3) (7 / 2)).2| + 1 / 40 ≤ Q.B.μ := by
  have hb : |1 - incoming.σ₃| * (1 / 2) ≤ car.mass * (Q.B.μ - 1 / 40) := by
    norm_num [Q, box, car, incoming]
  have hs := car.resampled_restart incoming h (Q := Q) (old := 3)
    (radius := 1 / 2) (η := 1 / 40) (z := (7 / 2, 0)) limited.1
    (by norm_num) (by norm_num [Q, box]) (by norm_num) hb
  exact hs

theorem actual_reading :
    let p := car.resampledReading incoming h 3 (7 / 2) 5
    p.gap = 5 ∧ Q.A.rate p = 1 ∧ Q.A.second p (7 / 2) = -(19 / 40) := by
  obtain ⟨hg, hr, hd⟩ := car.resampled_physics incoming h 3 (7 / 2) 5
  exact ⟨hg, hr.trans (by norm_num [car, incoming]), hd.trans (by norm_num [car, incoming])⟩

end

end GapResampleTests
