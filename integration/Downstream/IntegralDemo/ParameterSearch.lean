module

import IntegralDemo.Model
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.NormNum

/-! # Public §5.1 API on the downstream integrator

The boundary trial with u = 0 has exactly one grid contact. All positive
gains work for this trial. The search need not identify a unique gain.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.Learning

namespace IntegralDemo.ParameterSearch

noncomputable section

def O : Online ℝ ℝ ℝ Unit where
  S := plant
  τ := SampledData.Schedule.periodic 0 1 zero_lt_one
  steps := 1
  initial := 0
  b := fun _ ↦ Prod.snd
  Family := Unit
  kind := id
  order := fun _ ↦ 1
  scale := fun p _ _ ↦ p
  exponent := fun _ _ _ ↦ 1
  V := fun _ ↦ 0
  rate := 1
  C := fun d ↦ d ^ 2
  weight := 1
  weight_nonneg := zero_le_one

def trial (_ : ℝ) : Trial ℝ ℝ := ⟨fun _ ↦ 0, fun _ ↦ (0, 0)⟩
def A := O.offline () trial (fun _ ↦ 1) {0} false

theorem row (p t : ℝ) : O.value p () (t, 0) 0 = 0 := by
  change totalDerivative plant.timeDrift Prod.snd (t, 0) + powerGain p 1 0 +
    plant.timeLieG Prod.snd (t, 0) 0 = 0
  rw [totalDerivative, fderiv_snd, map_zero, powerGain_of_nonneg le_rfl, Real.rpow_one]
  change (0 : ℝ) + p * 0 + 0 = 0
  simp

theorem solves (p : ℝ) : O.Solves p (trial p) where
  screened := by
    intro j
    refine ⟨Nat.zero_lt_one, ?_⟩
    intro i hi
    change i < 1 at hi
    obtain rfl : i = 0 := by omega
    exact (le_refl (0 : ℝ))
  start := rfl
  optimal n _ := by
    refine ⟨Online.feasible_iff.mpr ⟨⟨le_rfl, zero_le_one⟩,
      fun _ ↦ (row p (O.τ.tick n)).ge, ?_⟩, ?_⟩
    · simp [trial, O, ControlAffineSystem.clfValue, ControlAffineSystem.lieF,
        ControlAffineSystem.lieG]
    · intro z _
      change ‖(0 : ℝ)‖ ^ 2 + 1 * 0 ^ 2 ≤ ‖z.1‖ ^ 2 + 1 * z.2 ^ 2
      simpa using add_nonneg (sq_nonneg ‖z.1‖) (sq_nonneg z.2)
  ode _ _ := fun t _ ↦ by
    change HasDerivWithinAt (fun _ ↦ (0 : ℝ)) (0 + 0) _ t
    rw [zero_add]
    exact (hasDerivAt_const t _).hasDerivWithinAt

theorem verified {p : ℝ} (hp : 0 < p) : A.Verified (p, 0) := by
  refine ⟨⟨fun _ _ _ ↦ ⟨hp, le_rfl⟩, (solves p).screened⟩, ⟨rfl, solves p, rfl⟩,
    O.τ.tick 0, ⟨⟨⟨0, Nat.zero_lt_one, rfl⟩, row p _⟩, ?_⟩, rfl⟩
  rintro _ ⟨⟨k, _, rfl⟩, _⟩
  exact O.τ.strict.monotone (Nat.zero_le k)

/-- A downstream client can choose any search, including approximate costs. -/
theorem returned_safe {L : Search ℝ} {n : ℕ} {z : ℝ × ℝ}
    (h : L.Run A n (1, 0) z) : O.Feasible z.1 ∧ O.Safe (trial z.1) ∧ z.2 ≤ 0 := by
  have hx := verified zero_lt_one
  obtain ⟨hv, hs, _, hd⟩ := Online.run_solves h hx
  refine ⟨⟨_, hs⟩, Online.run_safe h hx ?_ ?_, hd⟩
  · refine ⟨fun j i hi ↦ (hv _ _ hi).1.le, ?_, ?_⟩
    · intro j i hi t _
      change i < 1 at hi
      obtain rfl : i = 0 := by omega
      exact differentiableAt_snd
    · intro j i hi
      change i + 1 < 1 at hi
      omega
  · intro k _ j
    refine ⟨0, le_rfl, ?_, ?_⟩
    · rw [zero_mul]
      exact (row z.1 _).ge
    · intro t _
      change O.value z.1 () (_, 0) 0 - 0 * _ ≤ O.value z.1 () (_, 0) 0
      rw [row, row, zero_mul, sub_zero]

example (L : Search ℝ) (n : ℕ) :
    ∃ z, L.Run A n (1, 0) z ∧ O.Feasible z.1 ∧ O.Safe (trial z.1) ∧ z.2 ≤ 0 := by
  obtain ⟨z, hz⟩ := L.exists_run A n (1, 0)
  exact ⟨z, hz, returned_safe hz⟩

end
end IntegralDemo.ParameterSearch
