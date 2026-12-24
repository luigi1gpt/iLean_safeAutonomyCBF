module

import all Tests.PACBFDouble
import all Tests.AuxiliaryInitial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 121. The main initial levels in Theorem 6.2

Take the order-two certificate with identity gains. Both weights equal one,
the auxiliary input is zero, and the physical acceleration is −x − 2v.
Even equality in the executed last row cannot repair a negative initial v + x.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.PACBF
open PACBFDouble

namespace Counterexamples.PACBFMainInitial

noncomputable section

def k (p : ℝ × State) : ℝ × ℝ := (-2 * p.2.1.2 - p.2.1.1, 0)

theorem lipschitz : ∃ K, LipschitzWith K k := by
  let z := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ State)
  let x := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp z
  let v := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp z
  exact ⟨_, ((-2 : ℝ) • v - x).lipschitzWith.prodMk (LipschitzWith.const (0 : ℝ))⟩

/-- Reuse the double-integrator flow, here as the physical plant. -/
def orbit (z : ℝ × ℝ) (t : ℝ) : State := (AuxiliaryInitial.orbit z t, 1)

theorem solution (z : ℝ × ℝ) : IsSolution ((joint S A).closedLoop k) (orbit z) := by
  intro t ht
  have h := (AuxiliaryInitial.solution z t ht).prodMk
    ((hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt (s := Ici 0))
  convert! h using 1
  simp [joint, augment, closedLoop, S, A, Examples.DoubleIntegrator.integrator,
    Examples.SingleIntegrator.integrator, orbit, k, AuxiliaryBoundsCounterexample.feedback]

theorem admissible (z : ℝ × ℝ) (t : ℝ) :
    k (t, orbit z t) ∈ decisions S A D t (orbit z t).2 := by
  refine ⟨mem_univ _, mem_univ _, ?_⟩
  intro j hj
  change j + 1 < 2 at hj
  obtain rfl : j = 0 := by omega
  change (0 : ℝ) ∈ A.hocbfInputs (id ∘ Prod.snd) (fun _ ↦ id) 1 (t, 1)
  rw [hocbfInputs_one_autonomous]
  exact ⟨mem_univ _, by rw [Examples.SingleIntegrator.value]; norm_num⟩

theorem equality (z : ℝ × ℝ) (t : ℝ) :
    printed S A D O (orbit z t) 1 (k (t, orbit z t)) = 0 ∧
    value S A D (orbit z t) 1 (k (t, orbit z t)) = 0 := by
  rw [expansion, and_self, exact_value]
  simp only [k, orbit]
  ring

theorem executes (z : ℝ × ℝ) (t : ℝ) :
    k (t, orbit z t) ∈ PACBF.inputs S A D (printed S A D O) t (orbit z t) 1 ∧
    k (t, orbit z t) ∈ PACBF.inputs S A D (value S A D) t (orbit z t) 1 :=
  ⟨⟨admissible z t, (equality z t).1.ge⟩, ⟨admissible z t, (equality z t).2.ge⟩⟩

theorem first_level (z : ℝ × ℝ) (t : ℝ) :
    psi S A D 1 (orbit z t) = (z.1 + z.2) * Real.exp (-t) := by
  rw [first]
  simp only [orbit, AuxiliaryInitial.orbit]
  ring

/-- Sharp initial condition along these explicit trajectories. The first
level may start at zero although the physical output must start positive. -/
theorem strict_iff (z : ℝ × ℝ) :
    (∀ t ≥ (0 : ℝ), 0 < (orbit z t).1.1) ↔
      0 < z.1 ∧ 0 ≤ psi S A D 1 (orbit z 0) := by
  rw [first_level, neg_zero, Real.exp_zero, mul_one]
  constructor
  · intro h
    have hz : 0 < z.1 := by simpa [orbit, AuxiliaryInitial.initial] using h 0 le_rfl
    refine ⟨hz, le_of_not_gt fun hn ↦ ?_⟩
    have he := h (-z.1 / (z.1 + z.2)) (div_nonneg_of_nonpos (neg_nonpos.mpr hz.le) hn.le)
    simp only [orbit, AuxiliaryInitial.orbit, mul_div_cancel₀ _ hn.ne, add_neg_cancel,
      zero_mul, lt_self_iff_false] at he
  · rintro ⟨hz, hv⟩ t ht
    exact mul_pos (add_pos_of_pos_of_nonneg hz (mul_nonneg hv ht)) (Real.exp_pos _)

abbrev path := orbit (1, -2)

theorem coordinates (t : ℝ) :
    path t = (((1 - t) * Real.exp (-t), (t - 2) * Real.exp (-t)), 1) := by
  ext <;> simp [path, orbit, AuxiliaryInitial.orbit] <;> ring

theorem auxiliary (t : ℝ) : (path t).2 ∈ auxRegion A D t := by
  intro j hj i hi
  change j + 1 < 2 at hj
  change i < 2 - (j + 1) at hi
  obtain rfl : i = 0 := by omega
  exact zero_le_one

/-- Physical positivity alone does not replace membership in the main
intersection, even when the complete auxiliary region is preserved. -/
theorem counterexample :
    IsPACBFWith S A D (value S A D) 0 ∧ IsBookPACBFWith S A D O 0 ∧
    Regular S A D ∧ Signs D ∧ (∃ K, LipschitzWith K k) ∧
    IsSolution ((joint S A).closedLoop k) path ∧
    (path 0).1.1 = 1 ∧ psi S A D 1 (path 0) = -1 ∧ path 0 ∉ region S A D ∧
    (∀ t : ℝ, (path t).2 = 1 ∧ (path t).2 ∈ auxRegion A D t ∧
      k (t, path t) ∈ PACBF.inputs S A D (printed S A D O) t (path t) 1 ∧
      printed S A D O (path t) 1 (k (t, path t)) = 0 ∧
      value S A D (path t) 1 (k (t, path t)) = 0) ∧
    (∀ t < 1, 0 < (path t).1.1) ∧ (path 1).1.1 = 0 ∧
    (∀ t > 1, (path t).1.1 < 0) := by
  have hn : psi S A D 1 (path 0) = -1 := by norm_num [path, first_level]
  refine ⟨certificate, printed_certificate, regular, signs, lipschitz, solution _,
    by norm_num [coordinates], hn, fun h ↦ ?_,
    fun t ↦ ⟨rfl, auxiliary t, (executes _ t).1, equality _ t⟩, ?_,
    by norm_num [coordinates], ?_⟩
  · linarith [h 1 (by decide)]
  · intro t ht
    rw [coordinates]
    exact mul_pos (sub_pos.mpr ht) (Real.exp_pos _)
  · intro t ht
    rw [coordinates]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr ht) (Real.exp_pos _)

end

end Counterexamples.PACBFMainInitial
