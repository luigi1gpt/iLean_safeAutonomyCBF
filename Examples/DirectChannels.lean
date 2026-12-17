module

public import Examples.IntegralBarrier
public import ILeanSafeAutonomyCBF.HOCBF.DirectChannels
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! # A mixed-order plant with two direct channels

For q′ = p + s, p′ = n₁ + n₂, the output q has channel orders (2, 2, 1).
With s = z and z′ = ν, any linear reconstruction that can realize (1,0)
admits a certificate for the original definition, even if it cannot realize
(0,1). The tests compare these cases on the same plant.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem Examples.IntegralBarrier

namespace Examples.DirectChannels

@[expose] public noncomputable section

abbrev Input := Plane × ℝ

def sys : ControlAffineSystem Plane Input where
  f := plant.f
  g _ := (ContinuousLinearMap.snd ℝ Plane ℝ).prod
    (((ContinuousLinearMap.fst ℝ ℝ ℝ) + ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.fst ℝ Plane ℝ))
  inputs := univ ×ˢ Icc 0 1
  closed_inputs := isClosed_univ.prod isClosed_Icc
  drift_lip := plant.drift_lip
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def axis : Bool → Plane
  | false => (1, 0)
  | true => (0, 1)

def dirs : Bool ⊕ Unit → Input := Sum.elim (fun i ↦ (axis i, 0)) (fun _ ↦ (0, 1))
def orders : Bool ⊕ Unit → ℕ := Sum.elim (fun _ ↦ 2) (fun _ ↦ 1)

theorem channels : sys.HasRelativeDegreeSetOn Prod.fst univ dirs orders := by
  have hf : sys.lieF Prod.fst = Prod.snd := by
    funext z
    rw [lieF, fderiv_fst]
    rfl
  rintro (j | j)
  · change sys.HasChannelDegreeOn Prod.fst univ (axis j, 0) 2
    refine ⟨univ_nonempty, by decide, ?_, ?_, ?_⟩
    · intro i hi z _
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact differentiableAt_fst
      · change DifferentiableAt ℝ (sys.lieF Prod.fst) z
        rw [hf]
        exact differentiableAt_snd
    · intro i hi z _
      obtain rfl : i = 0 := by omega
      rw [iteratedLieF_zero, lieG, fderiv_fst]
      rfl
    · intro z _
      change sys.lieG (sys.lieF Prod.fst) z (axis j, 0) ≠ 0
      rw [hf, lieG, fderiv_snd]
      change (axis j).1 + (axis j).2 ≠ 0
      cases j <;> simp [axis]
  · change sys.HasChannelDegreeOn Prod.fst univ (0, 1) 1
    refine ⟨univ_nonempty, by decide, ?_, fun _ hi ↦ by omega, ?_⟩
    · intro i hi z _
      obtain rfl : i = 0 := by omega
      exact differentiableAt_fst
    · intro z _
      change sys.lieG Prod.fst z (0, 1) ≠ 0
      rw [lieG, fderiv_fst]
      exact one_ne_zero

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (A : N →L[ℝ] Plane)

def extn : IntegralExtension sys ℝ N ℝ Unit where
  aux := Examples.IntegralBounds.integrator
  direct := univ
  closed := isClosed_univ
  R := A.prod 0
  J := ContinuousLinearMap.inr ℝ Plane ℝ
  bounds := Examples.IntegralBounds.bounds 0 1
  admissible := by
    intro n _ z hz
    rw [Examples.IntegralBounds.box] at hz
    exact ⟨mem_univ _, by change 0 + z ∈ Icc (0 : ℝ) 1; rwa [zero_add]⟩

theorem reconstruction (n : N) : (extn A).R n = (A n, 0) := rfl

/-- The scalar feedback example can be reused because the autonomous
drift is unchanged, and only the sum of the direct inputs affects p′. -/
theorem same_drift : (extn A).system.timeDrift = W.system.timeDrift := by
  funext w
  change ((w.2.1.2, (0 : ℝ)) + (w.2.2, (0 : ℝ) + 0), (0 : ℝ)) =
    ((w.2.1.2, (0 : ℝ)) + (w.2.2, (0 : ℝ)), (0 : ℝ))
  rw [zero_add]

theorem same_iterate (i : ℕ) :
    (extn A).system.iteratedTotalF out i = W.system.iteratedTotalF out i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iteratedTotalF_succ, iteratedTotalF_succ, same_drift, ih]

theorem same_psi : (extn A).system.hocbfPsi out gains = W.system.hocbfPsi out gains := by
  rw [hocbfPsi, same_drift, hocbfPsi]

theorem input_effect (b : Point → ℝ) (w : Point) (u : N × ℝ) :
    (extn A).system.timeLieG b w u =
      W.system.timeLieG b w ((A u.1).1 + (A u.1).2, u.2) := rfl

theorem terminal_row (w : Point) (u : N × ℝ) :
    (extn A).system.timeLieG ((extn A).system.hocbfPsi out gains 1) w u =
      (A u.1).1 + (A u.1).2 + u.2 := by
  rw [same_psi, input_effect, row1]

theorem chain_for (a : ℝ) : (extn A).system.HasHOCBFChain out gains 2 a := by
  have h := chain a
  refine ⟨⟨h.degree.nonempty, h.degree.pos, ?_, ?_, ?_⟩, h.smooth, ?_, ?_, ?_, ?_⟩
  · intro i hi w hw
    rw [same_iterate]
    exact h.degree.smooth i hi w hw
  · intro i hi w hw
    refine ContinuousLinearMap.ext fun u ↦ ?_
    rw [same_iterate, input_effect, h.degree.lower i hi w hw]
    rfl
  · intro w _ he
    have hv := input_effect A (W.system.iteratedTotalF out 1) w (0,1)
    change (extn A).system.timeLieG ((extn A).system.iteratedTotalF out 1) w = 0 at he
    rw [same_iterate] at he
    simp [he, drift_row] at hv
  · rw [same_psi]
    exact h.gain
  · rw [same_psi]
    exact h.regular
  · intro i hi t ht y
    refine ContinuousLinearMap.ext fun u ↦ ?_
    rw [same_psi, input_effect, h.lower i hi t ht y]
    rfl
  · intro t ht y
    refine ContinuousLinearMap.ext fun u ↦ ?_
    rw [same_psi, same_iterate, input_effect, input_effect, h.last t ht y]

theorem actual_value (w : Point) (u : N × ℝ) :
    (extn A).system.hocbfValue out gains 2 w u =
      (A u.1).1 + (A u.1).2 + u.2 + 2 * (w.2.1.2 + w.2.2) + w.2.1.1 := by
  rw [hocbfValue, same_psi, input_effect]
  exact value w ((A u.1).1 + (A u.1).2, u.2)

theorem cert (hA : ∃ n, A n = (1, 0)) (a : ℝ) : (extn A).IsIHOCBFWith Prod.fst gains 2 a := by
  refine IntegralExtension.isIHOCBFWith_of_inputs (chain_for A a)
    (Examples.IntegralBounds.bounds_chain 0 1 a) (fun _ ↦ Nat.lt_succ_self 1) ?_
  intro t _ y _
  let w : Point := (t,y)
  obtain ⟨n, hn⟩ := hA
  have hf := selection w
  refine ⟨((feedback w).1 • n, (feedback w).2), ⟨mem_univ _, hf.1.2⟩, ?_⟩
  change 0 ≤ (extn A).system.hocbfValue out gains 2 w ((feedback w).1 • n, (feedback w).2)
  rw [actual_value, map_smul, hn]
  simp only [Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, add_zero]
  rw [← value w (feedback w)]
  exact hf.2

def coeff (j : Bool) (n : N) : ℝ := if j then (A n).2 else (A n).1

theorem hR (n : N) : (extn A).R n = ∑ j, coeff A j n • dirs (.inl j) := by
  rw [reconstruction, Fintype.sum_bool]
  simp [coeff, dirs, axis]

theorem hJ (z : ℝ) : (extn A).J z = ∑ j, (extn A).bounds.coord j z • dirs (.inr j) := by
  simp [extn, dirs, Examples.IntegralBounds.bounds]

theorem max_order : IsGreatest (range orders) 2 := by
  refine ⟨⟨.inl false, rfl⟩, ?_⟩
  rintro _ ⟨(j | j), rfl⟩ <;> simp [orders]

theorem original (hA : ∃ n, A n = (1, 0)) (a : ℝ) :
    sys.IsIHOCBF ℝ N ℝ Prod.fst univ dirs 2 a :=
  ⟨orders, extn A, gains, channels, max_order, fun _ ↦ rfl, fun _ ↦ rfl,
    ⟨coeff A, hR A⟩, hJ A, cert A hA a⟩

/-- The standard embedding places each direct command in its physical slot. -/
def retained : Plane →L[ℝ] Plane := ContinuousLinearMap.id ℝ Plane

theorem preserves :
    (extn retained).PreservesDirectChannels Prod.fst (fun j ↦ dirs (.inl j)) axis 2 := by
  refine ⟨fun _ ↦ rfl, ?_⟩
  intro j y
  rw [IntegralExtension.directRow_eq _ _ _ 0]
  change (extn retained).system.timeLieG
    ((extn retained).system.iteratedTotalF out 1) (0, y) (axis j, 0) ≠ 0
  rw [same_iterate, input_effect, drift_row]
  change (axis j).1 + (axis j).2 + 0 ≠ 0
  cases j <;> simp [axis]

theorem standard (a : ℝ) : sys.IsChannelPreservingIHOCBF ℝ Plane ℝ Prod.fst univ dirs 2 a :=
  ⟨orders, extn retained, gains, axis, channels, max_order, fun _ ↦ rfl, fun _ ↦ rfl,
    ⟨coeff retained, hR retained⟩, hJ retained, cert retained ⟨(1, 0), rfl⟩ a, preserves⟩

end
end Examples.DirectChannels
