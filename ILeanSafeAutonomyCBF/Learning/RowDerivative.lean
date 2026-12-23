module

public import ILeanSafeAutonomyCBF.Learning.CertifiedRegion

set_option linter.style.header false

/-! # From an evaluated last row to a derivative along a solution

The derivative is taken on the supplied time set. In particular one can
use either adjacent closed hold at a switching time, with its own input.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  {S : ControlAffineSystem E U} {x : ℝ → E} {k : ℝ × E → U}
  {b : ℝ × E → ℝ} {α : ℕ → ℝ → ℝ} {T : Set ℝ} {t : ℝ} {m : ℕ}

namespace ControlAffineSystem

/-- Only the last differentiated level is needed for the rate identity.
The earlier input terms and initial levels are separate safety hypotheses. -/
theorem hasDerivWithinAt_hocbfValue (hm : 0 < m)
    (hx : IsSolutionOn (S.closedLoop k) x T) (ht : t ∈ T)
    (hd : DifferentiableAt ℝ (S.hocbfPsi b α (m - 1)) (t, x t)) :
    HasDerivWithinAt (fun s ↦ S.hocbfPsi b α (m - 1) (s, x s))
      (S.hocbfValue b α m (t, x t) (k (t, x t)) -
        α (m - 1) (S.hocbfPsi b α (m - 1) (t, x t))) T t := by
  cases m with
  | zero => exact (lt_irrefl _ hm).elim
  | succ i =>
    have h := hx.hasDerivWithinAt_totalDerivative ht hd
    rw [totalDerivative_closedLoop k hd] at h
    rw [hocbfValue, hocbfPsi_succ, Nat.add_sub_cancel, add_right_comm, add_sub_cancel_right]
    exact h

/-- Uniqueness of the within derivative makes the tested residual exactly
the time derivative plus the last gain. A singleton needs separate care. -/
theorem hocbfValue_eq_derivWithin (hm : 0 < m)
    (hx : IsSolutionOn (S.closedLoop k) x T) (ht : t ∈ T)
    (hd : DifferentiableAt ℝ (S.hocbfPsi b α (m - 1)) (t, x t))
    (hu : UniqueDiffWithinAt ℝ T t) :
    S.hocbfValue b α m (t, x t) (k (t, x t)) =
      derivWithin (fun s ↦ S.hocbfPsi b α (m - 1) (s, x s)) T t +
      α (m - 1) (S.hocbfPsi b α (m - 1) (t, x t)) := by
  rw [(hasDerivWithinAt_hocbfValue hm hx ht hd).derivWithin hu, sub_add_cancel]

end ControlAffineSystem

namespace Learning

open ControlAffineSystem

variable {P J : Type*} {O : Online P E U J} {θ : P} {r : Trial E U}
  {C : StateClassifier E J}

/-- A genuine held trial supplies the derivative at every point of the
closed segment, including both endpoints with this segment's own input. -/
theorem Online.Solves.hasDerivWithinAt_value (hs : O.Solves θ r) (hr : O.Regular θ r)
    (j : J) {n : ℕ} (hn : n < O.steps) (ht : t ∈ Icc (O.τ.tick n) (O.τ.tick (n + 1))) :
    let l := O.order (O.kind j) - 1
    let ψ := O.S.hocbfPsi (O.b j) (O.gain θ j) l
    HasDerivWithinAt (fun s ↦ ψ (s, r.x s))
      (O.value θ j (t, r.x t) (r.z n).1 - O.gain θ j l (ψ (t, r.x t)))
      (Icc (O.τ.tick n) (O.τ.tick (n + 1))) t := by
  have hp := (hs.screened j).1
  have hall : t ∈ Icc (O.τ.tick 0) (O.τ.tick O.steps) :=
    ⟨(O.τ.strict.monotone (Nat.zero_le n)).trans ht.1, ht.2.trans (O.τ.strict.monotone hn)⟩
  exact hasDerivWithinAt_hocbfValue hp (hs.ode n hn) ht
    (hr.diff j _ (Nat.sub_lt hp Nat.one_pos) _ hall)

/-- The classifier regularity certificate rules out a zeroth-order row. -/
theorem StateClassifier.Regular.order_pos (h : C.Regular S) (j : J) : 0 < C.order j :=
  (h.chain j).degree.pos

/-- A zero order excludes the state from the corrected initial core,
regardless of what the algebraic formula returns. -/
theorem StateClassifier.not_mem_core_of_zero {j : J} (h : C.order j = 0) (z : E) :
    z ∉ C.core S :=
  fun hz ↦ h.not_gt (hz j).1

/-- Equation (5.21) as an inequality on a real trajectory. The certificate
justifies the expanded Lie terms and the chain rule separately. -/
theorem StateClassifier.Regular.mem_inputs_iff_rate (h : C.Regular S) (j : J)
    (hx : IsSolutionOn (S.closedLoop k) x T) (ht : t ∈ T)
    (ht0 : 0 ≤ t) (hu : UniqueDiffWithinAt ℝ T t) :
    let l := C.order j - 1
    let ψ := S.autonomousPsi (C.H j) (C.gain j) l
    k (t, x t) ∈ C.inputs S j (x t) ↔ k (t, x t) ∈ S.inputs ∧
      0 ≤ derivWithin (ψ ∘ x) T t + C.gain j l (ψ (x t)) := by
  have hm := h.order_pos j
  have hd := (h.chain j).regular _ (Nat.sub_lt hm Nat.one_pos) t ht0 (x t)
  dsimp only
  rw [h.inputs_eq_hocbfInputs j ht0, mem_hocbfInputs_iff,
    hocbfValue_eq_derivWithin hm hx ht hd hu, hocbfPsi_autonomous]
  rfl

end Learning
end SafeAutonomyCBF
