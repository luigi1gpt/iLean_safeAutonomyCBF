module

public import ILeanSafeAutonomyCBF.OptimalControl.PhysicalTracking
public import ILeanSafeAutonomyCBF.Feasibility.Penalty

set_option linter.style.header false

/-! # Hard safety and component limits (8.24)–(8.26)

One index for the three row families keeps the quantifier over the physical
input outside all constraints. Positive weights act inside every recursion.
The two limits of a coordinate share an order, not necessarily a gain.
The declared orders alone do not certify relative degree.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.FreeOCP

variable {σ κ : Type*}

/-- General safety, upper coordinate limit, lower coordinate limit, in this order. -/
abbrev HardRow (σ κ : Type*) := σ ⊕ κ ⊕ κ

structure HardSpec (σ κ : Type*) where
  safetyOrder : σ → ℕ
  stateOrder : κ → ℕ
  safety_pos : ∀ j, 0 < safetyOrder j
  state_pos : ∀ i, 0 < stateOrder i
  weight : HardRow σ κ → ℕ → ℝ
  positive : ∀ j i, 0 < weight j i
  gain : HardRow σ κ → ℕ → ℝ → ℝ

namespace HardSpec

def order (R : HardSpec σ κ) : HardRow σ κ → ℕ :=
  Sum.elim R.safetyOrder (Sum.elim R.stateOrder R.stateOrder)

theorem order_pos (R : HardSpec σ κ) (j : HardRow σ κ) : 0 < R.order j := by
  rcases j with j | (i | i)
  · exact R.safety_pos j
  · exact R.state_pos i
  · exact R.state_pos i

def α (R : HardSpec σ κ) (j : HardRow σ κ) : ℕ → ℝ → ℝ :=
  penaltyGain (R.weight j) (R.gain j)

theorem weighted_classK (R : HardSpec σ κ) {j : HardRow σ κ} {i : ℕ}
    (h : ClassKOn (R.gain j i) (Ici 0)) : ClassKOn (R.α j i) (Ici 0) :=
  (h.penaltyGain_iff (p := R.weight j) (mem_Ici.mpr le_rfl)
    (mem_Ici.mpr zero_le_one) zero_lt_one).mpr (R.positive j i)

/-- The first-order choice with identity gains on the entire real line. -/
def unitLinear : HardSpec σ κ where
  safetyOrder _ := 1
  stateOrder _ := 1
  safety_pos _ := one_pos
  state_pos _ := one_pos
  weight _ _ := 1
  positive _ _ := one_pos
  gain _ _ := id

theorem unitLinear_order (j : HardRow σ κ) : unitLinear.order j = 1 := by
  rcases j with j | (i | i) <;> rfl

end HardSpec

variable {E U ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] (P : FreeOCP E U ι κ σ)

def hardBarrier : HardRow σ κ → E → ℝ :=
  Sum.elim P.b (Sum.elim (fun i x ↦ P.states.upper i - P.states.coord i x)
    (fun i x ↦ P.states.coord i x - P.states.lower i))

theorem hardBarrier_iff (x : E) :
    (∀ j, 0 ≤ P.hardBarrier j x) ↔ (∀ j, 0 ≤ P.b j x) ∧ x ∈ P.states.inputs := by
  constructor
  · intro h
    exact ⟨fun j ↦ h (.inl j), fun i ↦ ⟨sub_nonneg.mp (h (.inr (.inr i))),
      sub_nonneg.mp (h (.inr (.inl i)))⟩⟩
  · rintro ⟨hb, hx⟩ (j | (i | i))
    · exact hb j
    · exact sub_nonneg.mpr (hx i).2
    · exact sub_nonneg.mpr (hx i).1

variable (R : HardSpec σ κ)

/-- Recursive nominal residual. The final coefficient is checked separately
when using the printed Lie expansion. -/
def hardValue (j : HardRow σ κ) (t : ℝ) (x : E) (u : U) : ℝ :=
  P.sys.hocbfValue (P.hardBarrier j ∘ Prod.snd) (R.α j) (R.order j) (t, x) u

/-- The projection of an additive disturbance in the last differentiated level. -/
def hardGradient (j : HardRow σ κ) (t : ℝ) (x : E) : E →L[ℝ] ℝ :=
  fderiv ℝ (fun z ↦ P.sys.hocbfPsi (P.hardBarrier j ∘ Prod.snd)
    (R.α j) (R.order j - 1) (t, z)) x

/-- Equations (8.24)–(8.26) with the input box (2.19) at M = 0.
At M ≥ 0 only the final row is tightened here. Lower levels are separate. -/
def hardInputs (M t : ℝ) (x : E) : Set U :=
  {u ∈ P.sys.inputs | ∀ j, ‖P.hardGradient R j t x‖ * M ≤ P.hardValue R j t x u}

/-- Literal state-only expansion, including the lower gain derivatives in O(b). -/
def printedValue (j : HardRow σ κ) (x : E) (u : U) : ℝ :=
  P.sys.autonomousValue (P.hardBarrier j) (R.α j) (R.order j) x u

/-- The differentiability conditions apply term by term. Equality of the
leading input coefficient is an independent hypothesis. -/
structure ExpansionAt (j : HardRow σ κ) (t : ℝ) (x : E) : Prop where
  drift : ∀ i < R.order j, Differentiable ℝ (P.sys.iteratedLieF (P.hardBarrier j) i)
  gains : ∀ i k, i + k + 1 < R.order j → Differentiable ℝ
    (P.sys.iteratedLieF (R.α j i ∘ P.sys.autonomousPsi (P.hardBarrier j) (R.α j) i) k)
  leading : P.sys.timeLieG (P.sys.hocbfPsi (P.hardBarrier j ∘ Prod.snd) (R.α j)
    (R.order j - 1)) (t, x) = P.sys.lieG (P.sys.iteratedLieF (P.hardBarrier j)
      (R.order j - 1)) x

theorem hardValue_eq_printed (j : HardRow σ κ) (t : ℝ) (x : E) (u : U)
    (h : P.ExpansionAt R j t x) : P.hardValue R j t x u = P.printedValue R j x u :=
  (ControlAffineSystem.hocbfValue_autonomous_eq_bookValue h.drift h.gains
    h.leading (R.order_pos j) u).trans
    (P.sys.bookValue_autonomous _ _ (R.order_pos j) (t, x) u)

theorem mem_hardInputs_zero_iff (t : ℝ) (x : E) (u : U)
    (h : ∀ j, P.ExpansionAt R j t x) :
    u ∈ P.hardInputs R 0 t x ↔ u ∈ P.box.inputs ∧ ∀ j, 0 ≤ P.printedValue R j x u := by
  simp only [hardInputs, mem_ofPred_eq, P.inputs_eq, mul_zero,
    fun j ↦ P.hardValue_eq_printed R j t x u (h j)]

theorem hardValue_unitLinear (j : HardRow σ κ) (t : ℝ) (x : E) (u : U) :
    P.hardValue HardSpec.unitLinear j t x u =
      fderiv ℝ (P.hardBarrier j) x (P.sys.f x + P.sys.g x u) + P.hardBarrier j x := by
  rw [hardValue, HardSpec.unitLinear_order, ControlAffineSystem.hocbfValue,
    ControlAffineSystem.hocbfPsi_autonomous, map_add]
  change fderiv ℝ (P.hardBarrier j) x (P.sys.f x) + 1 * P.hardBarrier j x +
    fderiv ℝ (P.hardBarrier j) x (P.sys.g x u) = _
  rw [one_mul, add_right_comm]

theorem hardGradient_unitLinear (j : HardRow σ κ) (t : ℝ) (x : E) :
    P.hardGradient HardSpec.unitLinear j t x = fderiv ℝ (P.hardBarrier j) x := by
  rw [hardGradient, HardSpec.unitLinear_order]
  rfl

end SafeAutonomyCBF.FreeOCP
