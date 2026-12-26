module

public import ILeanSafeAutonomyCBF.Synthesis.DisturbedHold

set_option linter.style.header false

/-! # Physical and auxiliary commands during a disturbed hold

The reported decision can be rebuilt from a reduced set of coordinates
only if the joint input and the terminal weight agree with those actually
held. Slacks are algebraic and may be selected anew at each instant. No
execution is removed when a command fails this check.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.PACBF

variable {X Y Ω : Type*} {n : ℕ}

/-- The entire joint input and the terminal weight agree. -/
def SameHard (z ref : Choice X n) : Prop :=
  z.1 = ref.1 ∧ z.2.1 = ref.2.1

/-- Only the slacks may be reselected. -/
def Program.HeldFeasible (P : Program X n) (z : Choice X n) : Prop :=
  ∃ δ, P.Feasible (z.1, z.2.1, δ)

/-- No optimization or choice of a new terminal weight is needed. -/
theorem Program.heldFeasible_iff (P : Program X n) (z : Choice X n) :
    P.HeldFeasible z ↔
      z.1 ∈ P.domain ∧ 0 ≤ z.2.1 ∧ 0 ≤ P.offset z.1 + z.2.1 * P.slope := by
  constructor
  · rintro ⟨_, hw, hr, hm, _⟩
    exact ⟨hw, hr, hm⟩
  · rintro ⟨hw, hr, hm⟩
    exact ⟨P.soft z.1, hw, hr, hm, fun _ ↦ le_rfl⟩

/-- Transfer feasibility of a rebuilt decision to the actual held data. -/
theorem SameHard.heldFeasible {P : Program X n} {z ref : Choice X n}
    (h : SameHard z ref) (hf : P.Feasible ref) : P.HeldFeasible z := by
  refine ⟨ref.2.2, ?_⟩
  rw [h.1, h.2]
  exact hf

namespace Program

/-- Keep the original guard and test the reconstruction on the actual
state of the hold. This predicate is used as a guard, never as a flow. -/
def Checked (P : ℕ → ℝ → Y → Program X n)
    (rebuild : ℕ → Choice X n → ℝ → Y → Choice X n)
    (good : ℕ → Choice X n → ℝ → Y → Prop)
    (k : ℕ) (z : Choice X n) (t : ℝ) (y : Y) : Prop :=
  good k z t y ∧ SameHard z (rebuild k z t y) ∧ (P k t y).Feasible (rebuild k z t y)

variable {P : ℕ → ℝ → Y → Program X n}
  {rebuild : ℕ → Choice X n → ℝ → Y → Choice X n}
  {Q : ℕ → Y → Program X n} {policy : ℕ → Y → Choice X n}
  {flow : ℕ → Y → Choice X n → Ω → (ℝ → Y) → Prop}
  {good : ℕ → Choice X n → ℝ → Y → Prop} {Δ : ℝ} {N k : ℕ} {y : Y}

/-- The checked guard yields feasible hard commands at the current point. -/
theorem Checked.heldFeasible {t : ℝ} {z : Choice X n}
    (h : Checked P rebuild good k z t y) : (P k t y).HeldFeasible z :=
  h.2.1.heldFeasible h.2.2

/-- A change of guard is justified only along the same policy and flows.
Every disturbance retains its existence witness and all of its paths. -/
theorem RobustRun.strengthen {guard : ℕ → Choice X n → ℝ → Y → Prop}
    (h : RobustRun Q policy flow good Δ N k y)
    (lift : ∀ j b ω f, flow j b (policy j b) ω f → ∀ t ∈ Icc 0 Δ,
      good j (policy j b) t (f t) → guard j (policy j b) t (f t)) :
    RobustRun Q policy flow guard Δ N k y := by
  induction N generalizing k y with
  | zero => exact h
  | succ N ih =>
    refine ⟨h.1, fun ω ↦ ⟨(h.2 ω).1, fun f hf ↦ ?_⟩⟩
    obtain ⟨h₀, hg, hn⟩ := (h.2 ω).2 f hf
    exact ⟨h₀, fun t ht ↦ lift k y ω f hf t ht (hg t ht), ih hn⟩

/-- For a consistent policy whose original guards certify the rebuilt
commands, the checked formulation preserves the finite-horizon guarantee. -/
theorem robustRun_checked_iff
    (lift : ∀ j b ω f, flow j b (policy j b) ω f → ∀ t ∈ Icc 0 Δ,
      good j (policy j b) t (f t) →
      SameHard (policy j b) (rebuild j (policy j b) t (f t)) ∧
      (P j t (f t)).Feasible (rebuild j (policy j b) t (f t))) :
    RobustRun Q policy flow (Checked P rebuild good) Δ N k y ↔
      RobustRun Q policy flow good Δ N k y :=
  ⟨fun h ↦ h.strengthen fun _ _ _ _ _ _ _ hc ↦ hc.1,
    fun h ↦ h.strengthen fun j b ω f hf t ht hg ↦ ⟨hg, lift j b ω f hf t ht hg⟩⟩

/-- Keep the original safety guard while replacing the rebuilt command
certificate by feasibility of the actual hard data at every instant. -/
theorem RobustRun.heldFeasible
    (h : RobustRun Q policy flow (Checked P rebuild good) Δ N k y) :
    RobustRun Q policy flow
      (fun j z t a ↦ good j z t a ∧ (P j t a).HeldFeasible z) Δ N k y :=
  h.strengthen fun _ _ _ _ _ _ _ hc ↦ ⟨hc.1, hc.heldFeasible⟩

end Program

end SafeAutonomyCBF.PACBF
