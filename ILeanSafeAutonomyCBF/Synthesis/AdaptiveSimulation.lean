module

public import ILeanSafeAutonomyCBF.Synthesis.AdaptiveFeasibility
public import ILeanSafeAutonomyCBF.Synthesis.RelaxationFeasibility

set_option linter.style.header false

/-! # Comparing optimal executions in Section 6.3.2

An instantaneous projection forgets costs, execution and successors.
A forward match suffices for one successful branch. Transferring a guarantee
for every optimizer requires coverage in the opposite direction as well.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.AdaptiveComparison

/-- E and U are the common physical state and input. Each method can have
its own auxiliary state Z, decision W and execution witness H. Separate
existence of an execution from the checks performed on that execution. -/
structure Sampled (E U Z W H : Type*) where
  feasible : ℕ → E × Z → Prop
  optimal : ℕ → E × Z → W → Prop
  command : W → U
  run : ℕ → E × Z → W → H → Prop
  valid : ℕ → E × Z → W → H → Prop
  next : ℕ → H → E × Z

namespace Sampled

variable {E U Z W H Z' W' H' : Type*} (P : Sampled E U Z W H) (R : Sampled E U Z' W' H')

/-- Some sequence of optimal decisions and valid executions reaches a
feasible terminal node. This does not allow an arbitrary feasible policy. -/
def SomeRun : ℕ → ℕ → E × Z → Prop
  | 0, k, x => P.feasible k x
  | n + 1, k, x => ∃ w h, P.optimal k x w ∧ P.run k x w h ∧ P.valid k x w h ∧
      SomeRun n (k + 1) (P.next k h)

/-- No empty optimizer or execution set is allowed at a nonterminal node. -/
def AllRuns : ℕ → ℕ → E × Z → Prop
  | 0, k, x => P.feasible k x
  | n + 1, k, x => (∃ w, P.optimal k x w) ∧
    ∀ w, P.optimal k x w → (∃ h, P.run k x w h) ∧
      ∀ h, P.run k x w h → P.valid k x w h ∧ AllRuns n (k + 1) (P.next k h)

theorem some_of_all {n k : ℕ} {x : E × Z} (a : P.AllRuns n k x) : P.SomeRun n k x := by
  induction n generalizing k x with
  | zero => exact a
  | succ n ih =>
    rw [AllRuns] at a
    obtain ⟨w, hw⟩ := a.1
    obtain ⟨h, hh⟩ := (a.2 w hw).1
    obtain ⟨hv, hn⟩ := (a.2 w hw).2 h hh
    exact ⟨w, h, hw, hh, hv, ih hn⟩

/-- Auxiliary states may differ, but the physical states must coincide. -/
def Linked (L : ℕ → E × Z → E × Z' → Prop) (k : ℕ) (x : E × Z) (y : E × Z') : Prop :=
  x.1 = y.1 ∧ L k x y

variable {P R} {L : ℕ → E × Z → E × Z' → Prop}
  {n k T : ℕ} {x : E × Z} {y : E × Z'}

/-- Lift a successful branch, preserving physical inputs. A different
target optimizer can be used for each source execution. -/
theorem some_transfer
    (terminal : ∀ i a b, Linked L i a b → P.feasible i a → R.feasible i b)
    (lift : ∀ i < T, ∀ a b, Linked L i a b →
      ∀ w h, P.optimal i a w → P.run i a w h → P.valid i a w h →
      ∃ v g, P.command w = R.command v ∧ R.optimal i b v ∧ R.run i b v g ∧
        R.valid i b v g ∧ Linked L (i + 1) (P.next i h) (R.next i g))
    (ht : k + n ≤ T) (hl : Linked L k x y) (hp : P.SomeRun n k x) :
    R.SomeRun n k y := by
  induction n generalizing k x y with
  | zero => exact terminal k x y hl hp
  | succ n ih =>
    obtain ⟨w, h, hw, hh, hv, hn⟩ := hp
    obtain ⟨v, g, _, hv', hg, hc, hl'⟩ := lift k (by omega) x y hl w h hw hh hv
    exact ⟨v, g, hv', hg, hc, ih (by omega : k + 1 + n ≤ T) hl' hn⟩

/-- Every target optimum must match a source optimum with the same physical
command. Every target execution must have a matching source execution.
The two existence obligations prevent vacuous transfer at a dead end. -/
theorem all_transfer
    (terminal : ∀ i a b, Linked L i a b → P.feasible i a → R.feasible i b)
    (attain : ∀ i < T, ∀ a b, Linked L i a b →
      (∃ w, P.optimal i a w) → ∃ v, R.optimal i b v)
    (cover : ∀ i < T, ∀ a b, Linked L i a b → ∀ v, R.optimal i b v →
      ∃ w, P.optimal i a w ∧ P.command w = R.command v ∧
        ((∃ h, P.run i a w h) → ∃ g, R.run i b v g) ∧
        ∀ g, R.run i b v g → ∃ h, P.run i a w h ∧
          (P.valid i a w h → R.valid i b v g ∧ Linked L (i + 1) (P.next i h) (R.next i g)))
    (ht : k + n ≤ T) (hl : Linked L k x y) (hp : P.AllRuns n k x) :
    R.AllRuns n k y := by
  induction n generalizing k x y with
  | zero => exact terminal k x y hl hp
  | succ n ih =>
    have hi : k < T := by omega
    rw [AllRuns] at hp ⊢
    refine ⟨attain k hi x y hl hp.1, fun v hv ↦ ?_⟩
    obtain ⟨w, hw, _, he, hc⟩ := cover k hi x y hl v hv
    refine ⟨he (hp.2 w hw).1, fun g hg ↦ ?_⟩
    obtain ⟨h, hh, hlink⟩ := hc g hg
    obtain ⟨hok, hn⟩ := (hp.2 w hw).2 h hh
    exact ⟨(hlink hok).1, ih (by omega : k + 1 + n ≤ T) (hlink hok).2 hn⟩

section Penalty

variable {V : Type*} {m : ℕ} (Q : ℕ → E × Z → PACBF.Program (U × V) m)
  (step : ℕ → E × Z → PACBF.Choice (U × V) m → E × Z → Prop)

/-- The PACBF endpoint API leaves the execution semantics to step.
Safety between samples must be supplied and verified by its caller. -/
def penalty : Sampled E U Z (PACBF.Choice (U × V) m) (E × Z) where
  feasible i a := (Q i a).IsFeasible
  optimal i a := (Q i a).IsOptimal
  command w := w.1.1
  run := step
  valid _ _ _ _ := True
  next _ a := a

theorem penalty_iff :
    (penalty Q step).AllRuns n k x ↔ PACBF.Program.Recursive Q step n k x := by
  induction n generalizing k x with
  | zero => rfl
  | succ n ih =>
    rw [AllRuns, PACBF.Program.Recursive]
    simp only [penalty, true_and] at ih ⊢
    simp only [ih]

end Penalty

section Relaxation

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  {ι : Type*} {D : RACBF.Data E Z} (B : RACBF.Design E Z U ι D) (τ : ℕ → ℝ)

/-- Use the actual hold, both barrier rows, the moving box and physical
safety on the entire closed segment. -/
def relaxation : Sampled E U Z ((U × ℝ) × ℝ) (ℝ → E × Z) where
  feasible i a := (B.point (τ i) a).IsFeasible
  optimal i a := (B.point (τ i) a).IsOptimal
  command w := w.1.1
  run i a w := B.Hold (τ i) (τ (i + 1)) a w.1
  valid i _ w h := ∀ t ∈ Icc (τ i) (τ (i + 1)),
    0 ≤ D.b (h t).1 ∧ w.1 ∈ (B.point t (h t)).hard
  next i h := h (τ (i + 1))

theorem relaxation_iff :
    (relaxation B τ).AllRuns n k x ↔ B.Recursive τ n k x := by
  induction n generalizing k x with
  | zero => rfl
  | succ n ih =>
    rw [AllRuns, RACBF.Design.Recursive]
    simp only [relaxation, PointProblem.HasOptimum] at ih ⊢
    simp only [ih]

end Relaxation

end Sampled

end SafeAutonomyCBF.AdaptiveComparison
