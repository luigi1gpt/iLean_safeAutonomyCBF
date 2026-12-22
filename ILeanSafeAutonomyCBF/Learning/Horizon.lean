module

public import ILeanSafeAutonomyCBF.Dynamics.ConstantInput
public import ILeanSafeAutonomyCBF.Learning.FeedbackReplay
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-!
# Composite obstacles, full holds and stationary optima (§5.2.6)

The unsafe union is represented by its separate smooth rows. Keep all
components of a composite obstacle together when testing dependence on the
initial state. A positive finite-window label does not imply goal progress.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.Learning.Online

variable {P E U J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] (O : Online P E U J)

/-- Definition 5.1 for a group of rows retained as one obstacle. The
comparison domain must consist of physically feasible starts. -/
def IrregularOn (θ : P) (physical : E → Prop) (D : Set E) : Prop :=
  (∀ x ∈ D, physical x) ∧ 0 < O.steps ∧
    ∃ x ∈ D, ∃ y ∈ D, O.HasQPPath θ O.steps x ∧ ¬ O.HasQPPath θ O.steps y

/-- n complete optimal holds of the original or augmented problem. No
screen or goal condition is implicit. At n = 0 only the initial state is read. -/
structure Window (θ : P) (old : Option (StateClassifier E J)) (x : E)
    (r : Trial E U) (n : ℕ) : Prop where
  start : r.x (O.τ.tick 0) = x
  optimal : ∀ i < n, (O.feedbackProblem θ old (O.τ.tick i, r.x (O.τ.tick i))).IsOptimal
    (r.z i)
  ode : ∀ i < n, IsSolutionOn (O.S.closedLoop fun _ ↦ (r.z i).1) r.x
    (Icc (O.τ.tick i) (O.τ.tick (i + 1)))

/-- A stationary decision is optimal at this state on every tick.
Other optimal decisions may be allowed if they use the same physical input. -/
structure Stationary (θ : P) (old : Option (StateClassifier E J)) (x : E)
    (z : U × ℝ) : Prop where
  field : O.S.f x + O.S.g x z.1 = 0
  optimal : ∀ i, (O.feedbackProblem θ old (O.τ.tick i, x)).IsOptimal z
  forced : ∀ i w, (O.feedbackProblem θ old (O.τ.tick i, x)).IsOptimal w → w.1 = z.1

variable {O} {θ : P} {x y : E} {z : U × ℝ} {r : Trial E U} {n k : ℕ}
  {old : Option (StateClassifier E J)} {C : StateClassifier E J}

/-- A short obstruction excludes every longer positive replay. -/
theorem irregularOn_of_prefix {physical : E → Prop} {D : Set E}
    (hd : ∀ v ∈ D, physical v) (hx : x ∈ D) (hy : y ∈ D)
    (hp : O.HasQPPath θ O.steps x) (hk : 0 < k) (hle : k ≤ O.steps)
    (hf : ¬ O.HasQPPath θ k y) : O.IrregularOn θ physical D :=
  ⟨hd, hk.trans_le hle, x, hx, y, hy, hp, fun h ↦ hf (h.prefix hk hle)⟩

/-- Applying the group test to a single isolated row recovers Definition 5.1. -/
theorem isolated_irregularOn_iff {physical : E → Prop} {D : Set E} {j : J} :
    (O.isolated j).IrregularOn θ physical D ↔
      (∀ v ∈ D, physical v) ∧ O.IsIrregularObstacle θ j D := Iff.rfl

/-- A complete baseline window is precisely a physical optimal prefix. -/
theorem window_none_iff :
    O.Window θ none x r n ↔ O.ReplaysTo θ x r n :=
  ⟨fun h ↦ ⟨h.start, h.optimal, h.ode⟩, fun h ↦ ⟨h.start, h.optimal, h.ode⟩⟩

/-- A full SP1 execution gives a baseline window including the last hold. -/
theorem Solves.window (h : O.Solves θ r) : O.Window θ none O.initial r O.steps :=
  ⟨h.start, h.optimal, h.ode⟩

/-- Retaining an entire baseline replay requires that its selected controls
pass all learned rows at the same states. No uniqueness assumption is needed. -/
theorem Window.retained_iff (h : O.Window θ none x r n) :
    O.Window θ (some C) x r n ↔
      ∀ i < n, (r.z i).1 ∈ C.jointInputs O.S (r.x (O.τ.tick i)) :=
  ⟨fun a i hi ↦ (optimal_augmented_iff (h.optimal i hi)).mp (a.optimal i hi),
    fun hu ↦ ⟨h.start, fun i hi ↦
      (optimal_augmented_iff (h.optimal i hi)).mpr (hu i hi), h.ode⟩⟩

/-- n nonempty holds certify n successful QP calls. The reverse direction
would additionally need a final optimizer and a last solution segment. -/
theorem Window.label (h : O.Window θ old x r n) (hn : 0 < n) :
    O.feedbackLabel θ n old x 1 n :=
  ⟨n - 1, by omega, by omega, r, h.start, fun i hi ↦ h.optimal i (by omega),
    fun i hi ↦ h.ode i (by omega), .inl ⟨rfl, rfl, _, (h.optimal _ (by omega)).1⟩⟩

/-- A learned model which retains the equilibrium command cannot unstick
the system. Any new minimizer must also minimize the original problem. -/
theorem Stationary.augment (h : O.Stationary θ none x z)
    (hu : z.1 ∈ C.jointInputs O.S x) : O.Stationary θ (some C) x z := by
  have hz (i : ℕ) : (O.augmented θ C (O.τ.tick i, x)).IsOptimal z :=
    (optimal_augmented_iff (h.optimal i)).mpr hu
  refine ⟨h.field, hz, ?_⟩
  intro i w hw
  exact h.forced i w ⟨(augmented_feasible_iff.mp hw.1).1,
    fun v hv ↦ (hw.2 z (hz i).1).trans ((h.optimal i).2 v hv)⟩

/-- Repeating the stationary command really solves the ODE on every hold. -/
theorem Stationary.window (h : O.Stationary θ old x z) (n : ℕ) :
    O.Window θ old x ⟨fun _ ↦ x, fun _ ↦ z⟩ n := by
  refine ⟨rfl, fun i _ ↦ h.optimal i, ?_⟩
  intro i _ t _
  change HasDerivWithinAt (fun _ ↦ x) (O.S.f x + O.S.g x z.1) _ t
  rw [h.field]
  exact (hasDerivAt_const t _).hasDerivWithinAt

/-- An equilibrium may have a positive label at every finite depth. -/
theorem Stationary.label (h : O.Stationary θ old x z) (hn : 0 < n) :
    O.feedbackLabel θ n old x 1 n :=
  (h.window n).label hn

/-- Uniqueness on each held segment forces every such execution to be
constant throughout its closed horizon, including the final endpoint. -/
theorem Stationary.fixed (h : O.Stationary θ old x z) (w : O.Window θ old x r n) :
    ∀ t ∈ Icc (O.τ.tick 0) (O.τ.tick n), r.x t = x := by
  induction n with
  | zero =>
    intro t ht
    rw [Icc_self, mem_singleton_iff] at ht
    exact ht.symm ▸ w.start
  | succ n ih =>
    have prev := ih ⟨w.start, fun i hi ↦ w.optimal i (by omega),
      fun i hi ↦ w.ode i (by omega)⟩
    have he := prev _ ⟨O.τ.strict.monotone (Nat.zero_le n), le_rfl⟩
    have ho := w.optimal n (Nat.lt_succ_self n)
    rw [he] at ho
    have hd := w.ode n (Nat.lt_succ_self n)
    rw [h.forced n _ ho] at hd
    intro t ht
    rcases le_total t (O.τ.tick n) with ht' | ht'
    · exact prev t ⟨ht.1, ht'⟩
    · exact ControlAffineSystem.constantInput_unique hd
        ((h.window (n + 1)).ode n (Nat.lt_succ_self n)) he ⟨ht', ht.2⟩

/-- To reach a target within the sampled horizon, it suffices to spend
a fixed positive amount of a nonnegative budget on each pre-hit step. -/
theorem Window.hits_of_progress (h : O.Window θ old x r n)
    {D : Set E} {V : E → ℝ} {δ : ℝ} (hδ : 0 < δ) (hbudget : V x / δ < n)
    (hend : 0 ≤ V (r.x (O.τ.tick n)))
    (hstep : ∀ i < n, r.x (O.τ.tick i) ∉ D →
      V (r.x (O.τ.tick (i + 1))) + δ ≤ V (r.x (O.τ.tick i))) :
    ∃ i ≤ n, r.x (O.τ.tick i) ∈ D := by
  by_contra! hno
  have hb (i : ℕ) (hi : i ≤ n) : V (r.x (O.τ.tick i)) + i * δ ≤ V x := by
    induction i with
    | zero => simp [h.start]
    | succ i ih =>
      have hp := hstep i hi (hno i (by omega))
      rw [Nat.cast_succ]
      nlinarith [ih (by omega)]
  exact (div_lt_iff₀ hδ).mp hbudget |>.not_ge
    ((le_add_of_nonneg_left hend).trans (hb n le_rfl))

end SafeAutonomyCBF.Learning.Online
