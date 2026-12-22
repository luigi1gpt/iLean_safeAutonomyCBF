module

public import ILeanSafeAutonomyCBF.Learning.Online

set_option linter.style.header false

/-!
# Obstacle regularity and state labels (§§5.2.1–5.2.3)

Fix the dynamics, the clock, the parameter, the decision horizon and the
domain of OCP-feasible starts before comparing starts in Definition 5.1.
Checking n QPs uses n−1 intersample transitions. A failed integration or
a missing optimizer does not certify that a QP has empty feasible set.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.Learning

/-- Subtract the obstacle position, retaining the rest of the state. -/
def relativeState {A B : Type*} [Sub A] (c : A) (x : A × B) : A × B :=
  (x.1 - c, x.2)

/-- Simultaneous translation preserves the features. Transfer of the
physical labels is a distinct requirement. -/
theorem relativeState_translate {A B : Type*} [AddCommGroup A]
    (c d : A) (x : A × B) :
    relativeState (c + d) (x.1 + d, x.2) = relativeState c x := by
  simp [relativeState]

/-- Exact agreement on the specified set for a state classifier (5.20).
F may describe a fixed selection of solutions or existence of a QP path. -/
def FitsStates {E Z : Type*} (z : E → Z) (H : Z → ℝ) (F : E → Prop) (samples : Set E) :
    Prop := ∀ x ∈ samples, 0 ≤ H (z x) ↔ F x

/-- A sign classifier on features can reproduce the labels exactly iff
states with equal features have equal labels on the comparison domain.
No regularity or trainability of this classifier is claimed. -/
theorem exists_fitsStates_iff {E Z : Type*} {z : E → Z} {F : E → Prop} {D : Set E} :
    (∃ H, FitsStates z H F D) ↔
      ∀ x ∈ D, ∀ y ∈ D, z x = z y → (F x ↔ F y) := by
  classical
  constructor
  · rintro ⟨H, h⟩ x hx y hy he
    rw [← h x hx, ← h y hy, he]
  · intro h
    refine ⟨fun w ↦ if ∃ y ∈ D, z y = w ∧ F y then 1 else -1, ?_⟩
    intro x hx
    dsimp only
    split
    · next he =>
        obtain ⟨y, hy, he, hf⟩ := he
        exact iff_of_true zero_le_one ((h y hy x hx he).mp hf)
    · next he =>
        exact iff_of_false (not_le.mpr (neg_lt_zero.mpr zero_lt_one))
          (fun hf ↦ he ⟨x, hx, rfl, hf⟩)

namespace Online

variable {P E U J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] (O : Online P E U J)

/-- Definition 5.1. For autonomous outputs this set is independent of t. -/
def unsafeSet (j : J) (t : ℝ) : Set E := {x | O.b j (t, x) < 0}

/-- Test one obstacle at a time, preserving its own family and gains. -/
def isolated (j : J) : Online P E U Unit where
  S := O.S
  τ := O.τ
  steps := O.steps
  initial := O.initial
  b := fun _ ↦ O.b j
  Family := O.Family
  kind := fun _ ↦ O.kind j
  order := O.order
  scale := O.scale
  exponent := O.exponent
  V := O.V
  rate := O.rate
  C := O.C
  weight := O.weight
  weight_nonneg := O.weight_nonneg

/-- A real prefix reaching decision k from the variable start x.
The initial screening of Algorithm 1 is separate from QP feasibility. -/
structure ReplaysTo (θ : P) (x : E) (r : Trial E U) (k : ℕ) : Prop where
  start : r.x (O.τ.tick 0) = x
  optimal : ∀ i < k, (O.problem θ (O.τ.tick i, r.x (O.τ.tick i))).IsOptimal (r.z i)
  ode : ∀ i < k, IsSolutionOn (O.S.closedLoop fun _ ↦ (r.z i).1) r.x
    (Icc (O.τ.tick i) (O.τ.tick (i + 1)))

/-- A recorded ±1 label for n QPs. Stop on the first infeasible decision
or check feasibility at the last decision after an optimal prefix. -/
def QPLabel (θ : P) (n : ℕ) (x : E) (r : Trial E U) (ℓ : ℤ) : Prop :=
  ∃ k < n, O.ReplaysTo θ x r k ∧
    ((ℓ = 1 ∧ k + 1 = n ∧ (O.problem θ (O.τ.tick k, r.x (O.τ.tick k))).IsFeasible) ∨
     (ℓ = -1 ∧ ¬ (O.problem θ (O.τ.tick k, r.x (O.τ.tick k))).IsFeasible))

/-- At least one choice of the intervening optimizers passes. -/
def HasQPPath (θ : P) (n : ℕ) (x : E) : Prop :=
  ∃ r, O.QPLabel θ n x r 1

/-- Definition 5.1 on a specified nonempty domain D of OCP-feasible starts.
Use the full horizon in O for this comparison, before choosing a sampling
depth. Constancy includes the case of failure at every start. -/
def IsRegularObstacle (θ : P) (j : J) (D : Set E) : Prop :=
  D.Nonempty ∧ 0 < O.steps ∧ ∀ x ∈ D, ∀ y ∈ D,
    (O.isolated j).HasQPPath θ O.steps x ↔ (O.isolated j).HasQPPath θ O.steps y

/-- Witnesses of dependence on the starting state for the same obstacle. -/
def IsIrregularObstacle (θ : P) (j : J) (D : Set E) : Prop :=
  0 < O.steps ∧ ∃ x ∈ D, ∃ y ∈ D,
    (O.isolated j).HasQPPath θ O.steps x ∧ ¬ (O.isolated j).HasQPPath θ O.steps y

/-- The two sampling depths of §5.2.3. Any finite depth above one is
permitted for irregular obstacles. -/
def LabelDepth (θ : P) (j : J) (D : Set E) (n : ℕ) : Prop :=
  (O.IsRegularObstacle θ j D ∧ n = 1) ∨ (O.IsIrregularObstacle θ j D ∧ 1 < n)

variable {O} {θ : P} {x : E} {r : Trial E U} {k n : ℕ} {j : J} {D : Set E}

/-- The single hard row still needs an admissible input. -/
theorem isolated_feasible_iff {y : ℝ × E} :
    ((O.isolated j).problem θ y).IsFeasible ↔ ∃ u ∈ O.S.inputs, 0 ≤ O.value θ j y u := by
  rw [isFeasible_iff]
  exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨u, hu, h ()⟩, fun ⟨u, hu, h⟩ ↦ ⟨u, hu, fun _ ↦ h⟩⟩

/-- The positive label checks every QP, with no requirement of a hold
after the last one. The empty window carries no label. -/
theorem positive_label_iff :
    O.QPLabel θ n x r 1 ↔ 0 < n ∧ O.ReplaysTo θ x r (n - 1) ∧
      ∀ i < n, (O.problem θ (O.τ.tick i, r.x (O.τ.tick i))).IsFeasible := by
  constructor
  · rintro ⟨i, hi, hp, (⟨_, rfl, hf⟩ | ⟨h, _⟩)⟩
    · refine ⟨Nat.succ_pos _, hp, fun a ha ↦ ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ha) with rfl | h
      · exact hf
      · exact ⟨_, (hp.optimal _ h).1⟩
    · contradiction
  · rintro ⟨hn, hp, hf⟩
    exact ⟨n - 1, by omega, hp, .inl ⟨rfl, by omega, hf _ (by omega)⟩⟩

/-- A negative label needs an actual infeasible QP after a valid prefix. -/
theorem negative_label_iff :
    O.QPLabel θ n x r (-1) ↔ ∃ i < n, O.ReplaysTo θ x r i ∧
      ¬ (O.problem θ (O.τ.tick i, r.x (O.τ.tick i))).IsFeasible := by
  constructor
  · rintro ⟨i, hi, hp, (⟨h, _⟩ | ⟨_, hf⟩)⟩
    · contradiction
    · exact ⟨i, hi, hp, hf⟩
  · rintro ⟨i, hi, hp, hf⟩
    exact ⟨i, hi, hp, .inr ⟨rfl, hf⟩⟩

/-- Opposite labels exclude one another for the very same replay. -/
theorem QPLabel.not_positive (h : O.QPLabel θ n x r (-1)) : ¬ O.QPLabel θ n x r 1 := by
  obtain ⟨i, hi, _, hf⟩ := negative_label_iff.mp h
  exact fun hp ↦ hf ((positive_label_iff.mp hp).2.2 i hi)

/-- One-step labels query exactly (5.3) at the start. -/
theorem hasQPPath_one_iff :
    O.HasQPPath θ 1 x ↔ (O.problem θ (O.τ.tick 0, x)).IsFeasible := by
  constructor
  · rintro ⟨r, h⟩
    obtain ⟨_, hp, hf⟩ := positive_label_iff.mp h
    rw [← hp.start]
    exact hf 0 Nat.zero_lt_one
  · intro h
    refine ⟨⟨fun _ ↦ x, fun _ ↦ 0⟩, positive_label_iff.mpr
      ⟨Nat.zero_lt_one, ⟨rfl, by simp, by simp⟩, ?_⟩⟩
    intro i hi
    obtain rfl : i = 0 := by omega
    exact h

/-- Restriction preserves the selection, not just the existence of some
other sequence of decisions. -/
theorem QPLabel.prefix (h : O.QPLabel θ n x r 1) (hk : 0 < k) (hle : k ≤ n) :
    O.QPLabel θ k x r 1 := by
  obtain ⟨_, hp, hf⟩ := positive_label_iff.mp h
  exact positive_label_iff.mpr ⟨hk, ⟨hp.start, fun i hi ↦ hp.optimal i (by omega),
    fun i hi ↦ hp.ode i (by omega)⟩, fun i hi ↦ hf i (hi.trans_le hle)⟩

/-- Existence becomes more restrictive as the positive window grows. -/
theorem HasQPPath.prefix (h : O.HasQPPath θ n x) (hk : 0 < k) (hle : k ≤ n) :
    O.HasQPPath θ k x := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r, hr.prefix hk hle⟩

/-- A full SP1 solution witnesses a positive label on a nonempty horizon. -/
theorem Solves.positive_label (h : O.Solves θ r) (hn : 0 < O.steps) :
    O.QPLabel θ O.steps O.initial r 1 :=
  positive_label_iff.mpr ⟨hn, ⟨h.start, fun i hi ↦ h.optimal i (by omega),
    fun i hi ↦ h.ode i (by omega)⟩, fun i hi ↦ ⟨_, (h.optimal i hi).1⟩⟩

/-- The two branches exhaust the intended domain, excluding empty domains
and zero decision horizons. -/
theorem irregular_iff_not_regular (hd : D.Nonempty) (hn : 0 < O.steps) :
    O.IsIrregularObstacle θ j D ↔ ¬ O.IsRegularObstacle θ j D := by
  constructor
  · rintro ⟨_, x, hx, y, hy, hp, hf⟩ h
    exact hf ((h.2.2 x hx y hy).mp hp)
  · intro h
    by_contra hno
    apply h
    exact ⟨hd, hn, fun x hx y hy ↦
      ⟨fun hp ↦ by_contra fun hf ↦ hno ⟨hn, x, hx, y, hy, hp, hf⟩,
       fun hp ↦ by_contra fun hf ↦ hno ⟨hn, y, hy, x, hx, hp, hf⟩⟩⟩

/-- Regularity transfers a single positive witness. Without such a
witness even the constant-false predicate is regular. -/
theorem IsRegularObstacle.all_of_witness (h : O.IsRegularObstacle θ j D)
    (hx : x ∈ D) (hp : (O.isolated j).HasQPPath θ O.steps x) :
    ∀ y ∈ D, (O.isolated j).HasQPPath θ O.steps y :=
  fun y hy ↦ (h.2.2 x hx y hy).mp hp

end Online
end SafeAutonomyCBF.Learning
