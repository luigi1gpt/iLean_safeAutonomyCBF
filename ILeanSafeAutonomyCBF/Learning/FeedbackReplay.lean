module

public import ILeanSafeAutonomyCBF.Learning.AugmentedQP
public import ILeanSafeAutonomyCBF.Learning.FeedbackTraining

set_option linter.style.header false

/-!
# QP evidence for feedback training (Figure 5.5)

A row of the training batch needs a real solver verdict. A depth of one
uses the diagram literally. Longer windows use the convention of §5.2.3:
the first failure counts once, including the call which failed. A missing
optimizer or a missing trajectory gives no evidence of infeasibility.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.Learning.Online

variable {P E U J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] (O : Online P E U J)

/-- The baseline (5.3) or the most recently fitted model in (5.22). -/
def feedbackProblem (θ : P) (old : Option (StateClassifier E J)) (y : ℝ × E) :
    PointProblem U :=
  old.elim (O.problem θ y) fun C ↦ O.augmented θ C y

/-- A prefix of k actual optimal holds and the next QP call. -/
def feedbackLabel (θ : P) (n : ℕ) (old : Option (StateClassifier E J)) (x : E)
    (ℓ : ℤ) (q : ℕ) : Prop :=
  ∃ k < n, q = k + 1 ∧ ∃ r : Trial E U, r.x (O.τ.tick 0) = x ∧
    (∀ i < k, (O.feedbackProblem θ old (O.τ.tick i, r.x (O.τ.tick i))).IsOptimal (r.z i)) ∧
    (∀ i < k, IsSolutionOn (O.S.closedLoop fun _ ↦ (r.z i).1) r.x
      (Icc (O.τ.tick i) (O.τ.tick (i + 1)))) ∧
    ((ℓ = 1 ∧ q = n ∧ (O.feedbackProblem θ old (O.τ.tick k, r.x (O.τ.tick k))).IsFeasible) ∨
      (ℓ = -1 ∧ ¬ (O.feedbackProblem θ old (O.τ.tick k, r.x (O.τ.tick k))).IsFeasible))

/-- Figure 5.5 trains per unsafe set. Use the isolated problem to train a
single type. The safety screen can include higher initial levels. -/
def feedbackProtocol {I : Type*} (A : Online P E U Unit) (θ : P) (n : ℕ)
    (safe : E → Prop) (unbiased : Feedback.Batch I E → Finset I → Finset I → Prop)
    (fit : Finset (I × E × ℤ) → StateClassifier E Unit → Prop)
    (ε : ℝ) (hε : 0 < ε) : Feedback.Protocol I E (StateClassifier E Unit) where
  safe := safe
  score C := C.H ()
  label := A.feedbackLabel θ n
  unbiased := unbiased
  fit := fit
  ε := ε
  positive := hε

variable {O} {θ : P} {x : E} {ℓ : ℤ} {q n : ℕ} {old : Option (StateClassifier E J)}

/-- Forgetting the number of calls before the first fit gives exactly the
previous signed replay semantics, including the empty horizon. -/
theorem feedbackLabel_none_iff :
    (∃ q, O.feedbackLabel θ n none x ℓ q) ↔ ∃ r, O.QPLabel θ n x r ℓ := by
  constructor
  · rintro ⟨_, k, hk, rfl, r, hs, ho, hd, hf⟩
    exact ⟨r, k, hk, ⟨hs, ho, hd⟩, hf⟩
  · rintro ⟨r, k, hk, hr, hf⟩
    exact ⟨k + 1, k, hk, rfl, r, hr.start, hr.optimal, hr.ode, hf⟩

/-- A positive label spends the whole budget. A negative one can stop early. -/
theorem feedbackLabel_calls (h : O.feedbackLabel θ n old x ℓ q) :
    0 < q ∧ q ≤ n ∧ (ℓ = 1 → q = n) := by
  obtain ⟨k, hk, rfl, _, _, _, _, hf⟩ := h
  refine ⟨Nat.succ_pos _, hk, ?_⟩
  rcases hf with h | h
  · exact fun _ ↦ h.2.1
  · simp [h.1]

/-- Both signs in the literal one-call flowchart. -/
theorem feedbackLabel_one_iff :
    O.feedbackLabel θ 1 old x ℓ q ↔ q = 1 ∧
      ((ℓ = 1 ∧ (O.feedbackProblem θ old (O.τ.tick 0, x)).IsFeasible) ∨
       (ℓ = -1 ∧ ¬ (O.feedbackProblem θ old (O.τ.tick 0, x)).IsFeasible)) := by
  constructor
  · rintro ⟨k, hk, rfl, r, rfl, _, _, hf⟩
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
    exact ⟨rfl, hf.imp (fun h ↦ ⟨h.1, h.2.2⟩) id⟩
  · rintro ⟨rfl, h⟩
    exact ⟨0, Nat.zero_lt_one, rfl, ⟨fun _ ↦ x, fun _ ↦ 0⟩, rfl,
      by simp, by simp, h.imp (fun h ↦ ⟨h.1, rfl, h.2⟩) id⟩

/-- A successful augmented replay exhibits original pointwise feasibility
at every visited decision. Its intervening optimizers can differ from (5.3). -/
theorem feedbackLabel_original {C : StateClassifier E J}
    (h : O.feedbackLabel θ n (some C) x 1 q) :
    ∃ r : Trial E U, r.x (O.τ.tick 0) = x ∧
      (∀ i, i + 1 < n → IsSolutionOn (O.S.closedLoop fun _ ↦ (r.z i).1) r.x
        (Icc (O.τ.tick i) (O.τ.tick (i + 1)))) ∧
      ∀ i < n, (O.problem θ (O.τ.tick i, r.x (O.τ.tick i))).IsFeasible := by
  obtain ⟨k, hk, rfl, r, hs, ho, hd, (⟨_, rfl, hf⟩ | ⟨he, _⟩)⟩ := h
  · refine ⟨r, hs, fun i hi ↦ hd i (Nat.lt_of_succ_lt_succ hi), fun i hi ↦ ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
    · obtain ⟨z, hz⟩ := hf
      exact ⟨z, (augmented_feasible_iff.mp hz).1⟩
    · exact ⟨_, (augmented_feasible_iff.mp (ho i hlt).1).1⟩
  · contradiction

/-- A replacement model preserves pointwise feasibility if it keeps the old
common inputs. This compares row sets, independently of classification accuracy. -/
theorem augmented_mono {C D : StateClassifier E J} {y : ℝ × E}
    (h : C.jointInputs O.S y.2 ⊆ D.jointInputs O.S y.2) :
    (O.augmented θ C y).feasibleSet ⊆ (O.augmented θ D y).feasibleSet := by
  intro z hz
  obtain ⟨hz', hu⟩ := augmented_feasible_iff.mp hz
  exact augmented_feasible_iff.mpr ⟨hz', h hu⟩

end SafeAutonomyCBF.Learning.Online
