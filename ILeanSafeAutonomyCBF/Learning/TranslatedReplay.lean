module

public import ILeanSafeAutonomyCBF.Learning.FeedbackTranslation
public import ILeanSafeAutonomyCBF.Learning.ReplayChoice
import Mathlib.Analysis.Calculus.Deriv.Add

set_option linter.style.header false

/-!
# Translation of actual feedback replays (§5.2.5)

Translate a complete trial in either direction. The last solver call
has a verdict but need not be executed. Matching the number of calls
also identifies the first failed decision of a negative replay.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.Learning

/-- Move the states of all draws, retaining identifiers, queries and verdicts. -/
def Feedback.Batch.translate {I E : Type*} [Add E] (b : Feedback.Batch I E) (d : E) :
    Feedback.Batch I E :=
  { b with state := fun i ↦ b.state i + d }

namespace Online.FeedbackTranslation

variable {P E U J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  {O O' : Online P E U J} {θ : P} {d : E}
  {old old' : Option (StateClassifier E J)}
  (h : O.FeedbackTranslation O' θ d old old')

include h

/-- Each closed hold translates with its endpoint derivatives. -/
theorem window_iff (x : E) (r : Trial E U) (n : ℕ) :
    O'.Window θ old' (x + d) (r.translate d) n ↔ O.Window θ old x r n := by
  have he (i : ℕ) :
      IsSolutionOn (O'.S.closedLoop fun _ ↦ (r.z i).1) (r.translate d).x
        (Icc (O'.τ.tick i) (O'.τ.tick (i + 1))) ↔
      IsSolutionOn (O.S.closedLoop fun _ ↦ (r.z i).1) r.x
        (Icc (O.τ.tick i) (O.τ.tick (i + 1))) := by
    simp only [IsSolutionOn, h.clock, ControlAffineSystem.closedLoop, Trial.translate, h.field,
      hasDerivWithinAt_add_const_iff]
  constructor
  · intro hw
    refine ⟨?_, ?_, fun i hi ↦ (he i).mp (hw.ode i hi)⟩
    · simpa only [Trial.translate, h.clock, add_left_inj] using hw.start
    · simpa only [Trial.translate, h.clock, h.isOptimal_iff] using hw.optimal
  · intro hw
    refine ⟨?_, ?_, fun i hi ↦ (he i).mpr (hw.ode i hi)⟩
    · simp only [Trial.translate, h.clock, hw.start]
    · simpa only [Trial.translate, h.clock, h.isOptimal_iff] using hw.optimal

variable {rule rule' : ℕ → E → U → Prop} {pick pick' : ℕ → E → U}

/-- A set-valued tie-breaking rule can be transported with the plant. -/
theorem follows_iff (ha : ∀ i y u, rule' i (y + d) u ↔ rule i y u)
    (x : E) (r : Trial E U) (n : ℕ) :
    O'.Follows θ old' (x + d) rule' (r.translate d) n ↔ O.Follows θ old x rule r n := by
  constructor
  · intro hr
    refine ⟨(h.window_iff x r n).mp hr.toWindow, ?_⟩
    simpa only [Trial.translate, h.clock, ha] using hr.chosen
  · intro hr
    refine ⟨(h.window_iff x r n).mpr hr.toWindow, ?_⟩
    simpa only [Trial.translate, h.clock, ha] using hr.chosen

/-- For this particular executed prefix it is necessary and sufficient
to agree on selected inputs just at the states actually visited. -/
theorem follows_useInput_iff {x : E} {r : Trial E U} {n : ℕ}
    (hr : O.Follows θ old x (useInput pick) r n) (pick' : ℕ → E → U) :
    O'.Follows θ old' (x + d) (useInput pick') (r.translate d) n ↔
      ∀ i < n, pick' i (r.x (O.τ.tick i) + d) = pick i (r.x (O.τ.tick i)) := by
  constructor
  · intro ht i hi
    have ht' := ht.chosen i hi
    rw [h.clock] at ht'
    exact Eq.trans (Eq.symm ht') (hr.chosen i hi)
  · intro hp
    refine ⟨(h.window_iff x r n).mpr hr.toWindow, fun i hi ↦ ?_⟩
    rw [h.clock]
    exact Eq.trans (hr.chosen i hi) (hp i hi).symm

/-- Carry the entire prefix and terminal decision, not just existence
of a positive label. In the reverse direction subtract the translation. -/
theorem replayLabel_iff (ha : ∀ i y u, rule' i (y + d) u ↔ rule i y u)
    (n : ℕ) (x : E) (ℓ : ℤ) (q : ℕ) :
    O'.ReplayLabel θ n old' (x + d) rule' ℓ q ↔ O.ReplayLabel θ n old x rule ℓ q := by
  unfold ReplayLabel
  refine exists_congr fun k ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have ht (r : Trial E U) :
      (O'.feedbackProblem θ old' (O'.τ.tick k, (r.translate d).x (O'.τ.tick k))).IsFeasible ↔
        (O.feedbackProblem θ old (O.τ.tick k, r.x (O.τ.tick k))).IsFeasible := by
    rw [h.clock]
    exact h.isFeasible_iff _ _
  constructor
  · rintro ⟨s, hs, hv⟩
    let r := s.translate (-d)
    have he : r.translate d = s := by simp [r, Trial.translate]
    rw [← he] at hs hv
    exact ⟨r, (h.follows_iff ha x r k).mp hs, by simpa only [ht] using hv⟩
  · rintro ⟨r, hr, hv⟩
    exact ⟨r.translate d, (h.follows_iff ha x r k).mpr hr, by simpa only [ht] using hv⟩

/-- The unrestricted relation preserves all possible signs and call counts,
even when different optimizers give different outcomes. -/
theorem feedbackLabel_iff (n : ℕ) (x : E) (ℓ : ℤ) (q : ℕ) :
    O'.feedbackLabel θ n old' (x + d) ℓ q ↔ O.feedbackLabel θ n old x ℓ q := by
  rw [← replayLabel_any_iff, ← replayLabel_any_iff]
  exact h.replayLabel_iff (fun _ _ _ ↦ Iff.rfl) n x ℓ q

/-- Transport labels under compatible deterministic selectors. -/
theorem useInput_iff (hp : ∀ i y, pick' i (y + d) = pick i y)
    (n : ℕ) (x : E) (ℓ : ℤ) (q : ℕ) :
    O'.ReplayLabel θ n old' (x + d) (useInput pick') ℓ q ↔
      O.ReplayLabel θ n old x (useInput pick) ℓ q :=
  h.replayLabel_iff (fun i y _ ↦ by rw [useInput, useInput, hp i y]) n x ℓ q

open Feedback

/-- Transfer a screened observation only if the two admission tests agree.
These tests may also include high-order initial conditions. -/
theorem checked_iff {safe safe' : E → Prop} {score score' : StateClassifier E J → E → ℝ}
    (ha : ∀ x, Admitted safe' score' old' (x + d) ↔ Admitted safe score old x)
    (n : ℕ) (x : E) (ℓ : ℤ) (q : ℕ) :
    Checked safe' score' (O'.feedbackLabel θ n) old' (x + d) ℓ q ↔
      Checked safe score (O.feedbackLabel θ n) old x ℓ q := by
  rw [Checked, Checked, ha, h.feedbackLabel_iff]

/-- Transfer a fixed recorded batch, including rejected draws. This theorem
does not assert that training on it produces corresponding models. -/
theorem recorded_iff {I : Type*} {A A' : Protocol I E (StateClassifier E J)} {n : ℕ}
    (hl : A.label = O.feedbackLabel θ n) (hl' : A'.label = O'.feedbackLabel θ n)
    (ha : ∀ x, Admitted A'.safe A'.score old' (x + d) ↔ Admitted A.safe A.score old x)
    (b : Batch I E) :
    A'.Recorded old' (b.translate d) ↔ A.Recorded old b := by
  have hc (i : I) :
      Checked A'.safe A'.score A'.label old' ((b.translate d).state i) (b.sign i) (b.queries i) ↔
        Checked A.safe A.score A.label old (b.state i) (b.sign i) (b.queries i) := by
    rw [hl, hl']
    exact h.checked_iff ha _ _ _ _
  constructor
  · intro hr
    exact ⟨fun i hi hs ↦ hr.complete i hi ((ha _).mpr hs),
      fun i hi ↦ ⟨(hr.valid i hi).1, (hc i).mp (hr.valid i hi).2⟩⟩
  · intro hr
    exact ⟨fun i hi hs ↦ hr.complete i hi ((ha _).mp hs),
      fun i hi ↦ ⟨(hr.valid i hi).1, (hc i).mpr (hr.valid i hi).2⟩⟩

end Online.FeedbackTranslation
end SafeAutonomyCBF.Learning
