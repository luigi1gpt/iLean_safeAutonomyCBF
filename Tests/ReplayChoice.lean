module

import ILeanSafeAutonomyCBF
import all Tests.Counterexamples.ReplayAmbiguity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Regression tests for optimizer choices and recorded outcomes

Use counterexample 102 twice, keeping the plant and the optimizer set
fixed. Then set just the slack penalty to zero and start at the boundary.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.Learning ReplayAmbiguityCounterexample

namespace ReplayChoiceTests

noncomputable section

def policy (a : ℝ) : ℕ → ℝ → Input := fun _ _ ↦ (1, a)

theorem advance {a : ℝ} (ha : a ∈ Icc (3 / 4 : ℝ) 1) :
    O.CanAdvance () 2 none (5 / 4) (Online.useInput (policy a)) := by
  intro i hi r hr y Q _
  obtain rfl : i = 0 := by omega
  have h := prefix_run ha
  refine ⟨((1, a), 0), ?_, rfl, (run a).x, h.start.trans hr.start.symm, flow a 0⟩
  change (O.problem () (O.τ.tick 0, r.x (O.τ.tick 0))).IsOptimal _
  rw [hr.start]
  exact (first_optimal_iff _ _ _ _).mpr ⟨rfl, ha, rfl⟩

theorem chosen_iff {a : ℝ} (ha : a ∈ Icc (3 / 4 : ℝ) 1) (ℓ : ℤ) (q : ℕ) :
    O.ReplayLabel () 2 none (5 / 4) (Online.useInput (policy a)) ℓ q ↔
      ℓ = (if a = 1 then 1 else -1) ∧ q = 2 := by
  have one : O.ReplayLabel () 2 none (5 / 4) (Online.useInput (policy a))
      (if a = 1 then 1 else -1) 2 := by
    refine ⟨1, by decide, rfl, run a,
      ⟨Online.window_none_iff.mpr (prefix_run ha), fun _ _ ↦ rfl⟩, ?_⟩
    split
    · rename_i he
      exact .inl ⟨rfl, rfl, (second_iff ha).mpr he⟩
    · rename_i he
      exact .inr ⟨rfl, fun hp ↦ he ((second_iff ha).mp hp)⟩
  exact ⟨fun h ↦ h.unique one (Online.uniqueReplayInputs_useInput _),
    fun ⟨e, f⟩ ↦ e.symm ▸ f.symm ▸ one⟩

/-- Fixing a failing selector does not invalidate the existential positive path. -/
theorem two_policies :
    O.ReplayLabel () 2 none (5 / 4) (Online.useInput (policy (3 / 4))) (-1) 2 ∧
    O.ReplayLabel () 2 none (5 / 4) (Online.useInput (policy 1)) 1 2 ∧
    O.HasQPPath () 2 (5 / 4) :=
  ⟨(chosen_iff (by norm_num) _ _).mpr (by norm_num),
   (chosen_iff (by norm_num) _ _).mpr (by norm_num), ambiguity.2.2.2⟩

example :
    ∃! out : ℤ × ℕ,
      O.ReplayLabel () 2 none (5 / 4) (Online.useInput (policy 1)) out.1 out.2 :=
  (advance (by norm_num)).existsUnique (Online.uniqueReplayInputs_useInput _) (by decide)

/-- The unrestricted training batch is valid, but no one policy explains it. -/
theorem no_shared_policy (pick : ℕ → ℝ → Input) :
    ¬ (∀ i ∈ batch.rows, O.ReplayLabel () 2 none (batch.state i) (Online.useInput pick)
      (batch.sign i) (batch.queries i)) := by
  intro h
  have h0 := h false (Finset.mem_univ _)
  have h1 := h true (Finset.mem_univ _)
  exact (by decide : (-1 : ℤ) ≠ 1) (h0.unique h1 (Online.uniqueReplayInputs_useInput pick)).1

example : ¬ O.UniqueReplayInputs () 2 none (5 / 4) Online.anyInput :=
  fun h ↦ negative.not_hasQPPath h ambiguity.2.2.2

example : ∃ pick, O.ReplayLabel () 2 none (5 / 4) (Online.useInput pick) (-1) 2 :=
  Online.feedbackLabel_iff_exists_pick.mp feedback_negative

/-- A selected protocol may use a single tie-break across all rows. -/
def fixed : Feedback.Protocol Bool ℝ (StateClassifier ℝ Unit) :=
  { protocol with label := fun old x ↦ O.ReplayLabel () 2 old x (Online.useInput (policy 1)) }

def repeated : Feedback.Batch Bool ℝ := { batch with sign := fun _ ↦ 1 }

example : repeated.sign false = repeated.sign true ∧
    repeated.queries false = repeated.queries true := by
  have hr : fixed.Recorded none repeated := by
    refine ⟨fun _ _ _ ↦ Finset.mem_univ _, ?_⟩
    intro i _
    exact ⟨Finset.mem_univ _, (both_recorded.1.valid i (Finset.mem_univ _)).2.1,
      .inl rfl, Nat.succ_pos 1, two_policies.2.1⟩
  exact Online.recorded_agree (O := O) (θ := ()) (n := 2)
    (rule := Online.useInput (policy 1)) hr (fun _ _ _ h ↦ h)
    (Finset.mem_univ _) (Finset.mem_univ _) rfl (Online.uniqueReplayInputs_useInput _)

/-- At x=1 the physical minimizer is forced, even when slack is free. -/
def loose : Online Unit ℝ Input Unit := { O with weight := 0, weight_nonneg := le_rfl }

theorem any_slack (t δ : ℝ) (hδ : 0 ≤ δ) :
    (loose.problem () (t, 1)).IsOptimal ((1, 1), δ) := by
  have h := Online.feasible_iff.mp (optimal (t := t) (x := 1) (a := 1)
    (by norm_num) (by norm_num)).1
  refine ⟨Online.feasible_iff.mpr ⟨h.1, h.2.1, h.2.2.trans hδ⟩, fun z hz ↦ ?_⟩
  have hw : 1 ≤ z.1.1 := (Online.feasible_iff.mp hz).1.1.1
  change ‖((1, 1) : Input)‖ ^ 2 + 0 * δ ^ 2 ≤ ‖z.1‖ ^ 2 + 0 * z.2 ^ 2
  rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  have hm := (hw.trans (le_abs_self _)).trans (le_max_left |z.1.1| |z.1.2|)
  norm_num
  exact hm.trans (le_abs_self _)

theorem forced : loose.UniqueReplayInputs () 2 none 1 Online.anyInput := by
  intro i hi r hr y z w hz _ hw _
  obtain rfl : i = 0 := by omega
  have eq (v : Input × ℝ) (hv : (loose.feedbackProblem () none (loose.τ.tick 0, y)).IsOptimal v) :
      v.1 = (1, 1) := by
    change (loose.problem () (_, r.x (loose.τ.tick 0))).IsOptimal v at hv
    rw [hr.start] at hv
    obtain ⟨hu, hrow, _⟩ := Online.feasible_iff.mp hv.1
    have hc := hv.2 _ (any_slack _ 0 le_rfl).1
    change ‖v.1‖ ^ 2 + 0 * v.2 ^ 2 ≤ ‖((1, 1) : Input)‖ ^ 2 + 0 * 0 ^ 2 at hc
    rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs] at hc
    have ha := hrow ()
    change 0 ≤ O.value () () (_, 1) v.1 at ha
    rw [row] at ha
    have hm := (le_abs_self v.1.1).trans (le_max_left |v.1.1| |v.1.2|)
    norm_num at hc
    have hw' : v.1.1 ≤ 1 := hm.trans ((le_abs_self _).trans hc)
    exact Prod.ext (hw'.antisymm hu.1.1) (le_antisymm hu.2.2 (by change 1 ≤ v.1.2; linarith))
  exact (eq z hz).trans (eq w hw).symm

theorem executable : loose.CanAdvance () 2 none 1 Online.anyInput := by
  apply Online.canAdvance_of_compact (isCompact_Icc.prod isCompact_Icc) (continuous_id.pow 2)
  intro i _ r _ z _
  refine ⟨fun t ↦ r.x (loose.τ.tick i) + (-2 + z.1.2) * (t - loose.τ.tick i),
    by simp, fun t _ ↦ ?_⟩
  change HasDerivWithinAt _ (-2 + z.1.2) _ t
  simpa using! ((((hasDerivAt_id' t).sub_const (loose.τ.tick i)).const_mul
    (-2 + z.1.2)).const_add (r.x (loose.τ.tick i))).hasDerivWithinAt

theorem unique_negative {ℓ : ℤ} {q : ℕ} (h : loose.feedbackLabel () 2 none 1 ℓ q) :
    ℓ = -1 ∧ q = 2 := by
  let s : Trial ℝ Input := ⟨fun t ↦ 1 - t, fun _ ↦ ((1, 1), 0)⟩
  have hneg : loose.feedbackLabel () 2 none 1 (-1) 2 := by
    refine ⟨1, by decide, rfl, s, ?_, ?_, ?_, .inr ⟨rfl, ?_⟩⟩
    · change 1 - O.τ.tick 0 = 1
      simp [tick]
    · intro i hi
      obtain rfl : i = 0 := by omega
      change (loose.problem () (O.τ.tick 0, 1 - O.τ.tick 0)).IsOptimal ((1, 1), 0)
      rw [tick]
      simpa using! any_slack 0 0 le_rfl
    · intro i _ t _
      change HasDerivWithinAt (fun s : ℝ ↦ 1 - s) ((-2 : ℝ) + 1) _ t
      rw [show (-2 : ℝ) + 1 = -1 by norm_num]
      exact ((hasDerivAt_id' t).const_sub 1).hasDerivWithinAt
    · intro hf
      have hp := (point (O.τ.tick 1) (1 - O.τ.tick 1)).mp hf
      rw [tick] at hp
      norm_num at hp
  exact Online.feedbackLabel_unique forced h hneg

example : (∃ r, loose.QPLabel () 2 1 r (-1)) ∧ ¬ loose.HasQPPath () 2 1 := by
  have hn : ¬ loose.HasQPPath () 2 1 := by
    intro hp
    obtain ⟨_, h⟩ := Online.feedbackLabel_none_iff.mpr hp
    exact (by decide : (1 : ℤ) ≠ -1) (unique_negative h).1
  exact ⟨(Online.negative_iff_not_hasQPPath executable forced (by decide)).mpr hn, hn⟩

example : ¬ ((∃ a k, loose.feedbackLabel () 2 none 1 a k) ∧
    ∀ a k, loose.feedbackLabel () 2 none 1 a k → a = 1) := by
  rw [← Online.hasQPPath_iff_all_positive forced]
  rintro ⟨_, h⟩
  obtain ⟨_, h'⟩ := Online.feedbackLabel_none_iff.mpr ⟨_, h⟩
  exact (by decide : (1 : ℤ) ≠ -1) (unique_negative h').1

/-- A deterministic rule that fails to select an optimizer supplies no
verdict. The raw feasible set at the initial state is unchanged. -/
theorem bad_policy (a : ℤ) (q : ℕ) :
    ¬ O.ReplayLabel () 2 none (5 / 4) (Online.useInput (policy 0)) a q := by
  rintro ⟨k, hk, rfl, r, hr, h⟩
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · rcases h with hp | hn
    · have := hp.2.1
      omega
    · rw [hr.start] at hn
      exact hn.2 ((point _ _).mpr (by norm_num))
  · have ho := hr.optimal 0 Nat.zero_lt_one
    have hc : (r.z 0).1 = (1, 0) := hr.chosen 0 Nat.zero_lt_one
    rw [hr.start] at ho
    have hb := (Online.feasible_iff.mp (show (O.problem () (O.τ.tick 0, 5 / 4)).Feasible
      (r.z 0) from ho.1)).2.1 ()
    rw [hc, row] at hb
    norm_num at hb

example (a : ℤ) (q : ℕ) : ¬ O.ReplayLabel () 0 none 1 (Online.useInput (policy 1)) a q :=
  fun h ↦ (Nat.not_lt_zero _) (h.choose_spec.1)

end
end ReplayChoiceTests
